// File-storage key-value DB.
// Uses a sorted block-linked list on a single file (db.bin) with a small
// in-memory block index (first/last key per block) for O(log B) lookup.
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <vector>
#include <string>
#include <algorithm>

using namespace std;

static const int BLOCK_SIZE = 4096;
static const char* DB_FILE = "db.bin";

struct Entry {
    string index;
    uint32_t value;
    bool operator<(const Entry& o) const {
        if (index != o.index) return index < o.index;
        return value < o.value;
    }
    bool operator==(const Entry& o) const {
        return index == o.index && value == o.value;
    }
};

struct Block {
    uint32_t next; // next block id in chain, 0 = end
    vector<Entry> entries;

    int byteSize() const {
        int s = 4 + 2; // next + count
        for (auto& e : entries) s += 1 + (int)e.index.size() + 4;
        return s;
    }
};

static FILE* fp = nullptr;
static uint32_t total_blocks = 1; // total blocks in file (incl free + header)
static uint32_t head_block = 0;   // first data block in chain (0 = empty)
static uint32_t free_head = 0;    // head of free list (0 = none)

struct BlockInfo {
    // We store first_entry (key,value) so we can binary-search within blocks
    // that share the same first key. last_key is enough for range filtering.
    Entry first_entry;
    string last_key;
    uint32_t block_id;
};
static vector<BlockInfo> blockIndex;

static char rwbuf[BLOCK_SIZE];

static inline void readBlockRaw(uint32_t bid) {
    fseek(fp, (long)bid * BLOCK_SIZE, SEEK_SET);
    size_t got = fread(rwbuf, 1, BLOCK_SIZE, fp);
    if (got < BLOCK_SIZE) memset(rwbuf + got, 0, BLOCK_SIZE - got);
}

static inline void writeBlockRaw(uint32_t bid) {
    fseek(fp, (long)bid * BLOCK_SIZE, SEEK_SET);
    fwrite(rwbuf, 1, BLOCK_SIZE, fp);
}

static void deserBlock(Block& b) {
    memcpy(&b.next, rwbuf, 4);
    uint16_t n;
    memcpy(&n, rwbuf + 4, 2);
    b.entries.clear();
    b.entries.reserve(n);
    int offset = 6;
    for (int i = 0; i < n; i++) {
        uint8_t len = (uint8_t)rwbuf[offset++];
        Entry e;
        e.index.assign(rwbuf + offset, len);
        offset += len;
        memcpy(&e.value, rwbuf + offset, 4);
        offset += 4;
        b.entries.push_back(std::move(e));
    }
}

static void serBlock(const Block& b) {
    memset(rwbuf, 0, BLOCK_SIZE);
    memcpy(rwbuf, &b.next, 4);
    uint16_t n = (uint16_t)b.entries.size();
    memcpy(rwbuf + 4, &n, 2);
    int offset = 6;
    for (auto& e : b.entries) {
        uint8_t len = (uint8_t)e.index.size();
        rwbuf[offset++] = (char)len;
        memcpy(rwbuf + offset, e.index.data(), len);
        offset += len;
        memcpy(rwbuf + offset, &e.value, 4);
        offset += 4;
    }
}

static void readBlock(uint32_t bid, Block& b) {
    readBlockRaw(bid);
    deserBlock(b);
}

static void writeBlock(uint32_t bid, const Block& b) {
    serBlock(b);
    writeBlockRaw(bid);
}

static void readHeader() {
    fseek(fp, 0, SEEK_SET);
    size_t got = fread(rwbuf, 1, BLOCK_SIZE, fp);
    if (got < BLOCK_SIZE) memset(rwbuf + got, 0, BLOCK_SIZE - got);
    memcpy(&total_blocks, rwbuf, 4);
    memcpy(&head_block, rwbuf + 4, 4);
    memcpy(&free_head, rwbuf + 8, 4);
    if (total_blocks == 0) total_blocks = 1;
}

static void writeHeader() {
    memset(rwbuf, 0, BLOCK_SIZE);
    memcpy(rwbuf, &total_blocks, 4);
    memcpy(rwbuf + 4, &head_block, 4);
    memcpy(rwbuf + 8, &free_head, 4);
    fseek(fp, 0, SEEK_SET);
    fwrite(rwbuf, 1, BLOCK_SIZE, fp);
}

static uint32_t allocBlock() {
    if (free_head != 0) {
        uint32_t bid = free_head;
        Block b;
        readBlock(bid, b);
        free_head = b.next;
        return bid;
    }
    uint32_t bid = total_blocks++;
    return bid;
}

static void freeBlockId(uint32_t bid) {
    Block b;
    b.next = free_head;
    b.entries.clear();
    writeBlock(bid, b);
    free_head = bid;
}

static void buildIndex() {
    blockIndex.clear();
    uint32_t bid = head_block;
    while (bid != 0) {
        Block b;
        readBlock(bid, b);
        BlockInfo info;
        info.block_id = bid;
        if (!b.entries.empty()) {
            info.first_entry = b.entries.front();
            info.last_key = b.entries.back().index;
        }
        blockIndex.push_back(std::move(info));
        bid = b.next;
        if (blockIndex.size() > 200000) break; // safety
    }
}

static int findInsertBlock(const Entry& e) {
    if (blockIndex.empty()) return -1;
    int lo = 0, hi = (int)blockIndex.size() - 1;
    int idx = -1;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        if (!(e < blockIndex[mid].first_entry)) { idx = mid; lo = mid + 1; }
        else hi = mid - 1;
    }
    if (idx == -1) idx = 0;
    return idx;
}

static void doInsert(const string& key, uint32_t val) {
    Entry e{key, val};
    if (blockIndex.empty()) {
        uint32_t bid = allocBlock();
        Block b;
        b.next = 0;
        b.entries.push_back(e);
        writeBlock(bid, b);
        head_block = bid;
        BlockInfo info{e, key, bid};
        blockIndex.push_back(std::move(info));
        return;
    }
    int idx = findInsertBlock(e);
    Block b;
    readBlock(blockIndex[idx].block_id, b);
    auto it = lower_bound(b.entries.begin(), b.entries.end(), e);
    b.entries.insert(it, e);

    if (b.byteSize() <= BLOCK_SIZE) {
        writeBlock(blockIndex[idx].block_id, b);
        blockIndex[idx].first_entry = b.entries.front();
        blockIndex[idx].last_key = b.entries.back().index;
    } else {
        // Split block in two
        Block left, right;
        int n = (int)b.entries.size();
        int half = n / 2;
        left.entries.assign(b.entries.begin(), b.entries.begin() + half);
        right.entries.assign(b.entries.begin() + half, b.entries.end());

        uint32_t newBid = allocBlock();
        right.next = b.next;
        left.next = newBid;

        writeBlock(blockIndex[idx].block_id, left);
        writeBlock(newBid, right);

        BlockInfo leftInfo{left.entries.front(), left.entries.back().index, blockIndex[idx].block_id};
        BlockInfo rightInfo{right.entries.front(), right.entries.back().index, newBid};
        blockIndex[idx] = std::move(leftInfo);
        blockIndex.insert(blockIndex.begin() + idx + 1, std::move(rightInfo));
    }
}

static void findRange(const string& key, int& left, int& right) {
    int n = (int)blockIndex.size();
    left = n;
    int lo = 0, hi = n - 1;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        if (blockIndex[mid].last_key >= key) { left = mid; hi = mid - 1; }
        else lo = mid + 1;
    }
    right = -1;
    lo = 0; hi = n - 1;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        if (blockIndex[mid].first_entry.index <= key) { right = mid; lo = mid + 1; }
        else hi = mid - 1;
    }
}

static void doDelete(const string& key, uint32_t val) {
    Entry e{key, val};
    int left, right;
    findRange(key, left, right);
    if (left > right) return;
    for (int i = left; i <= right; i++) {
        Block b;
        readBlock(blockIndex[i].block_id, b);
        auto it = lower_bound(b.entries.begin(), b.entries.end(), e);
        if (it != b.entries.end() && *it == e) {
            b.entries.erase(it);
            if (b.entries.empty()) {
                uint32_t bid = blockIndex[i].block_id;
                if (i > 0) {
                    Block prev;
                    readBlock(blockIndex[i-1].block_id, prev);
                    prev.next = b.next;
                    writeBlock(blockIndex[i-1].block_id, prev);
                } else {
                    head_block = b.next;
                }
                freeBlockId(bid);
                blockIndex.erase(blockIndex.begin() + i);
            } else {
                writeBlock(blockIndex[i].block_id, b);
                blockIndex[i].first_entry = b.entries.front();
                blockIndex[i].last_key = b.entries.back().index;
            }
            return;
        }
    }
}

static void doFind(const string& key) {
    int left, right;
    findRange(key, left, right);
    bool found = false;
    if (left <= right) {
        for (int i = left; i <= right; i++) {
            Block b;
            readBlock(blockIndex[i].block_id, b);
            for (auto& e : b.entries) {
                if (e.index == key) {
                    if (found) putchar(' ');
                    printf("%u", e.value);
                    found = true;
                } else if (e.index > key) {
                    break;
                }
            }
        }
    }
    if (!found) fputs("null", stdout);
    putchar('\n');
}

int main() {
    // Try to open existing DB; create new if missing.
    fp = fopen(DB_FILE, "rb+");
    bool fresh = false;
    if (!fp) {
        fp = fopen(DB_FILE, "wb+");
        if (!fp) { perror("fopen"); return 1; }
        fresh = true;
    }
    setvbuf(stdout, nullptr, _IOFBF, 1 << 16);

    if (fresh) {
        total_blocks = 1;
        head_block = 0;
        free_head = 0;
        writeHeader();
    } else {
        readHeader();
        buildIndex();
    }

    int n;
    if (scanf("%d", &n) != 1) {
        fclose(fp);
        return 0;
    }
    char cmd[16], idx[80];
    uint32_t val;
    for (int i = 0; i < n; i++) {
        if (scanf("%15s", cmd) != 1) break;
        if (cmd[0] == 'i') {
            scanf("%79s %u", idx, &val);
            doInsert(string(idx), val);
        } else if (cmd[0] == 'd') {
            scanf("%79s %u", idx, &val);
            doDelete(string(idx), val);
        } else { // find
            scanf("%79s", idx);
            doFind(string(idx));
        }
    }

    writeHeader();
    fflush(fp);
    fclose(fp);
    return 0;
}
