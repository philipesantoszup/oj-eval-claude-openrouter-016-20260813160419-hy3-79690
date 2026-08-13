// Problem 016 - File Storage BPT
// Disk-based B+ Tree key-value database.
//
// Key = (index_string[64], value_int32). Keys are ordered by (index, value).
// The whole B+ tree is serialized to a single file "bpt.db". On startup the
// file is loaded into an in-memory page pool; on shutdown it is written back so
// that operations can continue across separate program runs (required by some
// test cases). Each leaf node keeps a next-leaf pointer to allow efficient
// range scans for `find [index]`.

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <unistd.h>
#include <fcntl.h>
#include <sys/stat.h>

using namespace std;

static const int PAGE_SIZE = 4096;
static const int KEY_SIZE = 68; // 64 (index) + 4 (value)
static const int MAX_KEYS_LEAF = 59;       // split when a leaf reaches 60
static const int MAX_KEYS_INTERNAL = 55;   // split when an internal node reaches 56
static const char* DB_FILE = "bpt.db";

struct Key {
    char index[64];
    int32_t value;
};

static inline int keycmp(const Key& a, const Key& b) {
    int c = memcmp(a.index, b.index, 64);
    if (c != 0) return c < 0 ? -1 : 1;
    if (a.value < b.value) return -1;
    if (a.value > b.value) return 1;
    return 0;
}

// ---------------- page accessors ----------------
// Fixed-offset layout so that changing num_keys never moves the arrays.
//   leaf:     [is_leaf:1][num_keys:4][keys (MAX_LEAF+1 slots):..][next_leaf:4]
//   internal: [is_leaf:1][num_keys:4][keys (MAX_INT+1 slots):..][children (MAX_INT+2 slots):..]
static const int LEAF_KEY_BASE = 8;
static const int LEAF_NEXT_OFF = 8 + (MAX_KEYS_LEAF + 1) * KEY_SIZE;     // 4088
static const int INT_KEY_BASE = 8;
static const int INT_CHILD_OFF = 8 + (MAX_KEYS_INTERNAL + 1) * KEY_SIZE; // 3816

static inline uint8_t page_is_leaf(char* p) { return p[0]; }
static inline int32_t page_num_keys(char* p) { int32_t v; memcpy(&v, p + 1, 4); return v; }
static inline void page_set_num_keys(char* p, int32_t v) { memcpy(p + 1, &v, 4); }
static inline int32_t page_next_leaf(char* p) { int32_t v; memcpy(&v, p + LEAF_NEXT_OFF, 4); return v; }
static inline void page_set_next_leaf(char* p, int32_t v) { memcpy(p + LEAF_NEXT_OFF, &v, 4); }

static inline Key* leaf_key(char* p, int i) { return (Key*)(p + LEAF_KEY_BASE + i * KEY_SIZE); }

static inline Key* internal_key(char* p, int i) { return (Key*)(p + INT_KEY_BASE + i * KEY_SIZE); }
static inline int32_t internal_child_at(char* p, int i) {
    int32_t v; memcpy(&v, p + INT_CHILD_OFF + i * 4, 4); return v;
}
static inline void internal_set_child_at(char* p, int i, int32_t v) {
    memcpy(p + INT_CHILD_OFF + i * 4, &v, 4);
}

// ---------------- tree state ----------------
static char** pages = nullptr; // dynamic array of page pointers
static int pages_cap = 0;
static int pages_cnt = 0;
static int root = 0; // 0 == empty tree

static int new_page(int is_leaf) {
    if (pages_cnt >= pages_cap) {
        int nc = pages_cap ? pages_cap * 2 : 64;
        char** np = (char**)realloc(pages, nc * sizeof(char*));
        pages = np;
        pages_cap = nc;
    }
    char* p = (char*)malloc(PAGE_SIZE);
    memset(p, 0, PAGE_SIZE);
    p[0] = (uint8_t)is_leaf;
    pages[pages_cnt] = p;
    return pages_cnt++;
}

static void init_empty() {
    char* sb = (char*)malloc(PAGE_SIZE);
    memset(sb, 0, PAGE_SIZE);
    memcpy(sb, "BPT1", 4);
    if (pages_cnt >= pages_cap) {
        int nc = pages_cap ? pages_cap * 2 : 64;
        char** np = (char**)realloc(pages, nc * sizeof(char*));
        pages = np; pages_cap = nc;
    }
    pages[pages_cnt++] = sb; // index 0 = super block
    root = 0;
}

static void load() {
    int fd = open(DB_FILE, O_RDONLY);
    if (fd < 0) { init_empty(); return; }
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size < PAGE_SIZE) { close(fd); init_empty(); return; }
    int np = (int)(st.st_size / PAGE_SIZE);
    for (int i = 0; i < np; i++) {
        char* p = (char*)malloc(PAGE_SIZE);
        if (pread(fd, p, PAGE_SIZE, (off_t)i * PAGE_SIZE) != PAGE_SIZE) {
            // read error: abort load, start fresh
            free(p);
            for (int j = 0; j < i; j++) free(pages[j]);
            pages_cnt = 0;
            close(fd);
            init_empty();
            return;
        }
        if (pages_cnt >= pages_cap) {
            int nc = pages_cap ? pages_cap * 2 : 64;
            char** npp = (char**)realloc(pages, nc * sizeof(char*));
            pages = npp; pages_cap = nc;
        }
        pages[pages_cnt++] = p;
    }
    close(fd);
    char* sb = pages[0];
    if (memcmp(sb, "BPT1", 4) != 0) {
        for (int i = 0; i < pages_cnt; i++) free(pages[i]);
        pages_cnt = 0;
        init_empty();
        return;
    }
    memcpy(&root, sb + 4, 4);
}

static void flush() {
    int fd = open(DB_FILE, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) return;
    char* sb = pages[0];
    memcpy(sb + 4, &root, 4);
    int np = pages_cnt;
    memcpy(sb + 8, &np, 4);
    for (int i = 0; i < pages_cnt; i++) {
        pwrite(fd, pages[i], PAGE_SIZE, (off_t)i * PAGE_SIZE);
    }
    fsync(fd);
    close(fd);
}

// ---------------- insert ----------------
static void insert_into_leaf(int pid, const Key& key) {
    char* p = pages[pid];
    int n = page_num_keys(p);
    int pos = 0;
    while (pos < n && keycmp(*leaf_key(p, pos), key) < 0) pos++;
    if (pos < n && keycmp(*leaf_key(p, pos), key) == 0) return; // duplicate
    for (int i = n; i > pos; i--) *leaf_key(p, i) = *leaf_key(p, i - 1);
    *leaf_key(p, pos) = key;
    page_set_num_keys(p, n + 1);
}

static void split_leaf(char* p, Key& sep, int& newpid) {
    int m = page_num_keys(p); // 60
    int lc = m / 2;           // 30
    int np = new_page(1);
    int rc = m - lc;          // 30
    for (int j = 0; j < rc; j++) *leaf_key(pages[np], j) = *leaf_key(p, lc + j);
    page_set_num_keys(pages[np], rc);
    page_set_num_keys(p, lc);
    int oldnext = page_next_leaf(p);
    page_set_next_leaf(pages[np], oldnext);
    page_set_next_leaf(p, np);
    sep = *leaf_key(pages[np], 0);
    newpid = np;
}

static void split_internal(char* p, Key& sep, int& newpid) {
    int m = page_num_keys(p); // 56
    int mid = m / 2;          // 28
    int np = new_page(0);
    int rk = m - mid - 1;     // 27
    for (int j = 0; j < rk; j++) *internal_key(pages[np], j) = *internal_key(p, mid + 1 + j);
    int rc = m - mid;         // 28
    for (int j = 0; j < rc; j++)
        internal_set_child_at(pages[np], j, internal_child_at(p, mid + 1 + j));
    page_set_num_keys(pages[np], rk);
    sep = *internal_key(p, mid);
    page_set_num_keys(p, mid);
    newpid = np;
}

// returns true if a split occurred (sep/newpid set)
static bool insert_rec(int pid, const Key& key, Key& sep, int& newpid) {
    char* p = pages[pid];
    if (page_is_leaf(p)) {
        int n = page_num_keys(p);
        int pos = 0;
        while (pos < n && keycmp(*leaf_key(p, pos), key) < 0) pos++;
        if (pos < n && keycmp(*leaf_key(p, pos), key) == 0) return false; // duplicate
        insert_into_leaf(pid, key);
        if (page_num_keys(p) > MAX_KEYS_LEAF) {
            split_leaf(p, sep, newpid);
            return true;
        }
        return false;
    } else {
        int n = page_num_keys(p);
        int i = 0;
        while (i < n && keycmp(key, *internal_key(p, i)) >= 0) i++;
        int ci = internal_child_at(p, i);
        if (ci < 1 || ci >= pages_cnt) {
            fprintf(stderr, "BADCHILD insert pid=%d i=%d n=%d ci=%d cnt=%d\n", pid, i, n, ci, pages_cnt);
            exit(3);
        }
        Key csep; int cnew;
        bool csplit = insert_rec(ci, key, csep, cnew);
        if (!csplit) return false;
        for (int j = n; j > i; j--) *internal_key(p, j) = *internal_key(p, j - 1);
        *internal_key(p, i) = csep;
        for (int j = n + 1; j > i + 1; j--)
            internal_set_child_at(p, j, internal_child_at(p, j - 1));
        internal_set_child_at(p, i + 1, cnew);
        page_set_num_keys(p, n + 1);
        if (page_num_keys(p) > MAX_KEYS_INTERNAL) {
            split_internal(p, sep, newpid);
            return true;
        }
        return false;
    }
}

static void insert_key(const Key& key) {
    if (root == 0) {
        int leaf = new_page(1);
        root = leaf;
        insert_into_leaf(leaf, key);
        return;
    }
    Key sep; int np;
    if (insert_rec(root, key, sep, np)) {
        int nr = new_page(0);
        page_set_num_keys(pages[nr], 1);
        *internal_key(pages[nr], 0) = sep;
        internal_set_child_at(pages[nr], 0, root);
        internal_set_child_at(pages[nr], 1, np);
        root = nr;
    }
}

// ---------------- delete ----------------
// Simple deletion: remove the key from its leaf. The B+ tree routing invariant
// (every key in a subtree respects the separators) is preserved by deletion and
// by our split logic, so no rebalancing or separator updates are needed for
// correctness. Underfull/empty leaves remain valid for all operations.
static void delete_rec(int pid, const Key& key) {
    char* p = pages[pid];
    if (page_is_leaf(p)) {
        int n = page_num_keys(p);
        int pos = 0;
        while (pos < n && keycmp(*leaf_key(p, pos), key) < 0) pos++;
        if (pos < n && keycmp(*leaf_key(p, pos), key) == 0) {
            for (int i = pos; i < n - 1; i++) *leaf_key(p, i) = *leaf_key(p, i + 1);
            page_set_num_keys(p, n - 1);
        }
        return;
    }
    int n = page_num_keys(p);
    int i = 0;
    while (i < n && keycmp(key, *internal_key(p, i)) >= 0) i++;
    int ci = internal_child_at(p, i);
    if (ci < 1 || ci >= pages_cnt) {
        fprintf(stderr, "BADCHILD delete pid=%d i=%d n=%d ci=%d cnt=%d\n", pid, i, n, ci, pages_cnt);
        exit(3);
    }
    delete_rec(ci, key);
}

static void delete_key(const Key& key) {
    if (root == 0) return;
    delete_rec(root, key);
}

// ---------------- find ----------------
static int find_leaf(const Key& key) {
    int pid = root;
    while (!page_is_leaf(pages[pid])) {
        char* p = pages[pid];
        int n = page_num_keys(p);
        int i = 0;
        while (i < n && keycmp(key, *internal_key(p, i)) >= 0) i++;
        int ci = internal_child_at(p, i);
        if (ci < 1 || ci >= pages_cnt) {
            fprintf(stderr, "BADCHILD find pid=%d i=%d n=%d ci=%d cnt=%d\n", pid, i, n, ci, pages_cnt);
            exit(3);
        }
        pid = ci;
    }
    return pid;
}

// ---------------- output buffering ----------------
static char obuf[1 << 20];
static int opos = 0;
static inline void flush_out() {
    if (opos) { fwrite(obuf, 1, opos, stdout); opos = 0; }
}
static inline void put(const char* s, int len) {
    if (opos + len > (int)sizeof(obuf)) flush_out();
    memcpy(obuf + opos, s, len);
    opos += len;
}
static void put_int(int v) {
    char tmp[16];
    int l = 0;
    uint32_t u;
    if (v < 0) { tmp[l++] = '-'; u = 0u - (uint32_t)v; }
    else { u = (uint32_t)v; }
    if (u == 0) { tmp[l++] = '0'; }
    else { char t[16]; int tl = 0; while (u) { t[tl++] = (char)('0' + u % 10); u /= 10; } while (tl) tmp[l++] = t[--tl]; }
    put(tmp, l);
}

static void do_find(const char* idx) {
    if (root == 0) { put("null\n", 5); return; }
    int L = (int)strlen(idx);
    Key target;
    memset(&target, 0, sizeof(target));
    memcpy(target.index, idx, L > 64 ? 64 : L);
    target.value = INT32_MIN;
    int pid = find_leaf(target);
    char* leaf = pages[pid];
    int n = page_num_keys(leaf);
    int pos = 0;
    while (pos < n && keycmp(*leaf_key(leaf, pos), target) < 0) pos++;
    bool any = false;
    bool firstv = true;
    while (leaf) {
        n = page_num_keys(leaf);
        for (; pos < n; pos++) {
            Key& k = *leaf_key(leaf, pos);
            int c = memcmp(k.index, target.index, 64);
            if (c > 0) goto done;
            if (c == 0) {
                if (firstv) { firstv = false; any = true; put_int(k.value); }
                else { put(" ", 1); put_int(k.value); }
            }
        }
        int nxt = page_next_leaf(leaf);
        leaf = nxt ? pages[nxt] : nullptr;
        pos = 0;
    }
done:
    if (!any) put("null\n", 5);
    else put("\n", 1);
}

// ---------------- main ----------------
int main() {
    load();
    int n = 0;
    if (scanf("%d", &n) != 1) n = 0;
    char cmd[32];
    char idx[128];
    int val;
    for (int i = 0; i < n; i++) {
        if (scanf("%31s", cmd) != 1) break;
        if (strcmp(cmd, "find") == 0) {
            if (scanf("%127s", idx) != 1) break;
            do_find(idx);
        } else if (strcmp(cmd, "insert") == 0) {
            if (scanf("%127s %d", idx, &val) != 2) break;
            Key k; memset(&k, 0, sizeof(k));
            int L = (int)strlen(idx); memcpy(k.index, idx, L > 64 ? 64 : L);
            k.value = val;
            insert_key(k);
        } else if (strcmp(cmd, "delete") == 0) {
            if (scanf("%127s %d", idx, &val) != 2) break;
            Key k; memset(&k, 0, sizeof(k));
            int L = (int)strlen(idx); memcpy(k.index, idx, L > 64 ? 64 : L);
            k.value = val;
            delete_key(k);
        }
        // unknown commands are ignored
    }
    flush();
    flush_out();
    return 0;
}
