#pragma once
// codex-2f29, #856. Included by c5bfs after NodeMeta and expand_state.
// In an unconditional search an ID is inserted once and is never promoted.
// Its parent ID and two bits per syllable suffice to recover every queue.
#include "checkpoint_block.hpp"
#include <cmath>

namespace c5_io {
using checkpoint_io::Block;
using checkpoint_io::require;
namespace fs = std::filesystem;
using Nodes = vector<NodeMeta>;
using Buckets = vector<deque<uint32_t>>;
using Index = unordered_map<string, uint32_t>;
constexpr uint64_t seed = 14695981039346656037ULL;

inline void check_paths(const string &path, const string &jobs, const string &out, const string &tel) {
  // Before any output creation or stale-certificate cleanup. Resolve
  // symlinked parents as well as a direct alias of the journal directory.
  auto dir = fs::weakly_canonical(fs::absolute(path));
  require(!fs::is_symlink(fs::symlink_status(path)), "directory is a symlink");
  for (const string *p : {&jobs, &out, &tel}) {
    if (p->empty()) continue;
    if (p != &jobs)
      require(fs::symlink_status(*p).type() == fs::file_type::not_found, "need fresh output paths");
    auto file = fs::weakly_canonical(fs::absolute(*p));
    auto rel = file.lexically_relative(dir);
    require(!rel.empty() && *rel.begin() == "..", "keep inputs and outputs outside the journal");
    // On a case-insensitive filesystem canonical() need not normalize case.
    if (fs::exists(dir))
      for (auto parent = file.parent_path(); ; parent = parent.parent_path()) {
        require(!fs::equivalent(parent, dir), "file inside journal");
        if (parent == parent.root_path()) break;
      }
  }
}

class Journal {
  int dir = -1, telemetry = -1;
  string signature;
  uint64_t chain = seed;
  uint32_t parts = 0, saved = 1;
  uint32_t bound, width;
  int cap;

  void marker(bool save) {
    Block b(dir, "CURRENT", seed, save);
    b.check(int(signature.size()));
    string value = signature;
    b.bytes(value.data(), value.size());
    require(value == signature, "different engine, settings or input");
    uint32_t limit = bound;
    b.scalar(limit);
    b.scalar(parts);
    b.scalar(committed);
    b.scalar(saved);
    b.scalar(chain);
    b.scalar(seconds);
    b.finish();
    require(limit <= bound && saved >= 1 && saved <= limit && parts <= committed && committed <= saved &&
            isfinite(seconds) && seconds >= 0, "decreased limit or invalid marker");
  }

  static string part(uint32_t n) { return "part-" + to_string(n) + ".bin"; }

  // The format stores each appended ID once. Do not copy the visited
  // index, queues, or (potentially much longer) witness strings to disk.
  static void put(Block &b, const NodeMeta &node) {
    uint32_t parent = node.par;
    uint16_t n = uint16_t(node.s.size());
    b.scalar(parent);
    b.scalar(n);
    unsigned char buf[2500];
    for (size_t j = 0; j < n; ++j) {
      if (!(j % 4)) buf[j / 4] = 0;
      buf[j / 4] |= (node.s[j] - '1') << (2 * (j % 4));
    }
    b.bytes(buf, (n + 3) / 4);
  }

  void get(Block &b, Nodes &nodes, Index &idx) const {
    uint32_t parent = 0;
    uint16_t n = 0;
    b.scalar(parent);
    b.scalar(n);
    require(parent < nodes.size() && n && n <= cap && n % 2 == 0, "bad parent or length");
    unsigned char buf[2500];
    b.bytes(buf, (n + 3) / 4);
    string s(n, '1');
    for (size_t j = 0; j < n; ++j)
      s[j] += (buf[j / 4] >> (2 * (j % 4))) & 3;
    require(canon(fromDigits(s)) == s && idx.emplace(s, uint32_t(nodes.size())).second,
            "noncanonical or duplicate state");
    nodes.push_back({std::move(s), parent, '?', true, ""});
  }

  // Reverse the scheduler, not just the order of discoveries. First pop
  // the *entire* shortest-length batch. Then append each parent's children
  // in insertion order. A parent can have no new children. The next batch
  // can switch lengths, including to a newly discovered shorter length.
  void replay(const Nodes &nodes, Buckets &queues, size_t cursor, uint32_t count, int &front) const {
    while (count) {
      front = 0;
      while (front <= cap && queues[front].empty()) ++front;
      require(front <= cap, "early frontier exhaustion");
      auto &q = queues[front];
      size_t n = min(size_t(width), q.size());
      require(n <= count, "incomplete batch");
      for (size_t j = 0; j < n; ++j) {
        auto parent = q.front();
        q.pop_front();
        while (cursor < nodes.size() && nodes[cursor].par == parent) {
          queues[nodes[cursor].s.size()].push_back(uint32_t(cursor));
          ++cursor;
        }
      }
      count -= uint32_t(n);
    }
    require(cursor == nodes.size(), "unexpanded parent or out-of-order child");
  }

public:
  uint32_t committed = 0;
  double seconds = 0;
  Journal(const Journal &) = delete;
  Journal(const string &path, bool resume, const string &settings, long limit, int threads, int length)
      : signature(settings), bound(uint32_t(limit)), width(0), cap(length) {
    if (path.empty()) return;
    require(signature.size() < size_t(INT_MAX) && threads <= INT_MAX / 8, "oversize settings");
    width = 8U * unsigned(threads);
    if (!resume) require(mkdir(path.c_str(), 0700) == 0, "need a fresh directory");
    dir = open(path.c_str(), O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    require(dir >= 0 && flock(dir, LOCK_EX | LOCK_NB) == 0, "missing or busy directory");
    for (unsigned char c : signature) chain = (chain ^ c) * 1099511628211ULL;
  }
  ~Journal() {
    if (telemetry >= 0) close(telemetry);
    if (dir >= 0) close(dir);
  }
  bool enabled() const { return dir >= 0; }

  // Another attempt can publish a proof between the path check and
  // this process's first report. Never append through a reused name.
  void report(const string &path, const string &line) {
    if (telemetry < 0) {
      telemetry = open(path.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
      require(telemetry >= 0, "cannot create fresh telemetry");
    }
    struct stat dest{}, opened{};
    require(fstat(telemetry, &opened) == 0 && lstat(path.c_str(), &dest) == 0 &&
            opened.st_nlink == 1 && opened.st_dev == dest.st_dev && opened.st_ino == dest.st_ino,
            "telemetry path changed");
    for (size_t pos = 0; pos < line.size();) {
      ssize_t n = write(telemetry, line.data()+pos, line.size()-pos);
      if (n < 0 && errno == EINTR) continue;
      require(n > 0, "cannot write telemetry");
      pos += size_t(n);
    }
  }

  void start(bool resume, Nodes &nodes, Index &idx, Buckets &queues, int &front) {
    if (!enabled()) return;
    uint64_t sum = chain;
    marker(!resume);
    uint32_t prior = 0;
    for (uint32_t i = 1; i <= parts; ++i) {
      Block b(dir, part(i), sum, false);
      uint32_t id = 0, expanded = 0, end = 0;
      b.scalar(id);
      b.scalar(expanded);
      b.scalar(end);
      require(id == i && prior < expanded && expanded <= committed &&
              nodes.size() <= end && end <= saved && expanded <= end, "invalid batch counters");
      const size_t first = nodes.size();
      while (nodes.size() < end) get(b, nodes, idx);
      sum = b.finish();
      replay(nodes, queues, first, expanded - prior, front);
      prior = expanded;
    }
    require(sum == chain && prior == committed && saved == nodes.size(), "wrong journal chain");
  }

  void save(const Nodes &nodes, size_t end, long expanded, double elapsed) {
    if (!enabled() || expanded == committed) return;
    require(end <= nodes.size() && end >= saved && end <= bound && expanded > committed &&
            size_t(expanded) <= end, "bad commit boundary");
    ++parts;
    committed = uint32_t(expanded);
    seconds = elapsed;
    Block b(dir, part(parts), chain, true);
    b.scalar(parts);
    b.scalar(committed);
    uint32_t total = uint32_t(end);
    b.scalar(total);
    for (size_t i = saved; i < end; ++i) put(b, nodes[i]);
    chain = b.finish();
    saved = total;
    marker(true);
  }
};

// No certificate text is trusted from disk. Recreate only missing edges
// on the final path, with the original move generator and tie order.
inline void recover(NodeMeta &child, const Nodes &nodes, const ExpandConfig &cfg) {
  if (child.tag != '?') return;
  vector<Succ> successors;
  expand_state(nodes.at(child.par).s, cfg, successors);
  for (const auto &edge : successors) {
    if (edge.s != child.s) continue;
    child.tag = edge.tag;
    child.witness = edge.witness;
    return;
  }
  throw runtime_error("checkpoint: winning path edge does not replay");
}
}  // namespace c5_io
