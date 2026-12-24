// codex-1e9f, #890. Exact closure under fractional fifth turns.
// No dictionary, primitive-root restriction, ranking or fingerprint pruning.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <functional>
#include <limits>
#include <queue>
#include <utility>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace std;

namespace {
struct Options {
  string word;
  bool parents = false, linear = false, trace = false, short_first = false;
  size_t percent = 250, cap = 0, states = 0;
};

char inverse(char c) { return char(c ^ 32); }  // validated abAB alphabet
int rank_letter(char c) { return c == 'a' ? 0 : c == 'b' ? 1 : c == 'A' ? 2 : 3; }

// Least rotation in the verifier's order. A mismatch after k ties
// eliminates k+1 consecutive starts on the losing side.
string least(const string &s) {
  const size_t n = s.size();
  size_t i = 0, j = 1, k = 0;
  while (i < n && j < n && k < n) {
    char x = s[(i+k)%n], y = s[(j+k)%n];
    if (x == y) { ++k; continue; }
    if (rank_letter(x) < rank_letter(y)) j += k+1;
    else i += k+1;
    if (i == j) ++j;
    k = 0;
  }
  size_t start = min(i,j);
  return s.substr(start) + s.substr(0,start);
}

string normal(const string &w, bool linear) {
  string s;
  s.reserve(w.size());
  for (char c : w) {
    if (!s.empty() && s.back() == inverse(c)) s.pop_back();
    else s += c;
  }
  if (linear) return s;
  size_t i = 0, j = s.size();
  while (i+1 < j && s[i] == inverse(s[j-1])) { ++i; --j; }
  return least(s.substr(i,j-i));
}

Options options(int argc, char **argv) {
  Options o;
  unordered_set<string> seen;
  for (int i = 1; i < argc; ++i) {
    string arg = argv[i];
    if (!seen.insert(arg).second) throw invalid_argument("duplicate " + arg);
    if (arg == "--linear") { o.linear = true; continue; }
    if (arg == "--parents") { o.parents = true; continue; }
    if (arg == "--trace") { o.trace = true; continue; }
    if (arg == "--shortest-first") { o.short_first = true; continue; }
    if (++i == argc) throw invalid_argument("missing value for " + arg);
    string s = argv[i];
    if (arg == "--word") {
      if (s.find_first_not_of("abAB") != string::npos) throw invalid_argument("expected abAB letters");
      o.word = s;
      continue;
    }
    unsigned int v = 0;
    auto r = from_chars(s.data(), s.data() + s.size(), v);
    if (r.ec != errc{} || r.ptr != s.data() + s.size() || v > numeric_limits<int>::max())
      throw invalid_argument("invalid value for " + arg);
    if (arg == "--min-percent" && v >= 100 && v <= 250) o.percent = v;
    else if (arg == "--maxlen") o.cap = v;
    else if (arg == "--max-states" && v > 0) o.states = v;
    else throw invalid_argument("bad option or value for " + arg);
  }
  if (!seen.count("--word")) throw invalid_argument("missing --word");
  if (o.parents && (o.linear || o.trace))
    throw invalid_argument("--parents expects cyclic mode without --trace");
  o.word = normal(o.word, o.linear);
  if (!seen.count("--maxlen")) o.cap = o.word.size();
  if (o.word.size() > o.cap) throw invalid_argument("normalized start exceeds --maxlen");
  if (!o.states) o.states = max<size_t>(1, min<size_t>(200000, 134217728 / max<size_t>(1,o.cap)));
  return o;
}

// Pointers into the map survive rehash. No string is erased or modified.
// Store a cut and a period rather than duplicating a potentially long root.
struct Node {
  const string *word;
  size_t parent, cut, period;
};

void proof(const vector<Node> &q, size_t goal, bool linear) {
  vector<size_t> path;
  for (size_t i = goal; i; i = q[i].parent) path.push_back(i);
  reverse(path.begin(), path.end());
  cout << (linear ? "MODE: BIDIR_EQ\n[PATH LHS]\n" : "MODE: COLLAPSE\n");
  cout << "Start (len " << q[0].word->size() << "): " << *q[0].word << '\n';
  size_t turn = 0;
  for (size_t i : path) {
    const Node &v = q[i];
    const string &prev = *q[v.parent].word;
    string root = prev.substr(v.cut,v.period);
    if (root.size() < v.period) root += prev.substr(0,v.period-root.size());
    cout << (linear ? "LinearTurn " : "Turn ") << ++turn << (linear ? ": pos=" : ": rot=")
         << v.cut << (linear ? ", insert (" : ", mult by (") << root
         << ")^-5 -> len " << v.word->size() << '\n';
  }
  if (linear) cout << "[PATH RHS]\nStart (len 0): \n";
}

// The first p letters determine the whole fifth. Scan each lag backwards
// to get all maximal contacts in O(n^2) comparisons, even on long runs.
// In cyclic mode a contact can wrap, but consumes at most one lap.
struct Search {
  const Options &o;
  unordered_map<string,size_t> ids;
  vector<Node> q;
  using Priority = pair<size_t,size_t>;
  priority_queue<Priority,vector<Priority>,greater<Priority>> pending;
  uint64_t edges = 0;
  size_t shortest;

  explicit Search(const Options &options) : o(options), shortest(o.word.size()) {
    q.push_back({&ids.emplace(o.word,0).first->first,0,0,0});
    if (o.short_first) pending.emplace(o.word.size(),0);
  }

  bool expand(size_t parent) {
    const string &w = *q[parent].word;
    size_t n = w.size();
    string s = o.linear ? w : w+w;
    for (size_t p = 1; p <= 100*n/o.percent; ++p) {
      size_t need = (o.percent*p+99)/100, limit = min(5*p,n);
      size_t last = o.linear ? n-p : n-1;
      size_t run = 0;
      const string *next = nullptr;
      for (size_t t = o.linear ? last+1 : last+1+limit-p; t; --t) {
        size_t i = t-1;
        if (i+p < s.size() && s[i] == s[i+p]) ++run; else run = 0;
        if (i > last) continue;
        size_t k = min(limit,p+run);
        if (k < need || s[i] == inverse(s[i+p-1])) { next = nullptr; continue; }
        // When the next eligible cut starts one letter later and the
        // roots rotate, the very same child results: (xy)^-5 x = x(yx)^-5.
        // Count and trace both cuts, but normalize the child only once.
        if (!next || run == 0) {
          // Count possible left cancellations before rejecting a long
          // insertion. If either side is entirely consumed a newly
          // exposed seam may shorten it further, so reduce it literally.
          if (n+5*p-2*k > o.cap && k < limit) {
            size_t left = 0;
            while (k+left < limit && (!o.linear || left < i)
                   && w[(i+n-1-left)%n] == s[i+p-1-left%p]) ++left;
            if (k+left < limit && n+5*p-2*(k+left) > o.cap) {
              next = nullptr;
              continue;
            }
          }
          string raw;
          if (o.linear) raw.append(w,0,i);
          for (size_t a = 0; a < 5*p-k; ++a) raw += inverse(s[i+p-1-a%p]);
          raw.append(s,i+k,o.linear ? n-i-k : n-k);
          string child = normal(raw,o.linear);
          if (child.size() > o.cap) { next = nullptr; continue; }
          auto it = ids.find(child);
          if (it == ids.end()) {
            if (q.size() == o.states) return false;
            shortest = min(shortest,child.size());
            it = ids.emplace(std::move(child),q.size()).first;
            q.push_back({&it->first,parent,i,p});
            if (o.parents) clog << "NODE " << parent << ' ' << i << ' ' << p << ' '
                                << (it->first.empty() ? "-" : it->first) << '\n';
            if (o.short_first) pending.emplace(it->first.size(),it->second);
          }
          next = &it->first;
        }
        ++edges;
        if (o.trace) cerr << "EDGE " << w << ' ' << i << ' ' << s.substr(i,p) << ' '
                          << k << ' ' << (next->empty() ? "-" : *next) << '\n';
      }
    }
    return true;
  }

  int run() {
    if (o.parents) clog << "PARENTS " << (o.word.empty() ? "-" : o.word) << '\n';
    size_t expanded = 0;
    while (expanded < q.size()) {
      size_t parent = expanded;
      if (o.short_first) {
        parent = pending.top().second;
        pending.pop();
      }
      if (!expand(parent)) break;
      ++expanded;
    }
    if (o.parents && !clog.flush()) throw runtime_error("cannot write parent stream");
    bool complete = expanded == q.size();
    auto hit = ids.find("");
    bool solved = hit != ids.end();
    if (solved) proof(q,hit->second,o.linear);
    cerr << (!complete ? "INCOMPLETE" : solved ? "SOLVED" : "EXHAUSTED")
         << " states=" << q.size() << " expanded=" << expanded << " edges=" << edges
         << " shortest=" << shortest << " proof=" << solved << " min_percent=" << o.percent
         << " maxlen=" << o.cap << " max_states=" << o.states << '\n';
    return !complete ? 3 : solved ? 0 : 1;
  }
};
}  // namespace

int main(int argc, char **argv) {
  try {
    static_assert(sizeof(size_t) >= 8, "64-bit length arithmetic required");
    auto o = options(argc,argv);
    if (o.parents) ios::sync_with_stdio(false);
    return Search(o).run();
  } catch (const invalid_argument &e) {
    cerr << "ERROR " << e.what() << '\n';
    return 2;
  } catch (const exception &e) {
    cerr << "INCOMPLETE " << e.what() << '\n';
    return 3;
  }
}
