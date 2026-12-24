// codex-1e9f, #863. Standalone light conjugacy search. Replay the ordinary
// BIDIR_CONJ certificate against both inputs before accepting a hit.
#include "cli.hpp"
#include <algorithm>
#include <array>
#include <set>
#include <sstream>
#include <tuple>
#include <unordered_map>
#include <vector>

using namespace std;

namespace {
const string letters = "abAB";
char inv(char c) { return char(c ^ 32); }
string inverse(string w) {
  reverse(w.begin(), w.end());
  for (char &c : w) c = inv(c);
  return w;
}
string rot(const string &w, size_t i) { return w.substr(i) + w.substr(0, i); }

int order(char c) { return (c == 'a' ? 0 : c == 'b' ? 1 : c == 'A' ? 2 : 3); }

// Same order as verify_cert.py ('a', 'b', 'A', 'B').
string least(const string &w) {
  const size_t n = w.size();
  size_t i = 0, j = 1, k = 0;
  while (i < n && j < n && k < n) {
    char x = w[(i+k)%n], y = w[(j+k)%n];
    if (x == y) { ++k; continue; }
    if (order(x) < order(y)) j += k+1;
    else i += k+1;
    if (i == j) ++j;
    k = 0;
  }
  return rot(w, min(i, j));
}

string cyclic(const string &w) {
  string out;
  for (char c : w) {
    if (!out.empty() && out.back() == inv(c)) out.pop_back();
    else out += c;
  }
  size_t i = 0, j = out.size();
  while (j > i+1 && out[i] == inv(out[j-1])) { ++i; --j; }
  return out.substr(i, j-i);
}

// Stack normal form in C5*C5, then close the seam. Opposite end
// letters cancel first. A remaining run across the seam has size <= 4.
string linear(const string &w) {
  string s;
  s.reserve(w.size());
  for (char c : w) {
    if (!s.empty() && s.back() == inv(c)) s.pop_back();
    else if (s.size() >= 2 && s.back() == c && s[s.size()-2] == c) {
      s.back() = s[s.size()-2] = inv(c);
    } else s += c;
  }
  return s;
}

string balance(const string &w) {
  string s = linear(w);
  size_t i = 0, j = s.size();
  while (j > i+1 && s[i] == inv(s[j-1])) { ++i; --j; }
  if (j >= i+3 && s[i] == s[j-1]) {
    const char c = s[i];
    int a = 1 + (s[i+1] == c), b = 1 + (s[j-2] == c);
    if (a+b >= 3)
      return string(5-a-b, inv(c)) + s.substr(i+a, j-i-a-b);
  }
  if (!i && j == s.size()) return s;
  return s.substr(i, j-i);
}

int scaled_length(const string &w, bool close = true) {
  // a^±1 costs two, a^±2 costs one. First and last can be one run.
  int cost = int(w.size());
  for (size_t i = 0; i < w.size(); ++i) {
    if (w[i] != 'a' && w[i] != 'A') continue;
    ++cost;
    if (i && w[i-1] == w[i]) cost -= 3;
  }
  if (close && w.size() > 2 && w.front() == w.back() &&
      (w.front() == 'a' || w.front() == 'A')) cost -= 3;
  return cost;
}

// If neither seam cancels a whole syllable we know both lengths
// before constructing the word. Otherwise fall back to full reduction.
struct Length {
  int plain, scaled;
  Length operator+(Length l) const { return {plain + l.plain, scaled + l.scaled}; }
};
struct End { char c; int size; };
struct Profile {
  Length len;
  End first{}, last{};
  explicit Profile(const string &s) : len{int(s.size()), scaled_length(s,false)} {
    if (s.size() >= 5) { // at least three syllables in a linearly balanced word
      first = {s.front(), 1 + (s[1] == s.front())};
      last = {s.back(), 1 + (s[s.size()-2] == s.back())};
    }
  }
};
bool merge_cost(Length &l, End a, End b) {
  if (a.c != b.c && a.c != inv(b.c)) return true;
  int k = a.c == b.c ? a.size + b.size : abs(a.size-b.size);
  if (!k) return false;
  int len = min(k,5-k);
  l.plain += len - a.size - b.size;
  if (a.c == 'a' || a.c == 'A') l.scaled += (3-len) - (6-a.size-b.size);
  else l.scaled += len - a.size - b.size;
  return true;
}

// Width.rows, original marking. Keep the four T counts separately.
// The last eight bins are e0,e2,e5,e6,e7,e8,e9 and e6-e7+e8-e9 in
// slots 13..22. Each oriented primitive length-five type occurs once.
const array<pair<string,int>,16> types = {{
    {"AABAb",1}, {"AABab",2}, {"AAbAB",3}, {"AAbaB",4},
    {"AABaB",5}, {"AAbab",5}, {"AAbAb",6}, {"AbAbb",-6},
    {"AABAB",7}, {"ABABB",-7}, {"ABabb",8}, {"ABaBB",9},
    {"ABAbb",10}, {"ABBAb",-10}, {"ABBab",11}, {"ABBaB",12}
}};
struct Brick {
  string root, power;
  Profile shape;
  int type = 0;
  explicit Brick(const string &r) : root(r), power(inverse(r+r+r+r+r)), shape(power) {}
};

void roots(const string &r, vector<Brick> &out) {
  if (r.size() >= 2 && r.front() != inv(r.back()) &&
      (r+r).find(r, 1) == r.size() && balance(r) == r) {
    Brick b(r);
    if (r.size() == 5) {
      for (const auto &[name,id] : types) {
        if ((name+name).find(r) != string::npos) b.type = id;
        if ((name+name).find(inverse(r)) != string::npos) b.type = -id;
      }
      if (!b.type) throw logic_error("unclassified length-five root");
    }
    out.push_back(b);
  }
  if (r.size() < 5) for (char c : letters)
    if (r.empty() || r.back() != inv(c)) roots(r+c, out);
}

// To realize all five cuts of c^e, take its literal cuts, then the
// interior cuts of c^{e-5}. Record the exact rotation before that flip.
struct Cut { string at, before; };
vector<Cut> cuts(const string &w) {
  if (w.empty()) return {{"", ""}};
  vector<Cut> result;
  const size_t period = (w+w).find(w, 1);
  for (size_t i = 0; i < period; ++i) {
    string v = rot(w, i);
    result.push_back({v, ""});
    if (v.front() == v.back() && w.size() > 2) continue;
    size_t e = v.size() > 1 && v[1] == v[0] ? 2 : 1;
    string flip = string(5-e, inv(v[0])) + v.substr(e);
    for (size_t k = 1; k < 5-e; ++k) result.push_back({rot(flip,k),v});
  }
  return result;
}

struct Move { Cut cut; string root; };
struct Trace {
  string word;
  ostringstream log;
  int turns = 0;
  void turn(const string &at, const string &r) {
    auto offset = (word+word).find(at);
    if (word.size() != at.size() || offset == string::npos)
      throw logic_error("lost rotation");
    string block = inverse(r);
    word = least(cyclic(block+block+block+block+block+at));
    log << "  Turn " << ++turns << ": rot=" << offset << ", mult by (" << r
        << ")^-5 -> len " << word.size() << "\n";
  }
  void normalize() {
    while (word.size() >= 3) {
      string ww = word+word;
      size_t i = 0;
      while (i < word.size() && !(ww[i] == ww[i+1] && ww[i] == ww[i+2])) ++i;
      if (i == word.size()) break;
      turn(rot(word, i), word.substr(i,1));
    }
  }
  Trace(const string &input, char side) : word(least(cyclic(input))) {
    log << "[PATH " << side << "]\nStart (len " << word.size() << "): " << word << '\n';
    normalize();
  }
  void apply(const Move &m) {
    if (!m.cut.before.empty()) turn(m.cut.before, m.cut.before.substr(0,1));
    turn(m.cut.at, m.root);
    normalize();
  }
};

enum class Cap { Literal, Balanced, Either };

using Residue = array<int,12>;

struct Options {
  Cap metric = Cap::Balanced;
  int cap = 76, depth = 2, width = 16;
  string guide;
  bool trace = false;
  Residue goal(int side) const {
    // Counts already include the sign for traversing the right arm backwards.
    if (guide == "full1" || guide == "full2") {
      // Fixed shortest lifts for the prescribed T counts, not a filter.
      string digits = guide == "full1" ? (side ? "104010440003" : "401041044000")
                                      : (side ? "401000304003" : "104002040140");
      Residue g{};
      for (int i=0; i<12; ++i) g[i] = digits[i]-'0';
      return g;
    }
    if (guide == "y1" || guide == "y2") {
      int x = (guide == "y1") != bool(side) ? 4 : 1;
      return {x,0,5-x,0};
    }
    return side == 0 ? Residue{1,1,0,0} : Residue{0,0,1,1};
  }
  int cost(const string &w) const {
    return metric == Cap::Either ? min(int(w.size()), scaled_length(w)) : int(w.size());
  }
};

struct Node {
  string key;
  size_t parent = 0;
  Move move;
  Residue residue{};
  int exceptional = 0;
  int score = 0;
};

struct Side {
  vector<Node> nodes;
  unordered_map<string,size_t> seen;
  set<int> lengths;
  size_t first = 0;
  void add(Node n) {
    if (!seen.emplace(n.key, nodes.size()).second) throw logic_error("duplicate word");
    lengths.insert(int(n.key.size()));
    nodes.push_back(std::move(n));
  }
  string show(const string &input, char label, size_t index) const {
    vector<size_t> path;
    for (size_t u = index; u; u = nodes[u].parent) path.push_back(u);
    Trace trace(input, label);
    if (trace.word != nodes.front().key) throw logic_error("start mismatch");
    for (auto it = path.rbegin(); it != path.rend(); ++it) {
      trace.apply(nodes[*it].move);
      if (trace.word != nodes[*it].key) throw logic_error("turn mismatch");
    }
    return trace.log.str();
  }
};

// Hold only the best width distinct children. All candidates are checked
// against the other side's history BEFORE the width filter.
struct Frontier {
  set<pair<int,string>> order;
  unordered_map<string,Node> best;
  size_t limit;
  bool truncated = false;
  explicit Frontier(int n) : limit(n) {}
  void offer(Node n) {
    int score = n.score;
    auto entry = best.find(n.key);
    if (entry != best.end()) {
      if (entry->second.score <= score) return;
      order.erase({entry->second.score, n.key});
    } else if (order.size() == limit) {
      truncated = true;
      auto last = prev(order.end());
      if (score > last->first || (score == last->first && n.key >= last->second)) return;
      best.erase(last->second);
      order.erase(last);
    }
    order.emplace(score, n.key);
    string key = n.key;
    best.insert_or_assign(key, std::move(n));
  }
};

// Lee distance in the selected signed residues. This only ranks candidates.
int debt(const Residue &counts, const Residue &goal) {
  int distance = 0;
  for (int i = 0; i < 12; ++i) {
    int d = (counts[i] - goal[i] + 5) % 5;
    distance += min(d,5-d);
  }
  return distance;
}

int solve(const array<string,2> &inputs, const Options &o) {
  vector<Brick> bricks;
  roots("", bricks);
  array<Side,2> sides;
  for (int s : {0,1}) {
    string w = cyclic(inputs[s]), seed = least(balance(w));
    if (o.cost(seed) > o.cap || (o.metric == Cap::Literal && int(w.size()) > o.cap)) {
      cerr << "START_ABOVE_CAP\n";
      return 2;
    }
    sides[s].add({seed,0,{}});
  }
  auto hit = [&](size_t a, size_t b) {
    if (sides[0].nodes[a].key != sides[1].nodes[b].key) throw logic_error("wrong meeting");
    string left = sides[0].show(inputs[0], 'A', a);
    string right = sides[1].show(inputs[1], 'B', b);
    cout << "MODE: BIDIR_CONJ\n" << left << right;
    return 0;
  };
  if (sides[0].nodes[0].key == sides[1].nodes[0].key) return hit(0,0);
  for (int step = 1; step <= o.depth; ++step) {
    bool advanced = false;
    for (int side : {0,1}) {
      auto &us = sides[side];
      const auto &them = sides[1-side];
      const auto goal = o.goal(side);
      bool full = o.guide == "full1" || o.guide == "full2";
      Frontier frontier(o.width);
      for (size_t p = us.first; p < us.nodes.size(); ++p) {
        const auto &parent = us.nodes[p];
        for (const auto &cut : cuts(parent.key)) {
          if (o.metric == Cap::Literal && int(cut.at.size()) > o.cap) continue;
          Profile profile(linear(cut.at));
          for (const auto &b : bricks) {
            auto counts = parent.residue;
            bool is_t = b.type && abs(b.type) <= 4;
            if (is_t || (full && b.type)) {
              int &d = counts[abs(b.type)-1];
              d = (d + ((b.type > 0) != bool(side) ? 1 : 4)) % 5;
            }
            int penalty = o.guide.empty() ? 0 : (full ? 28 : 20) * debt(counts,goal);
            auto skip = [&](int len, int cost) {
              if (cost > o.cap) return true;
              // Never lose a meeting or a tie. Delay this shortcut until a
              // genuine width cut has already made this layer incomplete.
              return frontier.truncated && cost + penalty > frontier.order.rbegin()->first
                  && !them.lengths.count(len);
            };
            Length l = profile.len + b.shape.len;
            if (profile.first.size &&
                merge_cost(l,profile.last,b.shape.first) &&
                merge_cost(l,b.shape.last,profile.first) &&
                skip(l.plain,o.metric == Cap::Either ? min(l.plain,l.scaled) : l.plain))
              continue;
            string joined = b.power + cut.at;
            if (o.metric == Cap::Literal) {
              joined = cyclic(joined);
              if (int(joined.size()) > o.cap) continue;
            }
            string w = balance(joined);
            int cost = o.cost(w);
            if (skip(int(w.size()),cost)) continue;
            w = least(w);
            if (us.seen.count(w)) continue;
            auto opposite = them.seen.find(w);
            if (opposite == them.seen.end() && frontier.truncated &&
                cost + penalty > frontier.order.rbegin()->first) continue;
            Node n{std::move(w),p,{cut,b.root},counts,
                   parent.exceptional + is_t,cost + penalty};
            if (opposite != them.seen.end()) {
              size_t idx = us.nodes.size();
              us.add(std::move(n));
              return side ? hit(opposite->second,idx) : hit(idx,opposite->second);
            }
            frontier.offer(std::move(n));
          }
        }
      }
      us.first = us.nodes.size();
      int with_t = 0, latest_t = 0, both = 0, remaining = -1;
      for (const auto &entry : frontier.order) {
        auto &n = frontier.best.at(entry.second);
        with_t += n.exceptional != 0;
        latest_t += n.exceptional != us.nodes[n.parent].exceptional;
        if (!o.guide.empty() && (remaining < 0 || debt(n.residue,goal) < remaining))
          remaining = debt(n.residue,goal);
        bool at_goal = !o.guide.empty() && n.residue == goal;
        both += at_goal;
        us.add(std::move(n));
        if (at_goal && o.trace && both == 1) {
          size_t i = us.nodes.size()-1;
          cerr << "{\"layer\":" << step << ",\"arm\":\"" << "AB"[side]
               << "\",\"word\":\"" << us.nodes[i].key << "\",\"turns\":"
               << solver_cli::json_string(us.show(inputs[side], "AB"[side], i)) << "}\n";
        }
      }
      advanced |= !frontier.order.empty();
      cerr << "{\"side\":\"" << "AB"[side] << "\",\"layer\":" << step
           << ",\"selected\":" << frontier.order.size()
           << ",\"truncated\":" << (frontier.truncated ? "true" : "false")
           << ",\"path_T\":" << with_t << ",\"last_T\":" << latest_t
           << ",\"at_goal\":" << both << ",\"min_debt\":" << remaining << "}\n";
    }
    if (!advanced) break;
  }
  cerr << "NO_HIT\n";
  return 1;
}
} // namespace

int main(int argc, char **argv) {
  try {
    Options o;
    array<string,2> words;
    set<string> seen;
    for (int i=1; i<argc; ++i) {
      string k = argv[i];
      if (!seen.insert(k).second) solver_cli::bad_value(k);
      if (k == "--trace") { o.trace = true; continue; }
      if (++i == argc) solver_cli::bad_value(k);
      string v = argv[i];
      if (k == "--word" || k == "--word-b") {
        if (v.find_first_not_of(letters) != string::npos || v.size()>1000)
          solver_cli::bad_value(k);
        words[k == "--word-b"] = v;
      } else if (k == "--guide") {
        if (v != "split" && v != "y1" && v != "y2" && v != "full1" && v != "full2") solver_cli::bad_value(k);
        o.guide = v;
      } else if (k == "--metric") {
        if (v == "literal") o.metric = Cap::Literal;
        else if (v == "balanced") o.metric = Cap::Balanced;
        else if (v == "either") o.metric = Cap::Either;
        else solver_cli::bad_value(k);
      } else if (k == "--cap") o.cap = solver_cli::positive_int(k,v);
      else if (k == "--depth") o.depth = solver_cli::positive_int(k,v);
      else if (k == "--width") o.width = solver_cli::positive_int(k,v);
      else solver_cli::bad_value(k);
    }
    if (!seen.count("--word") || !seen.count("--word-b") || o.depth > 10000 || o.cap > 1000)
      throw invalid_argument("supply --word and --word-b, depth <= 10000, cap <= 1000");
    if (o.trace && o.guide.empty()) solver_cli::bad_value("--trace requires --guide");
    return solve(words, o);
  } catch (const exception &e) {
    cerr << "ERROR: " << e.what() << '\n';
    return 2;
  }
}
