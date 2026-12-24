// research/burnside-star/rank/PlacementCubic.cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

namespace {
constexpr int dim = 20;
constexpr int wedges = 190;
constexpr int cubics = 2660;
constexpr int width = wedges + cubics;
constexpr int blocks = (width + 63) / 64;

struct Frame {
  int i, j, k;
  int index() const { return (5*i+j)*5+k; }
};

using Vector = std::array<int, dim>;
using Quadratic = std::array<int, dim*dim>;
using Cubic = std::array<int, cubics>;
using Row = std::array<int, width>;
std::array<Vector, 125> steps;
struct CubicIndex { int slot, a, b; };
std::array<std::vector<CubicIndex>, dim> cubics_ending;
std::vector<std::array<int,3>> triples;

int mod(int x) { return (x%7+7)%7; }

struct Signature {
  Vector v{};
  Quadratic q{};
  Cubic c{};
  Frame frame{0,0,0};

  void append(const Vector& at_frame, int sign) {
    Vector step;
    for (int j=0;j<dim;++j) step[j] = mod(sign*at_frame[j]);
    // Store degree two scaled by 2 and degree three scaled by 6.
    for (int j=0;j<dim;++j) if (step[j])
      for (const auto& [slot,a,b] : cubics_ending[j])
        c[slot] = mod(c[slot]+step[j]*
          (3*q[dim*a+b]+step[b]*(3*v[a]+step[a])));
    for (int j=0;j<dim;++j) if (step[j])
      for (int i=0;i<dim;++i)
        q[dim*i+j] = mod(q[dim*i+j]+step[j]*(2*v[i]+step[i]));
    for (int j=0;j<dim;++j) v[j] = mod(v[j]+step[j]);
  }

  void walk(const std::string& word) {
    for (char letter : word) {
      if (letter=='b') { frame.j=(frame.j+1)%5; continue; }
      if (letter=='B') { frame.j=(frame.j+4)%5; continue; }
      if (letter=='A') {
        frame.i=(frame.i+4)%5;
        frame.k=(frame.k+5-frame.j)%5;
      }
      assert(letter=='a'||letter=='A');
      append(steps[frame.index()],letter=='a'?1:-1);
      if (letter=='a') {
        frame.i=(frame.i+1)%5;
        frame.k=(frame.k+frame.j)%5;
      }
    }
  }
};

struct Bits {
  std::array<std::uint64_t,blocks> a{},b{},c{};
  explicit Bits(const Row& row = {}) {
    for (int j=0;j<width;++j) {
      const auto m=std::uint64_t{1}<<(j%64);
      if (row[j]&1) a[j/64] |= m;
      if (row[j]&2) b[j/64] |= m;
      if (row[j]&4) c[j/64] |= m;
    }
  }
  int at(int j) const {
    return ((a[j/64]>>(j%64))&1) + 2*((b[j/64]>>(j%64))&1)
           + 4*((c[j/64]>>(j%64))&1);
  }
  int first(int begin) const {
    for (int k=begin/64;k<blocks;++k) {
      auto x=a[k]|b[k]|c[k];
      if (k==begin/64) x &= ~std::uint64_t{0}<<(begin%64);
      if (x) return 64*k+__builtin_ctzll(x);
    }
    return width;
  }
  void add(const Bits& other, int begin) {
    for (int k=begin/64;k<blocks;++k) {
      const auto carry0 = a[k]&other.a[k], sum0=a[k]^other.a[k];
      const auto xor1=b[k]^other.b[k], sum1=xor1^carry0;
      const auto carry1=(b[k]&other.b[k])|(xor1&carry0);
      const auto xor2=c[k]^other.c[k], sum2=xor2^carry1;
      const auto carry2=(c[k]&other.c[k])|(xor2&carry1);
      // Fold the high carry back into the low bit, using 8 = 1 mod 7.
      const auto low=sum0^carry2, step1=sum0&carry2;
      const auto mid=sum1^step1, high=sum2^(step1&sum1);
      const auto keep=~(low&mid&high);
      a[k]=low&keep; b[k]=mid&keep; c[k]=high&keep;
    }
  }
};

class Span {
  std::vector<std::array<Bits,6>> rows;
  std::array<int,width> pivots;
public:
  Span() { pivots.fill(-1); rows.reserve(width); }
  Bits reduce(Bits x) const {
    int pivot = x.first(0);
    while (pivot<width && pivots[pivot]>=0) {
      x.add(rows[pivots[pivot]][6-x.at(pivot)],pivot);
      pivot = x.first(pivot);
    }
    return x;
  }
  bool insert(const Row& row) {
    const Bits x=reduce(Bits(row));
    const int pivot=x.first(0);
    if (pivot==width) return false;
    static constexpr int inverse[]{0,1,4,5,2,3,6};
    Row normalized{};
    const int scalar=inverse[x.at(pivot)];
    for (int j=pivot;j<width;++j) normalized[j]=mod(scalar*x.at(j));
    const Bits unit(normalized);
    pivots[pivot]=static_cast<int>(rows.size());
    std::array<Bits,6> multiples;
    multiples[0]=unit;
    for (int j=1;j<6;++j) { multiples[j]=multiples[j-1]; multiples[j].add(unit,pivot); }
    rows.push_back(multiples);
    return true;
  }
  size_t size() const { return rows.size(); }
  Row separator(int missing) const {
    assert(missing<width && pivots[missing]<0);
    Row dual{};
    dual[missing]=1;
    for (int j=missing-1;j>=0;--j) if (pivots[j]>=0) {
      int value=0;
      const auto& row=rows[pivots[j]][0];
      for (int k=j+1;k<=missing;++k) value+=row.at(k)*dual[k];
      dual[j]=mod(-value);
    }
    return dual;
  }
};

int pairing(const Row& left, const Row& right) {
  int value=0;
  for (int j=0;j<width;++j) value+=left[j]*right[j];
  return mod(value);
}

Row rowOf(const Signature& s) {
  Row row{};
  int ix=0;
  for (int a=0;a<dim;++a) for (int b=a+1;b<dim;++b) row[ix++]=s.q[dim*a+b];
  for (auto v : s.c) row[ix++]=v;
  return row;
}

template <typename Visitor>
void visitLaws(const std::string& root, const Visitor& accept) {
  if (!root.empty()) {
    const auto fifth=root+root+root+root+root;
    for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int k=0;k<5;++k) {
      Signature s;
      s.frame={i,j,k};
      s.walk(fifth);
      assert(s.frame.index()==(5*i+j)*5+k && s.v==Vector{});
      accept(s);
    }
  }
  if (root.size()<4) for (char letter : std::string("abAB")) visitLaws(root+letter,accept);
}

Row cubicBracket(const Quadratic& q,int v) {
  Row bracket{};
  for (int t=0;t<cubics;++t) {
    const auto [a,b,c]=triples[t];
    bracket[wedges+t]=mod(3*((a==v?q[b*dim+c]:0)-(c==v?q[a*dim+b]:0)));
  }
  return bracket;
}
}  // namespace

int main() {
  for (int a=0;a<dim;++a) for (int b=0;b<dim;++b) for (int c=0;c<dim;++c)
    if (a<=b && a<c) {
      cubics_ending[c].push_back({static_cast<int>(triples.size()),a,b});
      triples.push_back({a,b,c});
    }
  assert(triples.size()==cubics);
  for (int p=0;p<7;++p) for (int q=0;q<7;++q) {
    Row x{},y{}; x[0]=p; y[0]=q; Bits sum(x);
    sum.add(Bits(y),0); assert(sum.at(0)==mod(p+q));
  }
  for (auto& step : steps) for (int& x : step) std::cin>>x;
  Span translation;
  for (int i=0;i<250;++i) {
    Row row{};
    for (int j=0;j<dim;++j) std::cin>>row[j];
    translation.insert(row);
  }
  assert(translation.size()==dim);
  std::string candidate;
  std::cin>>candidate;
  assert(!candidate.empty());
  Signature control;
  control.walk("abaBAbAB");
  control.walk("baBabABA");
  assert(control.frame.index()==0 && control.v==Vector{} &&
         control.q==Quadratic{} && control.c==Cubic{});
  Signature goal;
  goal.walk(candidate);
  assert(goal.frame.index()==0 && goal.v==Vector{} && goal.q==Quadratic{});
  std::cout<<"reduced modular word "<<candidate.size()<<" raw cubic nonzero ";
  int nonzero=0;
  for (int x : goal.c) if (x) ++nonzero;
  std::cout<<nonzero<<std::endl;
  Span span, quadratic;
  std::vector<Quadratic> basis;
  visitLaws("",[&](const Signature& s) {
    const Row row=rowOf(s);
    Row short_row{};
    std::copy_n(row.begin(),wedges,short_row.begin());
    if (quadratic.insert(short_row)) basis.push_back(s.q);
    span.insert(row);
  });
  std::cout<<"quadratic law rank "<<quadratic.size()<<" joint law rank "<<span.size()<<std::endl;
  assert(quadratic.size()==129 && span.size()==2453);
  for (const auto& q : basis) for (int v=0;v<dim;++v) span.insert(cubicBracket(q,v));
  assert(span.size()==2473);
  const Row target=rowOf(goal);
  const Bits rem=span.reduce(Bits(target));
  const int pivot=rem.first(0);
  assert(pivot==192 && rem.at(pivot)==5);
  const Row dual=span.separator(pivot);
  assert(pairing(dual,target)==5);
  int checked=0;
  std::vector<std::pair<std::array<int,3>,int>> cubic_functional;
  for (int j=0;j<cubics;++j) if (dual[wedges+j])
    cubic_functional.push_back({triples[j],dual[wedges+j]});
  // Verify the obstruction directly against every generator of the
  // normal span, independently of the packed elimination decisions.
  visitLaws("",[&](const Signature& s) {
    assert(pairing(dual,rowOf(s))==0);
    Vector bracket_values{};
    for (const auto& [triple,coefficient] : cubic_functional) {
      const auto [a,b,c]=triple;
      bracket_values[a] += 3*coefficient*s.q[b*dim+c];
      bracket_values[c] -= 3*coefficient*s.q[a*dim+b];
    }
    for (int value : bracket_values) assert(mod(value)==0);
    ++checked;
  });
  assert(checked==42500);
  const auto [a,b,c]=triples.at(pivot-wedges);
  std::cout<<"normal law rank "<<span.size()<<" first cubic remainder "
           <<a<<","<<b<<","<<c<<" residue "<<rem.at(pivot)
           <<"; directly verified "<<checked<<" signatures and all their cubic brackets\n";
}
