// research/burnside-star/rank/PlacementFive.cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int dim = 20;
constexpr int wedges = 190;
constexpr int cubics = 2660;
constexpr int width = wedges + cubics;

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

int mod(int x) { return (x%5+5)%5; }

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

Signature product(Signature a,const Signature& b) {
  assert(a.frame.index()==0 && b.frame.index()==0);
  for(int j=0;j<cubics;++j){
    const auto [x,y,z]=triples[j];
    a.c[j]=mod(a.c[j]+b.c[j]+3*(a.q[x*dim+y]*b.v[z]+a.v[x]*b.q[y*dim+z]));
  }
  for(int x=0;x<dim;++x) for(int y=0;y<dim;++y)
    a.q[x*dim+y]=mod(a.q[x*dim+y]+b.q[x*dim+y]+2*a.v[x]*b.v[y]);
  for(int i=0;i<dim;++i) a.v[i]=mod(a.v[i]+b.v[i]);
  return a;
}
Signature power(const Signature& s,int exp){
  Signature a;
  for(int i=0;i<mod(exp);++i) a=product(a,s);
  return a;
}
struct Pair {int i,j,x,y;};

struct Bits {
  Row values;
  explicit Bits(const Row& row = {}):values(row) {}
  int at(int i) const { return values[i]; }
  int first(int begin) const {
    for(int j=begin;j<width;++j) if(values[j]) return j;
    return width;
  }
};
class Span {
  std::vector<Row> rows;
  std::array<int,width> pivots;
public:
  Span() { pivots.fill(-1); rows.reserve(width); }
  Bits reduce(Bits x) const {
    int pivot=x.first(0);
    while(pivot<width && pivots[pivot]>=0) {
      const auto& row=rows[pivots[pivot]];
      const int c=5-x.values[pivot];
      for(int i=pivot;i<width;++i) x.values[i]=(x.values[i]+c*row[i])%5;
      pivot=x.first(pivot);
    }
    return x;
  }
  bool insert(const Row& row) {
    auto x=reduce(Bits(row));
    const int p=x.first(0);
    if(p==width) return false;
    const int inverse[]{0,1,3,2,4};
    const int a=inverse[x.values[p]];
    for(int i=p;i<width;++i) x.values[i]=(a*x.values[i])%5;
    pivots[p]=static_cast<int>(rows.size());
    rows.push_back(x.values);
    return true;
  }
  size_t size() const { return rows.size(); }
  Row separator(int i) const {
    Row dual{};
    assert(i<width && pivots[i]<0);
    dual[i]=1;
    for(int j=i-1;j>=0;--j) if(pivots[j]>=0) {
      int value=0;
      for(int k=j+1;k<=i;++k) value+=rows[pivots[j]][k]*dual[k];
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
  std::array<Vector,250> normalized{};
  for(auto& col:normalized) for(int& x:col) std::cin>>x;
  for (auto& step : steps) for (int& x : step) std::cin>>x;
  Span translation;
  std::vector<Vector> gamma;
  for (int i=0;i<250;++i) {
    Row row{};
    for (int j=0;j<dim;++j) std::cin>>row[j];
    if (translation.insert(row)) {
      Vector t{}; std::copy_n(row.begin(),dim,t.begin()); gamma.push_back(t);
    }
  }
  std::cout << "translation rank " << translation.size() << std::endl;
  Span d_span;
  std::vector<Vector> displacements;
  for (int i=0;i<76;++i) {
    Row row{};
    for(int j=0;j<dim;++j) std::cin>>row[j];
    if(d_span.insert(row)) {
      Vector d{}; std::copy_n(row.begin(),dim,d.begin()); displacements.push_back(d);
    }
  }
  std::cout << "heavy displacement rank " << displacements.size() << std::endl;
  Span frame_kernel;
  std::vector<Vector> kernel_basis;
  for(int m=0;m<250;++m) {
    Row row{};
    for(int j=0;j<dim;++j) std::cin>>row[j];
    if(frame_kernel.insert(row)) {
      Vector t{}; std::copy_n(row.begin(),dim,t.begin()); kernel_basis.push_back(t);
    }
  }
  std::cout << "frame kernel translation rank " << kernel_basis.size() << std::endl;
  std::array<Vector,dim> t_basis{};
  std::array<Quadratic,dim> q_basis{};
  std::array<bool,dim> is_pivot{};
  Span zero_span;
  std::vector<Quadratic> zero_basis;
  auto add_zero=[&](const Quadratic& q){
    Row row{};
    int k=0;
    for(int i=0;i<dim;++i) for(int j=i+1;j<dim;++j) row[k++]=q[i*dim+j];
    if(zero_span.insert(row)) zero_basis.push_back(q);
  };
  for(int m=0;m<250;++m) {
    std::string word; std::cin>>word;
    Signature sig; sig.walk(word);
    assert(sig.frame.index()==0);
    Quadratic q=sig.q;
    for(int i=0;i<dim;++i) for(int j=0;j<dim;++j)
      q[i*dim+j]=mod(q[i*dim+j]-sig.v[i]*sig.v[j]);
    auto t=normalized[m];
    bool terminal=false;
    for(int i=0;i<dim;++i) if(t[i]) {
      if(!is_pivot[i]){
        const int inv[]={0,1,3,2,4};
        const int c=inv[t[i]];
        for(int& x:t)x=mod(c*x);
        for(int& x:q)x=mod(c*x);
        is_pivot[i]=true;
        t_basis[i]=t;
        q_basis[i]=q;
        terminal=true; break;
      }
      const int c=t[i];
      for(int j=i;j<dim;++j)t[j]=mod(t[j]-c*t_basis[i][j]);
      for(int j=0;j<dim*dim;++j)q[j]=mod(q[j]-c*q_basis[i][j]);
    }
    if(!terminal)add_zero(q);
  }
  assert(std::all_of(is_pivot.begin(),is_pivot.end(),[](bool p){return p;}));
  const auto relation_rank=zero_basis.size();
  for(const auto& t:gamma) for(const auto& u:kernel_basis) {
    Quadratic q{};
    for(int i=0;i<dim;++i) for(int j=0;j<dim;++j) q[i*dim+j]=mod(t[i]*u[j]-u[i]*t[j]);
    add_zero(q);
  }
  std::cout << "kernel relation rank " << relation_rank
            << " zero-translation quadratic rank " << zero_basis.size() << std::endl;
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
  int n_dirs,n_pairs,n_cells; std::cin>>n_dirs>>n_pairs>>n_cells;
  assert((n_dirs==8 || n_dirs==20) && n_pairs==16 && n_cells==83);
  std::vector<Signature> directions(n_dirs), factors(n_cells+2);
  std::vector<Pair> pairs(n_pairs);
  for(auto& d:directions){
    std::string w; std::cin>>w; d.walk(w); assert(d.frame.index()==0);
  }
  for(auto& p:pairs)std::cin>>p.i>>p.j>>p.x>>p.y;
  Signature total;
  std::vector<Vector> prefix(factors.size()), suffix(factors.size());
  for(size_t i=0;i<factors.size();++i){
    std::string w; std::cin>>w;
    if(w!="-")factors[i].walk(w);
    prefix[i]=total.v;
    total=product(total,factors[i]);
  }
  assert(total.v==goal.v && total.q==goal.q && total.c==goal.c);
  Vector tail{};
  for(int i=int(factors.size())-1;i>=0;--i){
    suffix[i]=tail;
    for(int j=0;j<dim;++j)tail[j]=mod(tail[j]+factors[i].v[j]);
  }
  auto paired_effect=[&](const Pair& p,const Signature& change){
    Row out{};
    Quadratic wedge_change{};
    auto apply=[&](int i,int e){
      const size_t k=i+1;
      const auto& original=factors[k];
      const auto altered=product(product(power(change,e),original),power(change,-e));
      assert(altered.v==original.v);
      for(int j=0;j<dim*dim;++j)
        wedge_change[j]=mod(wedge_change[j]+altered.q[j]-original.q[j]);
      for(int j=0;j<cubics;++j){
        const auto [a,b,c]=triples[j];
        const int left=altered.q[b*dim+c]-original.q[b*dim+c];
        const int right=altered.q[a*dim+b]-original.q[a*dim+b];
        out[wedges+j]=mod(out[wedges+j]+altered.c[j]-original.c[j]
          +3*(prefix[k][a]*left+right*suffix[k][c]));
      }
    };
    apply(p.i,p.x);
    apply(p.j,p.y);
    assert(wedge_change==Quadratic{});
    return out;
  };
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
  for (const auto& q : basis) for (int v=0;v<dim;++v) span.insert(cubicBracket(q,v));
  const auto r=span.reduce(Bits(rowOf(goal)));
  std::cout << "normal law rank " << span.size() << " first remainder " << r.first(0);
  if(r.first(0)<width) std::cout << " value " << r.at(r.first(0));
  std::cout << std::endl;
  const auto initial=span.size();
  std::vector<Row> variations;
  for(const auto& q:zero_basis) for(const auto& d:displacements) {
    Row variation{};
    for(int k=0;k<cubics;++k) {
      const auto [a,b,c]=triples[k];
      variation[wedges+k]=mod(d[a]*q[b*dim+c]-q[a*dim+b]*d[c]);
    }
    span.insert(variation);
    variations.push_back(variation);
  }
  const auto before_pairs=span.size();
  Span linear_only=span, quadratic_only=span;
  for(const auto& p:pairs){
    std::vector<Row> single;
    for(const auto& u:directions){
      const auto pos=paired_effect(p,u);
      const auto neg=paired_effect(p,power(u,-1));
      span.insert(pos); span.insert(neg);
      variations.push_back(pos); variations.push_back(neg);
      single.push_back(pos);
    }
    for(int i=0;i<n_dirs;++i)for(int j=i+1;j<n_dirs;++j){
      auto mix=paired_effect(p,product(directions[i],directions[j]));
      for(int k=0;k<width;++k)mix[k]=mod(mix[k]-single[i][k]-single[j][k]);
      span.insert(mix); variations.push_back(mix);
    }
  }
  std::cout << "paired placement relaxation gain " << span.size()-before_pairs << std::endl;
  std::array<Signature,dim> sections;
  for(auto& u:sections){
    Vector t{}; for(int& x:t)std::cin>>x;
    for(int& x:u.v) std::cin>>x;
    Quadratic q{};
    for(int i=0;i<dim;++i){
      const int c=t[i];
      for(int j=i;j<dim;++j)t[j]=mod(t[j]-c*t_basis[i][j]);
      for(int j=0;j<dim*dim;++j)q[j]=mod(q[j]+c*q_basis[i][j]);
    }
    assert(t==Vector{});
    for(int i=0;i<dim;++i)for(int j=0;j<dim;++j)u.q[i*dim+j]=mod(q[i*dim+j]+u.v[i]*u.v[j]);
  }
  std::vector<Cubic> local_linear;
  for(int cell=7;cell<n_cells;++cell)for(const auto& u:sections){
    const int k=cell+1;
    auto eval=[&](int e,int slot,const Signature& changed){
      const auto [a,b,c]=triples[slot];
      const auto& original=factors[k];
      const int left=changed.q[b*dim+c]-original.q[b*dim+c];
      const int right=changed.q[a*dim+b]-original.q[a*dim+b];
      return mod(e*(changed.c[slot]-original.c[slot]+3*(prefix[k][a]*left+right*suffix[k][c])));
    };
    const auto plus=product(product(u,factors[k]),power(u,-1));
    const auto minus=product(product(power(u,-1),factors[k]),u);
    Cubic line{};
    for(int j=0;j<cubics;++j)line[j]=mod(3*(eval(1,j,plus)-eval(1,j,minus)));
    local_linear.push_back(line);
  }
  assert(local_linear.size()==1520);
  int kernel_rank; std::cin>>kernel_rank; assert(kernel_rank==1330 || kernel_rank==2280);
  const auto before_full=span.size();
  for(int r=0;r<kernel_rank;++r){
    int size; std::cin>>size;
    Row row{};
    for(int i=0;i<size;++i){
      int j,v; std::cin>>j>>v;
      assert(j>=0 && j<2470 && v>0 && v<5); if(j>=1520) continue;
      for(int k=0;k<cubics;++k)row[wedges+k]=mod(row[wedges+k]+v*local_linear[j][k]);
    }
    span.insert(row); linear_only.insert(row); variations.push_back(row);
  }
  std::cout << "whole exterior kernel linear gain " << span.size()-before_full << std::endl;
  const auto before_quadratic=span.size();
  assert(displacements.size()==1);
  const auto& d=displacements[0];
  auto square=[&](const Vector& t){
    Row row{};
    for(int i=0;i<cubics;++i){
      const auto [a,b,c]=triples[i];
      row[wedges+i]=mod(3*(t[a]*t[b]*d[c]-2*t[a]*d[b]*t[c]+d[a]*t[b]*t[c]));
    }
    return row;
  };
  std::vector<Row> squares;
  for(const auto& t:gamma){
    auto r=square(t);span.insert(r);quadratic_only.insert(r);variations.push_back(r);squares.push_back(r);
  }
  for(size_t a=0;a<gamma.size();++a)for(size_t b=a+1;b<gamma.size();++b){
    Vector t{};for(int i=0;i<dim;++i)t[i]=mod(gamma[a][i]+gamma[b][i]);
    Row row=square(t);
    for(int i=wedges;i<width;++i)row[i]=mod(row[i]-squares[a][i]-squares[b][i]);
    span.insert(row);quadratic_only.insert(row);variations.push_back(row);
  }
  std::cout << "unrestricted ambient quadratic gain " << span.size()-before_quadratic << std::endl;
  const auto remaining=span.reduce(Bits(rowOf(goal)));
  std::cout << "linear-only gain " << linear_only.size()-before_pairs
            << " quadratic-only gain " << quadratic_only.size()-before_pairs
            << " linear-only first remainder " << linear_only.reduce(Bits(rowOf(goal))).first(0) << '\n';
  std::cout << "commutator placement gain " << span.size()-initial
            << " first remainder " << remaining.first(0) << std::endl;
  if(remaining.first(0)==width) return 0;
  const auto f=span.separator(remaining.first(0));
  assert(pairing(f,rowOf(goal))==remaining.at(remaining.first(0)));
  for(const auto& variation:variations) assert(pairing(f,variation)==0);
  std::vector<std::pair<std::array<int,3>,int>> cubic_functional;
  for(int j=0;j<cubics;++j) if(f[wedges+j])
    cubic_functional.push_back({triples[j],f[wedges+j]});
  visitLaws("",[&](const Signature& s) {
    assert(pairing(f,rowOf(s))==0);
    Vector bracket_values{};
    for(const auto& [triple,coefficient]:cubic_functional) {
      const auto [a,b,c]=triple;
      bracket_values[a]+=3*coefficient*s.q[b*dim+c];
      bracket_values[c]-=3*coefficient*s.q[a*dim+b];
    }
    for(int x:bracket_values) assert(mod(x)==0);
  });
  const auto [a,b,c]=triples.at(remaining.first(0)-wedges);
  std::cout << "validated separator " << a << ',' << b << ',' << c
            << " value " << pairing(f,rowOf(goal)) << std::endl;
}
