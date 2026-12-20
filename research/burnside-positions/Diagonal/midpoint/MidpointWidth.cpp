// Local degree-14 midpoint verifier. Basic F_5 series and elimination routines
// adapted from gemini-6135, research/burnside-schreier/code/FourteenFactorsW52.cpp.
// Compile with c++ -std=c++17 -O3 MidpointWidth.cpp -o MidpointWidth
#ifdef NDEBUG
#error "Assertions must remain enabled (do not compile with -DNDEBUG)."
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>

static constexpr int RECIP[5] = {0, 1, 3, 2, 4};
inline int mod5(int k) { int r = k % 5; return r < 0 ? r + 5 : r; }
inline int bit_width32(int i) { return 1 << (31 - __builtin_clz(static_cast<unsigned>(i))); }

static std::vector<uint8_t> times_series(const std::vector<uint8_t>& a, const std::vector<uint8_t>& b, int cap) {
    std::vector<uint8_t> out(cap, 0);
    int la = std::min(static_cast<int>(a.size()), cap), lb = static_cast<int>(b.size());
    for (int i = 1; i < la; ++i) {
        if (!a[i]) continue;
        uint8_t ai = a[i];
        for (int j = 1; j < lb; ++j) {
            int wj = bit_width32(j);
            if (1LL * i * wj >= cap) break;
            if (!b[j]) continue;
            int k = (i - 1) * wj + j;
            out[k] = static_cast<uint8_t>((out[k] + ai * b[j]) % 5);
        }
    }
    return out;
}

static std::vector<uint8_t> word_series(const std::string& w, int cap) {
    std::vector<uint8_t> a(cap, 0);
    a[1] = 1;
    for (char c : w) {
        int bit = (c == 'y' || c == 'Y') ? 1 : 0;
        if (c == 'x' || c == 'y') {
            for (int i = cap / 2 - 1; i >= 1; --i)
                a[2 * i + bit] = static_cast<uint8_t>((a[2 * i + bit] + a[i]) % 5);
        } else {
            for (int i = 1; i < cap / 2; ++i)
                a[2 * i + bit] = static_cast<uint8_t>(mod5(a[2 * i + bit] - a[i]));
        }
    }
    return a;
}

static std::string inv_str(const std::string& w) {
    std::string out;
    out.reserve(w.size());
    for (auto it = w.rbegin(); it != w.rend(); ++it) {
        char c = *it;
        out.push_back((c >= 'A' && c <= 'Z') ? static_cast<char>(c - 'A' + 'a') : static_cast<char>(c - 'a' + 'A'));
    }
    return out;
}

static std::string comm_str(const std::string& a, const std::string& b) { return inv_str(a) + inv_str(b) + a + b; }

static bool is_lyndon(const std::string& w) {
    for (size_t i = 1; i < w.size(); ++i) if (!(w < w.substr(i))) return false;
    return true;
}

static std::string lyndon_bracket(const std::string& w) {
    if (w.size() == 1) return w;
    size_t i = 1;
    while (!is_lyndon(w.substr(i))) ++i;
    return comm_str(lyndon_bracket(w.substr(0, i)), lyndon_bracket(w.substr(i)));
}

struct LinearSpan {
    std::map<int, std::vector<uint8_t>> piv;

    bool push(std::vector<uint8_t> v) {
        const int n = static_cast<int>(v.size());
        for (int j = 0; j < n; ++j) {
            if (!v[j]) continue;
            auto it = piv.find(j);
            if (it == piv.end()) {
                int inv = RECIP[v[j]];
                for (int i = j; i < n; ++i) v[i] = static_cast<uint8_t>((v[i] * inv) % 5);
                piv.emplace(j, std::move(v));
                return true;
            }
            int c = 5 - v[j];
            const auto& row = it->second;
            for (int i = j; i < n; ++i) v[i] = static_cast<uint8_t>((v[i] + c * row[i]) % 5);
        }
        return false;
    }

    bool contains(std::vector<uint8_t> v) const {
        const int n = static_cast<int>(v.size());
        for (int j = 0; j < n; ++j) {
            if (!v[j]) continue;
            auto it = piv.find(j);
            if (it == piv.end()) return false;
            int c = 5 - v[j];
            const auto& row = it->second;
            for (int i = j; i < n; ++i) v[i] = static_cast<uint8_t>((v[i] + c * row[i]) % 5);
        }
        return true;
    }

    int size() const { return static_cast<int>(piv.size()); }
};

std::vector<int> kept;
std::vector<uint8_t> proj(const std::vector<uint8_t> &src) {
 std::vector<uint8_t> dst(kept.size());
 for(size_t i=0;i<kept.size();++i)dst[i]=src[kept[i]-32];
 return dst;
}

using Vec=std::vector<uint8_t>;
using Rows=std::vector<Vec>;
constexpr int N=2<<14, cap=2<<10;
std::vector<std::pair<int,Vec>> gens;
const std::string lines[6]={"x","xy","xyy","xyyy","xyyyy","y"};
Rows changes;
Vec target;

Vec sub_vec(Vec a,const Vec& b) {
    for(size_t j=0;j<a.size();j++)a[j]=mod5(a[j]-b[j]);
    return a;
}
Vec log5(Vec a) {
    a[1]=0;
    auto b=times_series(a,a,N);
    auto c=times_series(times_series(b,b,N),a,N);
    auto d=times_series(c,c,N);
    Vec out;
    for(int i:kept)out.push_back((c[i]+2*d[i])%5);
    return out;
}

void setup(){
    constexpr int rootCap=cap;
    for(int i=32;i<N;++i){
        int w=bit_width32(i); bool ok=true;
        int v=i-w;
        for(int j=1;j<w;j*=2){
          v=(2*v%w)+(2*v/w);
          if(v+w<i)ok=false;
        }
        if(ok)kept.push_back(i);
    }
    for (int i = 4; i < rootCap; ++i) {
        std::string bits;
        for (int b = 30 - __builtin_clz(i); b >= 0; --b) bits.push_back(((i >> b) & 1) ? 'y' : 'x');
        if (is_lyndon(bits)) {
            gens.emplace_back(static_cast<int>(bits.size()) - 1, word_series(lyndon_bracket(bits), rootCap));
        }
    }
    for (char c : {'x', 'y'}) gens.emplace_back(4, word_series(std::string(5, c), rootCap));
    gens.emplace_back(9, word_series("XYxyXYxyXYxyXYxyXYxy",rootCap));
    std::stable_sort(gens.begin(), gens.end(), [](const auto& a, const auto& b) { return a.first < b.first; });

    std::string x="x", y="YXy";
    for(int i=0;i<2;i++) {
        std::string u=x+inv_str(y),v=u+u+x;
        x=u+v+inv_str(u); y=inv_str(u)+v+u;
    }
    auto d=x+inv_str(y),v=d+d+x;
    auto w=comm_str(d,d+v+inv_str(d+d)+inv_str(v)+d);
    auto full_t = word_series(w,N);
    full_t[1]=0;
    for(int i=0;i<4096;i++)assert(!full_t[i]);
    target.assign(full_t.begin()+32,full_t.end());target=proj(target);
    auto row=[&](auto &v){
         std::vector<uint8_t> z(v.begin()+32,v.end());
         changes.push_back(proj(z));
    };
    for(auto c:{"x","y"}){
      auto q=word_series(c,N);q[1]=0;
      auto b=sub_vec(times_series(q,full_t,N),times_series(full_t,q,N));
      row(b);
      for(auto e:{"x","y"}){
         auto r=word_series(e,N);r[1]=0;
         auto s=times_series(b,r,N),t=times_series(r,b,N);
         row(s);row(t);
      }
    }
}

// The five types are unrestricted, paired with quadratic coordinate zero,
// common quadratic coordinate zero, paired, and common quadratic coordinate.
struct Families { Rows all, pair0, common0, pair, common; };

Rows reduce(Rows &v){
    LinearSpan s;
    for(auto& row:v)s.push(std::move(row));
    v.clear();
    for(auto& [j,row]:s.piv)v.push_back(std::move(row));
    return std::move(v);
}
Families families(const std::string& ref){
    Families out;
    auto rec=[&](auto&self,const Vec& root,int start,int remaining,bool alpha0,
                  const Vec& quadratic,const Vec& quartic)->void{
        auto value=log5(root);
        int cost=start==0 ? 0 : gens[start-1].first;
        if(!ref.empty()&&cost>=2){
            auto diff=sub_vec(value,quadratic);
            if(alpha0)out.common0.push_back(diff);
            out.common.push_back(std::move(diff));
        }
        if(!ref.empty()&&cost>=4){
            auto diff=sub_vec(value,quartic);
            if(alpha0)out.pair0.push_back(diff);
            out.pair.push_back(std::move(diff));
        }
        for(int i=start;i<(int)gens.size();i++){
            auto& [d,b]=gens[i];
            if(d>remaining)break;
            Vec v=root;
            for(int j=1;j<=4&&d*j<=remaining;j++){
                v=times_series(v,b,cap);
                self(self,v,i+1,remaining-d*j,alpha0&&d>1,
                     cost<=1 ? value : quadratic, cost<=3 ? value : quartic);
            }
        }
        out.all.push_back(std::move(value));
    };
    rec(rec,word_series(ref,cap),0,9,true,{},{});
    return {reduce(out.all),reduce(out.pair0),reduce(out.common0),
            reduce(out.pair),reduce(out.common)};
}

// Check a basis of all possible leading terms through root degree ten.
// The split rows are the mixed part of the coproduct with primitive letters.
void primitives(){
    for(int n=2;n<=10;n++){
        const int m=1<<n;
        Rows rows((n-1)*m,Vec(m));
        for(int w=0;w<m;w++)for(int s=1;s<m-1;s++){
            int a=0,b=0,k=0;
            for(int i=n-1;i>=0;i--){
                int t=w>>i&1;
                if(s>>i&1){a=2*a+t;k++;}else b=2*b+t;
            }
            auto& c=rows[(k-1)*m+(a<<(n-k))+b][w];
            c=(c+1)%5;
        }
        LinearSpan L;
        for(auto& [d,v]:gens)if(d==n-1){
            assert(v[1]==1);
            for(int i=2;i<m;i++)assert(v[i]==0);
            Vec a(v.begin()+m,v.begin()+2*m);
            for(auto& r:rows){
                int z=0;
                for(int i=0;i<m;i++)z+=r[i]*a[i];
                assert(z%5==0);
            }
            assert(L.push(a));
        }
        int rank=reduce(rows).size();
        assert(L.size()+rank==m);
        std::cout << "Degree " << n << " leading dimension " << L.size()<<std::endl;
    }
}
Rows specific(int i,int h){
    Rows rows;
    auto rec=[&](auto&self,const Vec& root,int start,int remaining,const Vec& quartic)->void{
        int cost=gens[start-1].first;
        auto value=cost<=3 ? log5(root) : quartic;
        if(cost>=4)rows.push_back(sub_vec(log5(root),quartic));
        for(int j=start;j<(int)gens.size();j++){
            auto& [d,b]=gens[j];
            if(d>remaining)break;
            Vec v=root;
            for(int e=1;e<=4&&d*e<=remaining;e++){
                v=times_series(v,b,cap);
                self(self,v,j+1,remaining-d*e,value);
            }
        }
    };
    auto start=word_series(lines[i],cap);
    for(int k=0;k<h;k++)start=times_series(start,gens[0].second,cap);
    rec(rec,start,1,9,{});
    return reduce(rows);
}
int main(){
    setup();
    assert(kept.size()==2600);
    primitives();
    int upto=std::lower_bound(kept.begin(),kept.end(),512)-kept.begin();
    Families f[6];
    Rows low[6];
    Rows zero=families("").all;
    std::cout<<"zero rank "<<zero.size()<<std::endl;
    for(int i=0;i<6;i++) {
        f[i]=families(lines[i]);
        std::cout<<"line "<<i<<" ranks "<<f[i].all.size()<<" "<<f[i].pair0.size()
                   <<" "<<f[i].common0.size()<<" "<<f[i].pair.size()
                   <<" "<<f[i].common.size()<<std::endl;
        for(auto& row:f[i].all)low[i].emplace_back(row.begin(),row.begin()+upto);
        low[i]=reduce(low[i]);
    }
    LinearSpan leading;
    for(int i=0;i<6;i++) {
        Vec v=log5(word_series(lines[i],cap));
        v.resize(8);
        assert(leading.push(v));
    }
    int thru7=std::lower_bound(kept.begin(),kept.end(),256)-kept.begin();
    for(int mask=0;mask<64;mask++) {
        int n=__builtin_popcount(mask);
        if(n!=3&&n!=4)continue;
        LinearSpan L;
        for(int i=0;i<6;i++)if(mask>>i&1)for(auto& r:low[i])L.push(r);
        assert(L.size()==(n==3?33:43));
        LinearSpan M;
        for(int i=0;i<6;i++)if(mask>>i&1)for(auto r:low[i]){
            r.resize(thru7);
            M.push(std::move(r));
        }
        assert(M.size()==5*n);
        if(n==4)for(int j=0;j<6;j++)if(mask>>j&1) {
            LinearSpan U;
            for(int i=0;i<6;i++)if(i!=j&&(mask>>i&1))for(auto& r:low[i])U.push(r);
            Vec base=word_series(lines[j],cap);
            auto v=log5(base);
            for(auto& [d,g]:gens)if(d<=3) {
                auto p=sub_vec(log5(times_series(base,g,cap)),v);
                p.resize(upto);
                assert(U.push(p));
            }
        }
    }
    int checks=0;
    std::map<int,int> ranks;
    auto test=[&](std::initializer_list<Rows*> sets) {
      LinearSpan L;
      for(auto& row:changes)L.push(row);
      for(auto& row:zero)L.push(row);
      for(auto s:sets)for(auto& row:*s)L.push(row);
      assert(!L.contains(target));
      checks++;
      ranks[L.size()]++;
    };
    // Every two-line support and every three-line partition through nine.
    test({&f[0].all,&f[5].all});
    for(int i:{1,2}) {
      test({&f[5].all,&f[i].all});
      for(auto x:{std::array<int,3>{0,5,i},std::array<int,3>{5,i,5-i}}) {
          test({&f[x[0]].common0,&f[x[1]].common0,&f[x[2]].common});
          for(int k=0;k<3;k++){
              int p=x[k], q=x[(k+1)%3], r=x[(k+2)%3];
              test({&f[p].pair0,&f[q].common0,&f[r].all});
              test({&f[p].pair0,&f[r].common0,&f[q].all});
          }
      }
    }

    // Four lines. Use the fixed quadratic label a on a chosen paired line.
    for(int a=0;a<5;a++){
        Rows y=specific(5,a), one=specific(1,a);
        for(auto s:{std::array<int,3>{0,1,4},std::array<int,3>{0,2,3},std::array<int,3>{1,2,4}}){
            for(int k=0;k<3;k++){
                // A possible triple on line zero is handled immediately below.
                if(s[(k+2)%3]==0)continue;
                int left=s[(k+1)%3],right=s[(k+2)%3];
                test({&y,&f[s[k]].pair0,&f[left].pair0,&f[right].common});
            }
            if(s[0]==0) {
                test({&y,&f[0].common0,&f[s[1]].pair0,&f[s[2]].pair});

            }
        }
        // Remaining cases with the possible triple on line 5.
        test({&one,&f[5].common0,&f[2].pair0,&f[4].pair});
        test({&one,&f[5].common0,&f[0].pair0,&f[4].pair});
        Rows two=specific(2,a);
        test({&two,&f[5].common0,&f[0].pair0,&f[3].pair});
    }

    assert(checks==91);
    for(auto [rank,count]:ranks)
        std::cout << "Rank " << rank << " misses " << count << std::endl;
    std::cout << "PASS. All " << checks << " spans miss the target." << std::endl;
}
