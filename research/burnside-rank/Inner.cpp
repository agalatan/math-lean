// codex-2f29. The radius-26 obstruction on the inner pair. See Inner.md.
#include "HWW.hpp"

namespace {
constexpr int N=15625;
const string letters="xyXY";
const string target="xYYxxYYxxYxyyxxyyxxy";
int stepK[N][4],image[4][N],label[N][4];
int act(int mask,int c) { return c ^ ((mask>>(c%2)&1)*2); }
int signAt(int mask,int chi) { return __builtin_parity(mask&chi)?-1:1; }

V translate(V p,const string& w) {
    for(char c:w) append(p,c=='a'?1:2);
    return p;
}
void buildK() {
    readTable();
    map<V,int> id;
    vector<V> states(1);
    id.emplace(states[0],0);
    vector<string> path(1);
    for(int i=0;i<int(states.size());i++) {
        assert(i<N);
        for(int c=0;c<2;c++) {
            V w=translate(states[i],c?"bbbaabbb":"aba");
            auto [it,added]=id.emplace(w,int(states.size()));
            if(added) {
                states.push_back(w);
                path.push_back(path[i]+letters[c]);
            }
            int j=it->second;
            stepK[i][c]=j;
            stepK[j][c+2]=i;
        }
    }
    assert(states.size()==N);
    for(int v=0;v<N;v++) for(int c=0;c<4;c++) {
        int u=stepK[v][c];
        assert(stepK[u][c^2]==v);
        for(char g:string("xy")) {
            int diff=int(count(path[u].begin(),path[u].end(),g))
                -int(count(path[v].begin(),path[v].end(),g));
            if(letters[c%2]==g) diff-=c<2?1:-1;
            assert(diff%5==0);
        }
    }
    // The five right cosets used in the extension to J.
    const string reps[]={"","a","aaaa","bb","bbb"};
    for(const string& a:reps) for(const string& b:reps) if(a<b) {
        string w=a;
        for(auto it=b.rbegin();it!=b.rend();++it) w+=string(4,*it);
        assert(!id.count(translate({},w)));
    }
    for(int m=0;m<4;m++) {
        for(int v=0;v<N;v++) {
            int t=0;
            for(char c:path[v]) t=stepK[t][act(m,int(letters.find(c)))];
            image[m][v]=t;
        }
        for(int v=0;v<N;v++) for(int c=0;c<4;c++) {
            assert(image[m][stepK[v][c]]==stepK[image[m][v]][act(m,c)]);
        }
    }
    cout<<"K "<<N<<", distinct intermediate cosets and two abelian coordinates checked"<<endl;
}

// Enumerate reduced words with nonzero runs of arbitrary integer exponents.
// Keep one from each orbit under the two sign changes and taking inverses.
vector<string> roots[27];
int rootCount[27];
bool vertex[N],edge[N][2];
void markPath(const string& w,int copies,bool check) {
    int v=0;
    for(int k=0;k<copies;k++) for(char c:w) {
        int i=int(letters.find(c)),u=stepK[v][i];
        bool& slot=edge[i<2?v:u][i%2];
        if(check) assert(slot && vertex[v]);
        else slot=vertex[v]=true;
        v=u;
    }
    assert(v==0);
}
void enumerate(const string& w,int color,int cost) {
    if(cost) {
        rootCount[cost]++;
        markPath(w,5,false);
        string rev(w.rbegin(),w.rend());
        for(char& c:rev) c=letters[letters.find(c)^2];
        bool keep=true;
        for(const auto& u:{w,rev}) for(int m=0;m<4;m++) {
            string t=u;
            for(char& c:t) c=letters[act(m,int(letters.find(c)))];
            if(t<w) keep=false;
        }
        if(keep) roots[cost].push_back(w);
    }
    for(int s:{0,2}) for(int j=1;cost+2*j+1<=26;j++)
        enumerate(w+string(j,letters[color+s]),color^1,cost+2*j+1);
}

// Two disjoint bits for each ternary entry, one for +1 and one for -1.
constexpr int MW=130;
struct Block {uint64_t pos,neg;};
struct Row {
    Block z[MW]={};
    void add(int k) {
        if(!k) return;
        auto& [a,b]=z[abs(k)/64];
        uint64_t bit=uint64_t(1)<<(abs(k)%64);
        uint64_t& u=k>0?a:b;
        uint64_t& v=k>0?b:a;
        if(u&bit) {u^=bit;v^=bit;}
        else if(v&bit) v^=bit;
        else u^=bit;
    }
};
Row basis[MW*64];
int rankNow,limit;
bool independent(Row r,bool insert) {
    for(int i=0;i<limit;i++) {
        while(uint64_t bits=r.z[i].pos|r.z[i].neg) {
            int j=__builtin_ctzll(bits)+64*i;
            uint64_t bit=bits&(-bits);
            auto& t=basis[j];
            if(!t.z[i].pos && !t.z[i].neg) {
                if(insert) {
                    if(r.z[i].neg&bit)
                        for(int k=i;k<limit;k++) swap(r.z[k].pos,r.z[k].neg);
                    t=r;
                    rankNow++;
                }
                return true;
            }
            // Add or subtract t to clear the first nonzero entry.
            bool flip=bool(r.z[i].pos&bit);
            for(int k=i;k<limit;k++) {
                uint64_t a=r.z[k].pos,b=r.z[k].neg;
                uint64_t c=flip?t.z[k].neg:t.z[k].pos;
                uint64_t e=flip?t.z[k].pos:t.z[k].neg;
                r.z[k].pos=(a&~(c|e))|(c&~(a|b))|(b&e);
                r.z[k].neg=(b&~(c|e))|(e&~(a|b))|(a&c);
            }
        }
    }
    return false;
}
Row readPath(const string& w,int copies) {
    Row r;
    int v=0;
    for(int k=0;k<copies;k++) for(char c:w) {
        int i=int(letters.find(c));
        r.add(label[v][i]);
        v=stepK[v][i];
    }
    assert(v==0);
    return r;
}

// Signed orbit coordinates in the quotient by g.e = chi(g)e.
// A stabilizer reversing the required sign sets its coordinate to zero.
void project(int chi) {
    fill_n(basis,MW*64,Row{});
    rankNow=0;
    int nv=0;
    bool seen[N][4]={};
    for(int v=0;v<N;v++) for(int c=0;c<2;c++) if(!seen[v][c]) {
        bool keep=true;
        for(int m=0;m<4;m++) {
            int u=image[m][v],y=act(m,c);
            if(u==v && y==c && signAt(m,chi)<0) keep=false;
            if(stepK[u][y]==v && (y^2)==c && signAt(m,chi)>0) keep=false;
        }
        nv+=keep;
        for(int m=0;m<4;m++) {
            int u=image[m][v],y=act(m,c);
            int k=keep?nv*signAt(m,chi):0;
            if(seen[u][y]) assert(label[u][y]==k);
            label[u][y]=k;
            label[stepK[u][y]][y^2]=-k;
            seen[u][y]=seen[stepK[u][y]][y^2]=true;
        }
    }
    limit=nv/64+1;
    assert(limit<=MW);
}
int yyxx() {
    // Match the successive prefixes of yyxx in the Magnus expansion.
    const string key="yyxx";
    int v[5]={1};
    for(char c:target) {
        int i=int(letters.find(c));
        if(i<2) {
            for(int j=4;j>0;j--) if(key[j-1]==letters[i]) v[j]=(v[j]+v[j-1])%5;
        } else {
            for(int j=1;j<=4;j++) if(key[j-1]==letters[i%2]) v[j]=(v[j]+5-v[j-1])%5;
        }
    }
    return v[4];
}
} // namespace

int main() {
    buildK();
    assert(yyxx()==1);
    enumerate("",0,0);
    enumerate("",1,0);
    int size25=0;
    for(int i=1;i<=25;i++) size25+=rootCount[i];
    assert(size25==46456 && rootCount[26]==24152);
    markPath(target,1,true);
    int nv=0,ne=0;
    for(int i=0;i<N;i++) {
        nv+=vertex[i];
        ne+=edge[i][0]+edge[i][1];
    }
    assert(nv==15621 && ne==31234);
    cout<<"Vertices "<<nv<<", edges "<<ne<<", cycle rank "<<ne-nv+1<<endl;
    int sum=0;
    const int low[]={3263,3399,3399,3353},high[]={3874,3921,3921,3898};
    for(int chi=0;chi<4;chi++) {
        project(chi);
        for(int i=1;i<=25;i++) for(const auto& w:roots[i]) independent(readPath(w,5),true);
        bool detects=independent(readPath(target,1),false);
        assert(rankNow==low[chi] && detects==(chi==0 || chi==3));
        for(const auto& w:roots[26]) independent(readPath(w,5),true);
        assert(rankNow==high[chi] && !independent(readPath(target,1),false));
        cout<<"Character "<<chi<<", ranks "<<low[chi]<<" and "<<rankNow
            <<", detects H at 25 "<<detects<<endl;
        sum+=rankNow;
    }
    assert(sum==ne-nv+1);
}
