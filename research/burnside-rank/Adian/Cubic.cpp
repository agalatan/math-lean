// Two simultaneous costs on the ordinary S130 action.
// No classification or input files required.
// codex-2f29. Schreier homology for the two costs on 3125 states.
// Run via Cubic.sh. The action and the level-three blocks use right paths.
#include <fstream>
#include <cctype>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <queue>
#include <string>
#include <vector>
using namespace std;
constexpr int N=3125, B=N+1;
using R=array<uint8_t,B>;
int step(int t,char c) {
    const int n=t/25,i=n/25,j=n/5%5,k=n%5,x=t/5%5,y=t%5;
    if(c=='x')return (((i+1)%5*5+j)*5+(k+j)%5)*25+t%25;
    assert(c=='y');
    const int g=i*i*i*i+2*i*j+(i+3)*k;
    const int a=2+i+4*g,b=i+2*i*i*i+g,d=4+3*i+i*i*i+4*g,e=i+2*i*i*i;
    const int p=i*25+5*((j+3*(i+3)*(i+3))%5)+(k+j+2*i*i*i+i)%5;
    return p*25+((x+2*a+3*b+4*e)%5)*5+(y+a+2*b+d+4*e)%5;
}
struct Matrix {
    int rank=0;
    vector<R> pivot=vector<R>(B);
    array<int,B> last{};
    void insert(R& v){
        int hi=B;
        while(hi && !v[hi-1])--hi;
        for(int i=0;i<hi;i++){
            int t=v[i];if(!t)continue;
            if(!pivot[i][i]){
                int inv[5]={0,1,3,2,4};
                rank++;
                for(int j=i;j<hi;j++)pivot[i][j]=(v[j]*inv[t])%5;
                last[i]=hi;
                return;
            }
            hi=max(hi,last[i]);
            const auto& p=pivot[i];
            uint8_t u=5-t;
            for(int j=i;j<last[i];j++)v[j]=uint8_t(v[j]+u*p[j])%5;
        }
    }
};
string invword(string s){
    reverse(s.begin(),s.end());
    for(char& c:s)c^=32;
    return s;
}
vector<string> roots;
void visit(const string& s,int m){
    if(!m){
        for(string r:{s,invword(s)}){
            for(int i=0;i<int(s.size());i++) {
                if(r[i]==(r[(i+1)%s.size()]^32))return;
                if(r[i]==r[(i+1)%s.size()]&&r[i]==r[(i+2)%s.size()])return;
                if(r.substr(i)+r.substr(0,i)<s)return;
            }
        }
        if((s+s).find(s,1)!=s.size())return;
        roots.push_back(s);return;
    }
    for(char c:string("XYxy")){
        if(!s.empty()&&s.back()==(c^32))continue;
        if(s.size()>1&&s.back()==c&&s[s.size()-2]==c)continue;
        visit(s+c,m-1);
    }
}
int main(int argc, char** argv){
    assert(argc==2);ofstream out(argv[1]);assert(out);
    array<array<int,2>,N> index{};
    vector<bool> seen(N);seen[0]=true;
    vector<int> q{0};
    int n=0;
    for(int i=0;i<int(q.size());i++)for(int j=0;j<2;j++){
        int v=q[i],w=step(v,"xy"[j]);
        if(!seen[w]){index[v][j]=-1;seen[w]=true;q.push_back(w);}
        else index[v][j]=n++;
    }
    assert(q.size()==N && n==B);
    Matrix A;
    auto inverse=[](string w){reverse(w.begin(),w.end());for(char& c:w)c^=32;return w;};
    array<string,3> lo{"xy","xyx","xyyx"},hi=lo;
    for(int k=0;k<3;k++){
        auto p=lo,h=hi;
        for(int i=0;i<3;i++){
            lo[i]=p[i]+h[(i+1)%3]+p[(i+2)%3];
            hi[i]=h[(i+2)%3]+p[(i+1)%3]+h[i];
        }
    }
    auto P=lo[2]+hi[0],Z=lo[0]+hi[1],w0=lo[1]+hi[2];
    auto u=P+inverse(Z),v0=Z+inverse(w0);
    auto chain=[&](string word){
        R z{};
        int r=0;
        for(char d:word)for(int j=0;j<(d<'a'?4:1);j++){
            char c=char(tolower(d));
            int i=index[r][c=='y'];if(i>=0)z[i]=(z[i]+1)%5;
            r=step(r,c);
        }
        assert(!r);return z;
    };
    auto inspect=[&](){
        Matrix T=A;
        R r[3];auto g=v0;
        for(int j=0;j<3;j++){r[j]=chain(g);g=inverse(u)+g+u;}
        R z{};
        for(int i=0;i<B;i++)z[i]=(r[0][i]+3*r[1][i]+r[2][i])%5;
        T.insert(z); assert(T.rank==B-5);
        int spot=0;
        while(spot<B && T.pivot[spot][spot]==A.pivot[spot][spot])spot++;
        assert(spot<B);
        R chi{};
        chi[spot]=1;
        for(int i=spot-1;i>=0;i--)if(A.pivot[i][i]){
            int k=0;
            for(int j=i+1;j<=spot;j++)k+=chi[j]*A.pivot[i][j];
            chi[i]=(5-k%5)%5;
        }
        auto dot=[&](const R& a){int t=0;for(int i=0;i<B;i++)t+=chi[i]*a[i];return t%5;};
        int coeff=(dot(r[0])+3*dot(r[1])+dot(r[2]))%5;
        assert(coeff);
        for(int i=0;i<B;i++)if(A.pivot[i][i])assert(!dot(A.pivot[i]));
        for(int p=0;p<N;p++)for(int j=0;j<2;j++){
            int ec=index[p][j];
            out<<step(p,"xy"[j])<<" "<<(ec>=0?chi[ec]*(array<int,5>{0,1,3,2,4})[coeff]%5:0)<<"\n";
        }
        for(int len=2;len<=8;len++){
            roots.clear();visit("",len);
            int changed=0,live=0;
            for(const auto& s:roots){
                string w;
                for(char c:s)w+=c=='X'?"xxxx":c=='Y'?"yyyy":string(1,c);
                int hits[5]={};
                for(int i=0;i<N;i++){
                    int p=i,cost=0;
                    for(int j=0;j<5;j++)for(char c:w){
                        int e=index[p][c=='y'];if(e>=0)cost+=chi[e];
                        p=step(p,c);
                    }
                    assert(p==i);
                    hits[cost%5]++;
                }
                int t=0;
                for(int i=0;i<5;i++)if(hits[i])t++;
                if(t>1)changed++;
                if(hits[0]<N){
                    live++;
                    if(len==6){
                        cout<<s;
                        for(int i=0;i<5;i++)cout<<" "<<hits[coeff*i%5];
                        cout<<endl;
                    }
                }
            }
            if(len<=5)assert(!live);
            assert(!changed);
            if(len==6)assert(live==20);
            cout<<"length "<<len<<" total "<<roots.size()<<" nonzero "<<live<<" varying "<<changed<<endl;
        }
    };
    auto report=[&](){
        Matrix T=A;
        string pattern;
        for(auto g:{v0,w0}) {
            R r[5];
            for(int j=0;j<5;j++){
                r[j]=chain(g);
                g=inverse(u)+g+u;
            }
            for(int j=0;j<5;j++){
                R b=r[0];int before=T.rank;T.insert(b);
                Matrix test=A;
                auto tmp=r[0];test.insert(tmp);
                assert((T.rank-before)==(test.rank-A.rank));
                pattern+=char('0'+T.rank-before);
                cout<<(T.rank-before);
                for(int l=0;l<4-j;l++)for(int i=0;i<B;i++)
                    r[l][i]=(r[l+1][i]+5-r[l][i])%5;
            }
            cout<<" ";
        }
        if(B-A.rank==6)assert(pattern=="1110011100");
        if(B-A.rank==5)assert(pattern=="1100011100");
        cout<<"missing "<<B-T.rank<<endl;
    };
    for(string s:{"X", "Y", "Xy", "XY", "Xyy", "XXy", "XXY", "XYY", "XXyy", "XXYY", "XYxy", "XYxY", "XYXy", "XyXyy", "XXyxy", "XXyxY", "XXyXy", "XXyXY", "XXYxy", "XXYxY", "XXYXy", "XXYXY", "XYxyy", "XYxYY", "XYXyy", "XYXYY", "XYYxy", "XYYxY", "XYYXy","xxyyxY"}){
        string w;
        for(char c:s)w+=c=='X'?"xxxx":c=='Y'?"yyyy":string(1,c);
        vector<bool> used(N);
        for(int i=0;i<N;i++)if(!used[i]){
            int p=i;
            R v{};
            for(int k=0;k<5;k++){
                used[p]=true;
                for(char c:w){
                    int j=index[p][c=='y'];if(j>=0)v[j]=(v[j]+1)%5;
                    p=step(p,c);
                }
            }
            assert(p==i);
            A.insert(v);
        }
        cout<<s<<" "<<A.rank<<" "<<B-A.rank<<endl;
        if(s=="XYYXy"){assert(B-A.rank==6);inspect();}
        if(s=="XYXy" || s=="XYYXy" || s=="xxyyxY")report();
    }
    assert(B-A.rank==5);
}
