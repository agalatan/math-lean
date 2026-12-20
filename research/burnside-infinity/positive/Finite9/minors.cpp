#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <map>
#include <random>
using namespace std;
using u=uint32_t;
using z=uint64_t;
// Arithmetic for determinant norms reduced at splitting primes.
struct Prime{
  u p,root;
  u mult(u a,u b)const{return z(a)*b%p;}
  u power(u a,u n)const{u s=1;while(n){if(n%2)s=mult(s,a);a=mult(a,a);n/=2;}return s;}
};
struct Row { vector<pair<int,int>> terms; int length; };
using matrix=array<array<u,125>,125>;
struct Trial{
  int n=0;
  vector<Row> active;
  vector<int> columns;
  matrix b{};
  // With pivoting choose a 100-by-100 minor, otherwise evaluate the same
  // minor, allowing arbitrary pivot swaps inside the selected columns.
  u process(const Prime& pm, const vector<Row>& data, bool pivoting) {
     u p=pm.p,w[5]={1};
     for(int i=1;i<5;i++)w[i]=pm.mult(w[i-1],pm.root);
     u det=1; n=0;
     int ptr[125];fill(ptr,ptr+125,-1);
     if(!pivoting)for(int col:columns)ptr[col]=0;
     for(const auto&r:data){
        auto &v=b[n];
        fill(v.begin(),v.end(),0);
        for(auto [j,k]:r.terms)v[j]=(v[j]+w[k]>=p?v[j]+w[k]-p:v[j]+w[k]);
        for(int i=0;i<n;i++){
           auto c=columnsAt(i);
           if(!v[c])continue;
           u f=p-v[c];auto &row=b[i];v[c]=0;
           for(int j=0;j<125;j++)if(row[j] && j!=c)v[j]=(z(f)*row[j]+v[j])%p;
        }
        int best=-1;
        if(!pivoting){for(int j=0;j<100;j++){auto c=columns[j];if(ptr[c]==0&&v[c]!=0){best=c;break;}}}
        else {for(int j=0;j<125;j++)if(v[j]){best=j;break;}}
        if(best<0){
          if(!pivoting)return 0;
          continue;
        }
        if(pivoting){active.push_back(r);columns.push_back(best);}
        else {
          int left=0;
          for(int c:columns){if(c==best)break;if(ptr[c]==0)left++;}
          if(left%2)det=p-det;
          ptr[best]=1;
        }
        det=pm.mult(det,v[best]);
        auto factor=pm.power(v[best],p-2);
        for(auto&x:v)if(x)x=pm.mult(x,factor);
        piv[n++]=best;
        if(n==100)break;
     }
     return n==100?det:0;
  }
  int piv[125];
  int columnsAt(int i)const{return piv[i];}
};
vector<string> roots;
void generate(string w){
  if(w.size()){
   bool ok=true;
   for(int i=1;i<(int)w.size();i++)if(w.substr(i)+w.substr(0,i)<=w){ok=false;break;}
   if(ok)roots.push_back(w);
  }
  if(w.size()<9){ generate(w+'a');generate(w+'b');}
}
int main(int argc,char**argv){
   generate("");sort(roots.begin(),roots.end(),[](auto&x,auto&y){return x.size()<y.size()||(x.size()==y.size()&&x<y);});
   ifstream inp("primes.txt"); vector<Prime> primes;
   Prime pm;while(inp>>pm.p>>pm.root)primes.push_back(pm);
   int a[125],b[125];
   for(int i=0;i<125;i++){
      int x=i%5,y=i/5%5,q=i/25;
      a[i]=(x+1)%5+5*y+25*q;
      b[i]=x+5*((y+1)%5)+25*((q+x)%5);
   }
   int size;string ph;
   int iter=argc>1?stoi(argv[1]):3;
   while(cin>>size>>ph){
      assert(ph.size()==125);
      int phase[125];for(int i=0;i<125;i++)phase[i]=ph[i]-'0';
      vector<Row> full;
      for(const auto&s:roots){
        bool used[125]{};
        for(int i=0;i<125;i++)if(!used[i]){
          int j=i,t=0;
          Row d;d.length=s.size();
          for(int rep=0;rep<5;rep++){
            used[j]=true;
            for(char c:s){
              if(c=='a')j=a[j];
              else{d.terms.emplace_back(j,t);t=(t+phase[j])%5;j=b[j];}
            }
          }
          assert(i==j&&t==0);
          if(!d.terms.empty())full.push_back(std::move(d));
        }
      }
      for(int pass=0;pass<iter;pass++){
         Trial trial;
         if(pass){
            mt19937 gen(45835+pass);
            for(size_t m=full.size();m>1;m--)swap(full[m-1],full[gen()%m]);
            stable_sort(full.begin(),full.end(),[](auto &x,auto &y){return x.terms.size()<y.terms.size();});
         }
         auto p=primes[pass];
         u e=trial.process(p,full,true);
         if(!e){cout<<ph<<" "<<pass<<" 0 "<<trial.n<<endl;continue;}
         int bits=0;int maxlen=0;
         for(auto &r:trial.active){
           int t=0;while((1u<<t)<r.terms.size())t++;
           bits+=4*t;maxlen=max(maxlen,r.length);
         }
         int count=bits/29+1;
         assert(count<(int)primes.size());
         cout<<ph<<" "<<pass<<" "<<bits<<" "<<maxlen;
         for(int j=0;j<count;j++){
           p=primes[j];
           auto w=p.root;
           u norm=1;
           for(int k=0;k<4;k++){
             auto D=trial.process(p,trial.active,false);
             norm=p.mult(norm,D);
             p.root=p.mult(p.root,w);
           }
           cout<<" "<<norm;
         }
         cout<<endl;
      }
   }
}
