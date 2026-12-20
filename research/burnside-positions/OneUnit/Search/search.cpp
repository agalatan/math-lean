// codex-2f29. Cyclic row search with all five step norms.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
#include <deque>
using namespace std;
using W=string;
inline char flip(char x){return x^32;}
inline char shift(char x,int d){return (x&32)+65+((x&31)-1+d)%5;}
W reduce(const W &s){
 W r; for(char c:s){if(!r.empty()&&r.back()==flip(c))r.pop_back();else r.push_back(c);}
 int i=0,n=r.size();while(2*i+1<n&&r[i]==flip(r[n-i-1]))i++;
 return r.substr(i,n-2*i);
}
// Identify shifts, rotations, word inverses and x -> x^-1.
W canon(const W &s){
 int n=s.size(); if(n==0)return "";
 W best=s, v(n,' ');
 for(int dir:{1,-1})for(int i=0;i<n;i++){
   int d=5-((s[i]&31)-1), f=s[i]&32;
   int k=i;
   for(int j=0;j<n;j++){
     char c=shift(s[k]^f,d);
     if(c>best[j])break;
     v[j]=c;
     if(c<best[j]){
       for(int t=j+1;t<n;t++){k+=dir;if(k<0)k=n-1;else if(k==n)k=0;v[t]=shift(s[k]^f,d);}
       best=v;break;
     }
     k+=dir;if(k<0)k=n-1;else if(k==n)k=0;
   }
 }
 return best;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 W start=canon(reduce(argv[1]));int n0=start.size(), cap=n0+stoi(argv[2]);size_t lim=stoull(argv[3]);
 if(cap>=200||cap<1)return 2;
 int best=n0;
 unordered_set<W> seen;
 vector<deque<const W*>> q(cap+1);
 auto add=[&](W w){auto p=seen.insert(std::move(w));if(p.second)q[p.first->size()].push_back(&*p.first);};
 add(start);
 size_t expanded=0;vector<int> counts(cap+1);
 cout<<"start "<<start<<" size "<<n0<<" cap "<<cap<<endl;
 for(;;){
   int n=0;while(n<=cap&&q[n].empty())n++;
   if(n>cap||seen.size()>=lim||best==0){
     cout<<(best==0?"SOLVED":n>cap?"COMPLETE":"LIMIT")<<" best "<<best<<" visited "<<seen.size()<<" expanded "<<expanded;
     for(int j=0;j<=cap;j++){if(counts[j])cout<<" "<<j<<"="<<counts[j];}
     cout<<endl;break;
   }
   int ncur=n;
   const W &w=*q[ncur].front();q[ncur].pop_front();expanded++;counts[ncur]++;
   W ww=w+w;
   for(int pos=0;pos<n;pos++){
     const char *a=ww.data()+pos;
     for(int L=1;5*L<=cap+n;L++){
       int lo=max(0,(5*L+n-cap+1)/2);
       if(lo>n)continue;
       for(int d=0;d<5;d++){
         char rel[410];
         int m=min(L,n);
         copy_n(a,m,rel);
         if(lo>=L){
           bool ok=true;
           for(int i=L;i<lo;i++)if(a[i]!=shift(a[i-L],d)){ok=false;break;}
           if(!ok)continue;
         }
         auto complete=[&](int size){
           for(int i=L;i<5*L;i++)rel[i]=shift(rel[i-L],d);
           W r;r.reserve(cap);
           for(int i=5*L-1;i>=size;i--)r+=flip(rel[i]);
           r.append(a+size,n-size);
           W z=canon(reduce(r));
           if((int)z.size()<best){best=z.size();cout<<"shorter "<<best<<" "<<z<<" from "<<w<<" pos "<<pos<<" match "<<size<<" root "<<W(rel,L)<<" step "<<d<<endl;if(getenv("DESCEND")) std::exit(0);}
           add(std::move(z));
         };
         // Extending a match by one forced letter leaves the same freely reduced result.
         if(n>=L){
           int size=max(L,lo);
           while(size<n&&size<5*L&&a[size]==shift(a[size-L],d))size++;
           complete(size);
         }
         for(int s=lo;s<L&&s<=n;s++){
           copy_n(a,s,rel);
           auto extend=[&](auto &self,int j)->void{
             if(j==L){complete(s);return;}
             for(char c:W("ABCDEabcde")){
               if(j==s&&s<n&&c==a[s])continue;
               rel[j]=c;self(self,j+1);
             }
           };
           extend(extend,s);
         }
       }
     }
   }
 }
}
