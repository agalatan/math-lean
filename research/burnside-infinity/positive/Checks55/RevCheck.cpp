// codex-2f29. An independent-pair test for the reversal law.
#include "Split.hpp"
using Word = vector<int>;
Word times(Word x,const Word& y){x.insert(x.end(),y.begin(),y.end());return x;}
Word iv(Word w){
 Word z;
 for(auto i=w.rbegin();i!=w.rend();i++)for(int k=0;k<4;k++)z.push_back(*i);
 return z;
}
V rev(const Word&s,const Word&t){
 auto d=times(times(iv(s),iv(t)),times(s,t));
 V v{};
 for(int c:{1,2,1,1,2,2,-1,-2,-1,-1,-2,-2}){
   auto w=abs(c)==1?s:d;
   if(c<0)w=iv(w);
   for(auto i:w)append(v,i);
 }
 return v;
}
V conj(V v,int k){
 V z=v;
 for(int j=15;j<=34;j++)if(v[j])for(int i:rel[j][k])z[i]=(z[i]+v[j])%5;
 return z;
}
struct Lin{
 V basis[35]={};int dim=0;
 bool add(V x,bool store=true,bool close=true){
   for(int i=1;i<=14;i++)assert(!x[i]);
   for(int i=15;i<=34;i++)if(x[i]){
     if(!basis[i][i]){
       if(!store)return true;
       int m=1;while(m*x[i]%5!=1)m++;
       for(int j=i;j<=34;j++)basis[i][j]=(x[j]*m)%5;
       dim++;
       if(close)for(int k:{1,2})add(conj(x,k));
       return true;
     }
     int m=5-x[i];for(int j=i;j<=34;j++)x[j]=(x[j]+m*basis[i][j])%5;
   }
   return false;
 }
};
int main(){
 readTable();setup();
 string p="aaababaaababbaabbabbbabbaabbab";
 string w="aabababbaabbaabababbaabbabaababbabaabbababaabbabaababbabaabb",e;
 for(auto c:p)e+=(c=='a'?"ab":"ba");
 assert(e==w.substr(1)+w[0]);
 Lin N{};
 for(int j=1;j<=4;j++)for(bool swap:{false,true}){
  string z;
  for(auto c:p)z+=string(j,swap?'a'+'b'-c:c);
  N.add(value(z));cout<<"powers "<<j<<" swapped "<<swap<<" rank "<<N.dim<<endl;
 }
 for(int j=29;j<=34;j++){V e{};e[j]=1;N.add(e);}
 cout<<"rank after class 9 cutoff "<<N.dim<<endl;
 int top=0,base=0,lift=0;
 for(int u=0;u<25;u++)for(int v=0;v<25;v++){
   int a=u/5,b=u%5,c=v/5,d=v%5;
   if((a*d-b*c)%5==0)continue;
   Word s=times(Word(a,1),Word(b,2)),t=times(Word(c,1),Word(d,2));
   auto z=rev(s,t);
   Lin pro=N;
   for(int i=19;i<=28;i++){V e{};e[i]=1;pro.add(e);}
   if(pro.add(z,false))continue;
   top++;
   if(!N.add(z,false))base++;
   Lin M=N;
   for(int i:{4,5})for(bool left:{false,true}){
     auto r=left?rev(times(s,{i}),t):rev(s,times(t,{i}));
     for(int j=1;j<=34;j++)r[j]=(r[j]+5-z[j])%5;
     for(int j=1;j<=22;j++)assert(!r[j]);
     M.add(r,true,false);
   }
   if(!M.add(z,false))lift++;
 }
 cout<<"class 7 survivors "<<top<<", class 9 simple "<<base<<", after four corrections "<<lift<<endl;
}
