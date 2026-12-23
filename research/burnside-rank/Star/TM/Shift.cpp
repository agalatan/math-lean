// Compare S153 on the free product cover with all 32 mark substitutions.
// Reuses the compressed Aut(D) fold of Proof825.
#include "group.hpp"
using namespace std;
// Replace delayed identifications by actual neighbours and compact the indices.
// No external references survive a call, and 0 remains the base representative.
void compact(){
 assert(pending.empty()&&vv[0].up<0);
 int n=0;
 vector<int> key(vv.size(),-1);
 for(size_t i=0;i<vv.size();i++)if(vv[i].up<0)key[i]=n++;
 auto remap=[&](int& z){
   if(z<0)return;
   Ref r=root(unpack(z,1));
   assert(key[r>>5]>=0&&color(r)==1);
   z=pack(Ref(key[r>>5])*32+(r&31));
 };
 // root only reads the parent field, never the ports.
 for(auto &a:vv)if(a.up<0){
    if(a.one<-1){for(int& z:hubs[-2-a.one])remap(z);}
    else{remap(a.one);remap(a.two);}
 }
 for(int i=0;i<int(vv.size());i++)if(key[i]>=0)vv[key[i]]=vv[i];
 vv.resize(n);
 assert(n<120000000);
 cout<<"compact";audit();
}
long long trials=0,placements=0;
void input(W& w,int m[2][2],int cap,bool check){
 int n=w.size();
 int price=n+min(m[0][0],m[0][1])+min(m[1][0],m[1][1]);
 if(price>cap)return;
 if(price==cap){
   trials++;
   if(!check&&n>=2){
     W v(n);for(int j=0;j<n;j++)v[j]=w[n-1-j]*recip(w[n-1-(j&1)])%5;
     if(v<w)return;
   }
   fold(w,check);if(!check&&vv.size()>131000000)compact();placements++;return;
 }
 for(int z=1;z<=(n<2?1:4);z++){
    int &a=m[n%2][z==2||z==3];a++;w.push_back(z);
    input(w,m,cap,check);
    w.pop_back();a--;
 }
}
// Signed letter cost. A following syllable can increase the minimum by two,
// so recursion tries every smaller price.
void layer(int n,bool check){
 int counts[2][2]={};trials=placements=0;W w;input(w,counts,n,check);
}
string substitute(string u){
 string s;
 for(char c:u)s+=c=='a'?"ba":"ab";
 return s;
}
W target(int k){
 string z="b";for(int i=0;i<k;i++)z=substitute(z);
 string g="a"+z+z+z+z+z+"A";
 W w;int prev=-1;
 for(char c:g){
    int i=(c=='b'?1:0),d=c=='A'?4:1;
    if(prev==i){w.back()=(w.back()+d)%5;assert(w.back());}
    else{assert(i==int(w.size())%2);w.push_back(d);prev=i;}
 }
 return w;
}

int trace(const W& w){
 int ends[2]={};Ref u=root(0);
 for(int j=0;j<int(w.size());j++){
    int c=j&1;
    if(color(u)!=c)u=cross(u,ends[1-c]);
    if(u<0)return j;
    assert(color(u)==c&&side(u)==ends[1-c]);ends[c]=(ends[c]+w[j])%5;
 }
 return ends[0]||ends[1]||canonical(u)!=canonical(16*color(u))?-2:-1;
}
int main(int argc,char**argv){
 assert(argc==2);int cap=atoi(argv[1]);assert(cap>0&&cap<=17);
 vv.reserve(cap<=14?18000000:134217728);hubs.reserve(4000000);
 init();
 for(int n=1;n<=cap;n++){
    layer(n,false);
    cout<<"cost "<<n<<" inputs "<<trials<<" placements "<<placements;
    audit();
    for(int k=1;k<=6;k++){
       auto t=target(k);
       int j=trace(t);cout<<" k"<<k;
       if(j>=0)cout<<" exit "<<j<<"/"<<t.size();else cout<<(j==-1?" closed":" different");
       if(k<=4)assert((j==-1)==(n>=(1<<k)+2));
       if(k>=4)assert(j!=-1);
    }
    cout<<endl;
 }
 for(int n=1;n<=cap;n++)layer(n,true);
 cout<<"all required loops checked"<<endl;
 for(int k=4;k<=6;k++){
   W t=target(k);int j=trace(t);assert(j>=0);cout<<"k"<<k<<" missing after ";
   for(int i=0;i<j;i++)cout<<t[i];
   cout<<endl;
 }
 // u6 starts u4 then the letter a, u5 starts the letter a.
 // Hence odd descendants extend a u5, even descendants extend a u6.
 for(int k=5;k<=6;k++){
   auto t=target(k);int j=trace(t);
   int pos=1;for(int i=0;i<j;i++)pos+=t[i];
   assert(pos<=(1<<k)+1);
   cout<<"k"<<k<<" prefix length "<<pos<<" persists"<<endl;
 }
}
