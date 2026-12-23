// codex-2f29. Eliminate in the five-generator Magnus algebra through degree five.
// Breadth-first index for prefix w followed by i is 5*index(w)+1+i.
// Each pivot row stores its provenance in the final N columns. At most N
// pivot additions of size 16 occur per coefficient, fitting uint16_t.
// 'partial' restricts the horizontal test vectors to the first two letters.
// Verify.py checks the resulting certificate without trusting elimination.
#include <cstdio>
#include <vector>
#include <array>
#include <cstdlib>
#include <string>
using namespace std;
constexpr int N=3906;
using V=array<unsigned short,2*N+1>;
V *pivot[N], t;
vector<string> name;
int pcount=0;
void add(string src) {
 int inv[]={0,1,3,2,4};
 int l=N+1+pcount;
 for(int i=0;i<N;i++) if(t[i]%5){
   int k=t[i]%5;
   if(!pivot[i]){
     t[l++]=1;
     for(int j=0;j<l;j++) t[j]=t[j]*inv[k]%5;
     pivot[i]=new V(t); name.push_back(src);pcount++;
     return;
   }
   for(int j=i;j<l;j++) t[j]+=(5-k)*(*pivot[i])[j];
 }
 if(t[N]%5){
   fprintf(stderr,"inconsistent at %s rank %d\n",src.c_str(),pcount);
   printf("1 %s\n",src.c_str());
   for(int j=N+1;j<l;j++)if(t[j]%5)printf("%d %s\n",t[j]%5,name[j-N-1].c_str());
   exit(0);
 }
}
void ten(int pos,int n,int c,vector<array<int,5>> const &v){
 if(!n){t[pos]=c;return;}
 for(int j=0;j<5;j++)if(int x=v[5-n][j])ten(pos*5+1+j,n-1,c*x%5,v);
}
int main(int argc,char**){
 for(int i=0;i<1024;i++){
   vector<array<int,5>> A;
   string w;
   for(int n=i,j=0;j<5;j++,n/=4){
     int r=(n%4==0)?0:n%4+1;
     array<int,5> a{};
     a[r]=1;a[1]=(5-r)%5;A.push_back(a);w+=char('0'+r);
   }
   t.fill(0);ten(0,5,1,A);add("V "+w);
 }
 fprintf(stderr,"V rank %d\n",pcount);
 for(int i=0;i<(argc>1?25:3125);i++){
   int s=0,z=0;
   string w;array<int,5> a{};
   for(int j=0,n=i;j<5;j++,n/=5){a[j]=n%5;w+='0'+a[j];s+=a[j];z+=a[j]*j;}
   t.fill(0);ten(0,5,1,vector<array<int,5>>(5,a));t[N]=s%5?0:z%5;add("P "+w);
 }
 fprintf(stderr,"P rank %d\n",pcount);
 vector<string> h={""};
 for(int m=0;m<3;m++){
   vector<string> r;
   for(string y:h)for(int a=0;a<5;a++)r.push_back(y+char('0'+a));h.swap(r);
   for(auto w:h)for(int d=1;d<=4;d++){
     int poly[781]={1};
     for(int j=0;j<5;j++)for(char a:w){
       int b=(a-'0'+d*j)%5;
       for(int k=155;k>=0;k--)poly[k*5+1+b]=(poly[k*5+1+b]+poly[k])%5;
     }
     for(int c=0;c<5;c++){
       t.fill(0);int p=1,l=5;
       for(int i=1;i<781;i++){
         if(i>=p+l){p+=l;l*=5;}
         t[i+l*(c+1)]+=poly[i];
         t[i*5+1+c]+=5-poly[i];
       }
       for(int i=0;i<781;i++){
         int k=i*5+1+c;
         t[k]=(t[k]+5-t[i]%5)%5;
       }
       add("C "+w+" "+to_string(d)+" "+to_string(c));
     }
   }
   fprintf(stderr,"m %d rank %d\n",m+1,pcount);
 }
}
