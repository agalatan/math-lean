// solvable54/extreme.cpp
// Exact obstruction for the case of h=2k syllables.
#include <iostream>
#include <cstdint>
#include <cstdlib>
#include <cassert>
using namespace std;
int k, nd, a[44];
long long done, ok2, ok3;
bool test(int t) {
  __int128 A=1,B=0,C=0,D=1,z=1;
  for(int i=0;i<k;i++) {
    int u=t*a[i]; z*=u;
    if(i%2==0) {B+=u*A; D+=u*C;}
    else {A+=u*B; C+=u*D;}
  }
  return ((k%2==0)?A-D:B+C)==z;
}
void rec(int i,int rem,int err,int sum){
  if(rem<0 || rem>k-i || err>k%2) return;
  if(i==k){
    int s=k%2?1:-1;
    if(k%2 && sum!=0) return;
    if(abs(a[k-1])==2 && (a[k-2]>0)==(s*a[0]>0)) ++err;
    if(abs(a[0])==2 && (a[1]>0)==(s*a[k-1]>0)) ++err;
    if(err>k%2) return;
    ++done;
    if(!test(2)) return;
    ++ok2;
    if(!test(3)) return;
    ++ok3;
    if(ok3<=2){ for(int j=0;j<k;j++) cerr<<a[j]<<" ";cerr<<"\n";}
    return;
  }
  for(int n:{1,-1,2,-2}){
    if(i==0 && n!=2)continue;
    int bad=i>=2 && abs(a[i-1])==2 && (n>0)==(a[i-2]>0);
    a[i]=n;
    rec(i+1,rem-(abs(n)==2),err+bad,sum+n);
  }
}
int main(int argc,char**argv){
 if(argc!=2||atoi(argv[1])<4||atoi(argv[1])>20)return 2;
 for(k=4;k<=atoi(argv[1]);k++){
   nd=(k-1)/2;done=ok2=ok3=0;
   rec(0,nd,0,0);
   cout<<k<<" "<<done<<" "<<ok2<<" "<<ok3<<endl;
 }
}
