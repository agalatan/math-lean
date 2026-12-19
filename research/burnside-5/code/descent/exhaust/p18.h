// p18.h
#include<bits/stdc++.h>
using namespace std;
vector<int>T[35][35];
using P=array<unsigned char,35>;
void ins(P &a,int i){
 P old=a;a[i]=(a[i]+1)%5;int j=i+1;
 while(j<=18&&(!a[j]||T[j][i].empty()))j++;
 if(j>18)return;
 fill(a.begin()+j,a.end(),0);
 for(;j<=18;j++)for(int k=0;k<old[j];k++) {ins(a,j);for(int l:T[j][i])if(l<=18)ins(a,l);}
}
P operator*(P a,const P &b){for(int i=1;i<=18;i++)for(int n=0;n<b[i];n++)ins(a,i);return a;}
P iv(P a){a=a*a;return a*a;}
P c(P a,P b){return iv(b*a)*a*b;}
void pr(P a){for(int i=1;i<=18;i++)if(a[i])cerr<<i<<'^'<<int(a[i])<<" ";cerr<<"\n";}
P powp(P a,int n){P t={};for(int i=0;i<n;i++)t=t*a;return t;}
P x{},y{};
void init(){
#include "tab.h"
x[1]=y[2]=1;}
