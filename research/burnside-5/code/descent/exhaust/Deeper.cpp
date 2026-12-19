// Deeper.cpp
#include "p34.h"
int main(){init();string w;int n;while(cin>>n>>w){
 P v{};for(char c:w)for(int j=0;j<(isupper(c)?4:1);j++)ins(v,tolower(c)=='a'?1:2);
 if(v==P{})cout<<n<<" "<<w<<'\n';
}}
