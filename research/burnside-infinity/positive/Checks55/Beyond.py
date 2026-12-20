# codex-2f29. Generate the single-length run at n=60.
from pathlib import Path
src=Path('Through55.cpp').read_text()
src=src.replace('void search(int len', '''Q negTable[2][4][3125];
void setupNeg(){
 for(int g:{1,2})for(int b=0;b<4;b++){
   int a=blocks[b][0],z=blocks[b][1],maxKey=1;
   for(int i=a;i<=z;i++)maxKey*=5;
   for(int k=0;k<maxKey;k++){
     Q t{};int j=k;
     for(int i=z;i>=a;i--){t.d[i]=j%5;j/=5;}
     for(int m=0;m<4;m++)t=step(t,g);
     if(b)t.d[g]=(t.d[g]+1)%5;
     negTable[g-1][b][k]=t;
   }
 }
}
Q back(Q v,int g){
 auto& t=negTable[g-1];
 const Q& a=t[0][pack(v,2,5)];
 const Q& b=t[1][pack(v,6,10)];
 const Q& c=t[2][pack(v,11,14)];
 const Q& d=t[3][pack(v,15,18)];
 v.d[1]=(v.d[1]+a.d[1])%5;
 for(int k=2;k<=5;k++)v.d[k]=a.d[k];
 for(int k=6;k<=18;k++)v.d[k]=(a.d[k]+b.d[k]+c.d[k]+d.d[k])%5;
 return v;
}
void search(int len''')
src=src.replace('sort(tab.begin(),tab.end());','''sort(tab.begin(),tab.end());
 cerr<<"heads="<<tab.size()<<endl;
 vector<uint32_t> start((1<<22)+1);
 size_t ix=0;
 for(unsigned i=0;i<start.size();i++){
    while(ix<tab.size() && (tab[ix].first>>42)<i)++ix;
    start[i]=ix;
 }
 assert(ix==tab.size());''')
src=src.replace('auto it=lower_bound(tab.begin(),tab.end(),make_pair(key,Id(0)));','''auto it=tab.begin()+start[key>>42];
   while(it!=tab.end()&&it->first<key)++it;''')
src=src.replace('Q p=t;for(int m=0;m<4;m++)p=step(p,g);','Q p=back(t,g);')
src=src.replace('for(int n=55;n>0;n-=5)search(n);','setupNeg();search(60);')
print(src)
