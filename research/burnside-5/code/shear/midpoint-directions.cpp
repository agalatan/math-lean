// codex-8e3d · #550. Moment tests for the five literal midpoint positions.
constexpr int n=12;
#include "../../../burnside-star/code/Magnus.hpp"
Mat prefix[6],tails[6][5],full[6],zeroRoots,Q[4];
void add(Row &a,const Row &b,int f){
 for(int i=0;i<nc;i++)a[i]=(a[i]+(f%5+5)*b[i])%5;
}
E midpoint(E x,E y){
 E u=ad(inv(y),x),v=ad(y,x);
 return pw(u*inv(v),2)*u;
}
void prepare(){
 setup(); nc=int(coords.size());
 assert(nc==742 && gen.front().s=="ab");
 for(int k=1;k<=4;k++)for(int j=0;j<5;j++){
   E q;
   for(int i=0;i<5;i++){
     E x=A*pw(B,-i*k);
     q=q*ad(pw(x,-j),comm(x,midpoint(x,B)));
   }
   assert(q.wt()>=7);
   Q[k-1].push_back(logrow(q));
 }
 grid(gen[0].e,1,2,0,zeroRoots);
 for(int i=0;i<6;i++)for(int a=0;a<5;a++){
   Mat raw;
   grid((i==5?B:A*pw(B,i))*pw(gen[0].e,a),1,1,0,raw);
   prefix[i].push_back(raw[0]);
   full[i].push_back(raw[0]);
   for(size_t j=1;j<raw.size();j++){
      add(raw[j],raw[0],-1);
      full[i].push_back(raw[j]);
      tails[i][a].push_back(raw[j]);
   }
 }
}
int pow5(int a,int k){int s=1;while(k-->0)s=s*a%5;return s;}
void moments(){
 Space z;
 for(auto &family:Q)for(auto &r:family)z.add(r);
 for(auto &r:zeroRoots)z.add(r);
 for(auto &line:tails)for(auto &label:line)for(auto &r:label)z.add(r);
 for(int i=0;i<=3;i++)for(int j=0;j<=5-i;j++){
   Space s=z;
   for(int t=0;t<6;t++)for(int a=0;a<5;a++){
     Row r=prefix[t][a];
     r.back()=(t==5?(j==5-i):pow5(t,j))*pow5(a+(t==5?0:t*3),i)%5;
     s.add(r);
   }
   assert(!s.bad);
 }
}

// Work first through degree 11. The samples are for degree 12.
// Keep one triangular basis of each projected family for the scans.
Mat fixedLabel[6][5],line[6];
Mat compressRows(const Mat &rows){
 Basis b;
 b.add(rows);
 Mat out;
 for(int i:b.piv)out.push_back(std::move(b.b[i]));
 return out;
}

bool independentFamilies(Basis &b){
 const int d=b.depth();
 for(auto &family:Q){
   b.add(family);
   int r=b.depth()-d;
   b.pop(d);
   if(r!=5)return false;
 }
 return true;
}

void directions(){
 int count=0;
 for(int mask=0;mask<64;mask++)if(__builtin_popcount(mask)==4){
   Basis b;
   b.add(zeroRoots);
   for(int i=0;i<6;i++)if(mask>>i&1)b.add(line[i]);
   assert(b.depth()==364 && independentFamilies(b));
   // Enlarge by all changes of orientation at fixed position.
   for(int k=1;k<4;k++)for(int j=0;j<5;j++){
     Row r=Q[k][j];add(r,Q[0][j],-1);b.add(r);
   }
   int d=b.depth();
   if(mask&32){
     for(string v:{"11420","01034"}){
       Row r(nc);
       for(int j=0;j<5;j++)add(r,Q[0][j],v[j]-'0');
       assert(!b.independent(r));
     }
   }
   b.add(Q[0]);
   assert(b.depth()-d==((mask&32)?3:5));
   count++;
 }
 assert(count==15);
}

int labels[6],lifted=0;
void lift(int mask){
 // Rebuild using all degree-12 columns, without the smaller bases.
 int old=nc;nc=int(coords.size());
 Basis b;b.add(zeroRoots);
 for(int i=0;i<6;i++)if(mask>>i&1)b.add(tails[i][labels[i]]);
 assert(independentFamilies(b));
 ++lifted;
 nc=old;
}

int leaves=0;
void scan(Basis &b,int mask,int support,bool joint){
 if(!mask){
   ++leaves;
   if(joint){
     if(!independentFamilies(b))lift(support);
   }else{
     for(auto &family:Q)for(int j=0;j<3;j++)assert(b.independent(family[j]));
   }
   return;
 }
 int i=__builtin_ctz(mask),d=b.depth();
 for(int a=0;a<5;a++){
   labels[i]=a;b.add(fixedLabel[i][a]);
   scan(b,mask^(1<<i),support,joint);
   b.pop(d);
 }
}

int main(){
 prepare();moments();
 nc=int(count_if(coords.begin(),coords.end(),[](int j){return len[j]<=11;}));
 assert(nc==407);
 for(int i=0;i<6;i++){
   line[i]=compressRows(full[i]);
   for(int a=0;a<5;a++)fixedLabel[i][a]=compressRows(tails[i][a]);
 }
 directions();
 cout<<"18 moment equations and 15 supports of four directions passed."<<endl;
 for(int omit=0;omit<6;omit++){
   Basis b;b.add(zeroRoots);
   int mask=63^(1<<omit);
   scan(b,mask,mask,true);
 }
 assert(leaves==18750 && lifted==6);
 cout<<"Five single labels: "<<leaves<<" cases, "<<lifted<<" needed degree 12."<<endl;
 leaves=0;
 for(int omit=0;omit<6;omit++)for(int freeLine=0;freeLine<6;freeLine++)if(omit!=freeLine){
   Basis b;b.add(zeroRoots);b.add(line[freeLine]);
   scan(b,63^(1<<omit)^(1<<freeLine),0,false);
 }
 assert(leaves==18750);
 cout<<"Four single labels, one unrestricted line: "<<leaves<<" cases."<<endl;
 leaves=0;
 Basis b;b.add(zeroRoots);
 scan(b,63,0,false);
 assert(leaves==15625);
 cout<<"Six single labels: "<<leaves<<" cases."<<endl;
}
