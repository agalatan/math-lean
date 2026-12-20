// research/burnside-star/code/StarSlopes.cpp
// codex-2127, research only.
// c++ -std=c++17 -O3 StarSlopes.cpp -o stars && ./stars
// All arithmetic is over F_5. See StarSlopes.md for proofs and conventions.
// The main mode checks degree 14. Do not define NDEBUG.
constexpr int n=14;
#include "Magnus.hpp"
int roots=0;
// Evaluate on a downward-closed interpolation grid. Changing one
// exponent by one finite difference costs at least weight(g)-d.
void rootsOf(E x,int start,int d,int cost,Space &s){
 roots++;
 E sq=dotp(x,x);
 s.add(logrow(dotp(dotp(sq,sq),x)));
 for(int i=start;i<(int)gen.size();i++){
  int w=gen[i].s.size()-d;
  if(cost+w>n-5*d)break;
  E y=x;
  for(int k=1;k<=4&&cost+k*w<=n-5*d;k++){
   y=y*gen[i].e;
   rootsOf(y,i+1,d,cost+k*w,s);
  }
 }
}
E delta;
vector<Row> words(){
 E L=ad(A,B),R=ad(inv(A),B),V[5];
 for(int i=0;i<5;i++)V[i]=pw(R,-i)*pw(B,-i)*L*pw(B,i-1)*pw(R,i+1);
 // b_i, c_i, d_i in slots 1,2,3. Uppercase in the note means inverse.
 E u[5][4];
 Group h;
 for(int i=0;i<5;i++)for(int j=1;j<=3;j++){
   E v=ad(pw(V[0],i),V[j]);u[i][j]=v;v.a[0]=(i*(2-j)+5)%5;h.add(v);
 }
 delta=inv(u[4][1])*u[0][3]*inv(u[1][2])*u[3][2]
        *u[0][2]*inv(u[0][3])*u[0][1]*inv(u[4][2]);
 assert(delta.wt()>=6);
 h.close();
 assert(!h.bad);
 Mat parts;
 for(auto &e:h.b)if(e.wt()>=5)parts.push_back(logrow(e));
 cerr<<"U="<<h.b.size()<<" intersection="<<parts.size()<<"\n";
 return parts;
}
int main(){
 setup();
 assert(coords.size()==2533 && gen.front().s=="ab");
 auto parts=words();
 assert(parts.size()==153);
 Space powers[7];
 for(int j=0;j<7;j++){
   roots=0;
   // At degree 14 a root of weight >=3 makes no contribution.
   // In weight two there is only one possible leading bracket up to scaling.
   if(j==6)rootsOf(gen[0].e,1,2,0,powers[6]);
   else rootsOf(j==5?B:A*pw(B,j),0,1,0,powers[j]);
   assert(roots==(j==6?72:1354));
   assert(powers[j].rank==(j==6?72:1220));
   cout<<"type "<<j<<", grid "<<roots<<", rank "<<powers[j].rank<<endl;
 }
 int tested=0;
 for(int mask=0;mask<=63;mask++){
   int lines=0;
   for(int j=0;j<6;j++)lines+=(mask>>j)&1;
   if(lines<4)continue;
   tested++;
   Space s=powers[6];
   for(int i=0;i<6;i++)if((mask>>i)&1)
     for(const auto &row:powers[i].basis)if(!row.empty())s.add(row);
   int r=s.rank;
   assert(r==(lines==4?2487:lines==5?2506:2507));
   Space t=s;
   t.add(logrow(delta));
   assert(t.rank==r+(lines==4));
   // With all directions, test each degree-five Lyndon coordinate
   // of the intersection of U and the span of fifth powers.
   if(mask==63){
     for(int k=0;k<8;k++){
       assert(len[coords[k]]==5);
       Space tagged=s;
       for(auto row:parts){row.back()=row[k];tagged.add(move(row));}
       assert(tagged.bad==(coords[k]==63)); // 63 encodes Y^5
     }
   }
   for(const auto &row:parts)s.add(row);
   assert(s.bad==(lines>=5));
   assert(s.rank==(lines==4?((mask&32)?2505:2514):
                   lines==5?((mask&32)?2514:2515):2515));
   cout<<"mask "<<mask<<", log ranks "<<r<<" "<<s.rank
       <<", character "<<(s.bad?"obstructed":"compatible")<<endl;
 }
 assert(tested==22);
 cout<<"All 22 masks passed. This does not decide the unrestricted group."<<endl;
}
