// research/burnside-star/rank/Directions.cpp
// codex-2127 · research only, task #195. See Directions.md.
constexpr int n=10;
#include "../code/Magnus.hpp"

int c2(int i){return i*(i-1)/2;}
int c3(int i){return i*(i-1)*(i-2)/6;}

// Collect the 15 literal generators paired with one of the two characters.
Mat marked(int which){
  E L=ad(A,B),C=ad(inv(A),B),v[5];
  for(int i=0;i<5;i++)v[i]=pw(C,-i)*pw(B,-i)*L*pw(B,i-1)*pw(C,i+1);
  Group h;
  for(int j=0;j<5;j++)for(int i=1;i<=3;i++){
    E g=ad(pw(v[0],j),v[i]*inv(v[0]));
    g.a[0]=which==1?(i*c3(j)-j*c3(i)+10)%5:c2(i)*c2(j)%5;
    h.add(g);
  }
  h.close();
  assert(!h.bad && h.b.size()==29);
  Mat m;
  for(const E &g:h.b)if(g.wt()>=5)m.push_back(logrow(g));
  assert(m.size()==27);
  return m;
}

// The last two columns are the formal values theta_1 and theta_2.
Mat graph,zeroRoots,full[6],tails[6][5];
Row prefix[6][5],unit[2];
void prepare(){
  setup();
  assert(coords.size()==221 && gen.front().s=="ab");
  nc=coords.size()+2;
  for(int i=0;i<2;i++){unit[i]=Row(nc);unit[i][nc-2+i]=1;}
  graph=marked(1);
  auto second=marked(2);
  for(size_t i=0;i<graph.size();i++){
    auto &r=graph[i];
    assert(equal(r.begin(),r.end()-1,second[i].begin()));
    r.push_back(second[i].back());
  }
  grid(gen[0].e,1,2,0,zeroRoots);
  assert(zeroRoots.size()==1);
  zeroRoots.front().push_back(0);
  for(int t=0;t<=5;t++)for(int a=0;a<5;a++){
    Mat raw;
    grid((t==5?B:A*pw(B,t))*pw(gen[0].e,a),1,1,0,raw);
    assert(raw.size()==32);
    for(auto &r:raw)r.push_back(0);
    prefix[t][a]=raw.front();
    full[t].push_back(raw.front());
    for(size_t i=1;i<raw.size();i++){
      for(int k=0;k<nc;k++)raw[i][k]=(raw[i][k]+4*raw[0][k])%5;
      tails[t][a].push_back(raw[i]);
      full[t].push_back(move(raw[i]));
    }
  }
  // Triangularize each direction once, preserving its untagged span.
  for(auto &family:full){
    Basis b;b.add(family);
    family.clear();
    for(int p:b.piv)family.push_back(move(b.b[p]));
  }
}

void directions(){
  int count=0;
  for(unsigned mask=0;mask<64;mask++){
    int size=__builtin_popcount(mask);
    if(size<3)continue;
    Basis b;b.add(zeroRoots);
    for(int t=0;t<6;t++)if(mask>>t&1)b.add(full[t]);
    assert(b.depth()==(size==3?154:size==4?184:size==5?197:198));
    b.add(graph);
    // The full kernel on the last two columns is tested by elimination.
    int dim=0;
    for(int j=0;j<2;j++)dim+=!b.b[nc-2+j].empty();
    int expected=size>=5?2:(size==4 && (mask&32)?1:0);
    assert(dim==expected);
    if(dim==1)assert(!b.independent(unit[0]));
    count++;
  }
  assert(count==42);
  cout<<"Verified both characters on 42 direction sets of sizes 3 to 6.\n";
}

int pow5(int a,int k){int s=1;while(k-->0)s=s*a%5;return s;}
void moments(){
  // Discard both characters. Append the proposed value instead.
  Space common;
  auto impose=[&](Row v){v.resize(nc-2);v.push_back(0);common.add(move(v));};
  for(auto &r:graph)impose(r);
  for(auto &r:zeroRoots)impose(r);
  for(auto &l:tails)for(auto &t:l)for(auto &r:t)impose(r);
  for(int r=0;r<=3;r++)for(int j=0;j<=4-r;j++){
    Space s=common;
    for(int t=0;t<6;t++)for(int a=0;a<5;a++){
      Row p=prefix[t][a];p.pop_back();
      p.back()=t==5?0:pow5(t,j)*pow5(a,r)%5;
      s.add(move(p));
    }
    assert(!s.bad);
  }
  cout<<"Verified all 14 moment equations.\n";
}

// All roots on each listed slope have one label and zero total scalar.
int mono(Basis &b,const vector<int>&lines,size_t k=0){
  if(k==lines.size()){
    assert(b.independent(unit[1]));
    return 1;
  }
  int d=b.depth(),count=0;
  for(int a=0;a<5;a++){
    b.add(tails[lines[k]][a]);count+=mono(b,lines,k+1);b.pop(d);
  }
  return count;
}
void counts(){
  Basis b;b.add(zeroRoots);b.add(graph);
  b.add(unit[0]); // discard theta_1, test theta_2 alone
  int base=b.depth();
  int four=0;
  for(int omit=0;omit<5;omit++)for(int pass=0;pass<5;pass++)if(pass!=omit){
    b.add(full[5]);b.add(full[pass]);
    vector<int> lines;
    for(int t=0;t<5;t++)if(t!=omit && t!=pass)lines.push_back(t);
    four+=mono(b,lines);b.pop(base);
  }
  assert(four==2500);
  b.add(full[5]);
  int five=mono(b,{0,1,2,3,4});
  assert(five==3125);
  b.pop(base);
  // All five finite slopes, vertical absent, nonzero first moment.
  // Allow the common scalar multiplier of the prefix sum to be arbitrary.
  int pairs=0;
  for(int c=0;c<5;c++)for(int e=0;e<5;e++)for(int h=1;h<=2;h++){
    Row diff(nc);
    for(int t=0;t<5;t++){
      int p=3*(c+e*t+h)%5,q=3*(c+e*t+5-h)%5;
      b.add(tails[t][p]);b.add(tails[t][q]);
      for(int j=0;j<nc;j++)diff[j]=(diff[j]+prefix[t][p][j]+4*prefix[t][q][j])%5;
    }
    b.add(diff);assert(b.independent(unit[1]));pairs++;
    b.pop(base);
  }
  assert(pairs==50);
  cout<<"Excluded 2500 and 3125 single-label configurations and 50 paired configurations.\n";
}
int main(){
  prepare();directions();moments();counts();
}
