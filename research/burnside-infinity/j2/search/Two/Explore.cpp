#define main solveOne
#include "../Saturate.cpp"
#undef main
int main(int argc,char**argv){
 cap=atoi(argv[1]);limit=atoi(argv[2]);freeGrowth=1;assert(cap<=76);
 q.reserve(limit+1);q.push_back({});
 string t,u,v;
 words.push_back("aabABABaBBabAbABababABBABaBabAABabbabAbbAB");
 while(cin>>t>>u>>v){
  if(v.size()>cap)continue;
  B a=0,b=0;
  for(int j=v.size()-1;j>=0;--j){a=(a<<1)|(v[j]&1); b=(b<<1)|((v[j]>>5)&1);}
  string r=t+"^5 "+u+"^5";++tries;
  put({a,b,int(v.size())},0,0,0,0,&r);
 }
 cout<<"accepted "<<tries<<" seeds "<<source.size()<<endl;
 for(unsigned i=1;i<q.size()&&!stopped;++i){
  expand(i);
  if(i%2000000==0)cout<<"expanded "<<i<<" queued "<<q.size()-1<<endl;
 }
 for(int n=0;n<=cap;n++)if(costs[n])cout<<n<<" "<<costs[n]<<endl;
 cout<<(stopped?"LIMIT":"DONE")<<" expanded "<<expanded<<" moves "<<moves<<" growth "<<growths<<" ties "<<ties<<" minimum "<<best<<endl;
}
