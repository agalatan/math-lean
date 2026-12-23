// Append this file to Law/Basis.cpp truncated immediately before void scan.
#include <fstream>
#include <sstream>
#include <set>
#include <map>
vector<string> laws,candidates;
void get(const string& dir){
 int i,j,t;
 while(cin>>j>>i>>t){
   assert(0<i&&i<j&&j<=34&&t>0&&rule[j][i].empty());
   for(int k=0;k<t;k++){int q;cin>>q;assert(q>j&&q<=34);rule[j][i].push_back(q);}
 }
 ifstream f(dir+"/Basis.check");
 string l;
 while(getline(f,l))if(l.substr(0,6)=="basis "){string s,v;int a;istringstream(l)>>s>>a>>v;laws.push_back(v);}
 assert(laws.size()==33);
 ifstream g(dir+"/Short.check");
 getline(g,l);getline(g,l);istringstream ss(l);ss>>l;while(ss>>l)candidates.push_back(l);
 assert(candidates.size()==156);
}
Word turns(const string& s){
 Word w;
 for(int k=0;k<(int)s.size();k++)for(int j=0;j<s[k]-'0';j++)w.push_back(1+(k&1));
 return w;
}
struct Record{vector<vector<string>> phases;int size;};
Record axes(Word w){
 vector<Word> pieces;
 for(int i:w){
    if(pieces.empty()||abs(pieces.back()[0])!=abs(i))pieces.push_back(Word{});
    pieces.back().push_back(i);
 }
 int l=pieces.size(); assert(l%2==0);
 Record rec; rec.size=l;
 for(int i=0;i<l;i++){
    Col c(Word{});
    vector<string> path;
    for(int j=0;j<5*l;j++){
       path.push_back(c.str());
       for(int x:pieces[(i+j)%l])c.push(x);
    }
    assert(c.e==V{}); assert(set<string>(path.begin(),path.end()).size()==path.size());
    rec.phases.push_back(path);
 }
 return rec;
}
void signs(const Record& t,const Record& l,bool same=false){
 int M[6][64]={};
 for(int h=0;h<t.size;h++)for(int k=0;k<l.size;k++){
   auto&a=t.phases[h];auto&z=l.phases[k];
   int s=0; vector<pair<int,int>> points;
   for(int i=0;i<5*t.size;i++)for(int j=0;j<5*l.size;j++)if(a[i]==z[j]){
       s++;points.emplace_back((i+h)%t.size,((i+h+j+k)%2)?1:4);
   }
   if(s==5*t.size){
     assert(t.size==l.size && same);
     for(const auto &[idx,c]:points){(void)idx; assert(c==4);}
     continue;
   }
   for(int b=1;b<=4;b++){
      for(int u=1;u<(1<<t.size);u++){
         int w=0;
         for(auto [i,c]:points)if((u>>i)&1)w+=1+(c==b);
         M[b][u]=max(M[b][u],w);
      }
   }
 }
 for(int b=1;b<=4;b++)for(int u=1;u<(1<<t.size);u++)cout<<" "<<M[b][u];
 cout<<endl;
}
void coeff(string s, Word w){
 Col c(pow(w,5));
 assert(c.e==V{});
 Row v=c.r;
 for(int k=0;k<m;k++)v[k]=mod(v[k]);
 for(int k=0;k<m;k++)if(basis[k][k] && v[k]){
    int c=v[k];
    for(int j=k;j<m;j++)v[j]=mod(v[j]-c*basis[k][j]);
 }
 cout<<s<<" ";
 for(int k=0;k<m;k++)if(!basis[k][k])cout<<v[k];
 cout<<"\n";
}
int main(int argc,char**argv){
 assert(argc==2);get(argv[1]);
 pc();assert(checked==7140 && rank0==562);
 assert(add(Col(Word(5,1)).r)&&add(Col(Word(5,2)).r)&&rank0==564);
 for(int i=2;i<33;i++)coeff(laws[i],letters(laws[i]));
 for(const auto& label:candidates)coeff(label,turns(label));
 // HWW projection to first 18 generators.
 for(int j=1;j<=n;j++)for(int i=1;i<=j;i++){auto& w=rule[j][i];w.erase(remove_if(w.begin(),w.end(),[](int j){return j>18;}),w.end());}
 vector<Record> lawsdata;
 for(int i=2;i<33;i++)lawsdata.push_back(axes(letters(laws[i])));
 for(auto &t:lawsdata){
   for(auto &l:lawsdata)signs(t,l,&t==&l);
 }
 for(auto label:candidates){
    auto t=axes(turns(label));
    for(auto &l:lawsdata)signs(t,l);
    for(auto &l:lawsdata)signs(l,t);
 }

 // Project further to the first twelve generators for the simultaneous bound.
 for(int j=1;j<=n;j++)for(int i=1;i<=j;i++){
   auto& w=rule[j][i];w.erase(remove_if(w.begin(),w.end(),[](int j){return j>12;}),w.end());
 }
 map<string,int> count,weight,owner; int target=0;
 map<string,Col> labels;
 for(const auto& label:candidates){
    Word root=turns(label);Col x(Word{});
    int pos=0;
    for(int i=0;i<5;i++){
       for(size_t j=0;j<root.size();j++){
          if(!j || root[j]!=root[j-1]){
             string v=x.str();count[v]++;owner[v]=target;labels.emplace(v,x);
             if(pos>=4&&pos<=16){
                weight[v]=(pos>=6&&pos<=14)?2:1;
                labels.emplace(v,x);
             }
             ++pos;
          }
          x.push(root[j]);
       }
    }
    assert(x.e==V{} && pos==20);target++;
 }
 assert(weight.size()==156*13);
 for(const auto& it:weight)assert(count[it.first]==1);
 vector<int> priv(156,0);
 map<pair<int,int>,int> bonus;
 for(auto& it:count)if(it.second==1)priv[owner.at(it.first)]++;
 cout<<"weights";
 for(int k=0;k<31;k++){
   Word w=letters(laws[k+2]);vector<Word> pieces;
   for(int i:w){
      if(pieces.empty()||abs(pieces.back()[0])!=abs(i))pieces.push_back(Word{});
      pieces.back().push_back(i);
   }
   int l=pieces.size(),maximum=0;
   for(const auto& it:labels)if(count.at(it.first)==1){
      for(int i=0;i<l;i++){
         int sum=0; map<int,int> hits;bool first=true;
         Col c=it.second;
         for(int j=0;j<5*l;j++){
             string r=c.str();
             auto h=count.find(r);
             if(h!=count.end() && h->second==1){
                hits[owner.at(r)]++;if(r<it.first)first=false;
             }
             auto f=weight.find(r);
             if(f!=weight.end())sum+=f->second;
             for(int x:pieces[(i+j)%l])c.push(x);
         }
         assert(c.str()==it.first);
         maximum=max(maximum,sum);
         if(first)for(auto [a,p]:hits){
            assert(p<=4);
            for(auto [b,q]:hits)if(a<b && p+q>4)bonus[{a,b}]+=p+q-4;
         }
      }
   }
   assert(maximum<=8);
   cout<<" "<<maximum<<flush;
 }
 cout<<endl;
 cout<<"private"; for(int z:priv)cout<<" "<<z;cout<<endl;
 for(const auto &[ab,u]:bonus)cout<<ab.first<<" "<<ab.second<<" "<<u<<"\n";
}
