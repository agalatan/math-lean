// Beam.cpp
#include <bits/stdc++.h>
using namespace std;
string inv(string s){reverse(s.begin(),s.end());for(char&c:s)c^=32;return s;}
void push(string& s,char c){
 if(!s.empty()&&s.back()==(c^32))s.pop_back();
 else if(s.size()>1&&s.back()==c&&s[s.size()-2]==c)s[s.size()-1]=s[s.size()-2]=c^32;
 else s+=c;
}
string norm(const string& s){
 string w;w.reserve(s.size());
 for(char c:s)push(w,c);
 int k=0;
 while(k+2<w.size() && (w[k]|32)==(w.back()|32)){
    int d=1+(w[k]==w[k+1]); for(int i=0;i<d;i++)push(w,w[k+i]); k+=d;
 }
 return w.substr(k);
}
int lexrot(const string&s){int n=s.size(),i=0,j=1,k=0;while(i<n&&j<n&&k<n){char a=s[(i+k)%n],b=s[(j+k)%n];if(a==b)k++;else{if(a>b){i+=k+1;if(i==j)i++;}else{j+=k+1;if(i==j)j++;}k=0;}}return min(i,j);}
string canon(string w){
 w=norm(w); if(w.empty())return w; int i=lexrot(w);string r=w.substr(i)+w.substr(0,i);w=inv(w); i=lexrot(w);return min(r,w.substr(i)+w.substr(0,i));
}
string sub(string w,string a,string b){string A=inv(a),B=inv(b),r;for(char c:w)r+=(c=='a'?a:c=='A'?A:c=='b'?b:B);return r;}
struct N {string w; int id;};
struct Step {string op;int parent;};
int main(int argc,char**argv){
 int width=atoi(argv[1]),depth=atoi(argv[2]),maxr=atoi(argv[3]),wiggle=atoi(argv[4]);int change=atoi(argv[5]);mt19937 rng(123);
 string a;cin>>a;
 vector<N> cur={{canon(a),0}};vector<Step> path={{"start",-1}};unordered_set<string> seen{cur[0].w};int best=a.size()+1;
 for(int d=0;d<=depth;d++){
 vector<pair<int,N>> nxt;
 for(auto&n:cur){
 string s=n.w,w=s+s;int L=s.size();
 if(L<best){best=L;cout<<d<<" "<<best<<" "<<s<<endl;vector<int> track;for(int u=n.id;u>=0;u=path[u].parent)track.push_back(u);reverse(track.begin(),track.end());for(int u:track)cout<<path[u].op<<" ";cout<<endl;}
 if(!L) return 0;
 auto offer=[&](string z,string op){
    if(z.size()>L+wiggle||z.size()>best+12||seen.count(z))return;
    int score=100*z.size()+rng()%205;
    if(nxt.size()>12*width){nth_element(nxt.begin(),nxt.begin()+width*3,nxt.end(),[](auto&x,auto&y){return x.first<y.first;});nxt.resize(width*3);}
    int id=path.size();path.push_back({op,n.id});nxt.push_back({score,{z,id}});
 };
 for(int i=0;i<L;i++)for(int k=1;k<=maxr && k<=L;k++){
    if((w[i]^32)==w[i+k-1])continue;
    int j=k;while(j<min(5*k,L)&&w[i+j-k]==w[i+j])j++;
    if(5*k-2*j>wiggle)continue;
    string r=w.substr(i,k),u=r+r+r+r+r;
    offer(canon(inv(u.substr(j))+w.substr(i+j,L-j)),"R"+to_string(i)+","+to_string(k)+","+to_string(j));
 }
 if(change)for(auto [x,y]:vector<pair<string,string>>{{"aa","b"},{"a","bb"},{"ab","b"},{"aB","b"},{"a","ba"},{"a","bA"},{"aab","b"},{"aaB","b"},{"a","bba"},{"a","bbA"}})
    offer(canon(sub(s,x,y)),x+"/"+y);
 }
 sort(nxt.begin(),nxt.end(),[](auto&x,auto&y){return x.first<y.first;});cur.clear();
 for(auto& [p,n]:nxt)if(seen.insert(n.w).second){cur.push_back(n);if(cur.size()==width)break;}
 if(cur.empty())break;
 if(path.size()>3000000){vector<Step> copy;map<int,int> lut; for(auto&n:cur){vector<int> ids;int i=n.id;while(i>=0&&!lut.count(i)){ids.push_back(i);i=path[i].parent;}reverse(ids.begin(),ids.end());for(int j:ids){lut[j]=copy.size();copy.push_back({path[j].op,path[j].parent==-1?-1:lut[path[j].parent]});}n.id=lut[n.id];}path.swap(copy);}
 }
 cout<<"seen "<<seen.size()<<" best "<<best<<endl;
}
