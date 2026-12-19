// codex-8e3d, #147. Cyclic search on step-five norms, TWOCOPY.md.
#ifdef NDEBUG
#error Assertions required
#endif
#include <cassert>
#include <algorithm>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
// Row letters 0,2,...,8, inverses 1,3,...,9.
string reduce(const string& s){
    string w;
    for(char c:s){
        if(!w.empty()&&(w.back()^1)==c)w.pop_back();
        else w+=c;
    }
    int i=0,n=w.size();
    while(2*i+1<n&&(w[i]^1)==w[n-1-i])i++;
    return w.substr(i,n-2*i);
}
// Read a string on m,n, replacing each by a word on a,t, where t is
// the shift. Moving t to the right translates the indices by -1.
string row(const string& W,string m,string n){
    string out;
    int k=0;
    for(char c:W){
        string v=(c=='a'||c=='A')?m:n;
        if(c=='A'||c=='B'){
            reverse(v.begin(),v.end());
            for(char& x:v)x^=32;
        }
        for(char x:v){
            if(x=='t')k=(k+4)%5;
            else if(x=='T')k=(k+1)%5;
            else {assert(x=='a'||x=='A');out+=char(2*k+(x=='A'));}
        }
    }
    assert(k==0);
    return reduce(out);
}
// For budget -1, return after the first strictly shortening move.
template<class F> void moves(const string& s,int budget,F add){
    int l=s.size();
    string w=s+s;
    for(int i=0;i<l;i++)for(int j=1;5*j<=2*l+budget;j++){
        // With at most two letters to spend, the overlap must
        // contain j+1 letters. They force the root and step.
        int d=(w[i+j]-w[i]+10)%10;
        if(d%2)continue;
        int h=j+1;
        while(h<min(5*j,l)&&(w[i+h]-w[i+h-j]+10)%10==d)h++;
        if(5*j-2*h>budget)continue;
        string right;
        for(int k=5*j-1;k>=h;k--)right+=char(((w[i+k%j]+d*(k/j))%10)^1);
        add(reduce(right+w.substr(i+h,l-h)),max(0,5*j-2*h));
        if(budget<0)return;
    }
}
// Only the last marking uses this initial descent.
string descent(string s){
    for(;;){
        string next=s;
        moves(s,-1,[&](string w,int){next=w;});
        if(next==s)return s;
        s=next;
    }
}
void test(const string& s,int target,const vector<size_t>& expected){
    constexpr int budget=2;
    vector<unordered_set<string>> seen(budget+1);
    vector<vector<string>> q(budget+1);
    auto add=[&](string w,int cost){
        assert(!w.empty());
        // Cyclic shift is free. Do not identify inverses or translations.
        string u=w+w;
        int n=w.size(),a=0;
        for(int i=1;i<n;i++)if(u.compare(i,n,u,a,n)<0)a=i;
        w=u.substr(a,n);
        if(seen[cost].insert(w).second)q[cost].push_back(w);
        assert(q[cost].size()<300000);
    };
    add(s,0);
    int best=s.size();
    for(int cost=0;cost<=budget;cost++){
        for(size_t p=0;p<q[cost].size();p++){
            auto w=q[cost][p];
            int l=w.size();
            best=min(best,l);
            moves(w,budget-cost,[&](string v,int price){add(v,cost+price);});
        }
        assert(q[cost].size()==expected[cost]);
        cout<<" "<<q[cost].size()<<"/"<<best<<flush;
    }
    assert(best==target);
    cout<<endl;
}
int main(){
    // Read the same input as TwoPath, skipping the collection table.
    int nrows;cin>>nrows;assert(cin&&nrows==151);
    string line;
    for(int i=0;i<=nrows;i++)getline(cin,line);
    string W;cin>>W;assert(W.size()==124&&W.find_first_not_of("aAbB")==string::npos);
    for(const auto& [m,n]:vector<pair<string,string>>{
        {"a","t"},{"t","a"},{"at","t"},{"att","t"},{"aT","t"},{"aTT","t"},
        {"Att","a"},{"aa","aaaat"}}){
        string s=row(W,m,n);
        if(m=="aa")s=descent(s);
        cout<<m<<","<<n<<" "<<s.size()<<flush;
        if(m=="t")test(s,54,{4,76,764});
        else if(m=="Att")test(s,71,{288,12528,268704});
        else if(m=="aa")test(s,70,{1,42,884});
        else test(s,67,{2,88,1945});
    }
}
