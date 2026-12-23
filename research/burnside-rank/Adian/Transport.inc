
// codex-2f29. Prepend the degree-twelve version of StarOrbit.cpp via Transport.sh. Line closure is delayed.
int firstDigit(const Row& r){
    int i=0;
    while(i<N&&!r[i])i++;
    return i;
}
string expand(const string& code){
    vector<string> p={"ab","aba","abba"},q=p;
    for(int k=0;k<2;k++){
        auto a=p,b=q;
        for(int i=0;i<3;i++){
            p[i]=a[i]+b[(i+1)%3]+a[(i+2)%3];
            q[i]=b[(i+2)%3]+a[(i+1)%3]+b[i];
        }
    }
    vector<string> m={p[1]+inverse(p[0]),p[2]+inverse(p[0]),p[0]+q[0],p[0]+q[1],p[0]+q[2]};
    string w;
    for(char c:code){
        int i=int(string("aAbBcCdDeE").find(c));
        assert(0<=i&&i<10);
        w+=i%2?inverse(m[i/2]):m[i/2];
    }
    return w;
}
void close(Space& b,size_t old){
    for(size_t j=old;j<b.keys.size();j++){
        auto i=b.keys[j];
        if(i<N/2) for(int a:{0,1})b.reduce(difference(b.piv[i],a),true);
    }
}

string choice(int k){return k==5?"b":"a"+string(k,'b');}
vector<string> lev[9];
void line(Space& b,int k){
    auto s=choice(k);
    b.reduce(logarithm(repeat(s)),true);
    for(int i=3;i<=8;i++)for(auto& u:lev[i]){
        b.reduce(logarithm(repeat(s+u)),true);
        for(int j=3;j<=9-i;j++)for(auto&v:lev[j]){
            b.reduce(logarithm(repeat(s+u+v)),true);
            for(int t=3;t<=10-i-j;t++)for(auto&z:lev[t]) b.reduce(logarithm(repeat(s+u+v+z)),true);
        }
    }
}
void canonical(Space &base,Space &full,int n,string u) {
    if(n){for(char c:letters)if(u.empty()||letters.find(u.back())!=(letters.find(c)^1))canonical(base,full,n-1,u+c);return;}
    if(letters.find(u.back())==(letters.find(u.front())^1))return;
    for(string v:{u,inverse(u)})for(int i=0;i<int(v.size());i++)if(v.substr(i)+v.substr(0,i)<u)return;
    auto r=base.reduce(logarithm(repeat(u)));
    assert(firstDigit(full.reduce(r))==N);
    if(firstDigit(r)==N)return;
    cout<<u<<" ";
    for(int j:{299,1107,1171,1203,1229,1239,1243,2387,2477,4709,4819,4917,4973})cout<<int(r[j]);
    cout<<endl;
}
int main(){
    Space b;b.close();
    lev[2]={comm("a","b")};
    for(int j=3;j<=8;j++)for(auto& u:lev[j-1])for(auto t:{"a","b"})lev[j].push_back(comm(u,t));
    string u=expand("eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED"),v=expand("abEDBeAcEdadEBCaBabCDBBCBDaccbddBAeBebcdeAc");
    Row x=logarithm(u),y=logarithm(v);
    size_t zero=b.keys.size();
    for(auto& w:lev[4])b.reduce(logarithm(repeat(lev[2][0]+w)),true);
    close(b,zero);assert(b.keys.size()==703);
    Space a=b;
    vector<Row> fixed[6];
    for(int k=0;k<6;k++){
        Space e=b;line(e,k);
        for(size_t j=b.keys.size();j<e.keys.size();j++){
            auto r=e.piv[e.keys[j]];fixed[k].push_back(r);a.reduce(r,true);
        }
    }
    close(a,b.keys.size());assert(a.keys.size()==716);
    vector<int> all(a.keys.begin()+b.keys.size(),a.keys.end()); sort(all.begin(),all.end());
    assert((all==vector<int>{299,1107,1171,1203,1229,1239,1243,2387,2477,4709,4819,4917,4973}));
    auto print=[&](Row r){
        r=b.reduce(r);assert(firstDigit(r)>=256 && firstDigit(a.reduce(r))==N);
        for(int i:all)cout<<int(r[i]);
        cout<<" ";
    };
    for(int i:all){print(a.piv[i]);print(difference(a.piv[i],0));print(difference(a.piv[i],1));cout<<endl;}
    print(x);print(y);
    print(logarithm(expand("dBcdAAbEBdEcecbEDABcBeaBdEBEaEaDBCCaCbcecEaC")));
    print(logarithm(expand("dEcecdBcdAAbEbbeeBADbeBBDCbdEEBdecAAeebCEcbdAc")));
    cout<<endl;
    for(int k=0;k<6;k++){for(auto& r:fixed[k])print(r);cout<<endl;}
    for(int n:{6,7,8,9})canonical(b,a,n,"");
}
