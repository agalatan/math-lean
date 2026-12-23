
// codex-2f29. Prepend the degree-ten version of StarOrbit.cpp as in Extra.sh.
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
void moreLaws(Space& b,int n,string u=""){
    if(n){for(char c: letters)moreLaws(b,n-1,u+c);return;}
    b.reduce(logarithm(repeat(u)),true);
}
void close(Space& b,size_t old){
    for(size_t j=old;j<b.keys.size();j++){
        auto i=b.keys[j];
        if(i<N/2) for(int a:{0,1})b.reduce(difference(b.piv[i],a),true);
    }
}

string choice(int k){return k==5?"b":"a"+string(k,'b');}
vector<string> lev[7];
void line(Space& b,int k){
    auto s=choice(k);
    size_t old=b.keys.size();
    b.reduce(logarithm(repeat(s)),true);
    for(int i=3;i<=6;i++)for(auto& u:lev[i]){
        b.reduce(logarithm(repeat(s+u)),true);
        for(int j=3;j<=7-i;j++)for(auto&v:lev[j])
            b.reduce(logarithm(repeat(s+u+v)),true);
    }
    close(b,old);
}
int main(){
    Space b;b.close();
    lev[2]={comm("a","b")};
    for(int j=3;j<=6;j++)for(auto& u:lev[j-1])for(auto t:{"a","b"})lev[j].push_back(comm(u,t));
    string u=expand("eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED"),v=expand("abEDBeAcEdadEBCaBabCDBBCBDaccbddBAeBebcdeAc");
    Row x=logarithm(u),y=logarithm(v);
    assert(b.keys.size()==191);
    for(const Row& r : {x,y}){
        auto t=b.reduce(r);
        assert(firstDigit(t)==299);
        for(int i:{0,1})assert(firstDigit(b.reduce(difference(t,i)))==N);
    }
    for(const string& w:{J,string("aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB"),
                         string("aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB")})
        assert(firstDigit(b.reduce(logarithm(w)))==N);
    cout<<"both central, J2 and both E words zero"<<endl;
    auto show=[&](Space& s,bool single) {
        cout<<"rank "<<s.keys.size();
        for(int i=0;i<6;i++){
            Row z=i==5?y:x;
            if(i<5)for(int j=32;j<N;j++)z[j]=(z[j]+i*y[j])%5;
            int k=firstDigit(s.reduce(z));
            if(single) assert(k<N);
            cout<<" "<<k;
        }
        cout<<endl;
    };
    for(int mask=0;mask<64;mask++){
        Space tmp=b;
        for(int i=0;i<6;i++)if(mask&(1<<i))line(tmp,i);
        cout<<mask<<" ";show(tmp,!(mask&(mask-1)));
    }
    size_t old=b.keys.size();
    moreLaws(b,6);close(b,old);
    cout<<"through six ";show(b,false);
    assert(b.keys.size()==197 && firstDigit(b.reduce(x))==N && firstDigit(b.reduce(y))==1239);
}
