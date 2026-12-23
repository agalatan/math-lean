
// codex-2f29. Prepend the degree-twelve version of StarOrbit.cpp as in Extra.sh.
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
    size_t old=b.keys.size();
    b.reduce(logarithm(repeat(s)),true);
    for(int i=3;i<=8;i++)for(auto& u:lev[i]){
        b.reduce(logarithm(repeat(s+u)),true);
        for(int j=3;j<=9-i;j++)for(auto&v:lev[j]){
            b.reduce(logarithm(repeat(s+u+v)),true);
            for(int t=3;t<=10-i-j;t++)for(auto&z:lev[t]) b.reduce(logarithm(repeat(s+u+v+z)),true);
        }
    }
    close(b,old);
}
int main(){
    Space b;b.close();
    lev[2]={comm("a","b")};
    for(int j=3;j<=8;j++)for(auto& u:lev[j-1])for(auto t:{"a","b"})lev[j].push_back(comm(u,t));
    string u=expand("eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED"),v=expand("abEDBeAcEdadEBCaBabCDBBCBDaccbddBAeBebcdeAc");
    Row x=logarithm(u),y=logarithm(v);
    size_t zero=b.keys.size();
    for(auto& u:lev[4])b.reduce(logarithm(repeat(lev[2][0]+u)),true);
    close(b,zero);
    vector<Row> more[6];
    for(int i=0;i<6;i++) {
        Space tmp=b;line(tmp,i);
        for(size_t j=b.keys.size();j<tmp.keys.size();j++)
            more[i].push_back(tmp.piv[tmp.keys[j]]);
        cout<<i<<" extra "<<more[i].size()<<endl;
    }
    auto show=[&](Space& s) {
        cout<<"rank "<<s.keys.size();
        for(int i=0;i<6;i++){
            Row z=i==5?y:x;
            if(i<5)for(int j=32;j<N;j++)z[j]=(z[j]+i*y[j])%5;
            int k=firstDigit(s.reduce(z));
            cout<<" "<<k;
        }
        cout<<endl;
    };
    for(int mask=0;mask<64;mask++){
        Space tmp=b;
        for(int i=0;i<6;i++)if(mask&(1<<i))for(auto& r:more[i])tmp.reduce(r,true);
        cout<<mask<<" ";show(tmp);
    }
}
