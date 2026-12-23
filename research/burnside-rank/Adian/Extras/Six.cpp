// codex-2f29. Disjoint balls in the finite image of the marked triple.
#include "HWW.hpp"
#include <utility>
V product(V v,const V& w){
    for(int i=1;i<=34;i++) for(int n=w[i];n;n--)append(v,i);
    return v;
}
V read(const string& s){
    V v{};
    for(char c:s){
        assert(c=='x'||c=='y'||c=='X'||c=='Y');
        for(int n=islower(c)?1:4;n;n--)append(v,tolower(c)=='x'?1:2);
    }
    return v;
}
string rev(string s){
    reverse(s.begin(),s.end());
    for(char& c:s)c=islower(c)?toupper(c):tolower(c);
    return s;
}
V letters[6];
vector<V> tab[6][625];
// Split g=H P T where H uses digits 2..5, P uses 6..10.
// In L*g=(L*H*P)*T, the remaining T starts at 11. Its digits
// simply add because all crossing tails for i >= 11 are empty.
V mulLeft(int k,const V& a){
    assert(!a[1]);
    int h=0,p=0;
    for(int j=2;j<=5;j++)h=h*5+a[j];
    for(int j=6;j<=10;j++)p=p*5+a[j];
    auto& t=tab[k][h];
    if(t.empty()){
        V w=letters[k];
        for(int i=2;i<=5;i++)for(int n=a[i];n;n--)append(w,i);
        t.resize(3125);
        for(int q=0;q<3125;q++){
            V z=w;
            for(int i=6,b=625;i<=10;i++,b/=5)
                for(int n=q/b%5;n;n--)append(z,i);
            t[q]=z;
        }
    }
    V r=t[p];
    for(int i=11;i<=34;i++)r[i]=(r[i]+a[i])%5;
    return r;
}
// No injectivity assumption. Equal group coordinates always produce equal keys.
// A false match could make the negative certificate fail, never pass.
U key(const V& v){
    U a=0;
    for(int i=1;i<=34;i++)a=a*5+v[i];
    a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;
    a^=a>>27;a*=0x94d049bb133111ebULL;
    return (a^(a>>31))|1ULL;
}
constexpr U cap=1ULL<<24;
vector<U> table(cap);
U counts[2],used;
void visit(const V& v,int left,int last,int run,int side){
    ++counts[side];
    U h=key(v),j=(h>>1)&(cap-1);
    while(table[j]&&table[j]!=h)j=(j+1)&(cap-1);
    if(side==0){
        if(!table[j]){table[j]=h;assert(++used<cap);}
    } else assert(!table[j]);
    if(!left)return;
    for(int k=0;k<6;k++){
        if((last^1)==k || (last==k&&run==2))continue;
        V b=mulLeft(k,v);
        if(counts[side]%200003==1)assert(b==product(letters[k],v));
        visit(b,left-1,k,last==k?run+1:1,side);
    }
}
U total(int n){
    U s=1,x=6,y=0;
    for(int i=1;i<=n;i++){s+=x+y;U a=x;x=4*(x+y);y=a;}
    return s;
}
int main(){
    readTable();
    array<string,3> p={"xy","xyx","xyyx"},q=p;
    for(int k=0;k<3;k++){
        auto a=p,b=q;
        for(int i=0;i<3;i++){
            int j=(i+1)%3,l=(i+2)%3;
            p[i]=a[i]+b[j]+a[l];q[i]=b[l]+a[j]+b[i];
        }
    }
    string d[3];
    for(int i=0;i<3;i++)d[i]=p[i]+q[(i+1)%3];
    int k=0;
    for(string s:{d[2]+rev(d[0]),d[0]+rev(d[1]),d[1]}){
        letters[k++]=read(s);letters[k++]=read(rev(s));
        assert(product(letters[k-2],letters[k-1])==V{});
        assert(letters[k-1][1]==0&&letters[k-2][1]==0);
    }
    V six=read("yxyyXy");
    cout<<"six ";
    for(int i=1;i<=34;i++)cout<<int(six[i]);
    cout<<endl;
    visit(V{},10,8,0,0);
    cout<<"radius 10 words "<<counts[0]<<" distinct keys "<<used<<endl;
    visit(six,11,8,0,1);
    assert(counts[0]==total(10)&&counts[1]==total(11));
    cout<<"radius 11 words "<<counts[1]<<" common keys 0\n";
    cout<<"Any signed u,v,w expression for six has length at least 22.\n";
}
