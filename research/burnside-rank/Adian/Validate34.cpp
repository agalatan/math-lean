// Certify the table as an exponent-five quotient. No maximality input.
#include "HWW.hpp"
namespace Check34 {
V unit[35];
V multiply(V a,const V& b) {
    for(int i=1;i<=34;i++) for(int e=0;e<b[i];e++)append(a,i);
    return a;
}
V action(int i,const V& a) {
    V v{};
    for(int j=i+1;j<=34;j++)for(int e=0;e<a[j];e++){
        append(v,j);
        for(int k:rel[j][i])append(v,k);
    }
    return v;
}
V fifth(const V& a){
    auto b=multiply(a,a);
    return multiply(multiply(b,b),a);
}
void overlaps(){
    int count=0;
    for(int i=1;i<=34;i++)unit[i][i]=1;
    for(int i=34;i>=1;i--)for(int j=i+1;j<=34;j++){
        V img=action(i,unit[j]);
        assert(fifth(img)==V{});
        V v=unit[j];
        for(int t=0;t<5;t++)v=action(i,v);
        assert(v==unit[j]);
        for(int k=j+1;k<=34;k++){
            V left=action(i,unit[k]);
            V right=multiply(img,left);
            for(int t:rel[k][j])right=multiply(right,action(i,unit[t]));
            assert(multiply(left,img)==right);
            ++count;
        }
    }
    assert(count==5984);
    cout<<"34-generator presentation, consistent. "<<count<<" triples."<<endl;
}
// Each row is the conjugation orbit u_i^(h^t), 0 <= t <= 4.
V a[35][5];
void exponent(){
    int count=0;
    for(int n=0;n<3125;n++){
        V h{};
        for(int j=1,k=n;j<=5;j++,k/=5) h[j]=k%5;
        assert(fifth(h)==V{});
        ++count;
        for(int i=6;i<=34;i++) {
            a[i][0]=unit[i];
            for(int t=1;t<=4;t++){
                V v=a[i][t-1];
                for(int j=1;j<=5;j++)
                    for(int e=0;e<h[j];e++)v=action(j,v);
                a[i][t]=v;
            }
        }
        // In the class-two tail these coordinates are polynomials of
        // total degree at most two in the tail exponents.
        for(int i=6;i<=34;i++){
            V v{};
            for(int t=4;t>=0;t--)v=multiply(v,a[i][t]);
            assert(v==V{});
            ++count;
            for(int j=i;j<=34;j++){
                v={};
                for(int t=4;t>=0;t--){
                    v=multiply(v,a[i][t]);
                    v=multiply(v,a[j][t]);
                }
                assert(v==V{});
                ++count;
            }
        }
    }
    assert(count==1453125);
    cout<<"Exponent divides five. "<<count<<" fifth powers."<<endl;
}
}
int main(){
    readTable();
    Check34::overlaps();
    Check34::exponent();
}
