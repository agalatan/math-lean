// research/burnside-factors/Half.cpp
// codex-2127. Reflection, compressed syllables, through cap 16.
#include <algorithm>
#include <array>
#include <cassert>
#include <cctype>
#include <iostream>
#include <string>
#include <vector>
#include <unordered_set>

using namespace std;
using W = string;
using Set = unordered_set<W>;
int x(char a){return (a-1)/4;}
int e(char a){return (a-1)%4+1;}
char c(int i,int p){
    assert(p%5);
    return 4*((i%5+5)%5)+(p%5+5)%5;
}
void add(W& u,char a){
    if(!u.empty() && x(u.back())==x(a)){
        int p=(e(u.back())+e(a))%5;
        u.pop_back();
        if(p) u+=c(x(a),p);
    }else u+=a;
}
W operator*(W u,const W& v){for(char a:v)add(u,a);return u;}
W inv(W w){reverse(w.begin(),w.end());for(char& a:w)a=c(x(a),-e(a));return w;}
W flip(W w){reverse(w.begin(),w.end());return w;}
W parse(W s){
    W w;
    for(char a:s)add(w,c(string("tuvwx").find(tolower(a)),isupper(a)?-1:1));
    return w;
}
W norm(W r,int h){
    W out;
    for(int k=0;k<5;k++)for(char a:r)out+=c(x(a)+k*h,e(a));
    return out;
}
W mid(const W& r){return r*flip(r)*r*flip(r)*r;}
W canon(const W& w){
    if(w.size()<2)return w;
    W best;
    for(W v:{w,flip(w)}){
        int i=x(v[0]), p=1,q=1;
        assert(x(v[1])!=i);
        while(((x(v[1])-i+5)*p)%5!=1)p++;
        while((q*e(v[0]))%5!=1)q++;
        for(char& a:v)a=c((x(a)-i)*p,e(a)*q);
        if(best.empty()||v<best)best=v;
    }
    return best;
}
void control(){
    W w=canon(parse("txwttxxwXttXXWW"));
    assert(w==parse("tuvttuuvUttUUVV"));
    auto insert=[&](int i,W r,int h){
        w=canon(w.substr(0,i)*inv(norm(parse(r),h))*w.substr(i));
    };
    insert(0,"t",1); assert(w==parse("tuVUUttUVXXWW"));
    insert(5,"U",1); assert(w==parse("tuttuuvwXXwwvv"));
    w=canon(inv(mid(parse("tUU")))*w); assert(w==parse("tuVUUTTXXWx"));
    insert(3,"UU",-1); assert(w==parse("tuvwx"));
    insert(0,"t",1); assert(w.empty());
}
Set visit(W seed,int cap){
    Set seen;
    vector<W> todo;
    auto push=[&](W w){
        if(int(w.size())>cap)return;
        assert(w.size()>=10);
        w=canon(w);
        if(seen.insert(w).second)todo.push_back(w);
    };
    push(seed);
    while(!todo.empty()){
        W w=todo.back();todo.pop_back();
        int n=w.size(),gap=cap-n;
        // Arbitrary powers and extraction in the free product.
        W t=w,h;
        while(t.size()>1&&x(t.front())==x(t.back())){
            h+=t.front();
            t=t.substr(1)*t.substr(0,1);
        }
        assert(t.size()>=2&&h*t*inv(h)==w);
        for(int k=1;k<=int(t.size());k++)if(k%5&&t.size()%k==0){
            W root=t.substr(0,t.size()/k),v;
            for(int j=0;j<k;j++)v+=root;
            if(v!=t)continue;
            v.clear();
            for(int j=1;int(v.size())<cap;j++){
                v+=root;
                if(j%5)push(h*v*inv(h));
            }
        }
        // A disjoint insertion or a split with no matching syllable.
        if(gap>=5){
            for(int i=0;i<=n;i++)for(char u=1;u<=20;u++)for(int d=1;d<=4;d++){
                W z=norm(W(1,u),d),p=w.substr(0,i),q=w.substr(i);
                push(p*z*q);
                if(i<n)for(int f=1;f<=4;f++){
                    W a(1,c(x(w[i]),f));
                    push(p*a*z*inv(a)*q);
                }
                if(gap==6)for(int f=1;f<=4;f++){
                    W a(1,c(x(u),f));
                    push(p*a*z*inv(a)*q);
                }
            }
        }
        // Overlap of a cyclic norm with n syllables of the input.
        for(int i=0;i<n;i++)for(int s=1;5*s<=n+cap;s++){
            int need=max(1,(5*s-gap+1)/2);
            if(i+need>n)continue;
            assert(need>=s);
            int step=need>s ? x(w[i+s])-x(w[i]) : 0;
            for(int d=step;d<=(need>s?step:4);d++){
                if((x(w[i])+d+5)%5==x(w[i+s-1]))continue;
                int first=need>s+1?e(w[i+s]):1;
                for(int f=first;f<=(need>s+1?first:4);f++){
                    W r=w.substr(i,s);
                    r[0]=c(x(w[i]),f);
                    auto tryr=[&](){
                        for(int j=s;j<need;j++){
                            char a=c(x(r[j%s])+d*(j/s),e(r[j%s]));
                            if(x(w[i+j])!=x(a)||(j<need-1&&w[i+j]!=a))return;
                        }
                        W p=w.substr(0,i);
                        if(e(w[i])!=f)add(p,c(x(w[i]),e(w[i])-f));
                        push(p*inv(norm(r,d))*W(1,r[0])*w.substr(i+1));
                        if(need==1)push(w.substr(0,i)*inv(norm(r,d))*w.substr(i));
                    };
                    if(need==s&&s>1){
                        assert(s==2);
                        for(int b=1;b<=4;b++){r[1]=c(x(w[i+1]),b);tryr();}
                    }else tryr();
                }
            }
        }
        // Single fixed multipliers on either end.
        for(W p:{w,flip(w)}){
            for(int s=2;5*s-4<=n+cap;s++){
                int need=(5*s-4-gap+1)/2;
                auto test=[&](const W& r){
                    W y=inv(mid(r))*p;
                    push(p==w ? y : flip(y));
                };
                if(s==2){
                    for(char u=1;u<=20;u++)if(!need||x(u)==x(p[0]))
                        for(char v=1;v<=20;v++)if(x(u)!=x(v))test(W(1,u)+v);
                }else{
                    assert(need>=s);
                    W r=p.substr(0,s);
                    if(need==s)for(int b=1;b<=4;b++){r.back()=c(x(p[s-1]),b);test(r);}
                    else{r.back()=c(x(p[s-1]),3*e(p[s-1]));test(r);}
                }
            }
        }
    }
    return seen;
}
int main(){
    control();
    for(int cap=10;cap<=16;cap++){
        auto a=visit(parse("TTxxWtXWXXtxww"),cap),b=visit(parse("tXXWttxWxxttXww"),cap);
        for(const auto& w:a)assert(!b.count(w));
        cout<<cap<<" "<<a.size()<<" "<<b.size()<<" disjoint"<<endl;
    }
}
