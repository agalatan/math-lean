// codex-8e3d, #173. Generate fifth products modulo degree CAP+1.
#include "series.hpp"

vector<int> pid(M,-1);
vector<int> count_at(D+1), goal(D+1);
void reduce(Unit u, string seed, bool target=false) {
    string proof;
    bool linear=false;
    for (int i:keys) {
        if (!linear && weight[i] > D/2) {
            need(u.start()>=(1 << (D/2+1)));
            linear=true;
        }
        Z c=u.a[i];
        if (!c) continue;
        if (c%5) {
            int id=pid[i];
            if (id<0) {
                if (target) cerr<<"unresolved "<<seed<<" at "<<lyndon[i]<<endl;
                need(!target);
                need(u.start()==i);
                // Keep integral coefficients small without changing the
                // leading mod-five pivot. Each adjustment is itself a fifth.
                if (weight[i] > D/2) for (int j:keys) if (j>=i) {
                    Z a=u.a[j], k=a/5;
                    if (a%5>2) ++k;
                    if (a%5< -2) --k;
                    if (k) {
                        fifths[slot[j]].remove(u,k,linear);
                        proof+=" "+lyndon[j]+":"+decimal(k);
                    }
                }
                pid[i]=int(pivots.size());
                pivot_key.push_back(i);
                pivots.emplace_back(std::move(u));
                ++count_at[weight[i]];
                cout<<"P"<<pid[i]<<" "<<seed<<" "<<proof<<'\n';
                return;
            }
            const Basis& p=pivots[id];
            int k=-2;
            while (k<=2 && (c%5 - k*(p.value.a[i]%5))%5!=0) ++k;
            need(k<=2);
            p.remove(u,k,linear);
            proof+=" P"+to_string(id)+":"+to_string(k);
        }
        Z amount=u.a[i]/5;
        if (amount) {
            fifths[slot[i]].remove(u,amount,linear);
            proof+=" "+lyndon[i]+":"+decimal(amount);
        }
        need(!u.a[i]);
    }
    need(u.start()==M);
    if (target) cout<<seed<<" "<<proof<<'\n';
}
bool complete() {
    for (int i=1;i<=D;++i) if(count_at[i]!=goal[i]) return false;
    return true;
}
void progress(int r) {
    cerr<<"length "<<r<<" basis";
    for (int i=1; i<=D; ++i) cerr<<" "<<count_at[i]<<"/"<<goal[i];
    cerr<<endl;
}
void make_pivots() {
    // Commuting a product of fifths with a letter gives two such products.
    // Close under those brackets and supply fresh fifths only when necessary.
    size_t cursor=0;
    const array<Unit,4> gen{letter(2),letter(3),inverse(letter(2)),inverse(letter(3))};
    const string abc="auAU";
    auto closure=[&]() {
        while (cursor<pivots.size()) {
            int k=int(cursor++);
            if (weight[pivot_key[k]]>=D) continue;
            for (int j=0;j<2;++j) {
                auto p=bracket(pivots[k].value,gen[j]);
                reduce(std::move(p),"B"+to_string(k)+abc[j]);
            }
        }
    };
    for (int n=2; n<=9 && !complete(); ++n) {
        auto visit=[&](auto& self,string w,const Unit& x)->void {
            if (complete()) return;
            if (int(w.size())==n) {
                if (w.back()=='A') return;
                reduce(power(x,5),"F"+w);
                closure();
                return;
            }
            for (int j=0;j<4;++j) {
                if (!w.empty() && w.back()==abc[j^2]) continue;
                if (w.size()>1 && w.back()==abc[j] && w[w.size()-2]==abc[j]) continue;
                self(self,w+abc[j],product(x,gen[j]));
            }
        };
        // Sample cyclically reduced roots starting with a positive a.
        visit(visit,"a",gen[0]);
        progress(n);
    }
    need(complete());
}
int main() {
    hall();
    for (int i:keys) ++goal[weight[i]];
    vector<Unit> g;
    g.reserve(35);
    g.emplace_back(); g.push_back(letter(2)); g.push_back(letter(3));
    for (int j=3;j<=34;++j) g.emplace_back();
    vector<int> depth(35);
    depth[1]=depth[2]=1;
    goal[1]-=2;
    vector<vector<int>> tails;
    vector<pair<int,int>> labels;
    for (int j=2;j<=34;++j) for (int i=1;i<j;++i) {
        int a,b,n;
        need(bool(cin>>a>>b>>n) && a==j && b==i && n>=0);
        vector<int> t(n);
        for (auto& v:t) need(bool(cin>>v) && v>j && v<=34);
        if (n==1) {
            int v=t[0];
            need(depth[v]==0 && depth[j] && depth[i]);
            depth[v]=depth[j]+depth[i];
            if (depth[v]<=D) --goal[depth[v]];
            g[v]=bracket(g[j],g[i]);
        } else {
            tails.push_back(t);
            labels.emplace_back(j,i);
        }
    }
    need(tails.size()==529);
    make_pivots();
    for (size_t r=0;r<labels.size();++r) {
        auto [j,i]=labels[r];
        Unit rhs;
        for (int v:tails[r]) rhs=product(rhs,g[v]);
        reduce(product(bracket(g[j],g[i]),inverse(rhs)),
               "T"+to_string(j)+","+to_string(i),true);
    }
    // Extra left-normed prefix identities for the higher-weight rows.
    string prefix;
    while (cin>>prefix) {
        need(prefix.size()==D && prefix.substr(0,2)=="ua");
        Unit a=g[3];
        for (int i=2;i<D;++i) {
            need(prefix[i]=='a' || prefix[i]=='u');
            a=bracket(a,g[prefix[i]=='a' ? 1 : 2]);
        }
        reduce(std::move(a),"L"+prefix,true);
    }
    cerr<<"products "<<labels.size()<<" through "<<D<<endl;
}
