// codex-2f29. Generate one dependency. Lean verifies the output independently.
#include <cstdint>
#include <cassert>
#include <iostream>
#include <vector>
#include <utility>
#include <algorithm>
using namespace std;
using Row=vector<uint8_t>;
struct Node{
    int id,inv;
    vector<pair<int,int>> links;
};
int main(){
    int n,m;
    cin>>n>>m;
    vector<Row> pivot(n);
    vector<int> at(n,-1);
    vector<Node> seq;
    for(int k=0;k<=m;k++){
        Row r(n);
        int length;
        cin>>length;
        while(length--){
            int j;cin>>j;assert(0<=j&&j<n);
            r[j]=(r[j]+1)%5;
        }
        Node e{k,1,{}};
        for(int i=0;i<n;i++)if(r[i]){
            if(at[i]==-1){
                if(k==m){cout<<"miss "<<seq.size()<<"\n";return 0;}
                int inv=(vector<int>{0,1,3,2,4})[r[i]];
                e.inv=inv;
                at[i]=int(seq.size());
                for(int j=i;j<n;j++)r[j]=uint8_t(r[j]*inv)%5;
                pivot[i]=std::move(r);
                break;
            }
            e.links.emplace_back(at[i],int(r[i]));
            const Row& p=pivot[i];
            uint8_t u=5-r[i];
            for(int j=i;j<n;j++)r[j]=uint8_t(r[j]+u*p[j])%5;
        }
        if(!r.size()||k==m)seq.push_back(std::move(e));
    }
    int t=int(seq.size())-1;cout<<"hit "<<t<<"\n";
    vector<int> a(t+1);a[t]=4;
    for(int k=t;k>=0;k--)if(a[k]){
        auto& e=seq[k];
        int c=a[k]*e.inv%5;
        if(k!=t)cout<<e.id<<" "<<c<<"\n";
        for(auto [i,z]:e.links)a[i]=(a[i]+(5-z)*c)%5;
    }
}
