#include <bits/stdc++.h>
using namespace std;
using M=unsigned __int128;
using S=pair<M,M>;
using Table=vector<S>;
int ones(M m){return __builtin_popcountll((uint64_t)m)+__builtin_popcountll((uint64_t)(m>>64));}
void uniq(Table&t){
    sort(t.begin(),t.end());
    t.erase(unique(t.begin(),t.end()),t.end());
}
int main(){
 for(int b=1;b<=5;b++){
    int n,q,r;
    ifstream f("small"+to_string(b+1)+".dat");f>>r>>n>>q;
    if(!f||r!=b||n%3||n>96||n<3||q<1)return 2;
    int k=n/3;
    M all=(M(1)<<n)-1;
    vector<M> a(q),c(q);
    vector<vector<vector<int>>> to(q,vector<vector<int>>(b,vector<int>(n)));
    for(int i=0;i<q;i++){
       uint64_t x,y;f>>x>>y;
       a[i]=x;c[i]=y;
       if(ones(x)!=2*k||ones(y)!=k||(x&y)!=y)return 3;
       for(auto&p:to[i]){
          M m=0;
          for(int&j:p){f>>j;if(!f||j<0||j>=n)return 4;m|=M(1)<<j;}
          if(m!=all)return 5;
       }
    }
    vector<Table> old(q,Table{{0,0}});
    unsigned long long checks=0;
    for(int h=1;h<=80;h++){
      vector<Table> update(q);
      for(int i=0;i<q;i++){
        Table agg={{0,0}};
        int child=(i+1)%q;
        for(const auto&p:to[i]){
           auto lift=[&](M m){M w=0;for(int r=0;r<n;r++)if((m>>r)&1)w|=M(1)<<p[r];return w;};
           if((lift(a[child])|a[i])!=all||(lift(a[child])&a[i])!=lift(c[child]))return 6;
           Table msg;
           for(auto [e,o]:old[child])msg.emplace_back(lift(e),lift(o));
           Table joined;
           checks+=1ULL*agg.size()*msg.size();
           for(auto [e,o]:agg)for(auto [d,u]:msg){
              M reject=e|d;
              if(ones(reject)<2*k)joined.emplace_back(reject,(o^u)&~reject);
           }
           uniq(joined);
           agg.swap(joined);
        }
        for(auto [e,o]:agg)for(int mark=0;mark<=1;mark++){
           M odd=(o^(mark?a[i]:0))&~e;
           if((e||o||mark) && ones(e|odd)<2*k)return 7;
           M close=e|(odd&~c[i]);
           if(ones(close)<2*k)update[i].emplace_back(close,odd&c[i]);
        }
        uniq(update[i]);
      }
      if(old==update){
         cout<<"degree "<<b+1<<" rows "<<n<<" fixed at "<<h<<" counts";
         for(auto&L:old)cout<<" "<<L.size();
         cout<<" pairs scanned "<<checks<<endl;break;
      }
      if(h==80)return 8;
      old.swap(update);
    }
 }
}
