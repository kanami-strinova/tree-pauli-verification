// Direct compatible-stabilizer kernel and stacked rank. No subtree DP.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Word = uint64_t;
int n;
struct Basis {
    array<Word,64> pivot{};
    int dim=0;
    void insert(Word x){
        while (x) {
            int i=__builtin_ctzll(x);
            if(!pivot[i]) {pivot[i]=x; ++dim; return;}
            x^=pivot[i];
        }
    }
};
struct Row {int w; vector<Word> gen;};
vector<Row> rows;
int limit;
long long cnt;
int worst;
void enumerate(int start, int sum, const Basis& b, uint32_t mask){
    if(sum>limit){
        ++cnt;
        worst=min(worst,b.dim);
        if(b.dim<n){
            cerr<<"Rank failure: n="<<n<<" selected mask in decreasing-weight order "<<mask
                <<" rank "<<b.dim<<" weight "<<sum<<'\n';
            exit(1);
        }
        return;
    }
    for(int i=start; i<(int)rows.size(); ++i){
        Basis tmp=b;
        if(tmp.dim<n) for(Word v:rows[i].gen) tmp.insert(v);
        enumerate(i+1,sum+rows[i].w,tmp,mask | (1u<<i));
    }
}
int main(){
    int k;
    while(cin>>n>>k){
        assert(1<n && n<64 && 0<k && k<32);
        vector<Word> near(n);
        for(auto& v:near) cin>>v;
        int total=0;
        rows.clear();
        for(int h=0; h<k; ++h){
            Word active;
            int w;
            cin>>w>>active;
            assert(w>0 && (active>>n)==0);
            total+=w;
            Basis constraints;
            for(int i=0;i<n;++i){
                Word unit=Word(1)<<i;
                if(!(active&unit)) constraints.insert(unit);
                else constraints.insert(near[i] ^ (__builtin_parityll(near[i]&active)?unit:0));
            }
            Row out{w,{}};
            for(int f=0;f<n;++f) if(!constraints.pivot[f]){
                Word x=Word(1)<<f;
                for(int i=n-1;i>=0;--i)
                    if(constraints.pivot[i] && __builtin_parityll(x&constraints.pivot[i])) x^=Word(1)<<i;
                for(int i=0;i<n;++i) assert(!__builtin_parityll(x&constraints.pivot[i]));
                out.gen.push_back(x);
            }
            assert((int)out.gen.size()+constraints.dim==n);
            rows.push_back(out);
        }
        assert(total%3==0);
        limit=total/3;
        stable_sort(rows.begin(),rows.end(),[](auto& a,auto& b){return a.w>b.w;});
        worst=n; cnt=0;
        enumerate(0,0,Basis{},0);
        cout<<cnt<<' '<<worst<<endl;
    }
}
