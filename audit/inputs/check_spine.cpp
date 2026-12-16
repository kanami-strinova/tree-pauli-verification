#include <bits/stdc++.h>
using namespace std;
#ifndef B
#define B 6
#endif
const int K=1<<B,N=3*K,T=K/64;
mt19937 rnd;
struct M{
 uint64_t w[3*T];
 M operator&(const M&x)const{M a;for(int i=0;i<3*T;i++)a.w[i]=w[i]&x.w[i];return a;}
 M operator^(const M&x)const{M a;for(int i=0;i<3*T;i++)a.w[i]=w[i]^x.w[i];return a;}
 M operator~()const{M a;for(int i=0;i<3*T;i++)a.w[i]=~w[i];return a;}
 int n()const{int m=0;for(auto x:w)m+=__builtin_popcountll(x);return m;}
 bool operator<(const M&x)const{return memcmp(w,x.w,sizeof w)<0;}
 bool operator==(const M&x)const{return !memcmp(w,x.w,sizeof w);}
 void set(int i){w[i/64]|=1ull<<(i%64);}
};
M A{},C{},Z{},ALL{};
struct Rule{
  int p[N];M tab[N/8][256];

  void read(int j, istream&in) {
    bool used[N]={};
    for(int i=0;i<N;i++){
        if(!(in>>p[i]) || p[i]<0 || p[i]>=N || used[p[i]])throw runtime_error("bad permutation");
        used[p[i]]=true;
        int expected=p[i]>=2*K ? 1 : (p[i]>>j&1) ? 2 : 0;
        if(expected!=i/K)throw runtime_error("inconsistent activity classes");
    }
    for(int i=0;i<N/8;i++)for(int k=1;k<256;k++)tab[i][k]=tab[i][k&(k-1)],tab[i][k].set(p[i*8+__builtin_ctz(k)]);
  }
  M operator()(M x)const{
    M r={};for(int i=0;i<N/8;i++)if(((uint8_t*)x.w)[i])r=r^tab[i][((uint8_t*)x.w)[i]];
    return r;
  }
};
Rule dirs[B];
using Q=pair<M,M>;
vector<Q>states;
int maxht;
bool append(M c,M y,int h){
 for(M x:{M{},A}){
   M z=(x^y)&c;
   M e=z^c;
   if(e.n()>K){cerr<<"bad root "<<h<<" "<<e.n()<<endl;return false;}
   M o=z&C;
   if((e^o).n()>K)states.emplace_back(e^o,o);
 }
 return true;
}
bool enumerate(){
 states.clear();
 for(int i=1;i<K;i++){
    M y={};for(int q=0;q<2*K;q++)if(__builtin_parity(i&~q))y.set(q);
    if(!append(A,y,2))return false;
 }
 int a=0;
 maxht=0;for(int h=3;h<50;h++){
   int end=states.size();
   map<int,int>hist;int nbad=0;
   for(int r=a;r<end;r++){
     auto [c,o]=states[r];hist[c.n()]++;
     int m=(c&(Z^C)).n();if(m>K)nbad++;
   }
   cerr<<"height "<<h-1<<" counts "<<end-a<<" total "<<end<<" bad "<<nbad<<" sec "<<double(clock())/CLOCKS_PER_SEC<<" : ";for(auto [m,n]:hist)cerr<<m<<'/'<<n<<" ";cerr<<endl;
   if(nbad||(!hist.empty() && hist.rbegin()->first>K+K/2))return false;
   if(end==a){maxht=h-2;break;}
   for(int i=a;i<end;i++)for(auto &f:dirs){
      auto [c,o]=states[i];
      if(!append(f(c),f(o),h))return false;
   }
   a=end;
   if(states.size()>18000000)return false;
 }
 if(!maxht)return false;sort(states.begin(),states.end());states.erase(unique(states.begin(),states.end()),states.end());
 return true;
}

#include <omp.h>

using Masks=vector<M>;
Masks g[B][K+1];
atomic<int> bad{0};
void verify(int d,int e,int p0,int p1,int q0,int q1){
    // Hash s disjoint blocks. Any conflict agrees on at least one such block.
    int s=p1+q1-1;
    int width=min(N/s,32);
    int size1=0,size2=0;
    for(int i=p0;i<=p1;i++)size1+=g[d][i].size();
    for(int i=q0;i<=q1;i++)size2+=g[e][i].size();
    if(!size1||!size2)return;
    if(width<14 || (int64_t)size1*size2<1000000){
        for(int i=p0;i<=p1;i++)for(auto&x:g[d][i])for(int j=q0;j<=q1;j++)for(auto&y:g[e][j])
            if((x&y).n()>K){bad++;return;}
        return;
    }
    if(size1<size2){swap(d,e);swap(p0,q0);swap(p1,q1);swap(size1,size2);}
    int nbits=16;while((1<<nbits)<size2*2)nbits++;
    nbits=min(width,nbits);
    vector<int> heads(1<<nbits),prev(size2+1);
    vector<M> b; b.reserve(size2);for(int i=q0;i<=q1;i++)b.insert(b.end(),g[e][i].begin(),g[e][i].end());
    for(int h=0;h<s;h++){
        int bit=h*width,i=bit/64,sh=bit%64;
        auto hash=[&](const M&v){
            uint64_t x=v.w[i]>>sh;
            if(sh+width>64)x|=v.w[i+1]<<(64-sh);
            return ((uint32_t(x&((1ull<<width)-1))*0x9e3779b1u)>>(32-nbits));
        };
        fill(heads.begin(),heads.end(),0);
        for(int j=0;j<size2;j++){auto x=hash(b[j]);prev[j+1]=heads[x];heads[x]=j+1;}
        for(int i=p0;i<=p1;i++)for(auto&x:g[d][i])for(int k=heads[hash(x)];k;k=prev[k])if((x&b[k-1]).n()>K){bad++;return;}
    }
}

// If |x|=K+p and x intersects y in >K bits, some one of ANY p
// disjoint chunks of x must be contained in y on that chunk.
void heavy(int d,int e,int p,int q0,int q1){
    auto&a=g[d][p]; if(a.empty())return;
    const int w=28, m=N/w;
    static_assert(m>=4);
    auto key=[&](const M&v,int h)->uint32_t{
       int off=h*w,i=off/64,sh=off%64;
       uint64_t x=v.w[i]>>sh;if(sh+w>64)x|=v.w[i+1]<<(64-sh);
       return x&((1<<w)-1);
    };
    vector<const M*> targets[m];
    for(int j=q0;j<=q1;j++)for(auto&y:g[e][j]){
        int ord[m];for(int h=0;h<m;h++)ord[h]=64*__builtin_popcount(key(y,h))+h;
        nth_element(ord,ord+p,ord+m);
        for(int i=0;i<p;i++)targets[ord[i]%64].push_back(&y);
    }
    int exp=16;while((1u<<exp)<a.size())exp++;
    vector<int>heads(1<<exp),prev(a.size()+1);
    auto hash=[&](uint32_t v){return (v*0x9e3779b1u)>>(32-exp);};
    for(int h=0;h<m;h++){
        if(targets[h].empty())continue;
        fill(heads.begin(),heads.end(),0);
        for(int j=0;j<a.size();j++){auto x=hash(key(a[j],h));prev[j+1]=heads[x];heads[x]=j+1;}
        for(auto y:targets[h]){
            auto r=key(*y,h);
            for(auto s=r;;s=(s-1)&r){
                for(int k=heads[hash(s)];k;k=prev[k])if((a[k-1]&*y).n()>K){bad++;return;}
                if(!s)break;
            }
        }
    }
}
bool pairs(){
    static Rule alt[B]={};
    int row[N];iota(row,row+N,0);shuffle(row,row+N,rnd);
    for(int d=0;d<B;d++){
       for(int i=0;i<N;i++)alt[d].p[i]=row[dirs[d].p[i]];
       for(int i=0;i<N/8;i++)for(int a=1;a<256;a++)alt[d].tab[i][a]=alt[d].tab[i][a&(a-1)],alt[d].tab[i][a].set(alt[d].p[i*8+__builtin_ctz(a)]);
       for(auto&[v,o]:states)g[d][v.n()-K].push_back(alt[d](v));
    }
    vector<array<int,2>>jobs;
    for(int d=0;d<B;d++)for(int e=d+1;e<B;e++)jobs.push_back({d,e});
    cerr<<"full pairs "<<jobs.size()*states.size()*states.size()<<endl;
    #pragma omp parallel for num_threads(4) schedule(dynamic)
    for(int j=0;j<jobs.size();j++){
        auto[d,e]=jobs[j];
        verify(d,e,1,4,1,4);
        verify(d,e,5,10,5,10);
        verify(d,e,11,K/2,11,K/2);
        for(int u=0;u<2;u++){
            verify(d,e,1,4,5,10);
            for(int p=1;p<=4;p++)heavy(d,e,p,11,K/2);
            verify(d,e,5,10,11,K/2);
            swap(d,e);
        }
        #pragma omp critical
        {cerr<<"direction pair "<<j<<" checked. Violations "<<bad<<endl;}
    }
    return bad==0;
}

int main(int argc,char**argv){
    static_assert(B==6||B==7);
    if(argc!=2){cerr<<"Pass the certificate file as argument."<<endl;return 2;}
    ifstream in(argv[1]);string head;
    getline(in,head);
    rnd.seed(49851);  // changes only how the disjoint chunks are chosen
    for(int i=0;i<N;i++){ALL.set(i);if(i<2*K)A.set(i);else Z.set(i);if(i<K)C.set(i);}
    for(int j=0;j<B;j++)dirs[j].read(j,in);
    if(!enumerate()){cerr<<"Single branch failed or enumeration incomplete."<<endl;return 1;}
    cout<<"spine "<<B<<" unique "<<states.size()<<" maxheight "<<maxht<<endl;
    if(!pairs()){cerr<<"At least one pair failed."<<endl;return 1;}
    cout<<"Verified all masks for the given permutations."<<endl;
}
