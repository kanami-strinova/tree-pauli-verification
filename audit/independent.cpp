// Clean-room comparison using sets of rows with a failed component (dead)
// and the odd root rows. The overlap search uses exact direct-address keys.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
constexpr int k=1<<B,n=3*k,words=n/64;
using Bits=array<uint64_t,words>;
using Perm=array<int,n>;
void put(Bits &b,int x){b[x/64]|=1ULL<<(x%64);}
bool has(const Bits& b,int x){return (b[x/64]>>(x%64))&1;}
int pop(const Bits& b){int a=0;for(auto z:b)a+=__builtin_popcountll(z);return a;}
struct Vertex {Bits dead,odd;};
struct Convert{
 Perm to;
 Bits send(const Bits &x) const {
    Bits y={};
    for(int i=0;i<words;i++)for(auto s=x[i];s;s&=s-1)put(y,to[64*i+__builtin_ctzll(s)]);
    return y;
 }
};
Convert port[B],indexing[B];
using List=vector<Bits>;
constexpr int cat[5]={0,2,5,10,k/2};
List lists[B][4];
void node(vector<Vertex>& out,Bits dead,Bits odd){
    for(int mark=0;mark<2;mark++){
        Vertex v{};
        for(int w=0;w<words;w++){
            uint64_t q=(odd[w]^(mark && 64*w<2*k?~0ULL:0ULL))&~dead[w];
            v.dead[w]=dead[w]|(64*w>=k?q:0);
            if(64*w<k)v.odd[w]=q;
        }
        int rem=n-pop(v.dead);
        if(rem-pop(v.odd)>k)throw runtime_error("an error passes too many rows");
        if(rem>k)out.push_back(v);
    }
}
void build(){
 vector<Vertex> level;
 // Children with just their roots marked, combined one at a time.
 for(int subset=1;subset<k;subset++){
   Bits fail={},o={};
   for(int j=0;j<B;j++)if(subset>>j&1){
      for(int t=k;t<2*k;t++)put(fail,port[j].to[t]);
      for(int t=0;t<k;t++){int x=port[j].to[t];o[x/64]^=1ULL<<(x%64);}
   }
   node(level,fail,o);
 }
 for(int h=2;;h++){
    cout<<"height "<<h<<" retained "<<level.size()<<endl;
    if(level.empty())break;
    if(h>=32)throw runtime_error("incomplete");
    for(auto& v:level){
        int alive=n-pop(v.dead),p=alive-k;
        if(p<1||p>k/2)throw runtime_error("uncovered size");
        int g=0;while(p>cat[g+1])g++;
        int overlap=0;
        for(int i=0;i<n;i++)if(!has(v.dead,i)&&(i<k||i>=2*k))overlap++;
        if(overlap>k)throw runtime_error("single root overlap");
        Bits valid=v.dead;for(auto &s:valid)s=~s;
        for(int j=0;j<B;j++)lists[j][g].push_back(indexing[j].send(valid));
    }
    vector<Vertex> res;
    for(auto& v:level)for(const auto &f:port)node(res,f.send(v.dead),f.send(v.odd));
    level.swap(res);
 }
}
// Test actual intersection. A bad pair has at most p+q-2 differing
// coordinates, and at most p-1 elements in the first set missing in the second.
inline void test(const Bits& a,const Bits& b){
   int z=0;for(int i=0;i<words;i++)z+=__builtin_popcountll(a[i]&b[i]);
   if(z>k)throw runtime_error("pair intersection");
}
inline unsigned slice(const Bits &s,int base,int length){
   int i=base/64,j=base%64;
   uint64_t t=s[i]>>j;
   if(j+length>64)t|=s[i+1]<<(64-j);
   return unsigned(t)&((1u<<length)-1);
}
void check(const List& a,const List& b,int p,int q){
   if(a.empty()||b.empty())return;
   // Fallback can always check the Cartesian product.
   if(1ULL*a.size()*b.size()<5000000 || (p>=10 && q>10)){
     for(auto&x:a)for(auto&y:b)test(x,y);
     return;
   }
   const int runs=p+q-1;
   if(n/runs>=16){
     // Index the smaller list. Bucket indices are actual projections.
     int w=min(n/runs, b.size()>=1000000?23:b.size()>=100000?21:18);
     vector<int> bucket(1u<<w),link(b.size());
     for(int i=0;i<runs;i++){
        fill(bucket.begin(),bucket.end(),-1);
        for(int j=0;j<(int)b.size();j++){
           auto id=slice(b[j],i*w,w);
           link[j]=bucket[id];bucket[id]=j;
        }
        for(const auto&x:a)for(int t=bucket[slice(x,i*w,w)];t!=-1;t=link[t])test(x,b[t]);
     }
     return;
   }
   // Query via p disjoint projections and all subsets of each projected y.
   // E.g. p=2 needs only two disjoint slices, no assumption on bit density.
   const int w=min(n/p, a.size()>=1000000?22:a.size()>=100000?20:17);
   vector<int> bucket(1u<<w),link(a.size());
   for(int r=0;r<p;r++){
      fill(bucket.begin(),bucket.end(),-1);
      for(int j=0;j<(int)a.size();j++){
         unsigned val=slice(a[j],r*w,w);
         link[j]=bucket[val];bucket[val]=j;
      }
      for(const auto&y:b){
         auto z=slice(y,r*w,w);
         unsigned t=z;
         while(true){
            for(int j=bucket[t];j!=-1;j=link[j])test(a[j],y);
            if(t==0)break;
            t=(t-1)&z;
         }
      }
   }
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 ifstream file(argv[1]);string info;getline(file,info);
 Perm order; iota(order.begin(),order.end(),0);
 mt19937 engine(172903);
 shuffle(order.begin(),order.end(),engine);
 for(int j=0;j<B;j++){
    Bits hits={};
    for(int i=0;i<n;i++){
       int x;
       if(!(file>>x)||x<0||x>=n||has(hits,x))return 3;
       put(hits,x);
       if( (x<2*k && !(x>>j&1))!=(i<k) || (x>=2*k)!=(i>=k&&i<2*k))return 4;
       port[j].to[i]=x;indexing[j].to[i]=order[x];
    }
 }
 build();
 long long m=0;
 for(auto &v:lists[0]){cout<<v.size()<<" ";m+=v.size();}
 cout<<"states "<<m<<endl;
 vector<pair<int,int>> jobs;
 for(int i=0;i<B;i++)for(int j=0;j<i;j++)jobs.emplace_back(i,j);
 unsigned long long exact=0;
 #pragma omp parallel for schedule(dynamic) num_threads(5) reduction(+:exact)
 for(int z=0;z<(int)jobs.size();z++){
    auto [i,j]=jobs[z];
    for(int x=0;x<4;x++)for(int y=0;y<4;y++){
        auto &a=lists[i][x];auto &b=lists[j][y];
        if(x<=y)check(a,b,cat[x+1],cat[y+1]);
        else check(b,a,cat[y+1],cat[x+1]);
        exact+=1ULL*a.size()*b.size();
    }
    #pragma omp critical
    cout<<"pair "<<j<<" "<<i<<" ok"<<endl;
 }
 if(exact!=1ULL*jobs.size()*m*m)return 5;
 cout<<"PASS. Covered pairs: "<<exact<<endl;
}
