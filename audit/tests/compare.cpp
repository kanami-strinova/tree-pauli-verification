#define main spine_main
#include "../inputs/check_spine.cpp"
#undef main
using namespace std;
static int tests=0;
void check(bool hv,int p1,int q1,int cnt,int cnt2,int delta){
    for(auto& row:g)for(auto& v:row)v.clear();
    int p0=(p1==4?1:(p1==10?5:11));
    int q0=(q1==4?1:(q1==10?5:11));
    if(hv)p0=p1;
    auto mkrand=[](int t){
        M z{}; vector<int> a(N);iota(a.begin(),a.end(),0);
        shuffle(a.begin(),a.end(),rnd);
        for(int i=0;i<t;i++)z.set(a[i]);return z;
    };
    auto make=[&](int d,int a,int b,int n){
      for(int i=0;i<n;i++){
        int l=a+rnd()%(b-a+1);
        g[d][l].push_back(mkrand(K+l));
      }
    };
    make(0,p0,p1,cnt); make(1,q0,q1,cnt2);
    M a={},b={};
    vector<int> slots(N);iota(slots.begin(),slots.end(),0);shuffle(slots.begin(),slots.end(),rnd);
    for(int i=0;i<K+delta;i++)a.set(slots[i]),b.set(slots[i]);
    for(int i=K+delta;i<K+p1;i++)a.set(slots[i]);
    for(int i=K+p1;i<K+p1+q1-delta;i++)b.set(slots[i]);
    assert(a.n()==K+p1&&b.n()==K+q1&&(a&b).n()==K+delta);
    g[0][p1].insert(g[0][p1].begin(),a); g[1][q1].push_back(b);
    bool raw=false;
    for(int p=p0;p<=p1;p++)for(int q=q0;q<=q1;q++)
       for(const auto& x:g[0][p])for(const auto& y:g[1][q])raw|=((x&y).n()>K);
    assert(raw==(delta==1));
    bad=0;
    if(hv)heavy(0,1,p0,q0,q1);else verify(0,1,p0,p1,q0,q1);
    assert(bool(bad)==raw);tests++;
}
int main(){
  rnd.seed(117);
  for(int delta:{0,1}){
    for(int p:{4,10,K/2})for(int q:{4,10,K/2})for(int cnt:{120,1010,1280})check(false,p,q,cnt,1100,delta);
    for(int p:{1,2,3,4})for(int q:{11,K/2})check(true,p,q,1800,180,delta);
  }
  cout<<"B="<<B<<" differential tests "<<tests<<" passed. Direct, Hamming and subset filters agreed at K and K+1.\n";
}
