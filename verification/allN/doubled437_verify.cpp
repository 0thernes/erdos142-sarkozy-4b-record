/* Independent exact interval feasibility check for doubled (19,23) schedule.
   Reads raw data, not the original generator's implementation. */
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using U=uint64_t;
using W=__uint128_t;
constexpr int B=3645;
std::string decimal(W n){if(!n)return "0";std::string s;while(n){s.push_back('0'+n%10);n/=10;}std::reverse(s.begin(),s.end());return s;}
template<size_t L>int compare(const std::array<int,L>&x,const std::array<int,L>&y,int p){
  for(size_t j=0;j<L;j++)if(x[j]!=y[j]){
    int delta=(y[j]-x[j]+p)%p;
    for(int i=1;i<p;i++)if(i*i%p==delta)return 1;
    return -1;
  }return 0;
}
struct Vertex{std::array<int,3>a;std::array<int,2>b;};
struct Summary{
  U lo,hi;std::vector<U> alo,ahi,blo,bhi;
  Summary(int a,int b,U span):lo(span),hi(0),alo(a,span),ahi(a,0),blo(b,span),bhi(b,0){}
};
struct Bin{U high,count;W excess;};
int run(int argc,char**argv){
  if(argc!=4)return 2;
  std::ifstream base(argv[1]);int n; base>>n;if(n!=B)throw std::runtime_error("base cardinality");
  std::vector<Vertex> v(B);std::map<std::array<int,3>,int> ma;std::map<std::array<int,2>,int> mb;
  std::vector<std::array<int,3>> aa;std::vector<std::array<int,2>> bb;
  std::vector<int> ia(B),ib(B);
  std::set<std::array<int,5>> seen;
  for(int i=0;i<B;i++){
    U junk;auto &x=v[i];base>>x.a[0]>>x.a[1]>>x.a[2]>>x.b[0]>>x.b[1]>>junk;
    if(!base||junk==0)throw std::runtime_error("base input");
    for(auto z:x.a)if(z<0||z>=19)throw std::runtime_error("digit19");
    for(auto z:x.b)if(z<0||z>=23)throw std::runtime_error("digit23");
    if(!seen.insert({x.a[0],x.a[1],x.a[2],x.b[0],x.b[1]}).second)throw std::runtime_error("duplicate vertex");
    if(!ma.count(x.a)){ma[x.a]=aa.size();aa.push_back(x.a);}
    if(!mb.count(x.b)){mb[x.b]=bb.size();bb.push_back(x.b);}
    ia[i]=ma[x.a];ib[i]=mb[x.b];
  }
  std::vector<std::vector<int>> raw(B),both(B),sameA(B),sameB(B),covers(B);
  U directed=0;
  for(int i=0;i<B;i++)for(int j=i+1;j<B;j++){
    int a=compare(v[i].a,v[j].a,19),b=compare(v[i].b,v[j].b,23);
    if(a<=0&&b<=0)throw std::runtime_error("backward base edge");
    if(a>=0&&b>=0){raw[j].push_back(i);(a==0?sameA:b==0?sameB:both)[j].push_back(i);directed++;}
  }
  if(directed!=2702644)throw std::runtime_error("edge count changed");
  // Descending predecessor sweep: each skipped predecessor already
  // has a certified path to j via a retained cover.
  std::vector<std::bitset<B>> reach(B);
  U cv=0;
  for(int j=0;j<B;j++){
    for(auto it=raw[j].rbegin();it!=raw[j].rend();++it){
      int i=*it;if(reach[j][i])continue;
      covers[j].push_back(i);reach[j]|=reach[i];reach[j].set(i);cv++;
    }
    for(int i:raw[j])if(!reach[j][i])throw std::runtime_error("uncovered base edge");
  }
  int A=aa.size(),C=bb.size();
  std::vector<std::vector<int>> aPred(A),bPred(C);
  for(int j=0;j<A;j++)for(int i=0;i<A;i++)if(compare(aa[i],aa[j],19)>=0)aPred[j].push_back(i);
  for(int j=0;j<C;j++)for(int i=0;i<C;i++)if(compare(bb[i],bb[j],23)>=0)bPred[j].push_back(i);
  std::ifstream in(argv[2],std::ios::binary);
  U records,span;in.read((char*)&records,8);in.read((char*)&span,8);
  if(!in||records!=U(B)*B||span==0)throw std::runtime_error("bad binary header");
  std::vector<Summary> sums;sums.reserve(B);
  std::vector<U> starts(B),ends(B);
  std::map<U,Bin> hist;
  U checkedLocal=0,mnw=span,mxw=0;
  for(int block=0;block<B;block++){
    sums.emplace_back(A,C,span);auto &s=sums.back();
    for(int j=0;j<B;j++){
      U a,w;in.read((char*)&a,8);in.read((char*)&w,8);
      if(!in||!w||a>span||w>span-a||w>=span)throw std::runtime_error("invalid exact interval");
      U e=a+w;starts[j]=a;ends[j]=e;
      s.lo=std::min(s.lo,a);s.hi=std::max(s.hi,e);
      s.alo[ia[j]]=std::min(s.alo[ia[j]],a);s.ahi[ia[j]]=std::max(s.ahi[ia[j]],e);
      s.blo[ib[j]]=std::min(s.blo[ib[j]],a);s.bhi[ib[j]]=std::max(s.bhi[ib[j]],e);
      int shift=std::max(0,63-__builtin_clzll(w)-12);U step=U(1)<<shift;
      U lo=w/step*step,hi=std::min(span,lo+step);
      auto [it,fresh]=hist.try_emplace(lo,Bin{hi,0,0});
      it->second.high=std::max(it->second.high,hi);it->second.count++;it->second.excess+=w-lo;
      mnw=std::min(mnw,w);mxw=std::max(mxw,w);
    }
    for(int j=0;j<B;j++)for(int i:covers[j]){if(ends[i]>starts[j])throw std::runtime_error("local cover interval conflict");checkedLocal++;}
  }
  char extra;if(in.read(&extra,1))throw std::runtime_error("extra binary bytes");
  U checksBoth=0,checksA=0,checksB=0;
  std::vector<U> reqA(A),reqB(C);
  for(int j=0;j<B;j++){
    for(int i:both[j]){
      if(sums[i].hi>sums[j].lo)throw std::runtime_error("cross strict interval conflict");
      checksBoth++;
    }
    if(!sameA[j].empty()){
      std::fill(reqA.begin(),reqA.end(),0);
      for(int i:sameA[j])for(int u=0;u<A;u++)reqA[u]=std::max(reqA[u],sums[i].ahi[u]);
      for(int t=0;t<A;t++)for(int u:aPred[t]){
        if(reqA[u]>sums[j].alo[t])throw std::runtime_error("cross first-projection conflict");checksA++;
      }
    }
    if(!sameB[j].empty()){
      std::fill(reqB.begin(),reqB.end(),0);
      for(int i:sameB[j])for(int u=0;u<C;u++)reqB[u]=std::max(reqB[u],sums[i].bhi[u]);
      for(int t=0;t<C;t++)for(int u:bPred[t]){
        if(reqB[u]>sums[j].blo[t])throw std::runtime_error("cross second-projection conflict");checksB++;
      }
    }
  }
  std::ofstream out(argv[3]);if(!out)throw std::runtime_error("cannot write histogram");
  out<<span<<"\n";
  U total=0;
  for(auto [lo,p]:hist){out<<lo<<" "<<p.high<<" "<<p.count<<" "<<decimal(p.excess)<<"\n";total+=p.count;}
  if(!out||total!=records)throw std::runtime_error("histogram count or write error");
  std::cout<<"{\n \"base_edges\":"<<directed<<",\n \"covers\":"<<cv<<",\n \"records\":"<<records
    <<",\n \"span\":"<<span<<",\n \"min_weight\":"<<mnw<<",\n \"max_weight\":"<<mxw
    <<",\n \"local_cover_checks\":"<<checkedLocal<<",\n \"strict_block_checks\":"<<checksBoth
    <<",\n \"first_projection_checks\":"<<checksA<<",\n \"second_projection_checks\":"<<checksB
    <<",\n \"histogram_bins\":"<<hist.size()<<"\n}\n";
  return 0;
}
int main(int argc,char**argv){try{return run(argc,argv);}catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 1;}}
