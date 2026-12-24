#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using I=__int128_t;
std::string dec(I x){ if(!x)return "0";std::string s;while(x){s.push_back('0'+x%10);x/=10;}std::reverse(s.begin(),s.end());return s;}
struct Point{std::array<int,3>a;std::array<int,2>b; long long w;};
bool qr(int d,int p){ d=(d%p+p)%p; if(!d)return false;for(int x=1;x<p;x++)if(x*x%p==d)return true;return false;}
template<size_t N> int cmp(const std::array<int,N>&a,const std::array<int,N>&b,int p){
  for(size_t k=0;k<N;k++)if(a[k]!=b[k])return qr(b[k]-a[k],p)?1:-1; return 0;
}
int verify(int argc,char**argv){
 if(argc!=2)return 2;
 std::ifstream in(argv[1]);int n;in>>n;if(n!=3645)throw std::runtime_error("bad count");
 std::vector<Point> pts(n);std::set<std::array<int,5>> uniq;
 for(auto&v:pts){in>>v.a[0]>>v.a[1]>>v.a[2]>>v.b[0]>>v.b[1]>>v.w;
   if(!in||v.w<=0)throw std::runtime_error("bad row");
   for(auto a:v.a)if(a<0||a>=19)throw std::runtime_error("base19 digit");
   for(auto b:v.b)if(b<0||b>=23)throw std::runtime_error("base23 digit");
   if(!uniq.insert({v.a[0],v.a[1],v.a[2],v.b[0],v.b[1]}).second)throw std::runtime_error("duplicate");
 }
 std::string extra;if(in>>extra)throw std::runtime_error("extra input");
 std::vector<std::vector<int>> pred(n),succ(n);
 int64_t both=0,ea=0,eb=0,back=0,total=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
    int a=cmp(pts[i].a,pts[j].a,19),b=cmp(pts[i].b,pts[j].b,23);
    // both primes are 3 mod 4, reverse signs flip except equal.
    if(a<=0&&b<=0)back++;
    if(a>=0&&b>=0){
      if(a==0&&b==0)throw std::runtime_error("duplicate pair");
      (a==0?ea:b==0?eb:both)++;total++;
      pred[j].push_back(i);succ[i].push_back(j);
    }
 }
 if(back)throw std::runtime_error("backward edge found");
 std::vector<I> f(n),g(n);I Lf=0,Lb=0;
 for(int i=0;i<n;i++){I m=0;for(int j:pred[i])m=std::max(m,f[j]);f[i]=m+pts[i].w;Lf=std::max(Lf,f[i]);}
 for(int i=n-1;i>=0;i--){I m=0;for(int j:succ[i])m=std::max(m,g[j]);g[i]=m+pts[i].w;Lb=std::max(Lb,g[i]);}
 if(Lf!=Lb||Lf<=0)throw std::runtime_error("span discrepancy");
 for(int i=0;i<n;i++)for(int j:succ[i])if(f[i]>f[j]-pts[j].w)throw std::runtime_error("interval violation");
 int64_t mn=pts[0].w,mx=mn;
 for(auto p:pts){mn=std::min(mn,p.w);mx=std::max(mx,p.w);}
 std::cout<<"{\n  \"vertices\": "<<n<<",\n  \"unordered_pairs\": "<<int64_t(n)*(n-1)/2<<",\n  \"edges\": "<<total
          <<",\n  \"strict_both\": "<<both<<",\n  \"same_first\": "<<ea<<",\n  \"same_second\": "<<eb
          <<",\n  \"backwards\": "<<back<<",\n  \"forward_span\": "<<dec(Lf)<<",\n  \"backward_span\": "<<dec(Lb)
          <<",\n  \"min_weight\": "<<mn<<",\n  \"max_weight\": "<<mx<<"\n}\n";
return 0;
}
int main(int argc,char **argv){try{return verify(argc,argv);}catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 1;}}
