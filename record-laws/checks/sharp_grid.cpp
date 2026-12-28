// The integer proof is in verify() and the final tail check in sharp_rate.py.
// No property of the fixed-point iteration is used in that proof.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>
#include <cstring>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
#ifdef _OPENMP
#include <omp.h>
#endif
using std::vector;
using std::min;
using std::max;
using u32=std::uint32_t;
using u64=std::uint64_t;
constexpr u64 P=1000000000, V=100000000, M=1ULL<<44;
constexpr int Batch=384;
int D,B,T,K,Q,R,N,unit;
static bool stream_table=false;
vector<int> grid;
vector<u32> mul,tail,cut;
vector<u32> values;
vector<int> nextR,first,last;
vector<u64> height;
static int label(int r) {return 3*(r/2)+1+(r%2);}
static int index3(int y) {return y-1-y/3;}
static int id(int i,int a) {return i*(Q+1)+a;}

static void setup() {
    std::cin>>D>>B>>T;
    assert(std::cin && D==13 && B==128 && T==7);
    static_assert(sizeof(u32)==4 && sizeof(u64)==8 && sizeof(int)>=4);
    K=B*(T+2); Q=T+3; unit=4*B;
    R=1;
    for(int j=1;j<D;++j) R*=3;
    N=2*(R/3);
    assert(u64(K+2)*N < u64(1)<<31);
    grid.resize(K+1);
    mul.resize((K+1)*(Q+1));
    tail.resize(K+1);
    first.resize(mul.size());
    last.resize(mul.size());
    for(int i=0;i<=K;++i) {
        grid[i]=(B+i%B)<<(i/B);
        std::cin>>tail[i];
        assert(std::cin && tail[i]<=V);
        u64 total=0;
        for(int a=1;a<=Q;++a) {
            std::cin>>mul[id(i,a)];
            assert(std::cin && mul[id(i,a)]>0);
            total+=mul[id(i,a)];
        }
        assert(std::cin && total<2*P);
    }
    int m=1;
    height.assign(1,0);
    for (int k=1;k<=D;++k) {
        vector<u64> g(3*m,0);
        for(int y=1;y<3*m;++y) if(y%3) {
            for(int a=(y%3==2?1:2);a<=k+2;a+=2) {
                int z=int((((u64(y)<<a)-1)/3)%m);
                g[y]=max(g[y],(M+3*height[z])>>a);
            }
            assert(g[y]>=M/4 && g[y]<M*300);
        }
        height.swap(g);
        m*=3;
    }
    assert(m==3*R);
    // A tester compares the index of the upper end of a child with a lower bound.
    nextR.resize((Q+1)*N);
    cut.resize((Q+1)*N);
    for(int r=0;r<N;++r) {
        int y=3*label(r)+1;
        for(int a=1;a<=Q;++a) {
            if(y%2) y+=3*R;
            y/=2;
            assert(y>0 && y<3*R && y%3);
            nextR[a*N+r]=index3(y%R);
            assert(nextR[a*N+r]>=0 && nextR[a*N+r]<N && label(nextR[a*N+r])==y%R);
            const u64 w=height[y]/(M/(unit*(1ULL<<Q)));
            assert(w<=UINT32_MAX);
            cut[a*N+r]=u32(w);
        }
    }
    for(int i=0;i<=K;++i) {
        int lo=3*grid[max(0,i-1)]+unit, hi=3*grid[i]+unit;
        for(int a=1;a<=Q;++a) {
            // Child in (lo/2^a,hi/2^a], or at hi/2^a if i=0.
            int h=int(std::lower_bound(grid.begin(),grid.end(),(hi+(1<<a)-1)>>a)-grid.begin());
            int l=int(std::upper_bound(grid.begin(),grid.end(),lo>>a)-grid.begin());
            first[id(i,a)]=max(1,min(h,l));
            last[id(i,a)]=h;
            assert(0<=h && h<=K+1 && 1<=first[id(i,a)] && first[id(i,a)]<=K+1);
            assert(h-first[id(i,a)]<=2 && (hi>>a)<grid[K]*2);
            if(h>K) assert(a==1 && tail[i]);
        }
    }
    values.assign((K+1)*N,0);
}

static void propose(int sweeps,u32 slack,int warm) {
    vector<u32> row(N);
    for(int step=1;step<=sweeps;++step) {
        // Early overrelaxation is only a speed-up for finding candidate vectors.
        #pragma omp parallel
        {
            u64 buf[Batch];
            for(int i=0;i<=K;++i) {
                int hi=3*grid[i]+unit;
                #pragma omp for schedule(static)
                for(int b=0;b<N;b+=Batch) {
                    int n=min(b+Batch,N);
                    for(int r=b;r<n;++r) buf[r-b]=u64(slack)*P+(P-1);
                    for(int a=1;a<=Q;++a) {
                        int t=id(i,a),h=last[t],l=first[t];
                        if(h==0) break;
                        u32 threshold=u32(u64(hi)<<(Q-a));
                        auto nr=nextR.data()+a*N;
                        auto co=cut.data()+a*N;
                        auto v=values.data()+min(l,K)*N;
                        u64 weight=mul[t];
                        if(l>K) {
                            auto total=weight*tail[i];
                            for(int r=b;r<n;++r) buf[r-b]+=total;
                        } else if(h==l) {
                            for(int r=b;r<n;++r) if(threshold>co[r])
                                buf[r-b]+=weight*v[nr[r]];
                        } else if(h==l+1 && h<=K) {
                            for(int r=b;r<n;++r) if(threshold>co[r]) {
                                int z=nr[r];
                                buf[r-b]+=weight*max(v[z],v[z+N]);
                            }
                        } else {
                            for(int r=b;r<n;++r) if(threshold>co[r]) {
                                int z=nr[r];u32 w=v[z];
                                if(h>l) w=max(w,l==K?tail[i]:v[z+N]);
                                if(h>l+1) w=max(w,l+1==K?tail[i]:v[z+2*N]);
                                buf[r-b]+=weight*w;
                            }
                        }
                    }
                    for(int r=b;r<n;++r) {
                        assert(buf[r-b]/P<12*V);
                        u32 w=u32(buf[r-b]/P);
                        if(step<=warm) {
                            int old=int(values[i*N+r]);
                            w=u32(max(1,int(w)+(int(w)-old)/4));
                        }
                        assert(w>0 && w<12*V);
                        row[r]=w;
                    }
                }
                #pragma omp single
                { std::copy(row.begin(),row.end(),values.begin()+i*N); }
            }
        }
        if(step==1 || step%20==0 || step==sweeps) {
            std::cerr<<"sweep "<<step<<" max heights";
            for(int i=2*B;i<=K;i+=B) {
                auto a=values.data()+i*N;
                std::cerr<<" "<<*std::max_element(a,a+N);
            }
            std::cerr<<"\n";
        }
    }
}

// Re-evaluate using independent modular inverses and interval comparisons.
static u64 checked_edges;
static std::int64_t checked_gap;
static bool verify() {
    u32 minw=*std::min_element(values.begin(),values.end());
    u32 maxw=*std::max_element(values.begin(),values.end());
    assert(minw>0 && maxw<3*V);
    std::cerr<<"values "<<values.size()<<" min "<<minw<<" max "<<maxw<<"\n";
    std::int64_t mingap=std::numeric_limits<std::int64_t>::max();
    u64 edges=0;
    for(int i=0;i<=K;++i) {
        const u64 lo=3*grid[max(0,i-1)]+unit, hi=3*grid[i]+unit;
        // Modulo 3R the inverse of two is (3R+1)/2.
        vector<u64> total(N,0);
        u64 inv=1;
        for(int a=1;a<=Q;++a) {
            const u64 den=1ULL<<a;
            inv=inv*((3*R+1)/2)%(3*R);
            if(hi<=B*den) continue;
            int l=1,h=K;
            while(l<=K && grid[l]*den<=lo && !(lo==hi && grid[l]*den==lo)) ++l;
            while(h>0 && grid[h-1]*den>=hi) --h;
            bool useTail=hi>u64(grid[K])*den;
            assert(!useTail || a==1);
            u64 w=mul[id(i,a)];
            for(int r=0;r<N;++r) {
                u64 y=(3ULL*label(r)+1)*inv%(3*R);
                if(hi*(M/(den*unit))<=height[y]) continue;
                int k=index3(int(y%R));
                assert(k>=0 && k<N && label(k)==y%R);
                u32 v=useTail?tail[i]:0;
                for(int j=l;j<=h;++j) v=max(v,values[j*N+k]);
                assert(v>0);
                total[r]+=w*v;
                ++edges;
            }
        }
        for(int r=0;r<N;++r) {
            std::int64_t gap=std::int64_t(values[i*N+r]*P)-std::int64_t(total[r]);
            mingap=min(mingap,gap);
        }
    }
    std::cerr<<"edges "<<edges<<" gap "<<mingap<<"\n";
    checked_edges=edges;
    checked_gap=mingap;
    return mingap>0;
}

// Correlated upper bound over all heights <=H in a geometric tail.
static vector<u64> cap(const vector<u64>& w) {
    vector<u64> result;
    vector<int> halve(N);
    for(int r=0;r<N;++r) {
        int z=label(r);
        if(z%2) z+=R;
        halve[r]=index3(z/2);
        assert((2*label(halve[r]))%R==label(r));
    }
    for(int i=K-B+1;i<=K;++i) {
        vector<u64> score(N,0);
        for(int j=0;j<=T+1;++j) {
            // When S(r)=sum_j w_j v_j(2^(-j)*r), update via the permutation.
            int offset=(i-j*B)*N;
            for(int r=0;r<N;++r)score[r]+=w[j]*values[offset+r];
            if(j<=T) {
                vector<u64> nxt(N);
                for(int r=0;r<N;++r)nxt[halve[r]]=score[r];
                score.swap(nxt);
            }
        }
        result.push_back(*std::max_element(score.begin(),score.end()));
        if(!stream_table) std::cout<<i<<" "<<result.back()<<"\n";
    }
    return result;
}

#ifdef REPLAY
#include "sharp_replay.h"
#endif

int main(int argc,char**argv) {
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
#ifdef _OPENMP
    omp_set_num_threads(min(6,omp_get_max_threads()));
#endif
    stream_table=argc==5 && std::strcmp(argv[4],"--stream")==0;
    if(argc!=4 && !stream_table) return 1;
    if(std::strcmp(argv[1],"198") || std::strcmp(argv[2],"35") || std::strcmp(argv[3],"65")) return 1;
    setup();
    assert(N==354294 && K==1152 && values.size()==408500982ULL);
    assert((u64(3*grid[K]+unit)<<(Q-1))<=UINT32_MAX);
    vector<u64> w(T+2);
    u64 sum=0;
    for(auto& v:w) {std::cin>>v; assert(std::cin && 0<v && v<=P);sum+=v;}
    assert(std::cin && sum<=2*P);
    std::cin>>std::ws;
    assert(std::cin.eof() && !std::cin.bad());
    propose(198,35,65);
    bool valid=verify();
    if(!valid) return 3;
    auto result=cap(w);
#ifdef REPLAY
    replay(w,result);
#endif
    if(stream_table) {
        // Output precisely the witness for Checked, omitting the auxiliary row.
        // 1152 rows in order, indexed within each row by increasing unit residue.
#ifdef _WIN32
        if(_setmode(_fileno(stdout),_O_BINARY)==-1) return 4;
#endif
        const u32 one=1;
        if(*reinterpret_cast<const unsigned char*>(&one)!=1) return 5;
        for(int i=1;i<=K;++i)
            if(std::fwrite(values.data()+i*N,sizeof(u32),N,stdout)!=size_t(N)) return 6;
        if(std::fflush(stdout)!=0) return 7;
    }
    return 0;
}
