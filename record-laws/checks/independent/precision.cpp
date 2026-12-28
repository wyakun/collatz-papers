// Diagnostic distinction between exact intercepts and unchanged cutoffs.
// No large witness is required. For scales below 2^19 use the literal
// inequality with both sides multiplied, never the cancelled quotient.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Compile with assertions enabled.
#endif

namespace {
using U=std::uint64_t;
constexpr int M=1594323,R=531441;
int mesh(int i) { return (128+i%128)*(1<<(i/128)); }
using Wall=std::array<U,1152>;
Wall walls(){
    Wall a{};
    for(int i=1;i<=1152;i++)a[i-1]=3*mesh(i)+512;
    return a;
}
const Wall w=walls();
std::vector<U> values(int precision){
    // Scatter from each predecessor to every image. No table at another
    // precision is used to generate these rounded values.
    std::vector<U> prev(1);
    const U D=U(1)<<precision;
    for(int j=0;j<13;j++){
        int size=int(prev.size())*3;
        std::vector<U> curr(size);
        for(int r=0;r<size/3;r++){
            U v=D+3*prev[r];
            int x=3*r+1;
            for(int k=0;k<j+3;k++){
                x=(x+size*(x%2))/2;
                v/=2;
                if(v>curr[x])curr[x]=v;
            }
        }
        prev.swap(curr);
    }
    for(U t:prev)assert(t<300*D);
    return prev;
}
int off(U z){return int(std::upper_bound(w.begin(),w.end(),z)-w.begin());}
void report(int m,const std::vector<U>& exact){
    const auto floor=values(m);
    int cells=0,excess=0,wrong=0;
    U terms=0;
    int rr=-1,aa=-1,yy=-1,ii=-1;
    for(int y=0;y<M;y++){
        assert((floor[y]<<(29-m))<=exact[y]);
        if((floor[y]<<(29-m))!=exact[y])cells++;
        if(floor[y]!=(exact[y]>>(29-m)))excess++;
    }
    for(int r=1;r<R;r++)if(r%3){
        int t=3*r+1;
        for(int a=1;a<=10;a++){
            t=(t+(t%2)*M)/2;
            // Parent rows i start with i=1. The two offs are the exact
            // numbers of leading rows where the literal inequality fails.
            const U ex=(exact[t]<<(9+a))>>29;
            const U alt=(floor[t]<<(9+a))>>m;
            if(ex==alt)continue;
            int lo=off(alt), hi=off(ex);
            assert(lo<=hi);
            if(hi>lo){
                wrong++;terms+=hi-lo;
                if(rr<0){rr=r;aa=a;yy=t;ii=lo+1;}
            }
        }
    }
    assert((terms==0)==(m>=19));
    assert((cells==0)==(m==29));
    if(m==19)assert(cells==291320 && excess==57353);
    if(m==18)assert(terms==30 && wrong==30);
    std::cout<<m<<" "<<cells<<" "<<excess<<" "<<wrong<<" "<<terms;
    if(rr>=0){
        const U ll=(floor[yy]<<(9+aa));
        const U rrhs=w[ii-1]<<m;
        const U real=(exact[yy]<<(9+aa));
        const U truth=w[ii-1]<<29;
        assert(ll<rrhs && real>=truth);
        std::cout<<" i="<<ii<<" r="<<rr<<" a="<<aa<<" y="<<yy
                 <<" at m "<<ll<<"<"<<rrhs<<" at 29 "<<real<<">="<<truth;
    }
    std::cout<<"\n";
}
}
int main(){
    auto exact=values(29);
    const auto large=values(44);
    for(int y=0;y<M;y++)assert((exact[y]<<15)==large[y]);
    std::cout<<"m mismatch_cells below_exact_floor wrong_cutoffs flipped_terms first_example\n";
    for(int m=29;m>=0;m--)report(m,exact);
    std::cout<<"PASS\n";
}
