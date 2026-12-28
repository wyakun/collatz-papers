// Direct implementation of Weights/Arithmetic.lean. No producer code is included.
// Protocol: one ASCII header (integer_input.py --header), then little-endian
// uint32 entries in row-major order. All large products in Checked.cap have
// already been divided out, using arbitrary precision in integer_input.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
#ifdef NDEBUG
#error Assertions are required.
#endif

namespace {
using U = std::uint64_t;
using W = std::uint32_t;
constexpr U den=1000000000, val=100000000, cutoff=U(1)<<44;
constexpr int rows=1152, R=531441, units=354294, mod=3*R;
constexpr int mesh(int i) { return (128+i%128)*(1<<(i/128)); }
constexpr U wall(int i) { return 3*mesh(i)+512; }
constexpr U div_at(int a) { return U(512)<<a; }
constexpr int half(int r) { return ((r+(r%2)*mod)/2)%mod; }
constexpr int slot(int r) { return r-1-r/3; }

std::array<std::array<U,10>,rows+1> coefficient{}, tip{};
std::array<U,9> tail_weight{};
std::array<U,rows+1> limit{};
static_assert(sizeof(U)==8 && sizeof(W)==4 && sizeof(int)>=4);
std::vector<W> v;
std::vector<U> pre{0};

void read_input() {
#ifdef _WIN32
    if(_setmode(_fileno(stdin),_O_BINARY)==-1) std::exit(2);
#endif
    const W one=1;
    assert(*reinterpret_cast<const unsigned char*>(&one)==1);
    std::string header;
    std::getline(std::cin, header);
    std::istringstream s(header);
    for(int i=1;i<=rows;i++) {
        U total=0;
        for(auto& x:coefficient[i]) {
            s>>x;
            assert(s && x>0 && x<2*den);
            total+=x;
        }
        assert(total<2*den);
        for(auto& x:tip[i]) {
            s>>x;
            assert(s && x<=val);
        }
    }
    U total=0;
    for(auto& x:tail_weight) {
        s>>x;
        assert(s && x<=den);
        total+=x;
    }
    assert(total<=2*den);
    for(int i=1025;i<=rows;i++) {
        s>>limit[i];
        assert(s && 0<limit[i] && limit[i]<(U(1)<<60));
    }
    s>>std::ws;
    assert(s.eof());
    v.resize(rows*units);
    for(int j=0;j<rows;j++) {
        std::cin.read(reinterpret_cast<char*>(&v[j*units]),units*sizeof(W));
        assert(std::cin);
    }
    assert(std::cin.peek()==std::char_traits<char>::eof() && !std::cin.bad());
    auto bounds=std::minmax_element(v.begin(),v.end());
    assert(*bounds.first>0 && *bounds.second<3*val);
    std::cerr<<"Checked entries "<<v.size()<<" range "<<*bounds.first<<" "<<*bounds.second<<"\n";
}

void compute_pre() {
    for(int n=0;n<13;n++) {
        std::vector<U> next(3*pre.size());
        for(U y=0;y<next.size();y++) {
            U z=0;
            for(int a=1;a<=n+3;a++) {
                U d=U(1)<<a;
                if(d*y%3==1) {
                    U t=(d*y-1)/3%pre.size();
                    z=std::max(z,(cutoff+3*pre[t])/d);
                }
            }
            assert(z<300*cutoff);
            next[y]=z;
        }
        pre.swap(next);
    }
    assert(pre.size()==mod);
}

void check_gap() {
    U active=0, tests=0, smallest=UINT64_MAX;
    // Cache the residue iteration once per (k,r). No inverse tables needed.
    std::vector<int> target(10*units);
    int next=0;
    for(int r=0;r<R;r++) if(r%3) {
        assert(slot(r)==next);
        next++;
        int y=3*r+1;
        for(int k=0;k<10;k++) {
            y=half(y);
            assert(y%3 && 0<=slot(y%R) && slot(y%R)<units);
            target[k*units+slot(r)]=y;
        }
    }
    assert(next==units);
    for(int i=1;i<=rows;i++) {
        std::vector<U> outlay(units);
        for(int k=0;k<10;k++) {
            int a=k+1;
            // The factor div_at(a) divides cutoff. Cancel before comparing.
            assert(cutoff%div_at(a)==0);
            U upper=wall(i)*(cutoff/div_at(a));
            std::vector<int> offsets;
            for(int j=0;j<rows;j++)
                if((U(mesh(j))<<a)<wall(i) && wall(i-1)<(U(mesh(j+1))<<a))
                    offsets.push_back(j*units);
            for(int u=0;u<units;u++) {
                tests++;
                int y=target[k*units+u];
                if(pre[y]>=upper) continue;
                active++;
                int b=slot(y%R);
                U cost=tip[i][k];
                for(int off:offsets) cost=std::max(cost,U(v[off+b]));
                outlay[u]+=coefficient[i][k]*cost;
            }
        }
        for(int u=0;u<units;u++) {
            U available=den*v[(i-1)*units+u];
            assert(outlay[u]<available);
            smallest=std::min(smallest,available-outlay[u]);
        }
    }
    assert(tests==U(10)*rows*units);
    std::cerr<<"Checked.gap "<<rows*units<<" terms "<<tests
             <<" active "<<active<<" smallest gap "<<smallest<<"\n";
}

void check_cap() {
    U count=0;
    for(int i=1025;i<=rows;i++) {
        U high=0;
        for(int r=0;r<R;r++) if(r%3) {
            int y=r;
            U b=0;
            for(int k=0;k<9;k++) {
                b+=tail_weight[k]*v[(i-k*128-1)*units+slot(y%R)];
                y=half(y);
            }
            assert(b<=limit[i]);
            high=std::max(high,b);
            count++;
        }
        std::cout<<i<<" "<<high<<"\n";
    }
    assert(count==U(128)*units);
    std::cerr<<"Checked.cap "<<count<<"\n";
}
}

int main() {
    read_input();
    compute_pre();
    check_gap();
    check_cap();
    return 0;
}
