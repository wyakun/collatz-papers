// Produce and check a second witness using a 22-bit entry only when the
// first cutoff is passed. Standard input as in integer_check.cpp. Standard
// output is the packed witness, with diagnostic counts sent to standard error.
// The input table is streamed once. The verifier uses the packed data only.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <climits>
#include <cstring>
#include <iostream>
#include <vector>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
#ifdef NDEBUG
#error Assertions must remain enabled.
#endif

namespace {
using W = std::uint32_t;
using U = std::uint64_t;
constexpr int N=354294, R=531441, H=1152, M=1594323;
constexpr W factor=35, P=1000000000, V=100000000, mask=(W(1)<<22)-1;
#ifdef SCALE38
constexpr U D=U(1)<<38;
#else
constexpr U D=U(1)<<29;
#endif
constexpr int mesh(int i) { return (128+i%128)<<(i/128); }
constexpr U wall(int i) { return 3*mesh(i)+512; }
constexpr int slot(int r) { return r-1-r/3; }
constexpr int half(int y) { return (y+(y%2)*M)/2; }

struct Term {
    W coeff=0, tip=0;
    int lo=0, hi=0;
};
struct Column {
    int residue;
    U base;
    std::array<int,5> first;
    std::array<int,10> dest;
};

std::array<std::array<Term,10>,H+1> terms{};
std::array<W,9> T{};
std::array<U,H+1> limit{};
std::vector<Column> columns(N);
std::vector<unsigned char> bytes;
U nentries=0;

// Find the one or two grid intervals met by each child (or none).
void parameters() {
    std::array<W,3> lengths{};
    for(int i=1;i<=H;i++){
        U sum=0;
        for(auto& t:terms[i]){
            std::cin>>t.coeff;
            assert(t.coeff>0);
            sum+=t.coeff;
        }
        assert(sum<2*U(P));
        for(auto& t:terms[i]) {
            std::cin>>t.tip;
            assert(t.tip<=V);
        }
        for(int k=0;k<10;k++){
            auto& t=terms[i][k];
            for(int j=1;j<=H;j++){
                if((U(mesh(j-1))<<(k+1))>=wall(i) ||
                   (U(mesh(j))<<(k+1))<=wall(i-1)) continue;
                if(!t.lo)t.lo=j;
                else assert(t.lo+1==j);
                t.hi=j;
            }
            lengths[t.lo ? t.hi+1-t.lo : 0]++;
        }
    }
    U sum=0;
    for(auto& t:T){std::cin>>t;sum+=t;}
    assert(sum<=2*U(P));
    for(int i=1025;i<=H;i++){
        std::cin>>limit[i];
        assert(limit[i]>0 && limit[i]<(U(1)<<60));
    }
    assert(std::cin.get()=='\n');
    std::cerr<<"Intervals for 0,1,2 cells "<<lengths[0]<<" "<<lengths[1]<<" "<<lengths[2]<<"\n";
}

std::vector<U> precursor(){
    std::vector<U> h(1);
    for(int j=0;j<13;j++){
        int m=3*int(h.size());
        std::vector<U> next(m);
        for(int y=0;y<m;y++){
            U t=y;
            for(int a=1;a<=j+3;a++){
                t=t*2%m;
                if(t%3==1) next[y]=std::max(next[y],(D+3*h[(t-1)/3])>>a);
            }
            assert(next[y]<300*D);
        }
        h.swap(next);
    }
    return h;
}

void layout(){
    const auto h=precursor();
    assert(h.size()==M);
    for(int r=0,u=0;r<R;r++)if(r%3){
        assert(slot(r)==u);
        auto& c=columns[u++];
        c.residue=r;
        c.base=nentries;
        int y=3*r+1;
        // The quantity 2^(k+1)*h[y] is monotone in k. Cancellation
        // avoids forming it at full precision before the comparison.
        for(int k=0;k<10;k++){
            y=half(y);
            c.dest[k]=slot(y%R);
            assert(y%3 && c.dest[k]>=0 && c.dest[k]<N);
            const U scale=D>>(10+k);
            int lo=1,hi=H+1;
            while(lo<hi){
                int mid=(lo+hi)/2;
                if(h[y]<wall(mid)*scale)hi=mid;
                else lo=mid+1;
            }
            if(k&1)assert(lo==c.first[k/2]);
            else c.first[k/2]=lo;
        }
        assert(std::is_sorted(c.first.begin(),c.first.end()));
        assert((c.first[0]==H+1)==(r==R-1));
        nentries+=H+1-c.first[0];
    }
    std::cerr<<"Stored "<<nentries<<" omitted "<<U(H)*N-nentries<<" width 22\n";
    assert(nentries==313677563);
    // Three unused bytes permit a four-byte read at the last offset.
    bytes.resize((22*nentries+7)/8+3,0);
}

U position(int i,const Column& c){
    assert(i>=c.first[0] && i<=H);
    return 22*(c.base+U(i-c.first[0]));
}

W fetch(int i,int u){
    const Column& c=columns[u];
    if(i<c.first[0])return factor;
    U pos=position(i,c);
    W x;
    std::memcpy(&x,bytes.data()+pos/8,sizeof(x));
    return factor*((x>>(pos%8))&mask);
}

void encode(){
    std::vector<W> row(N);
    U writes=0, replaced=0;
    W low=mask,high=0;
    for(int i=1;i<=H;i++){
        std::cin.read(reinterpret_cast<char*>(row.data()),N*sizeof(W));
        assert(std::cin && std::cin.gcount()==N*sizeof(W));
        for(int u=0;u<N;u++){
            const Column& c=columns[u];
            W x=row[u]/factor;
            assert(x>=1 && x<=mask);
            if(i<c.first[0]){
                replaced+=row[u]!=factor;
                continue;
            }
            low=std::min(low,x); high=std::max(high,x);
            U pos=position(i,c);
            W w;
            std::memcpy(&w,bytes.data()+pos/8,sizeof(w));
            assert((w & (mask<<(pos%8)))==0);
            w|=x<<(pos%8);
            std::memcpy(bytes.data()+pos/8,&w,sizeof(w));
            writes++;
        }
    }
    assert(std::cin.get()==EOF && !std::cin.bad() && writes==nentries);
    std::cerr<<"Quotient range "<<low<<" "<<high<<" inactive replacements "<<replaced<<"\n";
}

void gaps(){
    U checked=0,active=0,smallest=UINT64_MAX;
    W lo=UINT32_MAX, hi=0;
    for(int u=0;u<N;u++){
        const Column& c=columns[u];
        for(int i=c.first[0];i<=H;i++){
            U total=0;
            for(int k=0;k<10 && c.first[k/2]<=i;k++){
                const Term& t=terms[i][k];
                W x=t.tip;
                if(t.lo){
                    x=std::max(x,fetch(t.lo,c.dest[k]));
                    if(t.hi!=t.lo)x=std::max(x,fetch(t.hi,c.dest[k]));
                }
                total+=U(x)*t.coeff;
                active++;
            }
            W value=fetch(i,u);
            assert(value>0 && value<3*V);
            lo=std::min(lo,value); hi=std::max(hi,value);
            U credit=U(P)*value;
            assert(total<credit);
            smallest=std::min(smallest,credit-total);
            checked++;
        }
    }
    std::cerr<<"Gap checks "<<checked<<" active terms "<<active<<" smallest gap "<<smallest<<"\n";
    std::cerr<<"Active values "<<lo<<" "<<hi<<"\n";
    assert(checked==nentries && active==1535665094);
}

void caps(){
    U tested=0,margin=UINT64_MAX;
    int arg=0;
    std::array<U,H+1> maxima{};
    for(const auto& c:columns){
        int r=c.residue;
        std::array<int,9> idx{};
        for(auto& x:idx) {
            x=slot(r%R);
            r=half(r);
        }
        for(int i=1025;i<=H;i++){
            U cost=0;
            for(int k=0;k<9;k++)cost+=U(T[k])*fetch(i-128*k,idx[k]);
            assert(cost<=limit[i]);
            maxima[i]=std::max(maxima[i],cost);
            tested++;
        }
    }
    for(int i=1025;i<=H;i++){
        std::cerr<<"CAP "<<i<<" "<<maxima[i]<<"\n";
        if(limit[i]-maxima[i]<margin){margin=limit[i]-maxima[i];arg=i;}
    }
    assert(tested==45349632);
    std::cerr<<"Cap checks "<<tested<<" headroom "<<margin<<" at "<<arg<<"\n";
}
}

int main(){
#ifdef _WIN32
    if(_setmode(_fileno(stdin),_O_BINARY)==-1 || _setmode(_fileno(stdout),_O_BINARY)==-1)return 2;
#endif
    static_assert(CHAR_BIT==8 && sizeof(U)==8 && sizeof(W)==4 && sizeof(int)>=4);
    const W one=1;
    assert(*reinterpret_cast<const unsigned char*>(&one)==1);
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    parameters();
    layout();
    encode();
    gaps();
    caps();
    const U size=(22*nentries+7)/8;
    assert(size+3==bytes.size());
    if(22*nentries%8)assert((bytes[size-1]>>(22*nentries%8))==0);
    for(U j=0;j<size;j+=(U(1)<<20)){
        auto len=std::streamsize(std::min(size-j,U(1)<<20));
        std::cout.write(reinterpret_cast<const char*>(bytes.data()+j),len);
        assert(std::cout);
    }
    std::cout.flush();
    assert(std::cout);
    std::cerr<<"Packed bytes "<<size<<"\n";
    return 0;
}
