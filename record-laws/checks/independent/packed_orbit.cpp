// Independently audit a stream consisting of the canonical header, the
// full (row-ordered) witness, and the packed (column-ordered) witness.
// Uses the orbit of 2, never the producer's or compact checker's tables.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#if defined(_WIN32)
#include <fcntl.h>
#include <io.h>
#endif
#ifdef NDEBUG
#error Compile with assertions enabled.
#endif

namespace {
using U=std::uint64_t;
using W=std::uint32_t;
using B=unsigned char;
using std::vector;
constexpr int N=354294,R=531441,M=3*R,K=1152;
constexpr U P=1000000000ULL,V=100000000ULL,Scale=U(1)<<29;
constexpr U MaxFields=313677563, Payload=862613299;
constexpr W Mask=(W(1)<<22)-1;
static_assert(sizeof(B)==1 && sizeof(W)==4 && sizeof(U)==8 && sizeof(int)>=4);
static_assert((22*MaxFields+7)/8==Payload && 22*MaxFields%8==2);
struct Orbit {
    int mod, period;
    vector<int> power,exponent;
    explicit Orbit(int m):mod(m),period(2*(m/3)),power(period),exponent(m,-1) {
        int y=1;
        for(int e=0;e<period;e++){
            assert(y%3 && exponent[y]==-1);
            power[e]=y; exponent[y]=e;
            y=2*y%mod;
        }
        assert(y==1);
        for(int r=0;r<mod;r++) assert((r%3==0)==(exponent[r]==-1));
    }
};
const Orbit small(R), big(M);
struct Edge {
    W price,tip;
    int n=0;
    std::array<int,2> cells{};
};
struct GridPoint {
    int mesh=0;
    U rhs=0;
    std::array<Edge,10> edge{};
};
std::array<GridPoint,K+1> grid{};
std::array<W,9> tail{};
std::array<U,K+1> limit{};
vector<int> bySlot,slot(R,-1);
struct Span {
    int first;
    U begin;
};
vector<Span> spans;
vector<U> h29;
int intervalCounts[3]={};

void parameters(){
    grid[0].mesh=128;
    for(int i=1,step=1;i<=K;i++){
        grid[i].mesh=grid[i-1].mesh+step;
        if(i%128==0)step*=2;
    }
    for(auto& g:grid)g.rhs=(3*g.mesh+512)*Scale;
    assert(grid[0].mesh==128 && grid[1024].mesh==32768 && grid[K].mesh==65536);
    assert(grid[1066].rhs==131072*Scale);
    for(int i=1;i<=K;i++){
        auto& g=grid[i];
        U sum=0;
        for(auto& e:g.edge){
            std::cin>>e.price;
            assert(std::cin && e.price>0);
            sum+=e.price;
        }
        assert(sum<2*P);
        for(auto& e:g.edge){
            std::cin>>e.tip;
            assert(std::cin && e.tip<=V);
        }
        for(int k=0;k<10;k++){
            auto& e=g.edge[k];
            const int step=2<<k;
            for(int j=1;j<=K;j++){
                // Intersect open-left intervals in common integer units.
                const U l=std::max(grid[i-1].rhs,Scale*step*grid[j-1].mesh);
                const U r=std::min(g.rhs,Scale*step*grid[j].mesh);
                if(l<r){
                    assert(e.n<2);
                    e.cells[e.n++]=j;
                }
            }
            if(e.n==2)assert(e.cells[1]==e.cells[0]+1);
            intervalCounts[e.n]++;
            assert((e.tip>0)==(k==0 && i>1066));
            if(e.tip)assert(!e.n);
        }
    }
    U sum=0;
    for(auto& t:tail){std::cin>>t;assert(std::cin && t>0);sum+=t;}
    assert(sum<2*P);
    for(int i=1025;i<=K;i++){std::cin>>limit[i];assert(std::cin && limit[i]>0);}
    assert(std::cin.get()=='\n');
    assert(intervalCounts[0]==4821 && intervalCounts[1]==2680 && intervalCounts[2]==4019);
    std::cerr<<"Intersections "<<intervalCounts[0]<<" "<<intervalCounts[1]<<" "<<intervalCounts[2]<<"\n";
}

void predecessors(){
    // Compute scales 44,29,28 side by side. Before maximizing, assert exact
    // divisibility of every legal candidate at scale 44, including losers.
    vector<U> exact(1,0), q29(1,0), q28(1,0);
    std::array<vector<B>,14> argmax;
    int allLong=0;
    for(int d=1;d<=13;d++){
        const int m=int(exact.size())*3;
        const Orbit o(m);
        vector<U> a(m),b(m),c(m);
        argmax[d].resize(m);
        int defects28=0;
        for(int e=0;e<o.period;e++){
            const int y=o.power[e];
            for(int j=d+2;j>0;j--){
                int f=(e+j)%o.period;
                if(f&1)continue;
                const int pred=(o.power[f]-1)/3;
                assert(o.power[f]%3==1 && pred>=0 && pred<m/3);
                const U v=(U(1)<<44)+3*exact[pred];
                assert(v%(U(1)<<j)==0);
                if((v>>j)>a[y]){
                    a[y]=v>>j;
                    argmax[d][y]=B(j);
                }
                b[y]=std::max(b[y],(Scale+3*q29[pred])>>j);
                c[y]=std::max(c[y],((U(1)<<28)+3*q28[pred])>>j);
            }
            assert(a[y]>0 && a[y]==(b[y]<<15));
            if(b[y]!=2*c[y])defects28++;
        }
        U divisor=U(1)<<44;
        for(U z:a) divisor=std::gcd(divisor,z);
        int length=44;
        while(divisor>1){length--;divisor/=2;}
        assert(length==(9*d-1)/4);
        int nlong=0;
        bool found=false;
        std::string expected="2";
        for(int repeat=0;repeat<(d-1)/4;repeat++)expected+="2124";
        expected+=std::string((d-1)%4,'2');
        for(int y=0;y<m;y++)if((a[y]>>(44-length))&1){
            // The old table cannot have this denominator. Recover the exact
            // maximizing history, making sure it has d positive gaps.
            const U old=exact[y%(m/3)];
            assert(a[y]>old);
            int r=y,mod=m,duration=0;
            std::string word;
            for(int n=d;n>0;n--){
                const int gap=argmax[n][r];
                assert(gap>0 && gap<=n+2);
                const U x=U(r)<<gap;
                assert(x%3==1);
                mod/=3;
                r=int((x-1)/3%mod);
                word=std::string(1,"0123456789ABCDEF"[gap])+word;
                duration+=gap;
            }
            assert(duration==length && !r);
            const U gn=a[y]-old, gd=U(m)<<(44-length), fac=std::gcd(gn,gd);
            if(word==expected){
                assert(!found);found=true;
                assert((d<=4 && gn/fac==1 && gd/fac==3) ||
                       (d>=5 && gn/fac==5 && gd/fac==27));
            }
            std::cerr<<"WORD "<<d<<" "<<word<<" "<<y<<" "<<(a[y]>>(44-length))
                     <<" "<<gn/fac<<"/"<<gd/fac<<"\n";
            nlong++;
        }
        assert(nlong>0 && found && (d%4!=1 || nlong==1));
        assert((d==13 && defects28==1) || (d!=13 && defects28==0));
        std::cerr<<"Depth "<<d<<" minimum exponent "<<length<<" longest "<<nlong
                 <<" failures at 28 "<<defects28<<"\n";
        allLong+=nlong;
        if(d==13){
            int y=2855725%m;
            assert(b[y]==148175693 && 2*c[y]!=b[y]);
            assert(exact[y%(m/3)]==(U(288829)<<24));
            std::cerr<<"Endpoint 2855725 residue "<<y<<" b29 "<<b[y]<<" b28 "<<c[y]
                     <<" H12 288829/1048576\n";
        }
        a.swap(exact); b.swap(q29); c.swap(q28);
    }
    std::cerr<<"Longest words through 13 "<<allLong<<"\n";
    h29=std::move(q29);
    assert(h29.size()==M && h29[M-1]==((U(M)-8192)<<16));
}

struct Link {
    int child;
    U cut;
};
std::array<Link,10> links(int r){
    // If 3r+1=2^q, the k-th child has exponent q-1-k.
    std::array<Link,10> out{};
    const int q=big.exponent[3*r+1];
    assert(q>=0 && !(q&1));
    for(int k=0;k<10;k++){
        const int e=(q+big.period-1-k)%big.period;
        const int y=big.power[e];
        assert(small.power[e%N]==y%R);
        const U value=h29[y];
        assert(value<(U(300)<<29));
        out[k]={slot[small.power[e%N]],value<<(10+k)};
        assert(out[k].child>=0 && out[k].child<N);
        if(k)assert(out[k].cut>=out[k-1].cut);
        if(k&1)assert(out[k].cut==out[k-1].cut);
    }
    return out;
}

void make_layout(){
    for(int r=1;r<R;r++) if(small.exponent[r]!=-1){
        slot[r]=int(bySlot.size());
        bySlot.push_back(r);
    }
    assert(int(bySlot.size())==N);
    U count=0,highOff=0,empty=0;
    for(int r:bySlot){
        const auto edge=links(r);
        // Scan in descending order independently of the original binary search.
        int i=K;
        while(i>0 && grid[i].rhs>edge[0].cut)i--;
        assert((i==K)==(r==R-1));
        if(i==K)empty++;
        if(i>1066)highOff+=i-1066;
        spans.push_back({i+1,count});
        count+=K-i;
    }
    assert(count==MaxFields && empty==1 && highOff==145);
    std::cerr<<"Slots "<<count<<" default "<<U(K)*N-count<<" inactive high "<<highOff
             <<" empty "<<empty<<"\n";
}

// One 3-byte field per retained site. Its top bit marks a decoded field.
// Compare against the raw quotient before overwriting with the streamed
// field. Gap and cap checks only read the overwritten fields.
struct Entry {
    B lo,mid,top;
    W get() const {return W(lo)+256*W(mid)+65536*(W(top)&63);}
    void put(W v,bool received){
        assert(v>0 && v<=Mask);
        lo=B(v);mid=B(v>>8);top=B((v>>16)+(received?128:0));
    }
};
static_assert(sizeof(Entry)==3);
vector<Entry> table;

void originals(){
    table.resize(MaxFields);
    vector<B> row(4*N);
    W low=UINT32_MAX, high=0;
    U compared=0, replaced=0;
    for(int i=1;i<=K;i++){
        std::cin.read(reinterpret_cast<char*>(row.data()),std::streamsize(row.size()));
        assert(std::cin && std::cin.gcount()==std::streamsize(row.size()));
        for(int u=0;u<N;u++){
            const B* p=&row[4*u];
            const W x=W(p[0])+(W(p[1])<<8)+(W(p[2])<<16)+(W(p[3])<<24);
            assert(x>=35 && x<35*(Mask+1));
            low=std::min(low,x); high=std::max(high,x);
            const Span s=spans[u];
            if(i<s.first){
                assert((x!=35)==(i>=1067));
                replaced+=x!=35;
            }else{
                const U pos=s.begin+U(i-s.first);
                assert(pos<MaxFields);
                table[pos].put(x/35,false);
                compared++;
            }
        }
    }
    assert(low==35 && high==122803888 && compared==MaxFields && replaced==145);
    std::cerr<<"Original range "<<low<<" "<<high<<" replaced "<<replaced<<"\n";
}

struct BitReader {
    U available=0,buffer=0,bytes=0;
    std::istream& source;
    explicit BitReader(std::istream &s):source(s){}
    W take(){
        while(available<22){
            const int b=source.get();
            assert(0<=b && b<256);
            buffer+=U(b)<<available; available+=8; bytes++;
        }
        W w=W(buffer%4194304);
        buffer/=4194304; available-=22;
        return w;
    }
};
void reduced(){
    BitReader reader(std::cin);
    W lo=UINT32_MAX,hi=0;
    std::array<U,4> phases{};
    U position=0;
    for(int u=0;u<N;u++){
        const auto s=spans[u];
        assert(s.begin==position);
        for(int i=s.first;i<=K;i++){
            const W v=reader.take();
            auto& dest=table[position];
            assert(dest.top<64 && v==dest.get() && v>0 && v<=Mask);
            lo=std::min(lo,v);hi=std::max(hi,v);
            dest.put(v,true);
            phases[(position*22%8)/2]++;
            position++;
        }
    }
    assert(position==MaxFields && lo==79943 && hi==3508682);
    assert(reader.bytes==Payload && reader.available==6 && reader.buffer==0);
    assert(std::cin.get()==std::char_traits<char>::eof() && !std::cin.bad());
    std::cerr<<"Fields compared "<<position<<" range "<<lo<<" "<<hi<<" padding "<<reader.available
             <<" zero bits. Positions 0 2 4 6";
    for(U x:phases)std::cerr<<" "<<x;
    std::cerr<<"\n";
}
inline W value(int i,Span col){
    if(i<col.first)return 35;
    const auto& e=table[col.begin+U(i-col.first)];
    assert(e.top>=128);
    return 35*e.get();
}
void gaps(){
    U least=UINT64_MAX,multiplicity=0,active=0,tests=0,omitted=0,ties=0,zeros=0;
    int row=0,residue=0;
    std::array<U,10> byK{},equal{};
    for(int u=0;u<N;u++){
        const int r=bySlot[u];
        const auto edge=links(r);
        std::array<Span,10> children{};
        for(int k=0;k<10;k++)children[k]=spans[edge[k].child];
        const Span own=spans[u];
        // Inspect all ten terms, including those on omitted rows. Do not
        // use the paired cutoffs or the initial-segment optimization.
        for(int i=1;i<=K;i++){
            const auto& g=grid[i];
            U total=0;
            for(int k=0;k<10;k++){
                tests++;
                if(edge[k].cut>=g.rhs){
                    if(edge[k].cut==g.rhs){equal[k]++;ties++;}
                    continue;
                }
                byK[k]++;active++;
                const auto& e=g.edge[k];
                W height=e.tip;
                for(int j=0;j<e.n;j++)height=std::max(height,value(e.cells[j],children[k]));
                assert(0<height && height<3*V);
                total+=U(height)*e.price;
            }
            const U entry=value(i,own);
            assert(0<entry && entry<3*V && total<entry*P);
            if(i<own.first){
                assert(!total && entry==35);
                omitted++;
                continue;
            }
            const U gap=entry*P-total;
            if(gap<least){least=gap;multiplicity=0;row=i;residue=r;}
            if(gap==least)multiplicity++;
            zeros+=!total;
        }
    }
    std::cerr<<"Gap minimum "<<least<<" multiplicity "<<multiplicity<<" example i,r "<<row<<","<<residue
             <<" zero active outlays "<<zeros<<"\n";
    std::cerr<<"Terms "<<tests<<" active "<<active<<" ties "<<ties<<" omitted "<<omitted<<"\n";
    std::cerr<<"Active by k";for(U t:byK)std::cerr<<" "<<t;std::cerr<<"\n";
    std::cerr<<"Ties by k";for(U t:equal)std::cerr<<" "<<t;std::cerr<<"\n";
    assert(tests==4081466880ULL && active==1535665094 && ties==1365432 && omitted==94469125);
    assert(least==1479539907 && multiplicity==9 && zeros==0);
}
void caps(){
    U checks=0,minimum=UINT64_MAX;
    int critical=0;
    std::array<U,K+1> top{};
    std::array<int,K+1> arg{};
    for(int e=0;e<N;e++){
        std::array<Span,9> target{};
        for(int k=0;k<9;k++)target[k]=spans[slot[small.power[(e+N-k)%N]]];
        for(int i=1025;i<=K;i++){
            U cost=0;
            for(int k=8;k>=0;k--)cost+=U(value(i-128*k,target[k]))*tail[k];
            assert(cost%35==0 && cost<=1584962499ULL*V);
            const U rem=1584962499ULL*V-cost;
            const U a=25*grid[i-1].mesh;
            // Compare the original inequality by an exact Euclidean split.
            assert((rem/P)*a+((rem%P)*a)/P>=29*512*V);
            if(cost>top[i]){top[i]=cost;arg[i]=small.power[e];}
            checks++;
        }
    }
    for(int i=1025;i<=K;i++){
        assert(top[i]>0 && top[i]<=limit[i]);
        if(limit[i]-top[i]<minimum){minimum=limit[i]-top[i];critical=i;}
        std::cout<<"CAP "<<i<<" "<<top[i]<<"\n";
    }
    assert(checks==45349632 && minimum==7366897116550ULL && critical==1025);
    std::cerr<<"Cap comparisons "<<checks<<" headroom "<<minimum<<" at "<<critical
             <<" maximizing residue "<<arg[critical]<<"\n";
}
}
int main(int argc,char** argv){
#if defined(_WIN32)
    if(_setmode(_fileno(stdin),_O_BINARY)==-1)return 2;
#endif
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    bool setup=argc==2 && std::string(argv[1])=="--setup";
    if(argc!=1 && !setup)return 2;
    parameters();predecessors();make_layout();
    if(setup){std::cerr<<"SETUP PASS. No witness read.\n";return 0;}
    originals();reduced();gaps();caps();
    std::cout.flush();assert(std::cout);
    std::cerr<<"STREAM PASS\n";
}
