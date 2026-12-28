// Independent comparison of the streamed Section 6 witness. No project code.
// Use the unit orbit 1,2,...,2^e,... modulo 3^d throughout.
// Gap sums are accumulated in order of the residue 3u+1=2^q (mod 3^13).
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <limits>
#include <vector>
#include <cstdint>
#include <cstdio>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
using namespace std;
using Wide=uint64_t;
using Word=uint32_t;
constexpr int N=354294, R=531441, H=1152, P=1000000000, V=100000000;
constexpr Wide D=Wide{1}<<44;
struct UnitOrbit {
    int modulus, length;
    vector<int> byExponent, exponent;
    explicit UnitOrbit(int m):modulus(m),length(m/3*2),byExponent(length),exponent(m,-1){
        int x=1;
        for(int e=0;e<length;e++){
            assert(x%3!=0 && exponent[x]<0);
            byExponent[e]=x; exponent[x]=e; x=x*2%m;
        }
        assert(x==1);
        for(int y=0;y<m;y++)assert((y%3==0)==(exponent[y]<0));
    }
};
static vector<Wide> heights(){
    vector<Wide> old(1,0);
    for(int j=0;j<13;j++){
        const int m=int(old.size())*3;
        UnitOrbit seq(m);
        vector<Wide> h(m,0), cash(seq.length,0);
        for(int q=0;q<seq.length;q+=2){
            const int s=seq.byExponent[q];
            assert(s%3==1);
            cash[q]=D+3*old[(s-1)/3];
        }
        for(int e=0;e<seq.length;e++){
            // Sweep the possible future positions in descending order.
            // Adding one to the exponent multiplies the unit by two.
            Wide best=0;
            for(int a=j+3;a>=1;a--)
                best=max(best,cash[(e+a)%seq.length]>>a);
            assert(best>=D/4 && best<300*D);
            h[seq.byExponent[e]]=best;
        }
        old.swap(h);
        cerr<<"pre depth "<<j+1<<", maximum "<<*max_element(old.begin(),old.end())<<"\n";
    }
    return old;
}
struct Link { Wide cutoff; int index; };
struct Parent { int e, q; };
struct Parameters {
    array<Word,10> M{}, high{};
    Wide limit=0;
};
int main(){
#ifdef _WIN32
    assert(_setmode(_fileno(stdin),_O_BINARY)!=-1);
#endif
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    UnitOrbit units(R), units3(3*R);
    auto h=heights();
    // Enumerate q by residue classes of powers of two modulo 9.
    vector<Parent> parent;
    vector<bool> seen(N,false);
    for(int q=0;q<3*N;q++){
        const int x=units3.byExponent[q];
        if(x%9!=4 && x%9!=7) continue;
        const int e=units.exponent[(x-1)/3];
        assert(e>=0 && e<N && !seen[e]); seen[e]=true;
        parent.push_back({e,q});
    }
    assert(parent.size()==N);
    array<vector<Link>,10> arc;
    Wide overflow_links=0;
    for(int k=0;k<10;k++){
        const int bits=10+k; // d_(k+1) = 2^(10+k)
        for(auto row:parent){
            const int e=(row.q+3*N-k-1)%(3*N);
            const int y=units3.byExponent[e];
            assert(y%R==units.byExponent[e%N]);
            const Wide z=h[y];
            const bool overflow=z>>(64-bits);
            overflow_links+=overflow;
            arc[k].push_back({overflow?UINT64_MAX:(z<<bits),e%N});
        }
    }
    cerr<<"Links requiring >64 bits for b*d_a "<<overflow_links<<"\n";
    int mesh[H+1], wall[H+1];
    mesh[0]=128;
    for(int i=1,inc=1;i<=H;i++){
        mesh[i]=mesh[i-1]+inc;
        if(i%128==0)inc*=2;
    }
    for(int i=0;i<=H;i++)wall[i]=mesh[i]*3+512;
    assert(mesh[H]==65536 && wall[H]==197120);
    array<Parameters,H+1> pp{};
    for(int i=1;i<=H;i++){
        Wide sum=0;
        for(auto &m:pp[i].M){cin>>m; sum+=m;}
        assert(sum<2*P);
        for(auto &t:pp[i].high){cin>>t;assert(t<=V);}
    }
    array<Word,9> tail{};
    for(auto &m:tail)cin>>m;
    for(int i=1025;i<=H;i++)cin>>pp[i].limit;
    assert(cin.get()=='\n');
    vector<vector<Word>> table(H+1);
    vector<unsigned char> input(4*N);
    Word lo=UINT32_MAX, hi=0;
    for(int i=1;i<=H;i++){
        auto &row=table[i]; row.resize(N);
        cin.read(reinterpret_cast<char*>(input.data()),streamsize(input.size()));
        assert(cin && cin.gcount()==streamsize(input.size()));
        int p=0;
        for(int r=0;r<R;r++) if(units.exponent[r]>=0){
            Word v=0;
            for(int j=3;j>=0;j--)v=(v<<8)+input[p+j];
            assert(v>0 && v<3*V); p+=4;
            lo=min(lo,v); hi=max(hi,v);
            row[units.exponent[r]]=v;
        }
        assert(p==4*N);
    }
    assert(cin.get()==EOF && !cin.bad());
    cerr<<"Range "<<lo<<" "<<hi<<"\n";
    Wide count=0, active=0, equal=0, positive=0, extra=0, smallest=UINT64_MAX;
    int firstI=0,firstU=0;
    array<Wide,10> activeK{}, equalK{};
    vector<Wide> spend(N);
    int crossing=0;
    array<int,8> overlap{};
    for(int i=1;i<=H;i++){
        fill(spend.begin(),spend.end(),0);
        for(int k=0;k<10;k++){
            const int factor=2<<k;
            // Nonempty intersection iff maximum of both left endpoints
            // is strictly less than minimum of both right endpoints.
            vector<const Word*> choices;
            for(int j=1;j<=H;j++)
                if(max(wall[i-1],factor*mesh[j-1])<min(wall[i],factor*mesh[j]))
                    choices.push_back(table[j].data());
            assert(choices.size()<overlap.size()); overlap[choices.size()]++;
            const Word bonus=pp[i].high[k], coeff=pp[i].M[k];
            assert((bonus>0)==(wall[i]>mesh[H]*factor));
            if(bonus>0 && !choices.empty())crossing++;
            const Wide target=D*wall[i];
            const auto &links=arc[k];
            for(int q=0;q<N;q++){
                count++;
                const Link link=links[q];
                if(link.cutoff>=target){
                    if(link.cutoff==target){equal++;equalK[k]++;}
                    continue;
                }
                active++; activeK[k]++;
                Word z=bonus;
                for(auto row:choices)z=max(z,row[link.index]);
                if(z>0)positive++;
                assert(z<3*V);
                spend[q]+=Wide(z)*coeff;
            }
        }
        for(int q=0;q<N;q++){
            const int e=parent[q].e;
            const Wide credit=Wide(P)*table[i][e];
            if(credit<=spend[q]){
                cerr<<"FAIL gap at i "<<i<<" unit "<<units.byExponent[e]<<"\n";
                return 1;
            }
            const Wide gap=credit-spend[q];
            if(gap<smallest){firstI=i;firstU=units.byExponent[e];smallest=gap;extra=0;}
            if(gap==smallest)extra++;
        }
    }
    cerr<<"Gap terms "<<count<<" active "<<active<<" positive "<<positive<<" equal "<<equal
        <<" min "<<smallest<<" (multiplicity "<<extra<<", e.g. i,u "<<firstI<<","<<firstU<<")\n";
    cerr<<"Active by k ";for(auto n:activeK)cerr<<n<<" ";cerr<<"\n";
    cerr<<"Cutoff equality by k ";for(auto n:equalK)cerr<<n<<" ";cerr<<"\n";
    cerr<<"Number of cells met histogram ";for(auto n:overlap)cerr<<n<<" ";cerr<<"crossings "<<crossing<<"\n";
    Wide capcount=0;
    for(int i=1025;i<=H;i++){
        const Wide a=25*mesh[i-1];
        Wide top=0;
        int best=-1;
        for(int e=0;e<N;e++){
            Wide z=0;
            for(int k=8;k>=0;k--){
                z+=Wide(table[i-128*k][(e-k+N)%N])*tail[k];
            }
            assert(z<=1584962499ULL*V);
            const Wide surplus=1584962499ULL*V-z;
            // Exact check of a * surplus >= 29 * 512 * P * V using one
            // Euclidean split. No reliance on the supplied floor limit.
            assert(a*(surplus/P)+a*(surplus%P)/P>=29ULL*512*V);
            if(z>top){top=z;best=e;}
            capcount++;
        }
        assert(top<=pp[i].limit);
        if(i==1025)cerr<<"Cap row 1025 extremizing unit "<<units.byExponent[best]<<"\n";
        cout<<"CAP "<<i<<" "<<top<<"\n";
    }
    cerr<<"Cap tests "<<capcount<<"\n";
    assert(count==4081466880ULL && active==1535665094ULL);
    assert(smallest==35000000000ULL && lo==35 && hi==122803888);
    assert(capcount==45349632ULL);
    return 0;
}
