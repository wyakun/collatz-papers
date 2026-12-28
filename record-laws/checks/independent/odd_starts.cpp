// Independent direct enumeration of all possible least odd starts through n=9.
// No recurrence over ternary endpoints, no inverse coding, no intercept pruning.
#include <vector>
#include <iostream>
#include <cstdint>
#include <cassert>
#include <algorithm>
using U=std::uint64_t;
struct Candidate {
    U scaled=0, x=0, y=0;
    int t=0;
};
int main(){
    constexpr int D=9,K=3*D-1;
    U M[D+1]={1};
    std::vector<Candidate> layer[D+1];
    U counts[D+1]={};
    for(int d=1;d<=D;d++){M[d]=3*M[d-1];layer[d].resize(M[d]);}
    for(U x=1;x<(U(1)<<(K+1));x+=2){
        U y=x;
        int t=0;
        for(int n=1;n<=D;n++){
            assert(y&1);
            y=3*y+1;
            do{y/=2;t++;}while(!(y&1));
            if(t+(D-n)>K)break;         // impossible to regain a feasible duration
            if(t>=3*n || x>=(U(2)<<t))continue;
            assert(y<2*M[n] && (y<<t)>M[n]*x);
            const U h=((y<<t)-M[n]*x)<<(K-t);
            Candidate &c=layer[n][y%M[n]];
            assert(h!=c.scaled);
            if(h>c.scaled)c={h,x,y,t};
            counts[n]++;
        }
    }
    std::vector<U> last(1,0);
    for(int n=1;n<=D;n++){
        std::vector<U> current(M[n]);
        int cnt=0;
        for(U r=0;r<M[n];r++){
            auto c=layer[n][r]; U old=last[r%M[n-1]];
            current[r]=std::max(c.scaled,old);
            if(c.scaled>old){
                std::cout<<n<<" "<<r<<" "<<c.x<<" "<<c.y<<" "<<c.t<<" "<<c.scaled<<" "<<old<<"\n";
                cnt++;
            }
        }
        std::cerr<<"Depth "<<n<<": "<<counts[n]<<" least starts, "<<cnt<<" records\n";
        last.swap(current);
    }
    return 0;
}
