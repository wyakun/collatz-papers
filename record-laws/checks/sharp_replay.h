// Optional second check, included by sharp_grid.cpp under -DREPLAY.
// Enumerate from the child rather than from the parent. Do not use the
// first check's intercept arrays, interval arrays, cutoffs or residue maps.
static void replay(const vector<u64>& coefficients, const vector<u64>& reported) {
    constexpr u64 scale=1ULL<<42;
    vector<u64> h(1,0);
    int m=1;
    for(int step=1;step<=D;++step) {
        vector<u64> f(3*m,0);
        for(int x=0;x<m;++x) {
            int y=3*x+1;
            for(int a=1;a<=step+2;++a) {
                y=(y+3*m*(y&1))/2;
                f[y]=max(f[y],(scale+3*h[x])/(u64(1)<<a));
            }
        }
        m*=3;
        h.swap(f);
    }
    assert(m==3*R);
    vector<int> residues,rank(R,-1);
    for(int a=0;a<R;++a) if(a%3) {
        rank[a]=int(residues.size());
        residues.push_back(a);
    }
    assert(int(residues.size())==N);
    vector<u64> t(K+1);
    for(int i=0;i<=K;++i) {
        t[i]=(scale/4+u64(i%B)*(scale/(4*B)))<<(i/B);
        assert(t[i]==u64(grid[i])*(scale/unit));
    }
    vector<int> source(Q*N),target(Q*N);
    for(int a=1;a<=Q;++a) {
        vector<int> used(N);
        int count=0;
        for(int y=1;y<3*R;++y) {
            u64 three_x=((u64(y)<<a)-1)%(3*R);
            if(three_x%3 || three_x%9==0) continue;
            int x=rank[three_x/3];
            assert(x>=0 && used[x]++==0 && y%3);
            assert(count<N);
            int j=(a-1)*N+count++;
            source[j]=x;
            target[j]=y;
        }
        assert(count==N);
    }
    std::int64_t gap=INT64_MAX;
    u64 count=0;
    for(int i=0;i<=K;++i) {
        vector<u64> costs(N);
        for(int a=1;a<=Q;++a) {
            u64 l=(3*t[i?i-1:0]+scale)>>a;
            u64 u=(3*t[i]+scale)>>a;
            if(u<=scale/4) continue;
            vector<int> cells;
            for(int j=1;j<=K;++j)
                if(u>t[j-1] && (l<t[j] || (!i && l==t[j]))) cells.push_back(j*N);
            u32 high=u>t.back()?tail[i]:0;
            u64 w=mul[id(i,a)];
            for(int j=(a-1)*N;j<a*N;++j) {
                int y=target[j];
                if(h[y]>=u) continue;
                int r=rank[y%R];
                u32 z=high;
                for(int off:cells) z=max(z,values[off+r]);
                assert(z>0);
                costs[source[j]]+=w*z;
                ++count;
            }
        }
        for(int j=0;j<N;++j) {
            std::int64_t c=std::int64_t(values[i*N+j]*P)-std::int64_t(costs[j]);
            gap=min(gap,c);
        }
    }
    assert(gap>0 && int(reported.size())==B);
    assert(count==checked_edges && gap==checked_gap);
    for(int i=K-B+1;i<=K;++i) {
        u64 mx=0;
        for(int y:residues) {
            u64 cost=0;
            for(int j=0;j<=T+1;++j) {
                cost+=coefficients[j]*values[(i-j*B)*N+rank[y]];
                y=y%2?(y+R)/2:y/2;
            }
            mx=max(mx,cost);
        }
        assert(mx==reported[i-(K-B+1)]);
    }
    std::cerr<<"Replay edges "<<count<<" gap "<<gap<<" checked all "<<B<<" maxima\n";
}
