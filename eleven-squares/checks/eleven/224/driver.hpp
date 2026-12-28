// Fixed 224 replay stages. The Python driver alone verifies the entire chain.
#pragma once
#include <climits>
#include <cstring>
#include <exception>
#include <limits>
#ifndef CERT224_THREADS
#define CERT224_THREADS 1
#endif

namespace cert {
static_assert(CHAR_BIT == 8 && sizeof(int) == 4 && sizeof(unsigned) == 4);
static_assert(CERT224_THREADS >= 1 && CERT224_THREADS <= 3);

struct CoverSpec {
    const char *name;
    int n, m;
};
constexpr CoverSpec z4{"z214-10-4.dat",88,7767};
constexpr CoverSpec z5{"z214-10-5.dat",254,32505};
constexpr CoverSpec z6{"z214-10-6.dat",688,137980};
constexpr CoverSpec z7{"z214-10-7.dat",1732,571517};
constexpr CoverSpec t8{"target224-0-10-8.dat",2744,192893};
constexpr CoverSpec s8{"strong224-0-10-8.dat",868,10194};
constexpr CoverSpec s9{"strong224-1-10-9.dat",0,0};
constexpr CoverSpec first_levels[]={z4,z5,z6,z7};

// No path argument is accepted. Outputs use exclusive creation. All fields
// are signed 32-bit integers in little-endian order, independent of padding.
inline void put_int(std::FILE *fp,int x){
    auto u=std::uint32_t(x);
    unsigned char b[4]{};
    for(int j=0;j<4;++j)b[j]=static_cast<unsigned char>(u>>(8*j));
    require(std::fwrite(b,1,4,fp)==4);
}
inline int get_int(std::FILE *fp){
    unsigned char b[4]{};
    require(std::fread(b,1,4,fp)==4);
    i64 x=0;
    for(int j=3;j>=0;--j)x=256*x+b[j];
    return int(x>(std::numeric_limits<int>::max)()?x-(i64(1)<<32):x);
}
inline void write_cover(const Cells& cells,const CoverSpec &spec){
    require(cells.raw.size()==size_t(spec.n)&&cells.triples.size()==size_t(spec.m));
    auto fp=std::fopen(spec.name,"wbx");
    if(!fp)throw std::runtime_error("cannot exclusively create checkpoint");
    put_int(fp,spec.n);put_int(fp,spec.m);
    for(const auto &q:cells.raw){
        put_int(fp,q.a);put_int(fp,q.b);put_int(fp,q.c);put_int(fp,q.d);
    }
    for(const auto &t:cells.triples){
        put_int(fp,t.a);put_int(fp,t.b);put_int(fp,t.c);put_int(fp,t.mask);
    }
    require(std::fclose(fp)==0);
}
inline void read_parent(Cells &cells,const CoverSpec &spec,int width){
    auto fp=std::fopen(spec.name,"rb");
    if(!fp)throw std::runtime_error("missing parent checkpoint");
    require(get_int(fp)==spec.n&&get_int(fp)==spec.m);
    for(int k=0;k<spec.n;++k){
        Box b{get_int(fp),get_int(fp),get_int(fp),get_int(fp)};
        require(0<=b.a&&b.a<b.b&&b.b<=N&&-N<=b.c&&b.c<b.d&&b.d<=N);
        require(b.b-b.a==width&&b.d-b.c==width&&b.a%width==0&&b.c%width==0);
        require((k&1)?b.d<=0:b.c>=0);
        if(k&1){
            auto q=cells.raw[k-1].reflect();
            require(q.a==b.a&&q.b==b.b&&q.c==b.c&&q.d==b.d);
        }
        Box z=b;
        require(clip(z,false));
        cells.raw.push_back(b);cells.box.push_back(z);
    }
    for(int k=0;k<spec.m;++k){
        Triple t{get_int(fp),get_int(fp),get_int(fp),get_int(fp)};
        for(int id:{t.a,t.b,t.c})require(id>=0&&id<spec.n);
        require(t.mask==2&&!(t.b&1));
        cells.triples.push_back(t);
    }
    require(std::fgetc(fp)==EOF&&std::feof(fp)&&!std::ferror(fp));
    require(std::fclose(fp)==0);
}

inline int run_fixed(int argc,char**argv){
    Cells old;
    int begin=4,mx=7,limit=4300,batch=50000;
    bool same=false;
    const CoverSpec *single=nullptr;
#if CERT224_PROGRAM == 1
    if(argc!=1)throw std::invalid_argument("z214 takes no arguments");
    (void)argv;
#elif CERT224_PROGRAM == 2
    if(argc!=1)throw std::invalid_argument("target224 takes no arguments");
    (void)argv;
    begin=mx=8;limit=3200;batch=38000;
    single=&t8;
    read_parent(old,z7,N>>7);
#elif CERT224_PROGRAM == 3
    if(argc!=2||(std::strcmp(argv[1],"same")&&std::strcmp(argv[1],"split")))
        throw std::invalid_argument("strong224 expects exactly same or split");
    same=std::strcmp(argv[1],"same")==0;
    begin=mx=same?8:9;limit=3200;batch=same?90000:78000;
    splitMode=same?0:1;
    coarseLimit=16000;fineLimit=160000;
    single=same?&s8:&s9;
    read_parent(old,same?t8:s8,N>>8);
#else
#error Invalid production stage
#endif
    threads=CERT224_THREADS;
    init_trig();
#if CERT224_PROGRAM != 1
    (void)tilted();
#endif
#if CERT224_PROGRAM == 3
    (void)skew();
#endif
    layers({0,2*N,0,2*N},-1);
    auto out=outeredges();
    norm.prep(out);
#if CERT224_PROGRAM == 1
    require(fine.size()==16004&&states.size()==1864);
#else
    require(fine.size()==19902&&states.size()==1868);
    addprofiles(out);packRows();
#endif
    constexpr int mask=2;
    for(int lev=begin;lev<=mx;lev++){
        currentLevel=lev;
        Cells full;
        vector<Triple> work=std::move(old.triples);
        size_t at=0;
        if(lev>4){
            require(!work.empty());
            // The Morton-order tie break is the old triple index.
            auto key=[&](Triple t){
                unsigned long long k=0;
                auto x=old.raw[t.a],y=old.raw[t.b],z=old.raw[t.c];
                for(int bit=depth;bit>=depth-9;--bit)
                    for(int w:{x.a,x.c+N,z.a,z.c+N,y.a,y.c+N})
                        k=(k<<1)|((w>>bit)&1);
                return k;
            };
            vector<std::pair<unsigned long long,int>> order(work.size());
            for(int i=0;i<int(work.size());++i)order[i]={key(work[i]),i};
            std::sort(order.begin(),order.end());
            vector<Triple> tmp;tmp.reserve(work.size());
            for(auto entry:order)tmp.push_back(work[entry.second]);
            work.swap(tmp);
        }
        do{
            Cells c;
            vector<array<int,4>> child;
            if(lev==4)c.first(lev);
            else {
                vector<char> seen(old.count());
                int count=0;
                size_t end=at;
                for(;end<work.size()&&end-at<size_t(batch);++end){
                    auto t=work[end];
                    require(t.mask==2);
                    for(int j:{t.a,t.b,t.c}){
                        require(j>=0&&j<old.count());
                        if(!seen[j/2]){seen[j/2]=1;count+=same?2:8;}
                    }
                    if(count>limit)break;
                }
                require(end>at);
                old.triples.assign(work.begin()+at,work.begin()+end);
                at=end;
                if(same){
                    child.resize(old.count());
                    for(auto &v:child)v.fill(-1);
                    for(auto t:old.triples)for(int j:{t.a,t.b,t.c})if(child[j][0]<0){
                        child[j][0]=c.add(old.raw[j]);require(child[j][0]>=0);
                    }
                } else c.childset(old,child);
            }
            c.mark(lev==4?nullptr:&old,child);
            c.calc(int(states.size()),out,true);
            vector<unsigned char>().swap(c.needed);
            c.process(out,mask,lev==4?nullptr:&old,child);
            full.merge(c);
            std::printf("level %d parents %d/%d cumulative %d\n",lev,int(at),int(work.size()),int(full.triples.size()));
            std::fflush(stdout);
        }while(at<work.size());
        require(at==work.size());
        write_cover(full,single?*single:first_levels[lev-4]);
        old=std::move(full);
    }
    std::printf("completed 224 checkpoint stage %d\n",mx==9?4:CERT224_PROGRAM);
    // A nonempty cover is an intermediate result. Only the Python driver
    // can declare success after checking the complete chain and its digests.
    return mx==9?0:1;
}
} // namespace cert

int main(int argc,char**argv){
    try {return cert::run_fixed(argc,argv);}
    catch(const std::exception& e){
        std::fprintf(stderr,"224 stage failed: %s\n",e.what());return 2;
    }
}
