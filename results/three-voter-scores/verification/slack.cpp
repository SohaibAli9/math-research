// Check the binary X-ray assertion for arbitrary lengths with maximum prefix slack T.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <deque>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
using Mask = std::vector<Word>;
using std::cout;
using std::endl;

static constexpr Word bit(int n) { return Word(1)<<n; }
static int cap(int n) {
    int t=0;
    while ((t+1)*(t+2)<=2*n) ++t;
    return t;
}

template<class F> void each(const Mask& s,F f) {
    for (size_t i=0;i<s.size();++i)
        for (auto v=s[i];v;v&=v-1)
            f(int(64*i)+std::countr_zero(v));
}
struct Node {
    int h,t,size=0;
    Mask set;
    bool alive=true;
    Word trials=0;
    Node(int h0,int t0,Mask v):h(h0),t(t0),set(std::move(v)) {
        for(auto b:set)size+=std::popcount(b);
    }
    bool implies(Node const& other)const {
        if(t>other.t || size>other.size || set.size()>other.set.size()) return false;
        for(size_t i=0;i<set.size();++i) if(set[i]&~other.set[i])return false;
        return true;
    }
};
using Ptr=std::shared_ptr<Node>;

struct Board {
    std::unordered_map<Word,int> id;
    std::vector<Word> states;
    std::vector<std::vector<std::vector<int>>> edges;
    std::vector<Ptr> basis;
    int add(Word s){
        auto [it,ok]=id.emplace(s,id.size());
        if(ok)states.push_back(s);
        return it->second;
    }
};

struct Machine {
    int T,b,r;
    Word initial=0,transitions=0,expansions=0;
    std::vector<Board> at;
    std::deque<Ptr> queue;
    Machine(int T0,int b0):T(T0),b(b0),r(cap(T)),at(T+1) {
        if(T<1 || T>255 || b<1 || b>15)throw std::invalid_argument("parameters");
        for(int i=0;i<b;++i)initial|=bit(2*i+1);
        for(auto& d:at)d.edges.resize(2*r+1);
        at[0].add(initial);
    }

    // Occupied counts at offsets -b,...,b-1 in pairs of bits.
    std::vector<int> const& next(int h,int x,int id) {
        auto& table=at[h].edges[x+r];
        if(table.size()<=size_t(id))table.resize(id+1);
        auto& out=table[id];
        if(!out.empty())return out;
        auto& dest=at[h+x];
        Word state=at[h].states[id];
        for(int i=std::max(-b,x-b);2*i<=x;++i){
            int j=x-i, u=2*(i+b), v=2*(j+b);
            if((state&bit(u+1)) || (state&bit(v+1)) || (i==j && (state&bit(u)))) continue;
            Word w=state+bit(u)+bit(v);
            if((w&3)!=2)continue;
            out.push_back(dest.add(w>>2));
        }
        if(out.empty())out.push_back(-1);
        return out;
    }

    Mask project(Node const& s,int x){
        Mask y;
        each(s.set,[&](int i){
            for(int j:next(s.h,x,i))if(j>=0){
                size_t k=j/64;
                if(y.size()<=k)y.resize(k+1);
                y[k]|=bit(j%64);
            }
        });
        return y;
    }

    void admit(int h,int t,Mask y){
        auto& pool=at[h].basis;
        auto p=std::make_shared<Node>(h,t,std::move(y));
        if(!p->size) throw std::runtime_error("insufficient band or no continuation");
        if(h==0 && (p->size!=1 || p->set[0]!=1))
            throw std::logic_error("wrong terminal state");
        for(auto const& q:pool)if(q->implies(*p))return;
        auto dead=std::remove_if(pool.begin(),pool.end(),[&](Ptr const& q){
            if(!p->implies(*q))return false;
            q->alive=false;
            return true;
        });
        pool.erase(dead,pool.end());
        pool.push_back(p);
        queue.push_back(p);
    }

    void run(){
        admit(0,0,{1});
        while(!queue.empty()){
            Ptr p=queue.front();
            queue.pop_front();
            if(!p->alive)continue;
            ++expansions;
            for(int x=std::max(-p->h,p->t-1);x<=cap(T-p->h);++x){
                ++transitions;
                admit(p->h+x,x,project(*p,x));
            }
        }
        Word states=0,nodes=0,largest=0,count=0,arcs=0;
        for(int h=0;h<=T;++h){
            states+=at[h].states.size();
            nodes+=at[h].basis.size();
            largest=std::max(largest,Word(at[h].basis.size()));
            for(auto const& p:at[h].basis){
                count+=p->size;
                for(int x=std::max(-h,p->t-1);x<=cap(T-h);++x){
                    auto z=Node(h+x,x,project(*p,x));
                    bool ok=false;
                    for(auto const& q:at[h+x].basis)if(q->implies(z)){ok=true;break;}
                    if(!ok)throw std::logic_error("closure failure");
                    ++arcs;
                }
            }
        }
        cout<<"PASS slack="<<T<<" band="<<b<<" states="<<states<<" sets="<<nodes
            <<" maxfamily="<<largest<<" incidences="<<count<<" closure="<<arcs
            <<" visits="<<expansions<<" attempts="<<transitions<<endl;
    }
};

int main(int argc,char **argv){
    if(argc!=3)return 2;
    Machine m(std::stoi(argv[1]),std::stoi(argv[2]));
    m.run();
}
