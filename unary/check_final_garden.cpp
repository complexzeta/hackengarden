// Read n and the n red and n blue stem heights. Compute the least starting
// bare XOR for which Left wins, with every opposing flower pair allowed.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using Word = std::uint64_t;

Word low_bits(Word x) {
    return x == 0 ? 0 : ~Word(0) >> std::countl_zero(x);
}
Word threshold(const std::vector<Word>& red, const std::vector<Word>& blue) {
    const unsigned n = red.size(), limit = 1u << n;
    std::vector<std::vector<unsigned>> strata(n+1);
    for (unsigned m=0;m<limit;++m) strata[std::popcount(m)].push_back(m);
    std::vector<Word> table(std::size_t(limit)*limit);
    table[0] = 1;
    for (unsigned k=1;k<=n;++k) for (unsigned l : strata[k]) for (unsigned r : strata[k]) {
        Word best = std::numeric_limits<Word>::max();
        for (unsigned a=l;a;a&=a-1) {
            unsigned i=std::countr_zero(a);
            unsigned prev=l^(1u<<i);
            Word need=0, p=red[i]-1;
            for (unsigned b=r;b;b&=b-1) {
                unsigned j=std::countr_zero(b);
                Word child=table[std::size_t(prev)*limit+(r^(1u<<j))];
                if (child) {
                    Word q=blue[j]-1;
                    Word request=(((child-1)^q)|low_bits((child-1)&q))+1;
                    Word lower=(request^p)&~low_bits(p&~request);
                    need=std::max(need,lower);
                }
                if (need>=best) break;
            }
            best=std::min(best,need);
            if (best==0) break;
        }
        table[std::size_t(l)*limit+r]=best;
    }
    return table.back();
}
int main() {
    unsigned n;
    if (!(std::cin>>n) || n>12) return 1;
    std::vector<Word> red(n),blue(n);
    for(auto& x:red) if(!(std::cin>>x) || x==0 || x>=(Word(1)<<61)) return 1;
    for(auto& x:blue) if(!(std::cin>>x) || x==0 || x>=(Word(1)<<61)) return 1;
    std::cout << threshold(red,blue) << " " << threshold(blue,red) << "\n";
}
