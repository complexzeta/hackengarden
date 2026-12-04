"""Compare the QBF reduction with complete ordinary minimax, with no clock pruning."""
from itertools import combinations_with_replacement,product
from random import Random
from functools import cache
from unary_garden import suited,garden,untag,threshold,up,down,truth,literal_words,normalize


def forward(hands,z):
    L=[(i,p) for i,(a,b) in enumerate(hands) for p in a]
    R=[(i,q) for i,(a,b) in enumerate(hands) for q in b]
    @cache
    def win(ls,rs,x):
        if not ls:return bool(x)
        for i,(s,p) in enumerate(L):
            if ls&(1<<i) and all(win(ls^(1<<i),rs^(1<<j),down(q,up(p,x)))
                for j,(r,q) in enumerate(R) if r==s and rs&(1<<j)):
                return True
        return False
    m=(1<<len(L))-1
    result=win(m,m,z);win.cache_clear()
    return result


def check():
    for p,x in product(range(80),repeat=2):
        vals=[x^r for r in range(p+1)]
        assert up(p,x)==max(vals) and down(p,x)==min(vals)
    # All prefixes and multisets of up to two non-tautological clauses.
    ct=0
    for prefix in ['E','A','EE','EA','AE','AA']:
        opts=[[],[1],[-1]]
        if len(prefix)==2:
            opts += [[2],[-2],*[list(p) for p in product((1,-1),(2,-2))]]
        for k in range(3):
            for cs in combinations_with_replacement(opts,k):
                z,h,_=suited(prefix,cs)
                expect=truth(prefix,cs)
                assert (threshold(h)<=z)==expect,(prefix,cs,z)
                ct+=1
    print('Unpruned suited threshold minimax:',ct,flush=True)
    rng=Random(23)
    for i in range(24):
        pref=''.join(rng.choices('AE',k=3))
        cs=[rng.sample([rng.choice([1,-1])*j for j in (1,2,3)],rng.randint(1,3)) for _ in range(rng.randint(1,3))]
        z,h,_=suited(pref,cs)
        assert (threshold(h)<=z)==truth(pref,cs),(pref,cs)
    print('Additional three-variable threshold checks:',24,flush=True)
    for pref in ['E','A','EE','EA','AE','AA']:
        cs=[[1],[-1]] if len(pref)==1 else [[1,2],[-1,-2]]
        z,h,_=suited(pref,cs)
        assert forward(h,z)==truth(pref,cs)
    print('Independent forward recursion on suited games:',6,flush=True)
    cnt=0
    for pref in ('E','A'):
        for cs in ([],[[]],[[1]],[[-1]],[[1],[-1]]):
            red,blue=garden(pref,cs)
            assert min(red+blue)>0 and set(red).isdisjoint(blue) and max(blue)>max(red)
            full=[([v-1 for v in red],[v-1 for v in blue])]
            assert (threshold(full)==0)==truth(pref,cs),(pref,cs)
            assert threshold([(full[0][1],full[0][0])])==0
            cnt+=1
    print('Unrestricted final garden round minimax for both starters:',cnt,flush=True)
    for n in (4,8,16,32):
        cs=[rng.sample([rng.choice([1,-1])*j for j in range(1,n+1)],3) for _ in range(2*n)]
        words=literal_words(n,normalize('E'*n,cs))
        assert all(words[i]>words[-i] and not(words[i]&words[-i]) for i in range(1,n+1))
        for c in cs:
            mask=0
            for k in c:mask |= words[k]
            assert all((v & ~mask == 0)==(l in c) for l,v in words.items())
    print('Literal incidence and disjoint signs checked through 32 variables.',flush=True)

if __name__=='__main__':check()
