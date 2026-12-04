"""Small comparisons against every legal normal-play flower and bare-heap move."""
from functools import cache, reduce
from itertools import combinations_with_replacement,product
from operator import xor
from unary_garden import threshold

@cache
def raw(red,blue,bare,left):
    def wins(r,b,s):
        return not raw(r,b,s,not left)
    for i,h in enumerate(bare):
        for new in range(h):
            heaps=tuple(sorted(bare[:i]+bare[i+1:]+((new,) if new else ())))
            if wins(red,blue,heaps):
                return True
    for top,group in enumerate((red,blue)):
        for i,h in enumerate(group):
            remain=group[:i]+group[i+1:]
            for new in range(h+int(top==left)):
                heaps=tuple(sorted(bare+((new,) if new else ())))
                if wins(red if top else remain,remain if top else blue,heaps):
                    return True
    return False


def cancel(r,b):
    r=list(r);b=list(b)
    for h in list(r):
        if h in b:
            r.remove(h);b.remove(h)
    return r,b


if __name__=='__main__':
    count=0
    for size in range(4):
        groups=list(combinations_with_replacement(range(1,5),size))
        for red,blue in product(groups,repeat=2):
            r,b=cancel(red,blue)
            a=[h-1 for h in r];q=[h-1 for h in b]
            lt=threshold([(a,q)]);rt=threshold([(q,a)])
            for bare in [(),(1,),(2,),(1,3),(2,2)]:
                x=reduce(xor,bare,0)
                physical=(raw(red,blue,bare,True),raw(red,blue,bare,False))
                assert physical==(x>=lt,x>=rt),(red,blue,bare,physical,lt,rt)
                assert (physical==(False,False))==(not r and not b and x==0)
                count+=1
    print('Physical all-moves checks, both starters:',count)
