"""Polynomial reduction from quantified CNF to ordinary Hackengarden.

Variables are 1-based signed integers in clauses. Quantifiers are 'E' or 'A'.
garden() returns the red and blue stem heights, without initial bare stems.
All arithmetic uses integers; polynomially bounded heights may still be large.
"""
from functools import cache


def normalize(prefix, clauses):
    if not prefix or any(q not in 'EA' for q in prefix):
        raise ValueError('use a nonempty prefix of E and A')
    out = []
    for clause in clauses:
        c = frozenset(clause)
        if any(abs(v) > len(prefix) or not v for v in c):
            raise ValueError('literal outside the prefix')
        if not any(-v in c for v in c):
            out.append(c)
    return out


def literal_words(n, clauses):
    # Each request fixes at most four variables. A row covers it if the row
    # makes the target literal true and all literals in its clause false.
    literals = [l for i in range(1,n+1) for l in (i,-i)]
    requests = {frozenset({l} | {-v for v in c}) for l in literals
                for c in [*clauses,frozenset()] if l not in c}
    words = {l:0 for l in literals}
    bit = 2  # bit 0 is the marker excluding a universal variable's closing move
    while requests:
        live = [(r,2**(4-len(r))) for r in requests]
        selected = set()
        for i in range(1,n+1):
            plus = sum(w for r,w in live if i in r)
            minus = sum(w for r,w in live if -i in r)
            choice = i if plus >= minus else -i
            selected.add(choice)
            live = [(r,2*w if choice in r else w) for r,w in live if -choice not in r]
        requests.difference_update(r for r,w in live)
        for l in selected:
            words[l] |= bit
        bit <<= 1
    for i in range(1,n+1):
        words[i] |= bit  # positive word exceeds its negative partner
    return words


def suited(prefix, clauses):
    """Return (initial score, list of (Left hand, Right hand), explanatory labels)."""
    clauses = normalize(prefix,clauses)
    n=len(prefix)
    words=literal_words(n,clauses)
    data_mask=(1 << max(w.bit_length() for w in words.values()))-1
    block=4*(data_mask+1)
    def code(i):
        bits=max(1,(n-1).bit_length())
        return sum(1 << (2*j+((i>>j)&1)) for j in range(bits))
    width=2*max(1,(n-1).bit_length())
    idmask=(1<<width)-1
    def stage(i,phase):
        rank=3*n-(3*i+phase)
        flags=4 if phase==1 else 2  # READ vs administrative
        return (((rank<<width)|code(i))<<3) | flags | 1
    M=(1<<stage(0,0).bit_length())-1
    starts=[]; ends=[]
    for i,q in enumerate(prefix,1):
        starts.append(words[i] if q=='E' else words[i]|words[-i])
        ends.append(words[-i] if q=='E' else 1)
    hands=[]; names=[]
    def emit(label,a,b):
        hands.append((tuple(a),tuple(b)))
        names.append(label)
    for i,quant in enumerate(prefix):
        for phase in range(3):
            u=stage(i,phase)
            if phase<2:
                v=stage(i,phase+1)
                lp=rq=0
            elif i+1<n:
                v=stage(i+1,0)
                lp=4*(data_mask ^ ends[i])
                rq=4*(data_mask ^ starts[i+1])
            else:
                v=0
                lp=(block-1)-(4*ends[i]+2)
                rq=block-2
            emit(('clock',i,phase),[block*(M-u)+lp],[block*(M-v)+rq])
        # Neutral projection on the clock field; only the two administrative
        # stages of this particular variable are fixed.
        guard=block*(((idmask ^ code(i))<<3)|4)
        pos,neg=words[i+1],words[-i-1]
        if quant=='E':
            emit(('E',i),[guard+4*neg],[guard+4*pos])
        else:
            emit(('A',i),[guard,guard+4],[guard+4*pos,guard+4*neg])
    for j,c in enumerate(clauses):
        allowed=0
        for l in c:
            allowed |= words[l]
        p=2*block + 4*(data_mask^allowed)
        emit(('clause',j),[p],[p+1])
    return block*stage(0,0)+4*starts[0]+2, hands, names


def untag(initial,hands):
    """Implement mandatory suit replies by ordinary numerical cards."""
    vals=[v for ab in hands for side in ab for v in side]
    B=1<<max([initial,*vals]).bit_length()
    width=max(1,(len(hands)-1).bit_length())
    mask=(1<<width)-1
    left=[];right=[]
    for i,(a,b) in enumerate(hands):
        tag=((i<<width)|(mask^i))<<1
        left.extend(tag*B+p for p in a)
        right.extend(tag*B+q for q in b)
    return left,right


def garden(prefix,clauses):
    z,hands,_=suited(prefix,clauses)
    a,b=untag(z,hands)
    a=[2*p for p in a]; b=[2*q+1 for q in b]
    z*=2
    H=1<<max([z,*a,*b]).bit_length()
    return [z+1]+[H+p+1 for p in a], [1]+[H+q+1 for q in b]


def up(p,x):
    return (x^p) | ((1<<(x&p).bit_length())-1)


def down(q,x):
    return (x^q) & ~((1<<(q&~x).bit_length())-1)


def threshold(hands):
    """Least winning score with these hands, by exhaustive backward minimax."""
    cards=[(i,p) for i,(a,b) in enumerate(hands) for p in a]
    replies=[(i,q) for i,(a,b) in enumerate(hands) for q in b]
    @cache
    def visit(lmask,rmask):
        if not lmask:
            return 1
        choices=[]
        left=lmask
        while left:
            k=left & -left
            left ^= k
            i,p=cards[k.bit_length()-1]
            right=rmask
            needs=[]
            while right:
                h=right & -right
                right ^= h
                j,q=replies[h.bit_length()-1]
                if j==i:
                    child=visit(lmask^k,rmask^h)
                    needs.append(down(p,up(q,child-1)+1) if child else 0)
            choices.append(max(needs))
        return min(choices)
    full=(1<<len(cards))-1
    value=visit(full,full)
    visit.cache_clear()
    return value


def truth(prefix,clauses):
    def visit(bits):
        if len(bits)==len(prefix):
            return all(any(bits[abs(v)-1]==(v>0) for v in c) for c in clauses)
        branch=any if prefix[len(bits)]=='E' else all
        return branch(visit([*bits,x]) for x in (True,False))
    return visit([])


if __name__=='__main__':
    from argparse import ArgumentParser
    import json
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('prefix',help='e.g. AE')
    parser.add_argument('clauses',help='JSON, e.g. [[1,2],[-1,-2]]')
    args=parser.parse_args()
    red,blue=garden(args.prefix,json.loads(args.clauses))
    print(json.dumps({'red_stem_heights':red,'blue_stem_heights':blue},indent=2))
