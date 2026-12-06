#!/usr/bin/env python3
"""Conjecture 3A.2: does a public pass help a fraudster, and under what dependence?

Observers hold private counts of claim cards, see one public tell, and challenge iff their
posterior probability that the claim is false exceeds a threshold.  Simultaneous: each
ignores the others.  Sequential: each conditions on the earlier observers having passed.
Statistic: P(every observer passes | claim false), exact rationals.

part_polya():   card-by-card Polya urn with reinforcement d.
                d = -1 hypergeometric (sampling without replacement), d = 0 i.i.d., d > 0 positive dependence.
part_counter(): an exchangeable (but not urn) law of three players' counts where the inequality reverses.
"""
import itertools
from fractions import Fraction as F
from math import comb

def joint(N,m,sizes,d):
    """distribution over counts of claim cards per player; cards drawn one by one from a Polya urn
    with reinforcement d (d=-1: without replacement, d=0: iid with replacement, d>0: positive dependence)."""
    total=sum(sizes); out={}
    for seq in itertools.product((0,1),repeat=total):   # 1 = claim card
        p=F(1); cl=0
        for i,x in enumerate(seq):
            num=F(m+d*cl); den=F(N+d*i)
            if num<0 or den<=0: p=0;break
            pc=num/den
            p*= pc if x else 1-pc
            cl+=x
        if p==0: continue
        cnt=[];pos=0
        for r in sizes: cnt.append(sum(seq[pos:pos+r])); pos+=r
        out[tuple(cnt)]=out.get(tuple(cnt),0)+p
    return list(out.items())
def survival(W,n,lf,lt,th,mode):
    pred={}
    for k in range(1,n+1):
        tb={}
        for own in set(c[k] for c,_ in W):
            bl=tr=F(0)
            for cnt,p in W:
                if cnt[k]!=own: continue
                if mode=="seq" and not all(pred[j][cnt[j]] for j in range(1,k)): continue
                if cnt[0]==0: bl+=p*lf
                else: tr+=p*lt
            tb[own]=True if bl+tr==0 else bl*(1-th)<=tr*th
        pred[k]=tb
    return sum(p*lf for c,p in W if c[0]==0 and all(pred[k][c[k]] for k in range(1,n+1)))/sum(p*lf for c,p in W if c[0]==0)

def part_polya():
    for d in (-1, 0, 1, 2, 4):
        pos = neg = eq = 0
        for N in (12, 16, 20):
            for m in range(2, N - 3, 2):
                for sizes in ([2, 2, 2], [2, 2, 2, 2], [1, 2, 2]):
                    if sum(sizes) > N: continue
                    n = len(sizes) - 1
                    W = joint(N, m, sizes, d)
                    for f, t in [(F(a, 10), F(b, 10)) for a in (3, 6, 9) for b in (1, 3, 5, 7) if a != b]:
                        diff = survival(W, n, f, t, F(1, 2), "seq") - survival(W, n, f, t, F(1, 2), "sim")
                        if diff > 0: pos += 1
                        elif diff < 0: neg += 1
                        else: eq += 1
        print("reinforcement d =", d, "sequential > simultaneous:", pos, "< :", neg, "equal:", eq)
def survival_exch(w, lf, lt, th, mode):
    # three players (claimant 0, observers 1,2), one card each: x_i in {0,1}, 1 = holds the claim card.
    # P(x) = w[|x|]/comb(3,|x|); claim true iff x0=1.
    J={x:F(w[sum(x)],comb(3,sum(x))) for x in itertools.product((0,1),repeat=3)}
    tot=sum(J.values()); J={k:v/tot for k,v in J.items()}
    pass1={}
    for c1 in (0,1):
        bl=sum(J[(0,c1,c2)] for c2 in (0,1))*lf; tr=sum(J[(1,c1,c2)] for c2 in (0,1))*lt
        pass1[c1]= True if bl+tr==0 else bl*(1-th)<=tr*th
    pass2={}
    for c2 in (0,1):
        bl=tr=F(0)
        for c1 in (0,1):
            if mode=="seq" and not pass1[c1]: continue
            bl+=J[(0,c1,c2)]*lf; tr+=J[(1,c1,c2)]*lt
        pass2[c2]= True if bl+tr==0 else bl*(1-th)<=tr*th
    num=sum(J[(0,c1,c2)] for c1 in (0,1) for c2 in (0,1) if pass1[c1] and pass2[c2])
    den=sum(J[(0,c1,c2)] for c1 in (0,1) for c2 in (0,1))
    if den==0: return None,pass1,pass2
    return num/den, pass1, pass2

def part_counter():
    w, lf, lt, th = (1, 0, 6, 3), F(1, 2), F(1, 5), F(1, 2)
    s = survival_exch(w, lf, lt, th, "seq")[0]; m = survival_exch(w, lf, lt, th, "sim")[0]
    print("exchangeable counterexample: weights on 0..3 claim cards", w, "tell rates", lf, lt,
          "-> sequential survival", s, "simultaneous survival", m)

def part_random(K=3, trials=40000, seed=21):
    """Random exchangeable laws of three players' counts in range(K); floating point."""
    import random
    random.seed(seed)
    def surv(J, lf, lt, th, mode):
        p1 = {}
        for c1 in range(K):
            bl = sum(J[(0, c1, c2)] for c2 in range(K)) * lf
            tr = sum(J[(x0, c1, c2)] for x0 in range(1, K) for c2 in range(K)) * lt
            p1[c1] = True if bl + tr == 0 else bl * (1 - th) <= tr * th
        p2 = {}
        for c2 in range(K):
            bl = tr = 0
            for c1 in range(K):
                if mode == "seq" and not p1[c1]: continue
                bl += J[(0, c1, c2)] * lf
                tr += sum(J[(x0, c1, c2)] for x0 in range(1, K)) * lt
            p2[c2] = True if bl + tr == 0 else bl * (1 - th) <= tr * th
        num = sum(J[(0, c1, c2)] for c1 in range(K) for c2 in range(K) if p1[c1] and p2[c2])
        return num / sum(J[(0, c1, c2)] for c1 in range(K) for c2 in range(K))
    bad = 0
    for _ in range(trials):
        base = {k: random.random() ** 2 for k in itertools.product(range(K), repeat=3)}
        J = {k: sum(base[q] for q in itertools.permutations(k)) / 6 for k in base}
        s = sum(J.values()); J = {k: v / s for k, v in J.items()}
        lf, lt, th = random.uniform(.05, .95), random.uniform(.05, .95), random.uniform(.1, .9)
        if surv(J, lf, lt, th, "seq") < surv(J, lf, lt, th, "sim") - 1e-12: bad += 1
    print("random exchangeable laws, counts in range(%d):" % K, trials, "draws, sequential < simultaneous in", bad)


if __name__ == "__main__":
    part_counter()
    part_random()
    part_polya()
