#!/usr/bin/env python3
"""Randomised violation search for the pass-set lemma behind Conjecture 3A.2.

Hands of 1 to 4 cards for the claimant and 2 or 3 observers are drawn without replacement from a
pool with M claim cards.  Observers challenge iff their posterior probability of a false claim
exceeds a random threshold.  For every random configuration (exact rationals) we check that the
sequential pass sets contain the simultaneous ones, that they are monotone in own count, and that
sequential fraud survival is at least simultaneous.  Runs for about seven minutes.
"""
import random, time
from fractions import Fraction as F
from math import comb
random.seed(2024)
def worlds(N,M,sizes):
    out=[]
    def rec(k,remN,remM,acc,p):
        if k==len(sizes): out.append((tuple(acc),p)); return
        r=sizes[k]
        for c in range(0,min(r,remM)+1):
            if r-c>remN-remM: continue
            rec(k+1,remN-r,remM-c,acc+[c],p*F(comb(remM,c)*comb(remN-remM,r-c),comb(remN,r)))
    rec(0,N,M,[],F(1)); return out
def sets(W,n,lf,lt,th,mode,sizes):
    pred={}
    for k in range(1,n+1):
        tb={}
        for own in range(0,min(sizes[k],max(c[k] for c,_ in W))+1):
            bl=tr=F(0); seen=False
            for cnt,p in W:
                if cnt[k]!=own: continue
                if mode=="seq" and not all(pred[j][cnt[j]] for j in range(1,k)): continue
                seen=True
                if cnt[0]==0: bl+=p*lf
                else: tr+=p*lt
            tb[own]=True if bl+tr==0 else bl*(1-th)<=tr*th
        pred[k]=tb
    return pred
def surv(W,pred,n,lf):
    return sum(p*lf for c,p in W if c[0]==0 and all(pred[k].get(c[k],True) for k in range(1,n+1)))
t0=time.time();tot=0;bad=[];strict=0
while time.time()-t0<420:
    n=random.choice((2,3)); sizes=[random.choice((1,2,3,4))]+[random.choice((1,2,3,4)) for _ in range(n)]
    S=sum(sizes); N=S+random.randint(0,8); M=random.randint(1,N-1)
    f=F(random.randint(1,19),20); t=F(random.randint(1,19),20); th=F(random.randint(1,19),20)
    W=worlds(N,M,sizes)
    if len(W)>4000: continue
    tot+=1; ds=[]
    for tell in (True,False):
        lf=f if tell else 1-f; lt=t if tell else 1-t
        seq=sets(W,n,lf,lt,th,"seq",sizes); sim=sets(W,n,lf,lt,th,"sim",sizes)
        ok_sup=all((not sim[k][c]) or seq[k][c] for k in sim for c in sim[k])
        ok_down=all((not seq[k].get(c+1,False)) or seq[k][c] for k in seq for c in seq[k] if c+1 in seq[k])
        ds.append((ok_sup,ok_down,surv(W,seq,n,lf)-surv(W,sim,n,lf)))
    if not all(a and b for a,b,_ in ds) or any(d<0 for *_,d in ds): bad.append((N,M,sizes,f,t,th,ds))
    if sum(d for *_,d in ds)>0: strict+=1
print("random configs",tot,"violations",len(bad),"strict gains",strict)
for b in bad[:3]: print(b)
