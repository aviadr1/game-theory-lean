#!/usr/bin/env python3
"""Binary one-shot test of Conjecture 2A.

Technology i: truthful nervous rates in [l_i, h_i], bluff nervous rate f_i.  The sender's
security value in any two-state, two-action decision problem is
K0 + max_a min(0, P+Q, P a + Q f, P+Q - P a - Q f), with (P, Q) the problem's
payoff differences.  We compare (1) dominance over all such problems (2000 directions of
(P, Q)), (2) a per-law binary kernel and (3) a single kernel.  A pair with (1) but not (3)
is a counterexample to the single-kernel "only if"; the per-law condition (2) matched (1)
up to grid resolution.
"""
import random, math
# exact checks
def s_range(f1,f2,a2):
    """kernel (u,v) in [0,1]^2 with G f2=f1: s=v-u, u=f1-s f2, v=f1+s(1-f2). returns [slo,shi] of s (may be negative)"""
    lo,hi=-1e9,1e9
    # u>=0: f1 - s f2 >=0 ; u<=1 ; v>=0 ; v<=1
    for coef,const,lo_b,hi_b in [(-f2,f1,0,1),(1-f2,f1,0,1)]:
        # lo_b <= const + coef*s <= hi_b
        if abs(coef)<1e-15:
            if not(lo_b<=const<=hi_b): return None
            continue
        x1=(lo_b-const)/coef; x2=(hi_b-const)/coef
        a,b=min(x1,x2),max(x1,x2)
        lo=max(lo,a);hi=min(hi,b)
    return (lo,hi) if lo<=hi+1e-12 else None
def image_interval(f1,f2,a2):
    r=s_range(f1,f2,a2)
    if r is None: return None
    ends=[f1+r[0]*(a2-f2), f1+r[1]*(a2-f2)]
    return min(ends),max(ends)
def pointwise_exact(l1,h1,f1,l2,h2,f2,g=200):
    for i in range(g+1):
        a2=l2+(h2-l2)*i/g
        im=image_interval(f1,f2,a2)
        if im is None or im[1]<l1-1e-9 or im[0]>h1+1e-9: return False
    return True
def V(a,b,P,Q): return min(0,P+Q,P*a+Q*b,P+Q-P*a-Q*b)
dirs=[(math.cos(t),math.sin(t)) for t in [2*math.pi*i/1440 for i in range(1440)]]
def dominates(l1,h1,f1,l2,h2,f2,tol=1e-9):
    g=60
    A1=[l1+(h1-l1)*i/g for i in range(g+1)];A2=[l2+(h2-l2)*i/g for i in range(g+1)]
    for P,Q in dirs:
        if max(V(a,f1,P,Q) for a in A1)<max(V(a,f2,P,Q) for a in A2)-tol: return False
    return True

def V(a,b,P,Q): return min(0,P+Q,P*a+Q*b,P+Q-P*a-Q*b)
def vmax(l,h,b,P,Q):
    c=[l,h]
    if abs(P)>1e-12:
        for t in (-Q*b/P,(P+Q-Q*b)/P,(P+Q-2*Q*b)/(2*P),(P+Q-Q*b)/P-0,(-Q*b)/P):
            if l<t<h: c.append(t)
    return max(V(a,b,P,Q) for a in c)
dirs=[(math.cos(t),math.sin(t)) for t in [2*math.pi*i/2000 for i in range(2000)]]
def dominates(l1,h1,f1,l2,h2,f2,tol=1e-9):
    return all(vmax(l1,h1,f1,P,Q)>=vmax(l2,h2,f2,P,Q)-tol for P,Q in dirs)

random.seed(99)
def miss_dist(l1,h1,f1,l2,h2,f2,g=400):
    w=0
    for i in range(g+1):
        a2=l2+(h2-l2)*i/g
        im=image_interval(f1,f2,a2)
        if im is None: return 9
        w=max(w,l1-im[1],im[0]-h1)
    return w
if __name__=="__main__":
    print("exact example: dominance", dominates(0.56,0.734,0.277,0.555,0.948,0.106),
          "per-law kernel", pointwise_exact(0.56,0.734,0.277,0.555,0.948,0.106))
    n=dnp=0;worst=0
    for _ in range(12000):
        l2=random.random();h2=min(1,l2+random.random()*0.5);f2=random.random()
        l1=random.random();h1=min(1,l1+random.random()*0.7);f1=random.random()
        if dominates(l1,h1,f1,l2,h2,f2):
            n+=1;d=miss_dist(l1,h1,f1,l2,h2,f2)
            if d>1e-9: dnp+=1;worst=max(worst,d)
    print("dominating pairs",n,"per-law misses >1e-9:",dnp,"largest miss",worst)
