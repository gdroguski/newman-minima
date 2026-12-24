"""Small independent checks. The universal claims use the proof, not sampling."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd, comb, isqrt

def seed(q):
    # Work in the unscaled interval [-1,B]. All Laurent coefficients are rational.
    B=2*q-1
    C={}
    for d in range(4):
        zero=(0,)*d
        E=sum(x*x for x in C.values())
        H=defaultdict(F)
        H[zero]=F(B)
        for v,x in C.items():
            H[v]+=(B-1)*x
            for w,y in C.items():
                H[tuple(i+j for i,j in zip(v,w))]-=x*y
        assert H[zero]==B-E
        T={v+(0,):x for v,x in C.items()}
        for v,x in H.items():
            if x:
                for s in (-1,1):
                    T[v+(s,)]=x/(2*(1+B))
        C=T
        assert (0,)*(d+1) not in C
        for v,x in C.items():
            assert C[tuple(-i for i in v)]==x and gcd(*v)==1
            assert next(abs(i) for i in reversed(v) if i)==1
        new=sum(x*x for x in C.values())
        assert new-E>=F((B-E)**2,2*(B+1)**2)
        assert new<=B
    print('q',q,'pairs',len(C)//2,'energy fraction at step 4',float(new/B))
    for signs in product([-1,1],repeat=4):
        val=F(0)
        for s in signs:
            val+=(1+val)*(B-val)*s/(1+B)
            assert -1<=val<=B
        assert val==sum(x*prod_signs(v,signs) for v,x in C.items())


def prod_signs(v,signs):
    val=1
    for i,t in zip(v,signs):
        if i%2:val*=t
    return val


def constants():
    print('x, first integer q granting strict room, strict margin 2q(1-x²)-1')
    for num in (5,9,99,999,9999,999999):
        den=10**len(str(num))
        x=F(num,den)
        q=1+int(1/(2*(1-x*x)))
        margin=2*q*(1-x*x)-1
        assert margin>0 and 2*(q-1)*(1-x*x)<=1
        c=(x+1)/2
        while 2*q*(1-c*c)<=1:c=(x+c)/2
        assert x<c and c*c<1-F(1,2*q)
        print(x,q,margin)
        B=2*q-1
        for k in (q+100,10**5+q):
            for target in (k**48//q+1,((k+1)**48-1)//q):
                assert k**48<=q*target<(2*k)**48
                N=q*target-2*k**44-k**42
                assert N>0 and N+2*k**42<=k**50
                u=F(1,2)-F(4,k**6)
                assert F(1,2)-u==F(4,k**6)
                assert F(1,2)+u*B+F(4,k**6)<=q


def degree_checks():
    # Orthogonality in the quotient ring over integer coefficients.
    count=0
    for D in range(1,13):
        for size in range(1,D+2):
            for S in combinations(range(D+1),size):
                sums=Counter((i-j)%(D+1) for i in S for j in S)
                assert sums[0]==size
                total=(D+1)*sums[0]
                remaining=total-size**2
                assert F(remaining,D*size)==1-F(size-1,D)
                count+=1
    print('Degree identities verified for',count,'nonempty supports with ambient degrees 1 through 12.')


if __name__=='__main__':
    for q in (1,2,3,7,26,2501): seed(q)
    constants()
    degree_checks()
