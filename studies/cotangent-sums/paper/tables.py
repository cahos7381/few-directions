"""Check the paper's tables and the figure over the common order 360.

Use Python 3.10 or later without -O. Only integer operations are needed.
The Lean theorem has no denominator bound. This finite calculation is an
additional check of the printed exponents. Few Directions Project, Apache-2.0.
"""
from collections import defaultdict
from functools import cache
from math import gcd
N=360

def divide(a,b):
    assert b[-1]==1
    q = [0]*(len(a)-len(b)+1)
    for i in reversed(range(len(q))):
        t = q[i] = a[i+len(b)-1]
        for j,c in enumerate(b):
            a[i+j]-=t*c
    assert not any(a)
    return q

@cache
def phi(n):
    v=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0:
            v=divide(v,phi(d))
    return v

P=phi(N)
m=len(P)-1
assert m==96
def reduce(v):
    v=list(v)
    for j in range(len(v)-1,m-1,-1):
        x=v[j]
        if x:
            for i,y in enumerate(P):
                v[j-m+i]-=x*y
    return tuple(v[:m])
def shift(v,r):
    """Multiply by a power of a primitive 360th root zeta."""
    w=[0]*N
    for j,x in enumerate(v):
        w[(j+r)%N]=x
    return reduce(w)

def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))
def neg(x):
    return tuple(-a for a in x)

def scaled(j):
    """Return N*cot(pi*j/N). Use i=zeta^90 and the geometric derivative."""
    h=N//gcd(j,N)
    # For X=zeta^j one has h/(1-X)=-sum(k*X^k, 0<=k<h).
    v=[0]*N
    v[0]=N
    for k in range(h):
        v[j*k%N]+=2*k*(N//h)
    return shift(v,90)
V=[None]+[scaled(j) for j in range(1,N)]
one=(1,)+(0,)*(m-1)
zero=(0,)*m
two=(2*N,)+(0,)*(m-1)
assert len(set(V[1:]))==N-1
solutions=defaultdict(list)
for j in range(1,N):
    for k in range(j,N):
        solutions[plus(V[j],V[k])].append((j,k))
assert solutions[zero]==[(j,N-j) for j in range(1,N//2+1)]
def pairs(h,k,p):
    assert N%h==0 and gcd(h,k)==1
    return sorted(tuple(sorted((a*k%h)*(N//h) for a in row)) for row in p)
four=[(6,6),(2,20),(4,10),(3,15)]
assert solutions[two]==pairs(24,1,four)
assert solutions[neg(two)]==pairs(24,-1,four)
rows=[
    ('A',18,[(1,16),(2,8),(3,4)]),
    ('B',30,[(1,28),(2,14),(3,5)]),
    ('C',30,[(4,5),(2,21),(3,8)])]
values=set()
for name,h,template in rows:
    before=len(values)
    for k in range(1,h):
        if gcd(h,k)!=1:continue
        points=pairs(h,k,template)
        j,l=points[0]
        c=plus(V[j],V[l])
        assert solutions[c]==points and c not in values
        values.add(c)
        if name!='C':
            e=N//h*k
            assert plus(shift(c,e),neg(shift(c,-e)))==shift(two,90)
    print('Table',name,'order',h,'values',len(values)-before)
assert len(values)==22
assert {v for v,L in solutions.items() if len(L)==3}==values
assert {v for v,L in solutions.items() if v!=zero and len(L)>3}=={two,neg(two)}
print('All',N*(N-1)//2,'sorted pairs at denominator',N,'checked exactly.')
print('Nonzero sums of multiplicities three and four:',len(values),'and 2.')
print('Solutions for zero:',len(solutions[zero]))
# At p=1+i the line through zeta^a,zeta^b passes through p precisely
# when p+conj(p)*zeta^(a+b)=zeta^a+zeta^b. Equal arguments are tangents.
I=shift(one,90)
p,q=plus(one,I),plus(one,neg(I))
lines=[(a,b) for a in range(24) for b in range(a,24)
       if plus(p,shift(q,15*(a+b)))==plus(shift(one,15*a),shift(one,15*b))]
assert lines==sorted([(0,0)]+four)
print('Figure 1, all 300 possible contacts tested:',lines)
