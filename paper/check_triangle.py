from fractions import Fraction as F
from math import factorial
def atan(d,m):
    return sum(F((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(m))
p=314159265358979323846264338327950288419716939937510
assert p < 10**50*(16*atan(5,80)-4*atan(239,81))
assert p+1 > 10**50*(16*atan(5,81)-4*atan(239,80))
assert F(24**121,factorial(121)) < F(2,10**34)
M=131072
A=10**14
B=10**32
pi=p//10**18
def series(x,step):
    s=a=B
    for j in range(1,121,step):
        a=(-a*x)//(B*j) if step==1 else (-a*x*x)//(B*B*j*(j+1))
        s+=a
    return s
C=[series(2*pi*i//M,2) for i in range(M//2+1)]
C+=C[-2:0:-1]
L=[]
for h in range(-4,5):
    for k in range(-4,5):
        d=h*h+k*k+h*k
        if k>0 or (k==0 and h>0):
            if d<=16: L.append((h,k,d))
            else: assert d>=19
print(len(L),sum(F(h*h,4**d) for h,k,d in L))
assert sum(F(abs(h)+abs(k),4**d) for h,k,d in L)<F(6,5)
R=M//2
# Rational bounds for the analytic allowances in the text.
assert len(L)==30
for j in (0,1):
    assert sum(F(v[j]**2,4**v[2]) for v in L)==F(84124969,134217728)
assert 1415**4 > 4*1000**4
tail=F(40,4**19)+F(20*1415,999*4**19)
assert tail < F(249,10**12)
assert p+1 < 31416*10**46
quad=4*(2*F(31416,10000))**2*F(627,1000)/(16*R**2)
assert quad < F(145,10**11)
assert tail+quad+F(16,10**14) < F(17,10**10)
# q < 1/4 follows from a lower Taylor sum for exp(x).
x=2*F(p,10**50)**2*F(71266462,10**9)
assert sum(x**i/factorial(i) for i in range(8)) > 4
assert 2*F(p+1,10**50)**2*16*F(71266463,10**9)<24
assert 2*F(31416,10000)*F(6,5)+R*F(16,10**14)<8
def rnd(x):
    return (x+B//2)//B
for t in (71266462,71266463):
    W={}
    for d in set(d for h,k,d in L):
        w=series(2*pi*pi*d*t//(B*10**9),1)
        W[d]=[rnd(w*c*A//B) for c in C]
    layers={}
    size=1
    weights=[B]*5
    while size<=R:
        layers[size]=[(h,k,W[d],rnd(weights[abs(h)]*weights[k])) for h,k,d in L]
        weights=[rnd(w*C[(j*size)%M]) for j,w in enumerate(weights)]
        size*=2
    def visit(i,j,s):
        z=0
        for h,k,v,w in layers[s]:
            z+=v[(h*i+k*j)&(M-1)]*w
        if s==1 or abs(z)>8*A*B*s//R:
            return abs(z)*s*s
        a=s//2
        return sum(visit(i+x,j+y,a) for x in (-a,a) for y in (-a,a))
    S=visit(R,R,R)
    delta=F(S,A*B*R*R)-F(1,4)
    print(t,S,float(delta))
    assert (1 if t==71266462 else -1)*delta>F(175,10**11)
