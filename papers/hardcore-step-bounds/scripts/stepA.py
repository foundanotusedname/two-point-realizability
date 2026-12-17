"""Rational bounds in the Euclidean pure step construction. No external packages."""
from fractions import Fraction as F
def atan_bounds(q):
    terms=[(-1)**j*F(1,(2*j+1)*q**(2*j+1)) for j in range(20)]
    return sum(terms),sum(terms[:-1])
def log_interval(q,N=48):
    u=F(q-1,q+1)
    a=sum(2*u**(2*j+1)/(2*j+1) for j in range(N))
    return a,a+2*u**(2*N+1)/((2*N+1)*(1-u*u))
def cstar():
    # G(x)=1/2 (1+x) + x^2 log(x)/(1-x).
    # sign of G' = sign of 1-x^2 + 2x(2-x)log(x)
    lo,hi=F(127,1000),F(16,125)
    def sign(x):
        a,b=log_interval(1/x,96)
        return (1-x*x-2*x*(2-x)*b,1-x*x-2*x*(2-x)*a)
    assert sign(lo)[0]>0>sign(hi)[1]
    for _ in range(33):
        z=(lo+hi)/2
        u,v=sign(z)
        if u>0:lo=z
        elif v<0:hi=z
        else:raise ArithmeticError()
    a=(1+lo)/2-hi**2*log_interval(1/lo,96)[1]/(1-hi)
    b=(1+hi)/2-lo**2*log_interval(1/hi,96)[0]/(1-lo)
    assert F(5253752166,10**10)<a<b<F(5253752167,10**10)
    return '0.5253752166 < c_star < 0.5253752167'
def check():
    if not __debug__:
        raise SystemExit("Use Python without -O for exact checks")
    pi_lo=16*atan_bounds(5)[0]-4*atan_bounds(239)[1]
    assert pi_lo>F(31415926,10000000)
    c=F(58650,100000)
    assert 16*pi_lo**2*(1-c)**2>27
    out=['A_2 > 58650/100000 by Machin interval and squared comparison']
    for k,w,L,A in [(8,52536,2079441542,0),(9,60371,2197224578,F(15,32)),(10,63358,2302585094,c)]:
        a,b=log_interval(k)
        assert F(L-2,10**9)<a<b<F(L,10**9)
        H=F(k-1,k)
        m=(F(k*k-4*k+3,2)+F(L,10**9))/(k-1)**2
        r=F(w,10**5)/H
        slack=1-r-m*(1-A*r*r)
        assert slack > F({8:81,9:17,10:35}[k],10**7) and 0<m<F(1,2) and 0<r<1
        out.append(f'k={k} log_upper={L}/1000000000 m_upper={m} A_lower={A} V/B={r} slack={slack} eta={H*r}')
    out.extend([cstar(),'OK'])
    return '\n'.join(out)
if __name__=='__main__':
    t=check()
    print(t)
