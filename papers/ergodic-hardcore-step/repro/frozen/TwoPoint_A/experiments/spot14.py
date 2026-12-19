"""Independent spot checks only. Uses mpmath, never used by the proof."""
import mpmath as mp
from grid14 import *
mp.mp.dps=57
hh=mp.mpf(h.numerator)/h.denominator
def direct(t):
    # Integrate the original positive cardinal densities after a=t cosh(u).
    x,w=mp.gauss_quadrature(19,'legendre')
    results=[mp.mpf(0)]*3
    for i in range(2,44):
        l=mp.acosh(max(1,(1+hh*i)/t))
        r=mp.acosh(max(1,(1+hh*(i+1))/t))
        if r==l:continue
        for u,c in zip(x,w):
            v=(l+r+(r-l)*u)/2
            a=t*mp.cosh(v)
            q=(a-1)/hh
            density=sum(f[j]*sum(C[k]*(q-j-k)**5 for k in range(i-j+1)) for j in range(max(i-5,2),min(i,38)+1))/(120*W*hh)
            y=c*density*(r-l)
            g=mp.tanh(v)
            results[0]+=y
            results[1]+=y*g*g
            results[2]+=y*(g*g-v*g/mp.cosh(v)**2)/2
    return results
if __name__=='__main__':
    A=cumulative(tabulate())
    for v in ['0.0060418','0.5','1.091','1.20271','1.8562','2.9991','3.14149']:
        t=mp.mpf(v)
        values=direct(t)
        q=Fr(v)*K
        i,r=divmod(q.numerator,q.denominator)
        den=120*q.denominator**5*Q
        test=six(A,i,r,q.denominator)
        err=[abs(x-mp.mpf(u)/den) for x,u in zip(values,test)]
        assert err[0]<mp.mpf('1e-14') and max(err[1:])<mp.mpf('2e-17')
        print(v,'absolute discrepancies',*(mp.nstr(x,5) for x in err),flush=True)
