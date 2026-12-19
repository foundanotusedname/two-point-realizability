from grid14 import *
def normj(j,d):
    g=[sum(t[2] for t in data if t[0]==i and t[1]==j) for i in range(39)]
    for _ in range(d):g=diff(g)
    return g
def sj(m):
    # six derivatives of t^(−1−m) R^m f(R/t)
    coeff=[1]
    for k in range(6):
        coeff=[(k+1+m+i)*x+y for i,(x,y) in enumerate(zip(coeff+[0],[0]+coeff))]
    tot=0
    for d in range(7):
        moment=sum(abs(x)*(1+(i+6-d)*h)**(5+d+m) for j in [-1,*Z] for i,x in enumerate(normj(j,d)))/W
        moment+=2*Fr(5,10**11)*2**d*(1+40*h)**(5+d+m)
        tot+=coeff[d]*moment/h**d
    return tot
def bj(m,p):
    # sixth derivative Bessel transfer a^(-m) f = a^(−m−6) sum c_j a^j f^j. starts order p
    coeff=[1]
    for k in range(6):
        coeff=[x-(2*k+1+p+m-i)*y for i,(x,y) in enumerate(zip([0]+coeff,coeff+[0]))]
    return sum(abs(c)*sum(abs(x)/(1+i*h)**(6+m-d) for i,x in enumerate(dn(d)))/h**d for d,c in enumerate(coeff))/W
def tailbound():
    cc=[1,c1,c2]
    s=sum(cc[m]*sj(m)/6**m for m in range(3))*Fr(21,10)/6**6/(5*(CUT-5)**5)
    b=(bj(0,0)+c1*bj(1,1)/2+c2*bj(2,0)*Fr(6,20))*Fr(21,20)/2**5/(4*(CUT-1)**4)
    print('tail x1e12',int(s*10**12)+1,int(b*10**12)+1)
    assert s+b<Fr(54,10**6)
    return int((s+b)*10**12)+1
if __name__=='__main__':print(tailbound())
