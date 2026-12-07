"""Exact verification for the continuous uniform square. Uses only stdlib."""
from fractions import Fraction as F
from pathlib import Path
import argparse
import json
from math import isqrt


def clip(poly, A, B, C):
    """Clip a convex polygon to Ax+By+C >= 0 using rational arithmetic."""
    if not poly:
        return []
    out=[]
    prev=poly[-1]
    v=A*prev[0]+B*prev[1]+C
    for point in poly:
        w=A*point[0]+B*point[1]+C
        if (v<0 and w>0) or (v>0 and w<0):
            t=v/(v-w)
            out.append((prev[0]+t*(point[0]-prev[0]),prev[1]+t*(point[1]-prev[1])))
        if w>=0:
            out.append(point)
        prev,v=point,w
    return out


def lower(a, planes, denom):
    # Different intercepts with the same slope cannot both attain the maximum.
    best={(0,0):0}
    for x,y,k in planes:
        best[x,y]=max(best.get((x,y),k),k)
    planes=[(x,y,k) for (x,y),k in best.items()]
    total_area=F(0)
    profit=F(0)
    square=[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
    for A,B,C in planes:
        cell=square
        for x,y,k in planes:
            if (x,y)!=(A,B):
                cell=clip(cell,A-x,B-y,C-k)
                if not cell:
                    break
        if len(cell)<3:
            continue
        twice=sum(u[0]*v[1]-u[1]*v[0] for u,v in zip(cell,cell[1:]+cell[:1]))
        assert twice>=0
        area=twice/2
        total_area+=area
        profit+=area*(a*F(A+B,denom)-F(C,denom)-F(A*A+B*B,2*denom*denom))
    assert total_area==1
    return profit


def upper(a,n,dual,denom):
    m=n*n
    mass=F(1,m)
    p=[(F(2*i+1,2*n),F(2*j+1,2*n)) for i in range(n) for j in range(n)]
    balance=[0]*m
    ox=[F(0)]*m; oy=[F(0)]*m
    for i,j,r in dual:
        assert 0<=i<m and 0<=j<m and i!=j and r>=0
        balance[j]+=r; balance[i]-=r
        ox[i]+=r*(p[j][0]-p[i][0]); oy[i]+=r*(p[j][1]-p[i][1])
    # lambda_ij = r_ij / divisor enforces incoming minus outgoing <= mass.
    divisor=max(denom,m*max(balance))
    value=F(1,12*n*n)
    for i,(x,y) in enumerate(p):
        rx=mass*(a+x)-ox[i]/divisor; ry=mass*(a+y)-oy[i]/divisor
        value+=(rx*rx+ry*ry)/(2*mass)
    return value


def bounds(path):
    d=json.loads(path.read_text()); a=F(d['a']); n=d['n']; k=d['denominator']
    assert n>0 and k>0 and a>=0
    lo=lower(a,d['planes'],k)
    hi=upper(a,n,d['dual'],k)
    assert lo<=hi
    return a,lo,hi


def floor_d(x,places):
    scale=10**places
    return F((x*scale).__floor__(),scale)


def print_interval(lo,hi,places=9):
    def fixed(x):
        scale=10**places
        integer=int(x*scale)
        head,tail=divmod(abs(integer),scale)
        return f'{"-" if integer<0 else ""}{head}.{tail:0{places}d}'
    return f'[{fixed(floor_d(lo,places))}, {fixed(-floor_d(-hi,places))}]'


def beta_bounds(a):
    scale=10**12
    x=4*a*a+6
    r=F(isqrt((x.numerator*scale*scale)//x.denominator),scale)
    lo=(r-2*a)/3
    hi=(r+F(1,scale)-2*a)/3
    assert 0<lo<=hi and r*r<=x<=(r+F(1,scale))**2
    return (2*a+a*lo*lo+lo**3,2*a+a*hi*hi+hi**3)


def base_increment(a,b,bins=512):
    # beta'(a) = 2-t_a² > 0, hence monotone endpoint Riemann bounds.
    width=(b-a)/bins
    values=[beta_bounds(a+i*width) for i in range(bins+1)]
    low=width*sum(l for l,_ in values[:-1])
    high=width*sum(u for _,u in values[1:])
    return low,high


def analytic_certificate():
    # a in [0,1/100]. The barrier bounds c by 2/3+sqrt(1/150)<3/4.
    c=F(3,4); t=F(4,5); b=F(1,100)
    assert (c-F(2,3))**2>F(2,3)*b
    assert F(3,2)*t*t+2*b*t<1
    assert F(3,2)>1 and 2*c>1  # t_a<1<2c
    witness=b*(t-c)**3
    assert witness==F(1,800000)
    return witness


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('files',nargs='*',type=Path)
    args=parser.parse_args()
    print(f'Analytic corrected gap F(1/100)-F(0) > {analytic_certificate()}')
    results={}
    for path in args.files:
        a,lo,hi=bounds(path)
        if a in results:
            old_lower, old_upper = results[a]
            results[a] = (max(lo, old_lower), min(hi, old_upper))
        else:
            results[a] = (lo, hi)
        print(f'{path.name}  a={a}  continuum profit {print_interval(lo,hi)}')
    b=F(1,100)
    if F(0) in results and b in results:
        blo,bhi=base_increment(F(0),b)
        low=results[b][0]-results[0][1]-bhi
        high=results[b][1]-results[0][0]-blo
        print('Benchmark B(1/100)-B(0)',print_interval(blo,bhi))
        print('Independent level-enclosure corrected gap',print_interval(low,high))
