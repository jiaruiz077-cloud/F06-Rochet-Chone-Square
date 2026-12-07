"""Optional floating-point search. Output is data for the exact verifier."""
from fractions import Fraction
import argparse
from pathlib import Path
import json
import numpy as np
from scipy import sparse
from scipy.optimize import linprog


def generate(a, n, precision, path):
    m = n*n
    weight = 1/m
    x = np.array([[(i+.5)/n,(j+.5)/n] for i in range(n) for j in range(n)])
    # Variables are utility, q.x, q.y, and the two quadratic cost epigraphs.
    ic_count=m*(m-1)
    start=np.repeat(np.arange(m),m-1)
    end=np.concatenate([np.delete(np.arange(m),i) for i in range(m)])
    delta=x[end]-x[start]
    row=np.arange(ic_count)
    rows=[row,row,row,row]
    cols=[start,end,m+start,2*m+start]
    data=[np.ones_like(row),-np.ones_like(row),delta[:,0],delta[:,1]]
    rhs=[np.zeros_like(row)]
    idx=ic_count
    knots=np.arange(-.25, float(a)+1.251, 1/32)
    for d in range(2):
        for k in knots:
            block=np.arange(idx,idx+m)
            rows.extend([block,block])
            cols.extend([np.arange(m)+(1+d)*m,np.arange(m)+(3+d)*m])
            data.extend([np.full(m,k),-np.ones(m)])
            rhs.append(np.full(m,k*k/2))
            idx+=m
    A=sparse.coo_matrix((np.concatenate(data),(np.concatenate(rows),np.concatenate(cols))),shape=(idx,5*m)).tocsr()
    objective=np.concatenate([np.ones(m),-float(a)-x[:,0],-float(a)-x[:,1],np.ones(2*m)])*weight
    result=linprog(objective,A_ub=A,b_ub=np.concatenate(rhs),
                   bounds=[(0,None)]*m+[(None,None)]*(4*m),method="highs")
    if not result.success:
        raise RuntimeError(result.message)
    # Convert all candidates to integers over a common scale. No validity of
    # rounded primal or dual values is assumed by the verifier.
    dual=np.rint(-precision*result.ineqlin.marginals[:ic_count]).astype('int64')
    triples=[[int(start[i]),int(end[i]),int(dual[i])] for i in np.flatnonzero(dual>0)]
    ux=result.x[:m]; q=result.x[m:3*m].reshape(2,m).T
    intercept=ux-np.sum(q*x,axis=1)
    planes=np.rint(precision*np.c_[q,intercept]).astype('int64').tolist()
    out={"a":str(a),"n":n,"denominator":precision,"dual":triples,"planes":planes}
    path.write_text(json.dumps(out,separators=(',',':'))+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('a',type=Fraction); parser.add_argument('n',type=int)
    parser.add_argument('path',type=Path); parser.add_argument('--precision',type=int,default=10**10)
    args=parser.parse_args()
    generate(args.a,args.n,args.precision,args.path)
