"""Exact arithmetic verifier for the 73/100 Cartesian product domination bound."""
import json
import hashlib
from itertools import combinations
from fractions import Fraction

S = 1000000
D = 79990
T = 3*S


def require(value, label):
    if not value:
        raise RuntimeError(label)


def reduce_point(x, y, d):
    a, b = abs(x), abs(y)
    while b:
        a, b = b, a % b
    b = abs(d)
    while b:
        a, b = b, a % b
    if d < 0:
        a = -a
    return x//a, y//a, d//a


def cut(poly, line):
    # Keep the nonnegative half-plane. Homogeneous (y,q,n) is the paper's
    # (i,j,n), representing the load (u,v) = (i/n,j/n).
    if not poly:
        return ()
    a, b, c = line
    out = []
    i, j, k = poly[-1]
    v = i*a+j*b+k*c
    for x, y, d in poly:
        w = x*a+y*b+d*c
        if v*w < 0:
            out.append(reduce_point(w*i-v*x, w*j-v*y, w*k-v*d))
        if w >= 0:
            out.append((x,y,d))
        i,j,k,v = x,y,d,w
    return tuple(out) if len(out) >= 3 else ()


def branch(poly, line):
    a,b,c = line
    v = [a*x+b*y+c*d for x,y,d in poly]
    if min(v) >= 0:
        return ((1,poly),)
    if max(v) <= 0:
        return ((0,poly),)
    return ((1,cut(poly,line)),(0,cut(poly,(-a,-b,-c))))


def polygons(s, h, a, b, z, m):
    box = ((0,0,1),(10,0,1),(10,10,1),(0,10,1))
    shape = cut(cut(box,(1,1,-1)), (3*S,S,-s))
    planes = ((-2*a,-a,2*a-b),(-z,-z,z),(-3*z,-z,z*s//S))
    for i,(u,v,w) in enumerate(planes):
        if not z and i==2:
            continue
        poly=shape
        for j,(x,y,c) in enumerate(planes):
            if i!=j:
                poly=cut(poly,(u-x,v-y,w-c))
        if not poly:
            continue
        f = (4*S+u,T+v,w-h)
        if not m:
            yield poly,f,0,0,0
            continue
        for tax,p in bands(poly,m,0):
            for cap,r in bands(p,m,1):
                for pos,l in branch(r,(f[0],v,w-h)):
                    for big,cell in branch(l,(1,0,-1)):
                        yield cell,f,tax,cap,(2 if big else pos)


def bands(poly,m,j):
    for t,price in [(480000,m),(565000,m*3//5),(630000,m//5)]:
        rest=None
        for high,p in branch(poly,((1-j)*S,j*S,-t)):
            if not high:
                yield price,p
            else:
                rest=p
        if rest is None:
            return
        poly=rest
    yield 0,poly


def nonnegative(a,b,c):
    # a u^2 + b uv + c v^2, for nonnegative u,v. Endpoints checked first.
    return b >= 0 or b*b <= 4*a*c


def stats_at(point, f, U, V, active, config):
    z, cap, t0, t1, choices = config
    # (y,q,n) = (i,j,n). Each (k,u,j,d,e,l) is S times (K,U,J,B,E,L).
    # The local J below is SnI, distinct from the sampler parameter j = S*J.
    y,q,n=point
    F=f[0]*y+f[1]*q+f[2]*n
    # Divide by the coefficient of lambda (mode 0) or b_* (mode 1).
    # Round the mode 0 quotients down in units of 1/(S n).
    price=0
    low=30*S*n
    for idx,(k,u,j,d,e,l) in enumerate(choices):
        W=0 if idx else U
        t=t1 if idx else t0
        A=F-W*q
        J=(T-W)*q
        if idx:
            # Exact required credit in units of 1/(6 S^3 n).
            price=max(0,6*S*S*(2*t*n-F),
                      S*((6*t*n-3*J)*S-2*k*(F-3*S*q)),
                      3*S*(2*S*(d*n-F)+u*J),
                      3*S*S*((3*t-d)*n-F+e*(q-y)),
                      24*t*n*S*S//5-6*j*(F-3*S*q)*S-3*j*(2*S-j)*J,
                      3*S*S*(8*t*n-5*F+5*l*(q-y))//5)
        else:
            low=min(F-W*q-2*t*n,
                    F-3*S*q+(3*J-6*t*n)*S//(2*k),
                    A-d*n-u*J//(2*S) - (1 if u*J%(2*S) else 0),
                    (F-(3*t-d)*n-e*(q-y))//2,
                    F-3*S*q+((2*S-j)*j*J*5-8*t*n*S*S)//(10*j*S),
                    (5*F-8*t*n-5*l*(q-y))//10)
    if active==2:
        require(low>=0 and price<=min(z*n,cap*y)*6*S*S,"high vertex")
        return (y,n,0,0,0,0)
    if not active:
        require(low>=0 and not price,'inactive vertex')
        return (y,n,0,0,0,0)
    low = min(low, F-3*S*q,V*y)*6*S*S
    # y and lambda constraints are homogeneous quadratics along an edge.
    am = low*y-price*(n-y)
    bm = cap*6*S*S*y*y-price*n
    require(low>=0 and price<=z*6*S*S*y and am>=0 and bm>=0,'priced vertex')
    return (y,n,low,price,am,bm)


def expanded(point,f,U,funding,cfg,P):
    # Direct sampling expectations with no division by a probability.
    # Here (y,q,d) = (i,j,n) and (k,u,j,bar,e,l) = S*(K,U,J,B,E,L).
    # B stores SnF and adj stores 6 S^3 n I.
    z,cap,t0,t1,choices=cfg
    y,q,d=point
    B=f[0]*y+f[1]*q+f[2]*d
    if funding==1:
        x,D0,low,fee,_,_=P
    else:low=0;fee=0
    for idx,(t,(k,u,j,bar,e,l)) in enumerate(zip((t0,t1),choices)):
        M=0 if idx else U
        h0=0 if idx else low
        h1=fee if idx else 0
        V0=6*S*S
        adj=(T-M)*q*V0
        base=(B-3*S*q)*V0-h0
        node=base+adj
        target=t*d*V0
        anchor=bar*d*V0
        if funding==2 and idx:h1=min(z*d,cap*y)*V0
        require(node+h1>=2*target,'solo mismatch')
        require(2*k*base+3*S*adj+6*S*h1>=6*S*target,'three mismatch')
        require(2*S*(node+h1-anchor)>=u*adj,'isolated mismatch')
        require(B*V0-2*h0+2*h1-e*(q-y)*V0>=3*target-anchor,'mixed mismatch')
        require(10*j*S*base+5*j*(2*S-j)*adj+10*S*S*h1>=8*S*S*target,'large mismatch')
        require(5*(B*V0-2*h0+2*h1-l*(q-y)*V0)>=8*target,'pair mismatch')


def check_cell(cell, f, U, V, active, config):
    cap=config[1]*6*S*S
    def point(p):
        v=stats_at(p, f, U, V, active, config)
        expanded(p,f,U,active,config,v)
        return v
    def edge(p,a,r,b,depth):
        y,n,A,B,C,E=a
        x,d,G,H,I,J=b
        if (nonnegative(C,A*x+G*y-B*(d-x)-H*(n-y),I)
            and nonnegative(E,2*cap*x*y-B*d-H*n,J)):
            return 0
        require(depth>0,'edge depth')
        m=reduce_point(y*d+x*n,p[1]*d+r[1]*n,2*d*n)
        c=point(m)
        return 1+edge(p,a,m,c,depth-1)+edge(m,c,r,b,depth-1)
    v=[point(p) for p in cell]
    more=0
    if active:
        for i,p in enumerate(cell):
            more+=edge(cell[i-1],v[i-1],p,v[i],16)
    return len(v),more


def check_sampler(choice, m):
    k,u,j,d,e,l=choice
    require(2*S<=k<=T,'triple draw')
    require(0<=u<=S,'mixed share')
    require(S<=2*j<=2*S,'large draw')
    require(e*S>=T*S-(T-m)*u,'mixed debit')
    require(4*l>=T+3*m,'large debit')
    require(max(e,l)<=2*S,'tail slope')


def check_local(s,h,a,b,z,cap,m,t0,t1,choices):
    require(S<=a<=2*S and b>=0,'slope')
    require(0<=z<=7*S//10 and cap>=0,'price cap')
    require(0<=m<=S//2,'reserve cap')
    require(m%5==0,'step precision')
    require(m or z==cap==0,'unpriced mode')
    require(0<=t0<=S and 0<=t1<=S,'retention')
    require(3*S//2<=s<=h<=T,'cover intercept')
    require(len(choices)==2,'sampling modes')
    check_sampler(choices[0],m)
    check_sampler(choices[1],0)
    cfg=z,cap,t0,t1,choices
    cells=vertices=extra=0
    area2=0
    for cell,f,u,v,active in polygons(s,h,a,b,z,m):
        subtotal=0
        for i,(x,y,n) in enumerate(cell):
            px,py,pn=cell[i-1]
            subtotal+=Fraction(px*y-py*x,n*pn)
            require(n>0 and 0<=x<=10*n and 0<=y<=10*n and
                    x+y>=n and (3*x+y)*S>=s*n,'clipped domain')
            require(f[0]*x+f[1]*y+f[2]*n==4*S*x+T*y-h*n+
                    max(a*(2*n-2*x-y)-b*n,z*(n-y-x),
                        (z*s//S)*n-z*(3*x+y)), 'active plane')
        require(subtotal>=0,'polygon orientation')
        area2+=subtotal
        cnt,mid=check_cell(cell,f,u,v,active,cfg)
        cells+=1
        vertices+=cnt
        extra+=mid
    require(cells>0,'empty cover')
    require(2*S*S*area2==397*S*S+2*s*S-s*s,'polygon area')
    return cells,vertices,extra


def check_transfer(x, y, arg):
    s,h,a,b,z,cap,m,t0,t1,choices=arg
    sx=T-2*x
    require(s==T-2*y, 'opposite intercept')
    require(b*2*sx>=a*(2*x-D),'clean intercept')
    require(2*sx*S*2*s>=a*((3*sx-4*S)*2*s+max(0,2*y-D)*S),
            'clean packing')
    require(2*sx*(100*h-73*cap)>=a*365*S,'initial incidences')


def leaf(box,kind,groups):
    l,x,j,y=box
    require(0<=l<x<=750000 and 0<=j<y<=x,'box range')
    require(kind in (1,2,3),'leaf kind')
    require(len(groups)==kind-1,'direction count')
    if kind==1:
        require(2*y<=D,'small bound')
        return []
    raw=groups[0]
    check_transfer(x,y,raw)
    if kind==2:
        require(raw[1]==raw[0],'direct intercept')
        require(raw[4:7]==(0,0,0),'direct weights')
        require(2*l*raw[7]>(2*y-D)*S,'direct deficit')
    else:
        rev=groups[1]
        check_transfer(y,x,rev)
        require(raw[4:6]==rev[4:6],'shared charge')
        da=max((T-rev[1])*S-2*l*raw[7], 2*x*(S-raw[8]))
        db=max((T-raw[1])*S-2*j*rev[7], 2*y*(S-rev[8]))
        require(100*(da+db)<16*S*S,'two deficits')
    return [check_local(*a) for a in groups]


def unpack(line):
    nums=tuple(map(int,line.split()))
    require(len(nums) in (5,26,47),'record width')
    groups=[]
    for i in range(5,len(nums),21):
        a=nums[i:i+21]
        groups.append(a[:9]+((a[9:15],a[15:]),))
    return nums[:4],nums[4],tuple(groups)


def replay(body):
    rows=body.splitlines()
    n=0
    depth=0
    bins=[0,0,0,0]
    totals=[0,0,0]
    def walk(box,k):
        nonlocal n,depth
        require(n<len(rows),'missing record')
        p,q,r,s=box
        if r>=q:
            return
        data=unpack(rows[n])
        if data[0]==box:
            bills=leaf(*data)
            for cost in bills:
                for j,value in enumerate(cost):
                    totals[j]+=value
            bins[data[1]]+=1
            n+=1
            depth=max(depth,k)
            return
        require(k<26 and max(q-p,s-r)>1,'coverage')
        if q-p>=s-r:
            t=(q+p)//2
            walk((p,t,r,min(t,s)),k+1)
            walk((t,q,r,s),k+1)
        else:
            t=(r+s)//2
            walk((p,q,r,t),k+1)
            walk((p,q,t,s),k+1)
    walk((0,750000,0,750000),0)
    require(n==len(rows),'trailing data')
    return [bins[1:],depth,totals]


def digest(s):
    return hashlib.sha256(s.encode('ascii')).hexdigest()


OUTSIDE_SCALE=10**10


def outside_terms(row):
    # p = q = 89/500. The inputs, q, pq, A' and F' use the same scale.
    scale=OUTSIDE_SCALE
    q,pq=1780000000,316840000
    b,P,e,j,eta,L,R=row
    A=q-pq-e+j-P
    F=pq+2*e-j-b
    # Return qg, qu, qL_W and qR_W multiplied by scale squared.
    return q*(scale-q+eta)-scale*A, scale*F, q*L, q*R


def witness(row):
    qg,qu,qL,qR=outside_terms(row)
    # Twice the joint violation times the square of the input scale.
    return 2*(3*qg-qu)-qL-3*qR


WITNESSES=(
    (13486168,298399388,484706082,121979973,206,4088780996,1624643187),
    (9097081,299568539,484937873,120149320,900000,4108391595,1659723755))


def indices(bits):
    while bits:
        v=bits & -bits
        yield v.bit_length()-1
        bits-=v


def card(bits):
    return bin(bits).count('1')


def full(N):
    return (1<<len(N))-1


def neighborhood(N,A):
    z=0
    for i in indices(A):
        z|=N[i]
    return z


def graph(n,rule):
    return tuple(sum(1<<j for j in range(n) if i==j or rule(i,j))
                 for i in range(n))


def valid_graph(N):
    require(all(0<=w<=full(N) for w in N),'mask range')
    require(all(w & (1<<i) for i,w in enumerate(N)),'closed masks')
    require(all(N[j] & (1<<i) for i,w in enumerate(N) for j in indices(w)),
            'mask symmetry')


def cycle(n):
    return graph(n,lambda i,j:(i-j)%n in (1,n-1))


def subsets_graph(n,r,intersect):
    sets=[sum(1<<i for i in z) for z in combinations(range(n),r)]
    return graph(len(sets),lambda i,j:bool(sets[i]&sets[j])==intersect)


def square(A,B):
    m=len(B)
    return tuple((B[j]<<(m*i))|sum(1<<(m*x+j) for x in indices(A[i]))
                 for i in range(len(A)) for j in range(m))


def minimum(N,U):
    def search(left,d):
        if not left:
            return 0
        if not d:
            return None
        if d*max(card(v & left) for v in N)<card(left):
            return None
        v=min(indices(left),key=lambda i:card(N[i]))
        for i in indices(N[v]):
            z=search(left & ~N[i],d-1)
            if z is not None:
                return (1<<i)|z
        return None
    for d in range(len(N)+1):
        ans=search(U,d)
        if ans is not None:
            return ans
    raise RuntimeError('cover search')


def tested_sets(N):
    if len(N)<=10:
        return range(full(N)+1)
    return (0,full(N))+tuple(1<<i for i in range(len(N)))


def parts(N,A):
    left=full(N) & ~neighborhood(N,A)
    cover=minimum(N,left)
    out=[]
    for i in indices(cover):
        out.append(left & N[i])
        left &= ~N[i]
    require(not left and all(out),'partition cover')
    return out


def near_packing(N,U):
    chosen=0
    while U:
        i=next(indices(U))
        U^=1<<i
        b=neighborhood(N,N[i]) & U
        if b:
            U-=b & -b
        else:
            chosen|=1<<i
    return chosen


def sums(v,A):
    return sum(v[i] for i in indices(A))


def largest_limited(N,U,limit):
    # A center can be used once or twice. Each extension tests all
    # centers meeting the new vertex, using symmetry of the masks.
    best=0
    def grow(remaining,one,two,chosen):
        nonlocal best
        if card(chosen)>card(best):
            best=chosen
        while remaining and card(chosen)+card(remaining)>card(best):
            t=remaining & -remaining
            remaining-=t
            B=N[t.bit_length()-1]
            if not (B & (one if limit==1 else two)):
                grow(remaining,one|B,two|(one&B),chosen|t)
    grow(U,0,0,0)
    require(all(card(best & a)<=limit for a in N),'limited mask')
    return best


def outside_test(A,B,cols):
    P=largest_limited(A,full(A),1)
    Q=largest_limited(B,full(B),1)
    W=full(A) ^ neighborhood(A,P)
    R=card(largest_limited(A,W,1))
    L=card(largest_limited(A,W,2))
    s=card(minimum(A,W))
    center=sum(card(cols[h] & ~P) for h in indices(Q))
    shell=sum(card(cols[h] & ~P) for h in indices(neighborhood(B,Q) ^ Q))
    missed_total = 0
    for h in indices(Q):
        U=W & ~neighborhood(A,cols[h])
        missed_total += card(U)
        c=card(minimum(A,U))
        require(c+card(cols[h] & ~P)>=s,'outside cover')
        require(2*(3*c-card(U))<=L+3*R,'outside joint cost')
    require(missed_total <= shell, 'outside missed')
    require(card(Q)*(6*s-L-3*R)<=2*(3*center+shell),'outside columns')


def audit_direction(A,B,rows,k,l):
    m=len(A);n=len(B);M=sum(map(card,rows))
    cols=tuple(sum(1<<i for i in range(m) if rows[i]>>h & 1) for h in range(n))
    outside_test(A,B,cols)
    loads=tuple(map(card,cols))
    masses=tuple(map(card,rows))
    rlist=[]
    excess=[]
    for i,S0 in enumerate(rows):
        missing=full(B) & ~neighborhood(B,S0)
        block=sums(masses,A[i])
        projection=0
        for j in indices(A[i]):
            projection|=rows[j]
        require(missing & ~projection==0,'missed target')
        isolated=sum(1<<h for h in indices(missing)
                     if B[h] & missing==1<<h)
        clean=near_packing(B,isolated)
        clean=sum(1<<h for h in indices(clean)
                  if B[h]&projection==1<<h)
        repeat=block-card(projection)
        require(card(clean)>=2*l-block-card(S0)+repeat,'clean count')
        require(all(not (A[i] & ~neighborhood(A,cols[h])) for h in indices(clean)),
                'clean coverage')
        require(all(card(v & clean)<=1 for v in B),'clean packing')
        rlist.append(clean)
        excess.append(repeat)
    weight=tuple(min(2*w,k) for w in loads)
    energy=sum(w*max(0,k-x) for x,w in zip(loads,weight))
    # Use integer price weights in units of 1/(2k).
    has_profile=len(B)<=10
    plain=adjusted=0
    targets=0
    if has_profile:
        costs=[0]*6
        for U in tested_sets(B):
            centers=card(minimum(B,U))
            size=card(U)
            D0=3*centers-size
            for t in range(1,6):
                costs[t]=max(costs[t],t*centers-size)
            plain=max(plain,D0)
            adjusted=max(adjusted,2*k*D0-sums(weight,neighborhood(B,U)))
            targets+=1
        require(all((t+1)*M>=k*(t*l-costs[t]) for t in range(1,6)),
                'general cost')
        for i,r in enumerate(rows):
            require(sums(masses,A[i])+2*card(r)>=3*l-plain,'local cost')
    count=0
    for P in tested_sets(A):
        count+=1
        total=neighborhood(A,P)
        cells=parts(A,P)
        initial=[0]*n
        repeated=[0]*n
        hit=[0]*n
        missed=[0]*n
        rcount=sum(excess[i] for i in indices(P))
        raw=0
        for segment in cells:
            C=0
            for i in indices(segment):
                C|=rows[i]
            F=full(B) & ~neighborhood(B,C)
            for h in indices(C):
                hit[h]+=1
            for h in indices(F):
                missed[h]+=1
                require(segment & ~neighborhood(A,cols[h])==0,'missed part')
            for h in indices(neighborhood(B,F)):
                initial[h]+=1
            if has_profile:
                raw+=3*card(minimum(B,F))-card(F)
        gap=card(P)+len(cells)-k
        require(0<=gap<=card(P),'cover excess')
        K=L=credits=loss=0
        for h,C in enumerate(cols):
            kh=card(C & ~P)-missed[h]
            lh=card(C & ~total)-hit[h]
            t=sum((rlist[i]>>h)&1 for i in indices(P))
            require(kh>=max(0,t-gap) and lh>=0,'group replacement')
            repeated[h]=max(0,card(C & total)-card(P))
            require(initial[h]+loads[h]<=k+gap+lh+repeated[h],'neighborhood absence')
            K+=kh
            L+=lh
            credits+=min(t,gap)*loads[h]
            loss+=max(0,t-gap)
        require(credits<=gap*M and loss<=K,'split budget')
        require(sum(repeated)<=rcount,'block repeats')
        if has_profile:
            require(2*k*raw<=adjusted*len(cells)+sums(
                tuple(x*y for x,y in zip(initial,weight)),full(B)),'weighted defect')
            lhs=2*k*(3*sums(masses,total)+sums(masses,P)+K+3*L)
            lhs+=(6*k*l-adjusted)*(gap-card(P))
            rhs=2*k*(4*M-3*k*l)+k*adjusted+energy+gap*sum(weight)+k*(rcount+L)
            require(lhs<=rhs,'weighted partition')
    return count,targets


def board(A,B,D0,k,l):
    require(0<=D0<=full(square(A,B)),'board range')
    require(neighborhood(square(A,B),D0)==full(square(A,B)),'board domination')
    require(100*card(D0)>73*k*l,'product test')
    a=tuple((D0>>(i*len(B)))&full(B) for i in range(len(A)))
    b=tuple(sum(1<<i for i,row in enumerate(a) if row>>h&1) for h in range(len(B)))
    c,t=audit_direction(A,B,a,k,l)
    e,u=audit_direction(B,A,b,l,k)
    return c+e,t+u


def small_graphs(n):
    pairs=list(combinations(range(n),2))
    for code in range(1<<len(pairs)):
        N=[1<<i for i in range(n)]
        for i in indices(code):
            x,y=pairs[i]
            N[x]|=1<<y
            N[y]|=1<<x
        yield tuple(N)


def critical(N,k):
    # Every missing edge must be witnessed. Return the number of witnesses.
    count=0
    for i,j in combinations(range(len(N)),2):
        if N[i]>>j & 1:
            continue
        found=False
        for x,y in ((i,j),(j,i)):
            for B in combinations([v for v in range(len(N)) if v!=x and v!=y],k-2):
                C=(1<<x)|sum(1<<v for v in B)
                if neighborhood(N,C)==full(N)^(1<<y):
                    found=True
                    break
            if found:
                break
        require(found,'critical edge')
        count+=1
    return count


def components(N,Z):
    while Z:
        A=Z & -Z
        while True:
            B=neighborhood(N,A)&Z
            if A==B:
                break
            A=B
        Z ^= A
        yield A


def profile(N):
    # Compare the two unconstrained maxima to sums over disjoint components.
    n=len(N)
    common=tuple(neighborhood(N,z) for z in N)
    charges=tuple((2*i+card(w))%5 for i,w in enumerate(N))
    best=[0,0]
    components_best=[0,0]
    limited=0
    for A in range(1<<n):
        cov=card(minimum(N,A))
        cost=3*cov-card(A)
        tax=sums(charges,neighborhood(N,A))
        best[0]=max(best[0],cost)
        best[1]=max(best[1],5*cost-tax)
        if max(card(A&x) for x in N)>2:
            continue
        limited+=1
        R=0
        for C in components(common,A):
            j=card(C)
            R+=(j+3*(j%2))//2
        require(R<=cost,'component excess')
        components_best[0]=max(components_best[0],R)
        components_best[1]=max(components_best[1],5*R-tax)
    require(best==components_best,'component maxima')
    return limited


def extension(N):
    count=0
    for Q in range(1<<len(N)):
        y=tuple(5 if (Q>>i)&1 else 1 for i in range(len(N)))
        # Wages at scale 7, t=2, c=0. lambda is 1 on each high row.
        v=tuple((Q>>i)&1 for i in range(len(N)))
        for A in range(1<<len(N)):
            R=neighborhood(N,A)
            E=A|(Q & ~R)
            gain=3*sums(y,neighborhood(N,E))+sums(y,E)-14*card(E)
            base=3*sums(y,R)+sums(y,A)-14*card(A)
            require(gain>=base+card(Q)-sums(v,R),'extension gain')
            count+=1
    return count


def tiny():
    graphs=[]
    limited=augmented=0
    for n in range(1,5):
        for A in small_graphs(n):
            limited+=profile(A)
            augmented+=extension(A)
            if n<=3:
                graphs.append(A)
    pairs=placements=dom=opt=mass=ps=us=0
    for i,A in enumerate(graphs):
        k=card(minimum(A,full(A)))
        for B in graphs[i:]:
            pairs+=1
            l=card(minimum(B,full(B)))
            prod=square(A,B)
            z=card(minimum(prod,full(prod)))
            mass+=z
            for C in range(1<<len(prod)):
                placements+=1
                if neighborhood(prod,C)==full(prod):
                    dom+=1
                    require(card(C)>=z,'small optimum')
                    if card(C)==z:
                        opt+=1
                        inc,targets=board(A,B,C,k,l)
                        ps+=inc
                        us+=targets
    return [len(graphs),pairs,placements,dom,opt,mass,ps,us,limited,augmented]


def named():
    extra=(211,15,198,58,217,232,117,181)
    data=(
        (cycle(4),4,2,3075,2),
        (cycle(5),5,2,8470657,0),
        (cycle(7),4,3,8529927,0),
        (subsets_graph(5,2,False),4,3,143139365,0),
        (subsets_graph(6,2,False),2,3,663,0),
        (extra,4,3,10748945,14),
        (subsets_graph(9,3,True),2,3,
         187072209579376420630834473978074350338254670135297,840))
    rows=[]
    for A,n,k,P,r in data:
        B=cycle(n)
        valid_graph(A)
        valid_graph(B)
        l=card(minimum(B,full(B)))
        require(card(minimum(A,full(A)))==k,'named factor')
        if r:
            require(critical(A,k)==r,'critical total')
        checks,targets=board(A,B,P,k,l)
        rows.append([len(A),n,k,l,card(P),r,checks,targets])
    require(all(card(v)==64 for v in data[-1][0]),'uniform weights')
    return rows


def structural():
    N=(211,15,198,58,217,232,117,181)
    require(N[0]|N[1]==full(N)^(1<<5),'one orientation')
    require(all((N[5]|w)!=full(N)^(1<<0) for w in N),'absent orientation')
    def cliques(j):
        return [a for a in combinations(range(8),j)
                if all(N[x] & (1<<y) for x,y in combinations(a,2))]
    require(cliques(3)==[(0,4,6),(0,4,7)] and not cliques(4),'clique obstacle')
    ans=[]
    for r,n,h in ((2,6,5),(3,84,64)):
        A=subsets_graph(r*r,r,True)
        require(len(A)==n and all(card(w)==h for w in A),'intersection order')
        require(card(minimum(A,full(A)))==r,'intersection cover')
        require(card(largest_limited(A,full(A),1))==1,'intersection packing')
        require(2*h>n,'intersection weight')
        if r==2:
            require(critical(A,r)==3,'octahedral edges')
        trials=0
        for targets in combinations(A,r):
            common=full(A)
            for w in targets:
                common &= w
            require(common,'intersection center')
            trials+=1
        ans.append(trials)
    return ans



CERTIFICATE="""0 23437 0 23437 1
23437 46875 0 46875 2 2906250 2906250 1231160 2917 0 0 0 293575 293575 2990000 583333 1000000 -333469 1250010 1250000 2990000 583333 1000000 -333469 1250010 1250000
46875 93750 0 46875 2 2906250 2906250 1266919 24216 0 0 0 146785 146785 2990000 583333 1000000 -453676 1250010 1250000 2990000 583333 1000000 -453676 1250010 1250000
46875 58593 46875 58593 2 2882814 2882814 1238606 7993 0 0 0 396769 396769 2990000 583333 1000000 -68514 1250010 1250000 2990000 583333 1000000 -68514 1250010 1250000
58593 70312 46875 70312 2 2859376 2859376 1246250 13216 0 0 0 517426 517426 2990000 583333 1000000 120252 1250010 1250000 2990000 583333 1000000 120252 1250010 1250000
70312 93750 46875 70312 2 2859376 2859376 1264574 24172 0 0 0 431186 431186 2990000 583333 1000000 -46401 1250010 1250000 2990000 583333 1000000 -46401 1250010 1250000
70312 82031 70312 82031 3 2835938 2860938 1254098 18591 650000 1200000 280000 206736 512441 2980000 643382 990000 -252534 1250010 1250000 2990000 586667 1000000 417415 1240010 1240000 2835938 2890938 1254098 18591 650000 1200000 280000 420071 512441 2980000 643382 990000 21753 1250010 1250000 2990000 586667 1000000 417415 1240010 1240000
82031 93750 70312 82031 2 2835938 2835938 1263375 24149 0 0 0 512447 512447 2990000 586667 1000000 158184 1240010 1250000 2990000 586667 1000000 158184 1240010 1250000
82031 93750 82031 93750 3 2812500 2837500 1262159 24126 650000 1200000 280000 320062 573387 2970000 643382 990000 -83045 1250010 1250000 2990000 586667 1000000 537759 1240010 1240000 2812500 2867500 1262159 24126 650000 1200000 280000 502920 573387 2970000 643382 990000 156208 1250010 1250000 2010000 586667 1000000 537759 1240010 1240000
93750 140625 0 93750 2 2812500 2812500 1302272 48203 0 0 0 573393 573393 2990000 586667 1000000 66102 1240010 1240000 2990000 586667 1000000 66102 1240010 1240000
140625 187500 0 93750 2 2812500 2812500 1348178 75759 0 0 0 382262 382262 2990000 583333 1000000 -91351 1250010 1250000 2990000 583333 1000000 -91351 1250010 1250000
93750 99609 93750 99609 3 2800782 2825782 1266271 26954 650000 1200000 280000 342550 598481 2960000 643382 980000 -11769 1250010 1250000 2990000 586667 1000000 573289 1240010 1240000 2800782 2855782 1266271 26954 650000 1200000 280000 502550 598481 2960000 643382 990000 212708 1250010 1250000 2990000 586667 1000000 573289 1240010 1240000
99609 105468 93750 99609 3 2800782 2825782 1271075 29840 650000 1200000 280000 381221 620786 2960000 643382 990000 41250 1250010 1250000 2990000 586667 1000000 606748 1240010 1240000 2789064 2844064 1265645 26941 650000 1200000 280000 502550 598481 2950000 643382 980000 221946 1250010 1250000 2990000 586667 1000000 571180 1240010 1240000
99609 105468 99609 105468 3 2789064 2814064 1270441 29825 650000 1200000 280000 381221 620786 2950000 643382 980000 50217 1250010 1250000 2990000 586667 1000000 604638 1240010 1240000 2789064 2844064 1270441 29825 650000 1200000 280000 531810 620786 2950000 643382 980000 261616 1250010 1250000 2990000 586667 1000000 604638 1240010 1240000
105468 117187 93750 105468 3 2789064 2814064 1280267 35736 650000 1200000 280000 471158 658708 2950000 643382 980000 138519 1250010 1250000 2990000 586667 1000000 661522 1240010 1240000 2765626 2820626 1269158 29795 650000 1200000 280000 565046 620786 2930000 643382 970000 274862 1250010 1250000 2990000 586667 1000000 600419 1240010 1240000
105468 111327 105468 111327 3 2777346 2802346 1274668 32740 650000 1200000 280000 415596 640744 2950000 643382 980000 101998 1250010 1250000 2990000 586667 1000000 632465 1240010 1240000 2777346 2832346 1274668 32740 650000 1200000 280000 557819 640744 2950000 643382 980000 302169 1250010 1250000 2990000 586667 1000000 632465 1240010 1240000
111327 117187 105468 111327 3 2777346 2802346 1279613 35718 650000 1200000 280000 446361 658708 2950000 643382 980000 143777 1250010 1250000 2990000 586667 1000000 659413 1240010 1240000 2765626 2820626 1274016 32723 650000 1200000 280000 557819 640744 2930000 643382 980000 310240 1250010 1250000 2990000 586667 1000000 630356 1240010 1240000
111327 114257 111327 114257 3 2771486 2796486 1276803 34214 650000 1200000 280000 420042 649956 2950000 643382 980000 126061 1250010 1250000 2990000 586667 1000000 645230 1240010 1240000 2771486 2826486 1276803 34214 650000 1200000 280000 554781 649956 2950000 643382 980000 321050 1250010 1250000 2990000 586667 1000000 645230 1240010 1240000
114257 117187 111327 114257 3 2771486 2796486 1279284 35708 650000 1200000 280000 434915 658708 2950000 643382 980000 146403 1250010 1250000 2990000 586667 1000000 658358 1240010 1240000 2765626 2820626 1276475 34205 650000 1200000 280000 554781 649956 2930000 643382 980000 326511 1250010 1250000 2990000 586667 1000000 644175 1240010 1240000
114257 117187 114257 117187 3 2765626 2790626 1278954 35699 650000 1200000 280000 434915 658708 2940000 643382 980000 151864 1250010 1250000 2990000 586667 1000000 657303 1240010 1240000 2765626 2820626 1278954 35699 650000 1200000 280000 566198 658708 2940000 643382 980000 341930 1250010 1250000 2990000 586667 1000000 657303 1240010 1240000
117187 128906 93750 105468 2 2789064 2789064 1290419 41842 0 0 0 558710 558710 2990000 586667 1000000 276202 1240010 1240000 2990000 586667 1000000 276202 1240010 1240000
117187 123046 105468 111327 3 2777346 2802346 1284639 38744 650000 1200000 280000 474038 674959 2950000 643382 980000 181417 1250010 1250000 2990000 586667 1000000 683789 1240010 1240000 2753908 2808908 1273360 32706 650000 1200000 280000 557819 640744 2920000 643382 970000 321216 1250010 1250000 2990000 586667 1000000 628247 1240010 1240000
117187 123046 111327 114257 3 2771486 2796486 1284306 38733 650000 1200000 280000 474038 674959 2950000 643382 990000 184060 1250010 1250000 2990000 586667 1000000 682734 1240010 1240000 2753908 2808908 1275815 34187 650000 1200000 280000 554781 649956 2920000 643382 970000 337488 1250010 1250000 2990000 586667 1000000 642066 1240010 1240000
117187 123046 114257 117187 3 2765626 2790626 1283972 38723 650000 1200000 280000 474038 674959 2940000 643382 980000 189522 1250010 1250000 2990000 586667 1000000 681680 1240010 1240000 2753908 2808908 1278290 35681 650000 1200000 280000 566198 658708 2920000 643382 970000 352907 1250010 1250000 2990000 586667 1000000 655194 1240010 1240000
123046 128906 105468 111327 2 2777346 2777346 1289749 41820 0 0 0 579723 579723 2990000 586667 1000000 349806 1240010 1240000 2990000 586667 1000000 349806 1240010 1240000
123046 128906 111327 117187 3 2765626 2790626 1289074 41798 650000 1200000 280000 499090 689736 2950000 643382 980000 223613 1250010 1250000 2990000 586667 1000000 703844 1240010 1240000 2742188 2797188 1277621 35662 650000 1200000 280000 581099 658708 2920000 643382 970000 363885 1250010 1250000 2010000 586667 970000 686227 1240010 1240000
128906 140625 93750 105468 2 2789064 2789064 1300912 48153 0 0 0 507917 507917 2990000 586667 1000000 210063 1240010 1240000 2990000 586667 1000000 210063 1240010 1240000
128906 134765 105468 117187 2 2765626 2765626 1294259 44924 0 0 0 598828 598828 2990000 586667 1000000 385507 1240010 1240000 2990000 586667 1000000 385507 1240010 1240000
134765 140625 105468 117187 2 2765626 2765626 1299533 48102 0 0 0 572794 572794 2990000 586667 1000000 348415 1240010 1240000 2990000 586667 1000000 348415 1240010 1240000
117187 120116 117187 120116 3 2759768 2786515 1281119 37195 650000 1200000 280000 449035 667031 2930000 643382 970000 176544 1250010 1250000 2990000 586667 1000000 668732 1240010 1240000 2759768 2814768 1281119 37195 650000 1200000 280000 569583 667031 2930000 643382 970000 351134 1250010 1250000 2990000 586667 1000000 668732 1240010 1240000
120116 123046 117187 120116 3 2759768 2786110 1283637 38713 650000 1200000 280000 462478 674959 2930000 643382 980000 194923 1250010 1250000 2990000 586667 1000000 680625 1240010 1240000 2753908 2808908 1280784 37185 650000 1200000 280000 571311 667031 2920000 643382 970000 359152 1250010 1250000 2990000 586667 1000000 667677 1240010 1240000
120116 123046 120116 123046 3 2753908 2782824 1283300 38703 650000 1200000 280000 462478 674959 2920000 643382 970000 200246 1250010 1250000 2990000 586667 1000000 679570 1240010 1240000 2753908 2808908 1283300 38703 650000 1200000 280000 571056 674959 2920000 643382 970000 357552 1250010 1250000 2990000 586667 1000000 679570 1240010 1240000
123046 125976 117187 120116 3 2759768 2785706 1286175 40244 650000 1200000 280000 475278 682519 2930000 643382 980000 212410 1250010 1250000 2990000 586667 1000000 691965 1240010 1240000 2748048 2803048 1280448 37176 650000 1200000 280000 573033 667031 2930000 643382 970000 367161 1250010 1250000 2990000 586667 1000000 666623 1240010 1240000
123046 125976 120116 123046 3 2753908 2782409 1285836 40233 650000 1200000 280000 475278 682519 2920000 643382 970000 217734 1250010 1250000 2990000 586667 1000000 690910 1240010 1240000 2748048 2803048 1282962 38693 650000 1200000 280000 572785 674959 2930000 643382 970000 365573 1250010 1250000 2990000 586667 1000000 678516 1240010 1240000
125976 128906 117187 120116 3 2759768 2785304 1288734 41787 650000 1200000 280000 487482 689736 2930000 643382 980000 229066 1250010 1250000 2990000 586667 1000000 702790 1240010 1240000 2742188 2797188 1280111 37166 650000 1200000 280000 574749 667031 2930000 643382 970000 375161 1250010 1250000 2010000 586667 970000 698711 1240010 1240000
125976 128906 120116 123046 3 2753908 2781995 1288393 41776 650000 1200000 280000 487482 689736 2920000 643382 970000 234391 1250010 1250000 2990000 586667 1000000 701735 1240010 1240000 2742188 2797188 1282623 38683 650000 1200000 280000 574508 674959 2930000 643382 970000 373586 1250010 1250000 2010000 586667 970000 710604 1240010 1240000
123046 125976 123046 125976 3 2748048 2779123 1285496 40223 650000 1200000 280000 475278 682519 2930000 643382 970000 223058 1250010 1250000 2990000 586667 1000000 689856 1240010 1240000 2748048 2803048 1285496 40223 650000 1200000 280000 572500 682519 2930000 643382 970000 363955 1250010 1250000 2990000 586667 1000000 689856 1240010 1240000
125976 128906 123046 125976 3 2748048 2778697 1288051 41765 650000 1200000 280000 487482 689736 2930000 643382 970000 239716 1250010 1250000 2990000 586667 1000000 700680 1240010 1240000 2742188 2797188 1285155 40212 650000 1200000 280000 574230 682519 2930000 643382 970000 371980 1250010 1250000 2010000 586667 970000 721944 1240010 1240000
125976 128906 125976 128906 3 2742188 2775410 1287708 41754 650000 1200000 280000 487482 689736 2930000 643382 970000 245039 1250010 1250000 2010000 586667 990000 732768 1240010 1240000 2742188 2797188 1287708 41754 650000 1200000 280000 573921 689736 2930000 643382 970000 370345 1250010 1250000 2010000 586667 970000 732768 1240010 1240000
128906 131835 117187 120116 3 2759768 2784903 1291314 43343 650000 1200000 280000 499124 696629 2940000 643382 980000 244940 1250010 1250000 2990000 586667 1000000 713129 1240010 1240000 2736330 2791330 1279773 37156 650000 1200000 280000 576458 667031 2910000 643382 970000 383053 1250010 1250000 2010000 586667 980000 697656 1240010 1240000
128906 131835 120116 123046 3 2753908 2781582 1290971 43331 650000 1200000 280000 499124 696629 2930000 643382 970000 250266 1250010 1250000 2990000 586667 1000000 712075 1240010 1240000 2736330 2791330 1282282 38672 650000 1200000 280000 576225 674959 2910000 643382 970000 381178 1250010 1250000 2010000 586667 980000 709549 1240010 1240000
131835 134765 117187 120116 3 2759768 2784768 1293916 44912 650000 1200000 280000 510260 703225 2940000 643382 980000 260076 1250010 1250000 2990000 586667 1000000 723023 1240010 1240000 2730470 2785470 1279433 37146 650000 1200000 280000 577035 667031 2900000 643382 960000 386442 1250010 1250000 2010000 586667 980000 696601 1240010 1240000
131835 134765 120116 123046 3 2753908 2781171 1293571 44900 650000 1200000 280000 510260 703225 2930000 643382 970000 265420 1250010 1250000 2990000 586667 1000000 721968 1240010 1240000 2730470 2785470 1281941 38662 650000 1200000 280000 577936 674959 2900000 643382 970000 386236 1250010 1250000 2010000 586667 980000 708494 1240010 1240000
128906 134765 123046 125976 3 2748048 2777849 1293224 44888 650000 1200000 280000 521854 703225 2930000 643382 970000 270746 1250010 1250000 2990000 586667 1000000 720913 1240010 1240000 2730470 2785470 1284469 40191 650000 1200000 280000 577673 682519 2910000 643382 970000 384365 1250010 1250000 2010000 586667 980000 719834 1240010 1240000
128906 134765 125976 128906 3 2742188 2774539 1292877 44876 650000 1200000 280000 521854 703225 2930000 643382 970000 276072 1250010 1250000 2010000 586667 990000 753001 1240010 1240000 2730470 2785470 1287017 41731 650000 1200000 280000 577378 689736 2910000 643382 970000 382478 1250010 1250000 2010000 586667 980000 730659 1240010 1240000
134765 137695 117187 120116 2 2759768 2759768 1296539 46494 0 0 0 594528 594528 2990000 586667 1000000 403060 1240010 1240000 2990000 586667 1000000 403060 1240010 1240000
134765 137695 120116 123046 3 2753908 2780762 1296192 46481 650000 1200000 280000 520907 709540 2930000 643382 980000 279894 1250010 1250000 2990000 586667 1000000 731441 1240010 1240000 2724610 2779610 1281598 38652 650000 1200000 280000 579641 674959 2890000 643382 960000 391282 1250010 1250000 2010000 586667 980000 707440 1240010 1240000
137695 140625 117187 123046 2 2753908 2753908 1298836 48076 0 0 0 603156 603156 2990000 586667 1000000 420625 1240010 1240000 2990000 586667 1000000 420625 1240010 1240000
134765 137695 123046 125976 3 2748048 2777428 1295844 46469 650000 1200000 280000 520907 709540 2930000 643382 970000 285221 1250010 1250000 2990000 586667 1000000 730386 1240010 1240000 2724610 2779610 1284123 40180 650000 1200000 280000 579385 682519 2890000 643382 960000 389433 1250010 1250000 2010000 586667 980000 718780 1240010 1240000
134765 137695 125976 128906 3 2742188 2774105 1295494 46456 650000 1200000 280000 520907 709540 2930000 643382 970000 290547 1250010 1250000 2010000 586667 990000 762474 1240010 1240000 2724610 2779610 1286670 41720 650000 1200000 280000 579098 689736 2900000 643382 960000 387567 1250010 1250000 2010000 586667 980000 729604 1240010 1240000
137695 140625 123046 125976 3 2748048 2777008 1298485 48063 650000 1200000 280000 531102 715592 2930000 643382 970000 299057 1250010 1250000 2990000 586667 1000000 739464 1240010 1240000 2718750 2773750 1283777 40169 650000 1200000 280000 581091 682519 2900000 643382 960000 394489 1250010 1250000 2010000 586667 990000 717725 1240010 1240000
137695 140625 125976 128906 3 2742188 2773673 1298133 48050 650000 1200000 280000 531102 715592 2930000 643382 970000 304385 1250010 1250000 2010000 586667 990000 771552 1240010 1240000 2718750 2773750 1286322 41709 650000 1200000 280000 580812 689736 2900000 643382 960000 392644 1250010 1250000 2010000 586667 990000 728549 1240010 1240000
128906 131835 128906 131835 3 2736330 2771687 1289934 43296 650000 1200000 280000 499124 696629 2930000 643382 970000 265341 1250010 1250000 2010000 586667 980000 742053 1240010 1240000 2736330 2791330 1289934 43296 650000 1200000 280000 575316 696629 2930000 643382 970000 375453 1250010 1250000 2010000 586667 980000 742053 1240010 1240000
131835 134765 128906 131835 3 2736330 2771240 1292528 44863 650000 1200000 280000 510260 703225 2930000 643382 970000 280244 1250010 1250000 2010000 586667 980000 751947 1240010 1240000 2730470 2785470 1289586 43285 650000 1200000 280000 577049 696629 2910000 643382 970000 380575 1250010 1250000 2010000 586667 980000 740999 1240010 1240000
131835 134765 131835 134765 3 2730470 2767951 1292178 44851 650000 1200000 280000 510260 703225 2910000 643382 970000 282618 1250010 1250000 2010000 586667 990000 750892 1240010 1240000 2730470 2785470 1292178 44851 650000 1200000 280000 576701 703225 2910000 643382 970000 378654 1250010 1250000 2010000 586667 980000 750892 1240010 1240000
134765 137695 128906 131835 3 2736330 2770795 1295143 46444 650000 1200000 280000 520907 709540 2930000 643382 970000 294477 1250010 1250000 2010000 586667 980000 761420 1240010 1240000 2724610 2779610 1289237 43273 650000 1200000 280000 578777 696629 2890000 643382 960000 385685 1250010 1250000 2010000 586667 980000 739944 1240010 1240000
134765 137695 131835 134765 3 2730470 2767494 1294791 46431 650000 1200000 280000 520907 709540 2920000 643382 970000 296861 1250010 1250000 2010000 586667 990000 760365 1240010 1240000 2724610 2779610 1291826 44839 650000 1200000 280000 578436 703225 2900000 643382 960000 383786 1250010 1250000 2010000 586667 980000 749837 1240010 1240000
137695 140625 128906 131835 3 2736330 2770351 1297780 48037 650000 1200000 280000 531102 715592 2930000 643382 970000 308082 1250010 1250000 2010000 586667 980000 770497 1240010 1240000 2718750 2773750 1288886 43261 650000 1200000 280000 580498 696629 2900000 643382 960000 390784 1250010 1250000 2010000 586667 990000 738889 1240010 1240000
137695 140625 131835 134765 3 2730470 2767038 1297425 48024 650000 1200000 280000 531102 715592 2920000 643382 970000 310476 1250010 1250000 2010000 586667 990000 769443 1240010 1240000 2718750 2773750 1291473 44827 650000 1200000 280000 580165 703225 2900000 643382 960000 388906 1250010 1250000 2010000 586667 990000 748783 1240010 1240000
134765 137695 134765 137695 3 2724610 2764204 1294437 46418 650000 1200000 280000 520907 709540 2910000 643382 970000 299241 1250010 1250000 2010000 586667 990000 759310 1240010 1240000 2724610 2779610 1294437 46418 650000 1200000 280000 578064 709540 2910000 643382 970000 381869 1250010 1250000 2010000 586667 980000 759310 1240010 1240000
137695 140625 134765 137695 3 2724610 2763736 1297070 48011 650000 1200000 280000 531102 715592 2910000 643382 970000 312866 1250010 1250000 2010000 586667 990000 768388 1240010 1240000 2718750 2773750 1294082 46406 650000 1200000 280000 579801 709540 2900000 643382 960000 387011 1250010 1250000 2010000 586667 990000 758255 1240010 1240000
137695 140625 137695 140625 3 2718750 2760446 1296712 47998 650000 1200000 280000 531102 715592 2900000 643382 960000 315253 1250010 1250000 2010000 586667 990000 767333 1240010 1240000 2718750 2773750 1296712 47998 650000 1200000 280000 579411 715592 2900000 643382 960000 385099 1250010 1250000 2010000 586667 990000 767333 1240010 1240000
140625 164062 93750 117187 2 2765626 2765626 1321543 61367 0 0 0 548925 548925 2990000 586667 1000000 225416 1240010 1240000 2990000 586667 1000000 225416 1240010 1240000
140625 152343 117187 123046 2 2753908 2753908 1309634 54591 0 0 0 590589 590589 2990000 586667 1000000 349844 1240010 1240000 2990000 586667 1000000 349844 1240010 1240000
140625 146484 123046 128906 3 2742188 2772815 1303478 51278 650000 1200000 280000 561700 726967 2930000 643382 970000 330291 1250010 1250000 2010000 586667 980000 788615 1240010 1240000 2707032 2762032 1285621 41686 650000 1200000 280000 598131 689736 2890000 643382 960000 406516 1250010 1250000 2010000 586667 990000 726440 1240010 1240000
146484 152343 123046 128906 2 2742188 2742188 1308914 54561 0 0 0 606971 606971 2990000 586667 1000000 417830 1240010 1240000 2990000 586667 1000000 417830 1240010 1240000
152343 164062 117187 128906 2 2742188 2742188 1320070 61299 0 0 0 583628 583628 2990000 586667 1000000 352565 1240010 1240000 2990000 586667 1000000 352565 1240010 1240000
140625 146484 128906 134765 3 2730470 2766131 1302761 51250 650000 1200000 280000 561700 726967 2930000 643382 970000 335964 1250010 1250000 2010000 586667 990000 786506 1240010 1240000 2707032 2762032 1290764 44802 650000 1200000 280000 596865 703225 2900000 643382 960000 402842 1250010 1250000 2010000 586667 990000 746673 1240010 1240000
146484 152343 128906 134765 3 2730470 2765231 1308188 54531 650000 1200000 280000 579231 737468 2930000 643382 970000 359357 1250010 1250000 2010000 586667 990000 802257 1240010 1240000 2695314 2750314 1290049 44777 650000 1200000 280000 600356 703225 2860000 643382 950000 419035 1250010 1250000 2010000 586667 1000000 744564 1240010 1240000
140625 146484 134765 140625 3 2718750 2759490 1302039 51222 650000 1200000 280000 561700 726967 2900000 643382 960000 340782 1250010 1250000 2010000 586667 990000 784397 1240010 1240000 2707032 2762032 1295994 47971 650000 1200000 280000 595555 715592 2900000 643382 960000 399100 1250010 1250000 2010000 586667 990000 765224 1240010 1240000
146484 152343 134765 140625 3 2718750 2758541 1307456 54500 650000 1200000 280000 579231 737468 2910000 643382 970000 364217 1250010 1250000 2010000 586667 990000 800148 1240010 1240000 2695314 2750314 1295270 47944 650000 1200000 280000 599075 715592 2870000 643382 960000 415346 1250010 1250000 2010000 586667 1000000 763115 1240010 1240000
152343 158202 128906 134765 3 2730470 2764338 1313708 57868 650000 1200000 280000 584012 747191 2930000 643382 970000 364415 1250010 1250000 2010000 586667 990000 816841 1240010 1240000 2683596 2742070 1289328 44752 650000 1200000 280000 603820 703225 2850000 643382 950000 434901 1250010 1250000 2990000 586667 1000000 742455 1240010 1240000
152343 158202 134765 140625 3 2718750 2757600 1312967 57836 650000 1200000 280000 587672 747191 2910000 643382 970000 374604 1250010 1250000 2010000 586667 990000 814732 1240010 1240000 2683596 2740955 1294541 47917 650000 1200000 280000 602569 715592 2850000 643382 950000 431356 1250010 1250000 2990000 586667 1000000 761005 1240010 1240000
158202 164062 128906 134765 2 2730470 2730470 1319325 61264 0 0 0 599048 599048 2990000 586667 1000000 414890 1240010 1240000 2990000 586667 1000000 414890 1240010 1240000
158202 164062 134765 140625 3 2718750 2756665 1318574 61229 650000 1200000 280000 586135 756221 2920000 643382 970000 370589 1250010 1250000 2010000 586667 990000 828277 1240010 1240000 2671876 2734555 1293805 47890 650000 1200000 280000 606037 715592 2850000 643382 940000 442970 1250010 1250000 2990000 586667 1000000 758896 1240010 1240000
164062 187500 93750 117187 2 2765626 2765626 1345139 75589 0 0 0 470509 470509 2990000 586667 1000000 131431 1240010 1240000 2990000 586667 1000000 131431 1240010 1240000
164062 175781 117187 140625 2 2718750 2718750 1330085 68196 0 0 0 613369 613369 2990000 586667 1000000 409458 1240010 1240000 2990000 586667 1000000 409458 1240010 1240000
175781 187500 117187 140625 2 2718750 2718750 1342009 75413 0 0 0 572477 572477 2990000 586667 1000000 353575 1240010 1240000 2990000 586667 1000000 353575 1240010 1240000
140625 143554 140625 143554 3 2712892 2756677 1299003 49589 650000 1200000 280000 540864 721395 2900000 643382 960000 331396 1250010 1250000 2010000 586667 990000 774983 1240010 1240000 2712892 2767892 1299003 49589 650000 1200000 280000 580739 721395 2900000 643382 960000 389053 1250010 1250000 2010000 586667 990000 774983 1240010 1240000
143554 146484 140625 143554 3 2712892 2756188 1301676 51207 650000 1200000 280000 550239 726967 2900000 643382 960000 343894 1250010 1250000 2010000 586667 990000 783342 1240010 1240000 2707032 2762032 1298641 49575 650000 1200000 280000 582479 721395 2900000 643382 960000 397204 1250010 1250000 2010000 586667 990000 773928 1240010 1240000
143554 146484 143554 146484 3 2707032 2752896 1301311 51193 650000 1200000 280000 550239 726967 2900000 643382 960000 349274 1250010 1250000 2010000 586667 1000000 782287 1240010 1240000 2707032 2762032 1301311 51193 650000 1200000 280000 582061 726967 2900000 643382 960000 395290 1250010 1250000 2010000 586667 990000 782287 1240010 1240000
146484 152343 140625 146484 3 2707032 2751897 1306720 54470 650000 1200000 280000 579231 737468 2900000 643382 960000 372727 1250010 1250000 2010000 586667 1000000 798038 1240010 1240000 2695314 2750314 1300578 51164 650000 1200000 280000 597735 726967 2880000 643382 960000 411588 1250010 1250000 2010000 586667 1000000 780178 1240010 1240000
146484 152343 146484 152343 3 2695314 2745299 1305977 54439 650000 1200000 280000 579231 737468 2880000 643382 960000 383486 1250010 1250000 2010000 586667 1000000 795929 1240010 1240000 2695314 2750314 1305977 54439 650000 1200000 280000 596350 737468 2880000 643382 960000 407760 1250010 1250000 2010000 586667 1000000 795929 1240010 1240000
152343 158202 140625 146484 3 2707032 2750906 1312221 57803 650000 1200000 280000 591307 747191 2900000 643382 960000 388385 1250010 1250000 2010000 586667 1000000 812623 1240010 1240000 2683596 2739847 1299840 51135 650000 1200000 280000 601259 726967 2850000 643382 950000 427744 1250010 1250000 2990000 586667 1000000 778069 1240010 1240000
152343 158202 146484 152343 3 2695314 2744257 1311469 57770 650000 1200000 280000 594919 747191 2890000 643382 960000 404365 1250010 1250000 2010000 586667 1000000 810513 1240010 1240000 2683596 2738747 1305229 54407 650000 1200000 280000 599905 737468 2850000 643382 950000 424061 1250010 1250000 2990000 586667 1000000 793820 1240010 1240000
158202 164062 140625 146484 3 2707032 2749922 1317819 61194 650000 1200000 280000 589802 756221 2900000 643382 960000 384440 1250010 1250000 2010000 586667 1000000 826168 1240010 1240000 2671876 2733394 1299096 51106 650000 1200000 280000 604757 726967 2850000 643382 950000 438975 1250010 1250000 2990000 586667 1000000 775959 1240010 1240000
158202 164062 146484 152343 3 2695314 2743223 1317057 61159 650000 1200000 280000 593445 756221 2900000 643382 960000 400478 1250010 1250000 2010000 586667 1000000 824058 1240010 1240000 2671876 2732242 1304476 54376 650000 1200000 280000 603435 737468 2860000 643382 950000 434946 1250010 1250000 2990000 586667 1000000 791710 1240010 1240000
152343 158202 152343 158202 3 2683596 2737654 1310712 57736 650000 1200000 280000 595413 747191 2860000 643382 950000 415840 1250010 1250000 2990000 586667 1000000 808404 1240010 1240000 2683596 2738596 1310712 57736 650000 1200000 280000 598505 747191 2860000 643382 950000 420227 1250010 1250000 2990000 586667 1000000 808404 1240010 1240000
158202 164062 152343 158202 3 2683596 2736569 1316290 61123 650000 1200000 280000 597063 756221 2860000 643382 950000 416476 1250010 1250000 2990000 586667 1000000 821949 1240010 1240000 2671876 2731097 1309948 57703 650000 1200000 280000 602067 747191 2860000 643382 950000 430875 1250010 1250000 2990000 586667 1000000 806295 1240010 1240000
158202 164062 158202 164062 3 2671876 2729960 1315516 61087 650000 1200000 280000 600657 756221 2860000 643382 950000 426759 1250010 1250000 2990000 586667 1000000 819839 1240010 1240000 2671876 2729960 1315516 61087 650000 1200000 280000 600657 756221 2860000 643382 950000 426759 1250010 1250000 2990000 586667 1000000 819839 1240010 1240000
164062 169921 140625 146484 3 2707032 2748946 1323513 64644 650000 1200000 280000 588244 764626 2910000 643382 970000 380421 1250010 1250000 2010000 586667 1000000 838776 1240010 1240000 2660158 2726993 1298346 51076 650000 1200000 280000 608228 726967 2820000 643382 940000 448457 1250010 1250000 2990000 586667 1000000 773850 1240010 1240000
164062 169921 146484 152343 3 2695314 2742197 1322742 64607 650000 1200000 280000 591919 764626 2900000 643382 970000 396516 1250010 1250000 2990000 586667 1000000 836667 1240010 1240000 2660158 2725787 1303716 54344 650000 1200000 280000 606937 737468 2830000 643382 940000 444525 1250010 1250000 2990000 586667 1000000 789601 1240010 1240000
169921 175781 140625 146484 3 2707032 2747978 1329309 68156 650000 1200000 280000 586648 772473 2920000 643382 970000 377710 1250010 1250000 2010000 586667 1000000 850546 1240010 1240000 2648438 2720643 1297590 51046 650000 1200000 280000 611671 726967 2810000 643382 930000 462625 1250010 1250000 2100000 586667 950000 795403 1240010 760000
169921 175781 146484 152343 3 2695314 2741179 1328527 68116 650000 1200000 280000 590355 772473 2900000 643382 970000 392476 1250010 1250000 2990000 586667 1000000 848437 1240010 1240000 2648438 2719383 1302951 54313 650000 1200000 280000 610413 737468 2810000 643382 930000 458763 1250010 1250000 2030000 586667 950000 812528 1240010 760000
164062 169921 152343 158202 3 2683596 2735492 1321964 64569 650000 1200000 280000 595569 764626 2870000 643382 950000 412572 1250010 1250000 2990000 586667 1000000 834558 1240010 1240000 2660158 2724590 1309179 57669 650000 1200000 280000 605601 747191 2840000 643382 940000 440553 1250010 1250000 2990000 586667 1000000 804185 1240010 1240000
164062 169921 158202 164062 3 2671876 2728831 1321181 64530 650000 1200000 280000 599196 764626 2860000 643382 950000 422593 1250010 1250000 2990000 586667 1000000 832448 1240010 1240000 2660158 2723400 1314737 61051 650000 1200000 280000 604224 756221 2840000 643382 940000 436536 1250010 1250000 2990000 586667 1000000 817730 1240010 1240000
169921 175781 152343 158202 3 2683596 2734423 1327740 68076 650000 1200000 280000 594038 772473 2880000 643382 960000 408338 1250010 1250000 2990000 586667 1000000 846328 1240010 1240000 2648438 2718131 1308404 57635 650000 1200000 280000 609109 747191 2810000 643382 930000 454862 1250010 1250000 2010000 586667 950000 828478 1240010 760000
169921 175781 158202 164062 3 2671876 2727711 1326946 68035 650000 1200000 280000 597697 772473 2860000 643382 950000 418371 1250010 1250000 2990000 586667 1000000 844218 1240010 1240000 2648438 2716887 1313952 61015 650000 1200000 280000 607765 756221 2810000 643382 930000 450916 1250010 1250000 2010000 586667 960000 843380 1240010 760000
175781 181640 140625 146484 2 2707032 2707032 1335207 71730 0 0 0 605808 605808 2990000 586667 1000000 437291 1240010 1240000 2990000 586667 1000000 437291 1240010 1240000
175781 181640 146484 152343 3 2695314 2740169 1334415 71687 650000 1200000 280000 588740 779812 2910000 643382 970000 390815 1250010 1250000 2990000 586667 1000000 859446 1240010 1240000 2636720 2713032 1302180 54280 650000 1200000 280000 613859 737468 2790000 643382 930000 474584 1250010 1170000 2010000 586667 960000 817726 1240010 760000
181640 187500 140625 152343 2 2695314 2695314 1340410 75323 0 0 0 618523 618523 2990000 586667 1000000 465565 1240010 1240000 2990000 586667 1000000 465565 1240010 1240000
175781 181640 152343 158202 3 2683596 2733363 1333617 71644 650000 1200000 280000 592456 779812 2900000 643382 960000 403957 1250010 1250000 2990000 586667 1000000 857336 1240010 1240000 2636720 2711725 1307623 57600 650000 1200000 280000 612589 747191 2800000 643382 930000 470744 1250010 1200000 2010000 586667 960000 833109 1240010 760000
175781 181640 158202 164062 3 2671876 2726599 1332812 71601 650000 1200000 280000 596149 779812 2870000 643382 950000 414092 1250010 1250000 2990000 586667 1000000 855227 1240010 1240000 2636720 2710427 1313161 60978 650000 1200000 280000 611279 756221 2810000 643382 930000 466860 1250010 1230000 2010000 586667 960000 846654 1240010 760000
181640 187500 152343 158202 3 2683596 2732311 1339601 75277 650000 1200000 280000 590838 786694 2910000 643382 970000 402746 1250010 1250000 2990000 586667 1000000 867659 1240010 1240000 2625000 2705371 1306836 57565 650000 1200000 280000 616040 747191 2760000 643382 910000 486581 1250010 1250000 2560000 586667 960000 821243 1240010 1240000
181640 187500 158202 164062 3 2671876 2725496 1338785 75232 650000 1200000 280000 594565 786694 2880000 643382 960000 409750 1250010 1250000 2990000 586667 1000000 865549 1240010 1240000 2625000 2704017 1312364 60941 650000 1200000 280000 614764 756221 2770000 643382 920000 482759 1250010 1250000 2010000 586667 960000 844545 1240010 1240000
164062 169921 164062 169921 3 2660158 2722218 1320391 64492 650000 1200000 280000 602796 764626 2850000 643382 950000 432470 1250010 1250000 2990000 586667 1000000 830339 1240010 1240000 2660158 2722218 1320391 64492 650000 1200000 280000 602796 764626 2850000 643382 950000 432470 1250010 1250000 2990000 586667 1000000 830339 1240010 1240000
169921 175781 164062 169921 3 2660158 2721045 1326146 67994 650000 1200000 280000 601331 772473 2850000 643382 950000 428351 1250010 1250000 2990000 586667 1000000 842109 1240010 1240000 2648438 2715653 1319596 64453 650000 1200000 280000 606371 764626 2810000 643382 930000 446922 1250010 1250000 2010000 586667 960000 857335 1240010 760000
169921 175781 169921 175781 3 2648438 2714426 1325340 67952 650000 1200000 280000 604940 772473 2820000 643382 940000 442874 1250010 1250000 2010000 586667 960000 870443 1240010 760000 2648438 2714426 1325340 67952 650000 1200000 280000 604940 772473 2820000 643382 940000 442874 1250010 1250000 2010000 586667 960000 870443 1240010 760000
175781 181640 164062 169921 3 2660158 2719881 1332002 71557 650000 1200000 280000 599817 779812 2860000 643382 950000 424174 1250010 1250000 2990000 586667 1000000 853117 1240010 1240000 2636720 2709137 1318795 64414 650000 1200000 280000 609918 764626 2820000 643382 940000 462927 1250010 1250000 2010000 586667 960000 859263 1240010 760000
175781 181640 169921 175781 3 2648438 2713209 1331185 71513 650000 1200000 280000 603460 779812 2840000 643382 940000 438770 1250010 1250000 2010000 586667 960000 882780 1240010 760000 2636720 2707856 1324528 67911 650000 1200000 280000 608522 772473 2820000 643382 930000 458941 1250010 1250000 2010000 586667 960000 871033 1240010 760000
181640 187500 164062 169921 3 2660158 2718726 1337964 75185 650000 1200000 280000 598267 786694 2870000 643382 950000 419936 1250010 1250000 2990000 586667 1000000 863440 1240010 1240000 2625000 2702672 1317987 64374 650000 1200000 280000 613438 764626 2780000 643382 920000 478889 1250010 1250000 2010000 586667 960000 857153 1240010 1240000
181640 187500 169921 175781 3 2648438 2712001 1337136 75139 650000 1200000 280000 601945 786694 2850000 643382 950000 434604 1250010 1250000 2010000 586667 960000 894420 1240010 760000 2625000 2701336 1323710 67869 650000 1200000 280000 612077 772473 2790000 643382 930000 474967 1250010 1250000 2010000 586667 960000 868923 1240010 1240000
175781 181640 175781 181640 3 2636720 2706585 1330363 71469 650000 1200000 280000 607077 779812 2820000 643382 930000 454900 1250010 1250000 2010000 586667 960000 882041 1240010 760000 2636720 2706585 1330363 71469 650000 1200000 280000 607077 779812 2820000 643382 930000 454900 1250010 1250000 2010000 586667 960000 882041 1240010 760000
181640 187500 175781 181640 3 2636720 2705323 1336303 75092 650000 1200000 280000 605597 786694 2830000 643382 940000 450797 1250010 1250000 2010000 586667 960000 892364 1240010 760000 2625000 2700009 1329533 71425 650000 1200000 280000 610667 779812 2800000 643382 930000 470988 1250010 1250000 2010000 586667 960000 879932 1240010 1240000
181640 187500 181640 187500 3 2625000 2698692 1335462 75045 650000 1200000 280000 609223 786694 2810000 643382 930000 466856 1250010 1250000 2010000 586667 960000 890254 1240010 1240000 2625000 2698692 1335462 75045 650000 1200000 280000 609223 786694 2810000 643382 930000 466856 1250010 1250000 2010000 586667 960000 890254 1240010 1240000
187500 281250 0 93750 2 2812500 2812500 1463245 144829 0 0 0 286697 286697 2990000 583333 1000000 -254599 1250010 1250000 2990000 583333 1000000 -254599 1250010 1250000
187500 234375 93750 140625 2 2718750 2718750 1394324 107075 0 0 0 536697 536697 2990000 586667 1000000 180355 1240010 1240000 2990000 586667 1000000 180355 1240010 1240000
187500 199218 140625 152343 2 2695314 2695314 1352725 82793 0 0 0 599193 599193 2990000 586667 1000000 409843 1240010 1240000 2990000 586667 1000000 409843 1240010 1240000
187500 193359 152343 158202 3 2683596 2731269 1345692 78976 650000 1200000 280000 589169 793157 2920000 643382 970000 403448 1250010 1250000 2990000 586667 1000000 877354 1240010 1240000 2613282 2699072 1306043 57531 650000 1200000 280000 619461 747191 2700000 643382 910000 497420 1250010 1250000 2010000 586667 960000 828890 1240010 1240000
193359 199218 152343 158202 2 2683596 2683596 1351894 82742 0 0 0 611337 611337 2990000 586667 1000000 464236 1240010 1240000 2990000 586667 1000000 464236 1240010 1240000
187500 193359 158202 164062 3 2671876 2724403 1344865 78927 650000 1200000 280000 592930 793157 2900000 643382 960000 409079 1250010 1250000 2990000 586667 1000000 875244 1240010 1240000 2613282 2697661 1311560 60904 650000 1200000 280000 618220 756221 2730000 643382 910000 493302 1250010 1250000 2070000 586667 960000 842435 1240010 1240000
193359 199218 158202 164062 3 2671876 2723319 1351056 82690 650000 1200000 280000 591257 799241 2910000 643382 970000 409600 1250010 1250000 2990000 586667 1000000 884369 1240010 1240000 2601564 2691361 1310751 60866 650000 1200000 280000 621646 756221 2730000 647059 900000 501518 1240010 1140000 2010000 586667 970000 845747 1240010 1150000
199218 210937 140625 164062 2 2671876 2671876 1363784 90427 0 0 0 622773 622773 2990000 586667 1000000 461405 1240010 1240000 2990000 586667 1000000 461405 1240010 1240000
187500 193359 164062 169921 3 2660158 2717581 1344033 78878 650000 1200000 280000 596667 793157 2870000 643382 960000 415633 1250010 1250000 2990000 586667 1000000 873135 1240010 1240000 2613282 2696260 1317173 64335 650000 1200000 280000 616929 764626 2750000 643382 910000 489164 1250010 1250000 2150000 586667 960000 854472 1240010 1240000
193359 199218 164062 169921 3 2660158 2716445 1350212 82639 650000 1200000 280000 595028 799241 2890000 643382 960000 415242 1250010 1250000 2990000 586667 1000000 882260 1240010 1240000 2601564 2689902 1316353 64295 650000 1200000 280000 620390 764626 2740000 643382 910000 498479 1250010 1170000 2010000 586667 970000 856797 1240010 1180000
187500 193359 169921 175781 3 2648438 2710802 1343194 78829 650000 1200000 280000 600380 793157 2850000 643382 950000 430375 1250010 1250000 2010000 586667 960000 904168 1240010 760000 2613282 2694868 1322885 67827 650000 1200000 280000 615603 772473 2770000 643382 920000 484997 1250010 1250000 2010000 586667 970000 866814 1240010 1240000
193359 199218 169921 175781 3 2648438 2709614 1349362 82587 650000 1200000 280000 598777 799241 2870000 643382 950000 426078 1250010 1250000 2010000 586667 960000 913293 1240010 760000 2601564 2688452 1322055 67784 650000 1200000 280000 619101 772473 2750000 643382 910000 494419 1250010 1200000 2010000 586667 970000 866980 1240010 1200000
199218 205077 164062 169921 3 2660158 2715319 1356505 86468 650000 1200000 280000 593346 804976 2910000 643382 970000 415598 1250010 1250000 2990000 586667 1000000 890863 1240010 1240000 2589846 2683600 1315527 64254 650000 1200000 280000 623822 764626 2710000 647059 890000 512591 1240010 1090000 2010000 586667 920000 862392 1240010 1030000
199218 205077 169921 175781 3 2648438 2708435 1355643 86413 650000 1200000 280000 597131 804976 2880000 643382 960000 425965 1250010 1250000 2010000 586667 960000 921897 1240010 760000 2589846 2682092 1321217 67741 650000 1200000 280000 622569 772473 2720000 647059 900000 508603 1240010 1110000 2010000 586667 950000 872610 1240010 1060000
205077 210937 164062 169921 2 2660158 2660158 1362917 90370 0 0 0 633550 633550 2990000 586667 1000000 508906 1240010 1240000 2990000 586667 1000000 508906 1240010 1240000
205077 208007 169921 175781 3 2648438 2707850 1358828 88354 650000 1200000 280000 587775 807723 2890000 643382 960000 426441 1250010 1250000 2010000 586667 960000 926017 1240010 760000 2583986 2678932 1320796 67720 650000 1200000 280000 624292 772473 2710000 647059 890000 516614 1240010 1090000 2010000 586667 920000 875422 1240010 1000000
208007 210937 169921 175781 3 2648438 2707267 1362042 90312 650000 1200000 280000 587057 810394 2890000 643382 960000 426864 1250010 1250000 2010000 586667 960000 930024 1240010 760000 2578126 2675786 1320373 67698 650000 1200000 280000 626006 772473 2690000 647059 890000 524611 1240010 1090000 2010000 586667 920000 878231 1240010 930000
187500 193359 175781 181640 3 2636720 2704070 1342349 78780 650000 1200000 280000 604068 793157 2840000 643382 940000 446631 1250010 1250000 2010000 586667 960000 902059 1240010 760000 2613282 2693485 1328698 71380 650000 1200000 280000 614230 779812 2780000 643382 920000 480797 1250010 1250000 2010000 586667 970000 877823 1240010 1240000
193359 199218 175781 181640 3 2636720 2702828 1348505 82534 650000 1200000 280000 602501 799241 2850000 643382 950000 442398 1250010 1250000 2010000 586667 960000 911184 1240010 760000 2601564 2687012 1327856 71335 650000 1200000 280000 617764 779812 2760000 643382 910000 490327 1250010 1220000 2010000 586667 970000 876375 1240010 1230000
187500 193359 181640 187500 3 2625000 2697384 1341497 78730 650000 1200000 280000 607730 793157 2820000 643382 930000 462460 1250010 1250000 2010000 586667 960000 899949 1240010 1240000 2613282 2692111 1334615 74997 650000 1200000 280000 612821 786694 2790000 643382 930000 476555 1250010 1250000 2010000 586667 970000 888145 1240010 1240000
193359 199218 181640 187500 3 2625000 2696087 1347641 82481 650000 1200000 280000 606199 799241 2830000 643382 940000 458012 1250010 1250000 2010000 586667 970000 909074 1240010 1240000 2601564 2685582 1333762 74949 650000 1200000 280000 616392 786694 2770000 643382 920000 486195 1250010 1250000 2010000 586667 970000 886036 1240010 1240000
199218 205077 175781 181640 3 2636720 2701596 1354774 86358 650000 1200000 280000 600891 804976 2860000 643382 950000 438137 1250010 1250000 2010000 586667 960000 919787 1240010 760000 2589846 2680594 1327008 71289 650000 1200000 280000 621268 779812 2740000 643382 900000 505513 1250010 1120000 2010000 586667 970000 882040 1240010 1090000
199218 205077 181640 187500 3 2625000 2694801 1353899 86302 650000 1200000 280000 604627 804976 2840000 643382 940000 453507 1250010 1250000 2010000 586667 970000 917678 1240010 1240000 2589846 2679105 1332902 74901 650000 1200000 280000 619934 786694 2740000 643382 910000 501453 1250010 1140000 2010000 586667 980000 890755 1240010 1120000
205077 208007 175781 181640 3 2636720 2700984 1357953 88297 650000 1200000 280000 591499 807723 2870000 643382 950000 438607 1250010 1250000 2010000 586667 960000 923908 1240010 760000 2583986 2677404 1326581 71266 650000 1200000 280000 623010 779812 2720000 643382 900000 513527 1250010 1120000 2010000 586667 920000 884869 1240010 1030000
208007 210937 175781 181640 3 2636720 2700374 1361161 90253 650000 1200000 280000 590800 810394 2870000 643382 950000 439024 1250010 1250000 2010000 586667 960000 927914 1240010 760000 2578126 2674229 1326152 71243 650000 1200000 280000 624743 779812 2710000 643382 890000 521529 1250010 1110000 2010000 586667 930000 887696 1240010 950000
205077 210937 181640 187500 3 2625000 2693524 1360273 90195 650000 1200000 280000 603014 810394 2850000 643382 950000 449992 1250010 1250000 2010000 586667 970000 925805 1240010 1240000 2578126 2672682 1332036 74852 650000 1200000 280000 623447 786694 2720000 643382 900000 517538 1250010 1130000 2010000 586667 930000 896446 1240010 990000
210937 234375 140625 164062 2 2671876 2671876 1390716 106798 0 0 0 588174 588174 2990000 586667 1000000 367673 1240010 1240000 2990000 586667 1000000 367673 1240010 1240000
210937 216796 164062 169921 2 2660158 2660158 1369447 94344 0 0 0 615950 615950 2990000 586667 1000000 482499 1240010 1240000 2990000 586667 1000000 482499 1240010 1240000
210937 216796 169921 172851 2 2654298 2654298 1369004 94313 0 0 0 629840 629840 2990000 586667 1000000 506774 1240010 1240000 2990000 586667 1000000 506774 1240010 1240000
210937 213866 172851 175781 3 2648438 2706687 1365285 92288 650000 1200000 280000 586322 812991 2910000 643382 970000 427237 1250010 1250000 2010000 586667 960000 933919 1240010 760000 2572268 2672656 1319949 67676 650000 1200000 280000 617073 772473 2680000 665441 880000 525065 1190010 1090000 2530000 586667 930000 880466 1240010 920000
213866 216796 172851 175781 2 2648438 2648438 1368560 94283 0 0 0 634914 634914 2990000 586667 1000000 532181 1240010 1240000 2990000 586667 1000000 532181 1240010 1240000
216796 222656 164062 175781 2 2648438 2648438 1375203 98329 0 0 0 626334 626334 2990000 586667 1000000 506000 1240010 1240000 2990000 586667 1000000 506000 1240010 1240000
210937 213866 175781 181640 3 2636720 2699768 1364398 92228 650000 1200000 280000 590084 812991 2880000 643382 960000 439390 1250010 1250000 2010000 586667 960000 931809 1240010 760000 2572268 2671069 1325722 71220 650000 1200000 280000 626469 779812 2700000 654412 890000 525280 1220010 1110000 2010000 586667 930000 889947 1240010 920000
213866 216796 175781 181640 3 2636720 2699164 1367667 94221 650000 1200000 280000 589359 815518 2890000 643382 960000 439707 1250010 1250000 2010000 586667 960000 935601 1240010 760000 2566408 2667922 1325291 71197 650000 1200000 280000 628187 779812 2690000 680147 890000 523366 1150010 1120000 2490000 586667 930000 894764 1240010 890000
210937 213866 181640 184570 3 2630860 2696324 1363952 92198 650000 1200000 280000 591957 812991 2870000 643382 950000 445464 1250010 1250000 2010000 586667 970000 930755 1240010 760000 2572268 2670279 1328648 73016 650000 1200000 280000 615741 783308 2710000 650735 890000 524963 1230010 1120000 2010000 586667 930000 894417 1240010 920000
213866 216796 181640 184570 3 2630860 2695706 1367217 94190 650000 1200000 280000 591241 815518 2880000 643382 950000 445778 1250010 1250000 2010000 586667 970000 934546 1240010 760000 2566408 2667117 1328213 72992 650000 1200000 280000 617441 783308 2690000 672794 890000 524182 1170010 1120000 2490000 586667 930000 899235 1240010 880000
210937 213866 184570 187500 3 2625000 2692891 1363504 92167 650000 1200000 280000 593823 812991 2850000 643382 950000 450230 1250010 1250000 2010000 586667 970000 929700 1240010 1240000 2572268 2669492 1331600 74828 650000 1200000 280000 615267 786694 2710000 643382 900000 525558 1250010 1120000 2010000 586667 930000 899214 1240010 920000
213866 216796 184570 187500 3 2625000 2692260 1366766 94159 650000 1200000 280000 593117 815518 2860000 643382 950000 450422 1250010 1250000 2010000 586667 970000 933491 1240010 1240000 2566408 2666315 1331162 74803 650000 1200000 280000 616976 786694 2710000 665441 890000 525113 1190010 1130000 2490000 586667 930000 903535 1240010 880000
216796 219726 175781 181640 3 2636720 2698562 1370966 96233 650000 1200000 280000 588617 817978 2900000 643382 960000 439977 1250010 1250000 2010000 586667 960000 939291 1240010 760000 2560548 2664790 1324857 71174 650000 1200000 280000 629897 779812 2680000 691176 880000 523751 1120010 1120000 2440000 586667 930000 899914 1240010 850000
219726 222656 175781 181640 2 2636720 2636720 1374296 98265 0 0 0 644647 644647 2990000 586667 1000000 555167 1240010 1240000 2990000 586667 1000000 555167 1240010 1240000
216796 219726 181640 187500 3 2625000 2691631 1370059 96170 650000 1200000 280000 592395 817978 2870000 643382 950000 450569 1250010 1250000 2010000 586667 970000 937181 1240010 1240000 2560548 2663153 1330723 74778 650000 1200000 280000 628658 786694 2700000 683824 880000 522531 1140010 1130000 2440000 586667 930000 908685 1240010 830000
219726 222656 181640 187500 3 2625000 2691006 1373383 98199 650000 1200000 280000 591658 820374 2870000 643382 960000 450672 1250010 1250000 2010000 586667 970000 940774 1240010 1240000 2554688 2660005 1330282 74754 650000 1200000 280000 630379 786694 2680000 683824 880000 527568 1140010 1130000 2380000 586667 930000 913836 1240010 790000
222656 234375 164062 175781 2 2648438 2648438 1388871 106656 0 0 0 609849 609849 2990000 586667 1000000 457269 1240010 1240000 2990000 586667 1000000 457269 1240010 1240000
222656 228515 175781 181640 2 2636720 2636720 1381051 102385 0 0 0 636163 636163 2990000 586667 1000000 529219 1240010 1240000 2990000 586667 1000000 529219 1240010 1240000
222656 225585 181640 184570 3 2630860 2693871 1377198 100281 650000 1200000 280000 589000 822706 2890000 643382 960000 446439 1250010 1250000 2010000 586667 970000 945327 1240010 760000 2548830 2657721 1326899 72920 650000 1200000 280000 622493 783308 2660000 691176 870000 531840 1120010 1110000 2320000 586667 890000 914683 1240010 760000
225585 228515 181640 184570 2 2630860 2630860 1380589 102350 0 0 0 640892 640892 2990000 586667 1000000 553587 1240010 1240000 2990000 586667 1000000 553587 1240010 1240000
222656 225585 184570 187500 3 2625000 2690384 1376737 100247 650000 1200000 280000 590905 822706 2880000 643382 960000 450732 1250010 1250000 2010000 586667 970000 944272 1240010 1240000 2548830 2656873 1329839 74729 650000 1200000 280000 622058 786694 2670000 691176 870000 529804 1120010 1120000 2320000 586667 880000 918984 1240010 760000
225585 228515 184570 187500 3 2625000 2689764 1380125 102316 650000 1200000 280000 590144 824979 2890000 643382 960000 450750 1250010 1250000 2010000 586667 970000 947682 1240010 1240000 2542970 2653755 1329395 74704 650000 1200000 280000 623736 786694 2650000 691176 870000 534340 1120010 1120000 2250000 586667 890000 923578 1240010 760000
228515 234375 175781 187500 2 2625000 2625000 1386998 106512 0 0 0 645496 645496 2990000 586667 1000000 552236 1240010 1240000 2990000 586667 1000000 552236 1240010 1240000
234375 281250 93750 187500 2 2625000 2625000 1447139 143235 0 0 0 629357 629357 2990000 586667 1000000 382262 1240010 1240000 2990000 586667 1000000 382262 1240010 1240000
281250 375000 0 187500 2 2625000 2625000 1603586 238762 0 0 0 524465 524465 2990000 583333 1000000 150502 1250010 1240000 2990000 583333 1000000 150502 1250010 1240000
187500 193359 187500 193359 3 2613282 2690748 1340639 78679 650000 1200000 280000 611366 793157 2800000 643382 930000 472269 1250010 1250000 2010000 586667 970000 897840 1240010 1240000 2613282 2690748 1340639 78679 650000 1200000 280000 611366 793157 2800000 643382 930000 472269 1250010 1250000 2010000 586667 970000 897840 1240010 1240000
193359 199218 187500 193359 3 2613282 2689395 1346771 82428 650000 1200000 280000 609872 799241 2810000 643382 930000 467932 1250010 1250000 2010000 586667 970000 906965 1240010 1240000 2601564 2684162 1339774 78628 650000 1200000 280000 614973 793157 2780000 643382 920000 482020 1250010 1250000 2010000 586667 970000 895731 1240010 1240000
193359 199218 193359 199218 3 2601564 2682752 1345895 82375 650000 1200000 280000 613517 799241 2790000 643382 930000 477794 1250010 1250000 2010000 586667 970000 904856 1240010 1240000 2601564 2682752 1345895 82375 650000 1200000 280000 613517 799241 2790000 643382 930000 477794 1250010 1250000 2010000 586667 970000 904856 1240010 1240000
199218 205077 187500 193359 3 2613282 2688053 1353017 86246 650000 1200000 280000 608336 804976 2820000 643382 940000 463540 1250010 1250000 2010000 586667 970000 915569 1240010 1240000 2589846 2677627 1338902 78577 650000 1200000 280000 618553 793157 2760000 643382 910000 497351 1250010 1160000 2010000 586667 980000 898814 1240010 1150000
199218 205077 193359 199218 3 2601564 2681353 1352128 86189 650000 1200000 280000 612019 804976 2800000 643382 930000 473515 1250010 1250000 2010000 586667 970000 913459 1240010 1240000 2589846 2676160 1345011 82320 650000 1200000 280000 617134 799241 2770000 643382 920000 493200 1250010 1180000 2010000 586667 980000 906272 1240010 1180000
205077 210937 187500 193359 3 2613282 2686721 1359379 90135 650000 1200000 280000 606761 810394 2840000 643382 940000 459087 1250010 1250000 2010000 586667 970000 923695 1240010 1240000 2578126 2671145 1338024 78526 650000 1200000 280000 622104 793157 2740000 643382 900000 513504 1250010 1150000 2010000 586667 930000 904541 1240010 1010000
205077 210937 193359 199218 3 2601564 2679965 1358478 90076 650000 1200000 280000 610483 810394 2810000 643382 930000 469176 1250010 1250000 2010000 586667 970000 921586 1240010 1240000 2578126 2669618 1344121 82266 650000 1200000 280000 620724 799241 2750000 643382 910000 509421 1250010 1160000 2010000 586667 930000 912037 1240010 1040000
199218 205077 199218 205077 3 2589846 2674703 1351232 86132 650000 1200000 280000 615675 804976 2780000 643382 920000 488994 1250010 1210000 2010000 586667 980000 913179 1240010 1210000 2589846 2674703 1351232 86132 650000 1200000 280000 615675 804976 2780000 643382 920000 488994 1250010 1210000 2010000 586667 980000 913179 1240010 1210000
205077 210937 199218 205077 3 2589846 2673257 1357570 90015 650000 1200000 280000 614177 810394 2790000 643382 930000 484730 1250010 1240000 2010000 586667 980000 919578 1240010 1230000 2578126 2668103 1350330 86075 650000 1200000 280000 619304 804976 2760000 643382 910000 505285 1250010 1190000 2010000 586667 950000 918981 1240010 1060000
205077 210937 205077 210937 3 2578126 2666599 1356654 89955 650000 1200000 280000 617845 810394 2770000 643382 920000 501090 1250010 1200000 2010000 586667 970000 925418 1240010 1100000 2578126 2666599 1356654 89955 650000 1200000 280000 617845 810394 2770000 643382 920000 501090 1250010 1200000 2010000 586667 970000 925418 1240010 1100000
210937 213866 187500 193359 3 2613282 2686060 1362603 92106 650000 1200000 280000 597537 812991 2840000 643382 940000 456837 1250010 1250000 2010000 586667 970000 927591 1240010 1240000 2572268 2667925 1337582 78500 650000 1200000 280000 623867 793157 2730000 643382 900000 521558 1250010 1140000 2010000 586667 930000 907400 1240010 940000
213866 216796 187500 193359 3 2613282 2685401 1365859 94097 650000 1200000 280000 596851 815518 2840000 643382 940000 456379 1250010 1250000 2010000 586667 970000 931382 1240010 1240000 2566408 2664718 1337139 78474 650000 1200000 280000 625624 793157 2720000 658088 900000 523902 1210010 1150000 2010000 586667 930000 911651 1240010 880000
210937 213866 193359 199218 3 2601564 2679276 1361696 92045 650000 1200000 280000 601226 812991 2820000 643382 930000 466984 1250010 1250000 2010000 586667 970000 925481 1240010 1240000 2572268 2666369 1343673 82239 650000 1200000 280000 622507 799241 2740000 643382 910000 517510 1250010 1160000 2010000 586667 930000 914914 1240010 970000
213866 216796 193359 199218 3 2601564 2678589 1364945 94034 650000 1200000 280000 600559 815518 2820000 643382 940000 464775 1250010 1250000 2010000 586667 970000 929273 1240010 1240000 2566408 2663132 1343224 82211 650000 1200000 280000 624283 799241 2730000 643382 900000 525589 1250010 1160000 2010000 586667 930000 919168 1240010 880000
216796 219726 187500 193359 3 2613282 2684745 1369146 96106 650000 1200000 280000 596148 817978 2850000 643382 950000 456544 1250010 1250000 2010000 586667 970000 935072 1240010 1240000 2560548 2661525 1336694 78448 650000 1200000 280000 627373 793157 2710000 680147 890000 519806 1150010 1150000 2440000 586667 930000 916802 1240010 830000
219726 222656 187500 193359 3 2613282 2684092 1372463 98134 650000 1200000 280000 595431 820374 2850000 643382 950000 456665 1250010 1250000 2010000 586667 970000 938665 1240010 1240000 2554688 2658347 1336247 78421 650000 1200000 280000 629114 793157 2690000 680147 890000 524855 1150010 1140000 2380000 586667 940000 921952 1240010 790000
216796 219726 193359 199218 3 2601564 2677905 1368225 96041 650000 1200000 280000 599876 817978 2830000 643382 940000 462549 1250010 1250000 2010000 586667 970000 932963 1240010 1240000 2560548 2659909 1342772 82183 650000 1200000 280000 626052 799241 2720000 672794 900000 518531 1170010 1160000 2440000 586667 930000 924319 1240010 830000
219726 222656 193359 199218 3 2601564 2677224 1371536 98067 650000 1200000 280000 599179 820374 2840000 643382 940000 462633 1250010 1250000 2010000 586667 970000 936556 1240010 1240000 2554688 2656700 1342319 82156 650000 1200000 280000 627813 799241 2710000 680147 890000 521529 1150010 1160000 2380000 586667 940000 929470 1240010 790000
210937 216796 199218 205077 3 2589846 2671823 1364024 93970 650000 1200000 280000 612632 815518 2810000 643382 930000 480404 1250010 1250000 2010000 586667 980000 927163 1240010 1240000 2566408 2661557 1349420 86017 650000 1200000 280000 622902 804976 2740000 643382 910000 521379 1250010 1170000 2010000 586667 930000 926706 1240010 900000
210937 216796 205077 210937 3 2578126 2665106 1363096 93906 650000 1200000 280000 616339 815518 2790000 643382 920000 496833 1250010 1210000 2010000 586667 990000 931383 1240010 1130000 2566408 2659993 1355732 89893 650000 1200000 280000 621484 810394 2750000 643382 910000 517000 1250010 1190000 2010000 586667 930000 932873 1240010 930000
216796 219726 199218 205077 3 2589846 2671111 1367297 95976 650000 1200000 280000 603579 817978 2810000 643382 930000 478216 1250010 1250000 2010000 586667 980000 930853 1240010 1240000 2560548 2658303 1348962 85988 650000 1200000 280000 624691 804976 2740000 661765 900000 518701 1200010 1170000 2010000 586667 930000 931286 1240010 830000
219726 222656 199218 205077 3 2589846 2670401 1370602 98000 650000 1200000 280000 602902 820374 2820000 643382 930000 476010 1250010 1250000 2010000 586667 980000 934446 1240010 1240000 2554688 2655064 1348503 85958 650000 1200000 280000 626472 804976 2720000 669118 900000 520769 1180010 1170000 2380000 586667 940000 936438 1240010 780000
216796 222656 205077 210937 3 2578126 2663626 1369660 97933 650000 1200000 280000 614798 820374 2790000 643382 930000 492510 1250010 1240000 2010000 586667 980000 936912 1240010 1160000 2554688 2653439 1354802 89832 650000 1200000 280000 625094 810394 2740000 665441 900000 517947 1190010 1180000 2380000 586667 930000 942898 1240010 780000
222656 225585 187500 193359 3 2613282 2683443 1375811 100180 650000 1200000 280000 594698 822706 2860000 643382 950000 456743 1250010 1250000 2010000 586667 970000 942163 1240010 1240000 2548830 2655184 1335798 78395 650000 1200000 280000 630846 793157 2680000 683824 880000 528495 1140010 1140000 2320000 586667 890000 927101 1240010 760000
225585 228515 187500 193359 3 2613282 2682796 1379191 102247 650000 1200000 280000 593956 824979 2870000 643382 950000 456780 1250010 1250000 2010000 586667 970000 945573 1240010 1240000 2542970 2652035 1335347 78369 650000 1200000 280000 632571 793157 2670000 683824 880000 533555 1140010 1130000 2250000 586667 890000 932252 1240010 760000
222656 225585 193359 199218 3 2601564 2676546 1374877 100112 650000 1200000 280000 598466 822706 2840000 643382 940000 462730 1250010 1250000 2010000 586667 970000 940054 1240010 1240000 2548830 2653506 1341864 82128 650000 1200000 280000 629565 799241 2700000 680147 890000 525766 1150010 1150000 2320000 586667 920000 934620 1240010 760000
225585 228515 193359 199218 3 2601564 2675871 1378251 102177 650000 1200000 280000 597744 824979 2850000 643382 950000 462786 1250010 1250000 2010000 586667 970000 943464 1240010 1240000 2542970 2650326 1341408 82100 650000 1200000 280000 631310 799241 2690000 680147 880000 530840 1150010 1150000 2250000 586667 890000 939771 1240010 760000
228515 231445 187500 193359 3 2613282 2682152 1382605 104333 650000 1200000 280000 593197 827195 2880000 643382 950000 456776 1250010 1250000 2010000 586667 970000 948897 1240010 1240000 2537110 2648901 1334895 78342 650000 1200000 280000 634288 793157 2650000 691176 870000 536416 1120010 1120000 2170000 586667 890000 936831 1240010 760000
231445 234375 187500 193359 3 2613282 2681512 1386051 106440 650000 1200000 280000 592425 829355 2880000 643382 960000 456732 1250010 1250000 2010000 586667 970000 952137 1240010 1240000 2531250 2645783 1334441 78315 650000 1200000 280000 635996 793157 2620000 691176 860000 540913 1120010 1110000 2070000 586667 890000 940852 1240010 760000
228515 231445 193359 199218 3 2601564 2675199 1381657 104262 650000 1200000 280000 597006 827195 2850000 643382 950000 462801 1250010 1250000 2010000 586667 970000 946787 1240010 1240000 2537110 2647161 1340949 82072 650000 1200000 280000 633047 799241 2660000 683824 870000 536699 1140010 1130000 2170000 586667 890000 944351 1240010 760000
231445 234375 193359 199218 3 2601564 2674531 1385096 106366 650000 1200000 280000 596253 829355 2860000 643382 950000 462776 1250010 1250000 2010000 586667 980000 950028 1240010 1240000 2531250 2644010 1340489 82044 650000 1200000 280000 634776 799241 2630000 691176 860000 538582 1120010 1120000 2070000 586667 890000 948407 1240010 760000
222656 225585 199218 205077 3 2589846 2669695 1373936 100044 650000 1200000 280000 602209 822706 2820000 643382 940000 474112 1250010 1250000 2010000 586667 980000 937945 1240010 1240000 2548830 2651839 1348042 85929 650000 1200000 280000 628244 804976 2710000 672794 890000 524392 1170010 1160000 2320000 586667 940000 941588 1240010 760000
225585 228515 199218 205077 3 2589846 2668992 1377303 102107 650000 1200000 280000 601507 824979 2830000 643382 940000 474165 1250010 1250000 2010000 586667 980000 941355 1240010 1240000 2542970 2648628 1347579 85899 650000 1200000 280000 630010 804976 2700000 672794 890000 529435 1170010 1160000 2250000 586667 890000 946739 1240010 760000
222656 225585 205077 208007 3 2583986 2666287 1373463 100009 650000 1200000 280000 604071 822706 2810000 643382 930000 482061 1250010 1250000 2010000 586667 980000 936890 1240010 1240000 2548830 2651010 1351174 87856 650000 1200000 280000 618606 807723 2720000 669118 900000 523689 1180010 1170000 2320000 586667 940000 944879 1240010 760000
225585 228515 205077 208007 3 2583986 2665569 1376826 102071 650000 1200000 280000 603380 824979 2820000 643382 930000 480266 1250010 1250000 2010000 586667 980000 940300 1240010 1240000 2542970 2647783 1350708 87826 650000 1200000 280000 620356 807723 2710000 672794 890000 527371 1170010 1160000 2250000 586667 900000 950031 1240010 760000
222656 225585 208007 210937 3 2578126 2662890 1372988 99974 650000 1200000 280000 605927 822706 2800000 643382 930000 490323 1250010 1240000 2010000 586667 980000 939521 1240010 1180000 2548830 2650184 1354335 89801 650000 1200000 280000 618056 810394 2730000 669118 900000 521584 1180010 1180000 2320000 586667 940000 948048 1240010 760000
225585 228515 208007 210937 3 2578126 2662158 1376348 102036 650000 1200000 280000 605246 824979 2810000 643382 930000 488117 1250010 1250000 2010000 586667 990000 942033 1240010 1190000 2542970 2646941 1353865 89770 650000 1200000 280000 619817 810394 2710000 669118 900000 526642 1180010 1170000 2250000 586667 910000 953200 1240010 760000
228515 231445 199218 205077 3 2589846 2668291 1380703 104190 650000 1200000 280000 600789 827195 2840000 643382 940000 474178 1250010 1250000 2010000 586667 980000 944678 1240010 1240000 2537110 2645431 1347114 85870 650000 1200000 280000 631767 804976 2680000 680147 880000 535086 1150010 1140000 2170000 586667 890000 951891 1240010 760000
231445 234375 199218 205077 3 2589846 2667594 1384135 106293 650000 1200000 280000 600058 829355 2840000 643382 940000 474150 1250010 1250000 2010000 586667 980000 947919 1240010 1240000 2531250 2642249 1346648 85840 650000 1200000 280000 633516 804976 2650000 683824 870000 538819 1140010 1130000 2070000 586667 890000 955412 1240010 760000
228515 231445 205077 210937 3 2578126 2661428 1379740 104117 650000 1200000 280000 604549 827195 2810000 643382 930000 486372 1250010 1250000 2010000 586667 990000 944450 1240010 1210000 2537110 2643713 1353394 89738 650000 1200000 280000 630450 810394 2690000 680147 880000 531177 1150010 1160000 2170000 586667 890000 958353 1240010 760000
231445 234375 205077 210937 3 2578126 2660702 1383166 106218 650000 1200000 280000 603838 829355 2820000 643382 930000 486339 1250010 1250000 2010000 586667 990000 946775 1240010 1230000 2531250 2640500 1352921 89707 650000 1200000 280000 632220 810394 2670000 680147 870000 537761 1150010 1140000 2080000 586667 890000 961910 1240010 760000
210937 216796 210937 216796 3 2566408 2658441 1362160 93842 650000 1200000 280000 620018 815518 2760000 643382 910000 512572 1250010 1200000 2010000 586667 930000 937250 1240010 990000 2566408 2658441 1362160 93842 650000 1200000 280000 620018 815518 2760000 643382 910000 512572 1250010 1200000 2010000 586667 930000 937250 1240010 990000
216796 222656 210937 216796 3 2566408 2656901 1368711 97865 650000 1200000 280000 618517 820374 2770000 643382 920000 508089 1250010 1220000 2010000 586667 930000 942818 1240010 1020000 2554688 2651826 1361218 93777 650000 1200000 280000 623669 815518 2740000 661765 910000 515077 1200010 1200000 2010000 586667 930000 948886 1240010 780000
216796 222656 216796 222656 3 2554688 2650226 1367755 97797 650000 1200000 280000 622209 820374 2760000 650735 910000 515026 1230010 1210000 2010000 586667 930000 954440 1240010 780000 2554688 2650226 1367755 97797 650000 1200000 280000 622209 820374 2760000 650735 910000 515026 1230010 1210000 2010000 586667 930000 954440 1240010 780000
222656 225585 210937 216796 3 2566408 2656135 1372032 99905 650000 1200000 280000 609617 822706 2780000 643382 920000 505826 1250010 1230000 2010000 586667 930000 945448 1240010 1030000 2548830 2648540 1360744 93744 650000 1200000 280000 625482 815518 2740000 661765 900000 520121 1200010 1190000 2320000 586667 940000 954038 1240010 760000
225585 228515 210937 216796 3 2566408 2655373 1375386 101965 650000 1200000 280000 608957 824979 2790000 643382 930000 503547 1250010 1240000 2010000 586667 930000 947980 1240010 1050000 2542970 2645267 1360268 93711 650000 1200000 280000 627289 815518 2730000 665441 900000 523804 1190010 1190000 2250000 586667 930000 959190 1240010 760000
222656 228515 216796 222656 3 2554688 2648638 1374415 101893 650000 1200000 280000 620701 824979 2770000 643382 920000 513481 1250010 1220000 2010000 586667 930000 960157 1240010 780000 2542970 2643605 1366791 97728 650000 1200000 280000 625870 820374 2740000 661765 910000 520913 1200010 1200000 2250000 586667 940000 964745 1240010 760000
228515 231445 210937 216796 3 2566408 2654614 1378771 104044 650000 1200000 280000 608281 827195 2790000 643382 930000 501252 1250010 1250000 2010000 586667 950000 950417 1240010 1070000 2537110 2642008 1359790 93679 650000 1200000 280000 629088 815518 2700000 669118 890000 530787 1180010 1160000 2170000 586667 890000 964343 1240010 760000
231445 234375 210937 216796 3 2566408 2653859 1382189 106143 650000 1200000 280000 607591 829355 2800000 643382 930000 498940 1250010 1250000 2010000 586667 960000 952763 1240010 1080000 2531250 2638762 1359310 93645 650000 1200000 280000 630879 815518 2680000 680147 880000 535305 1150010 1160000 2080000 586667 890000 968510 1240010 760000
228515 231445 216796 222656 3 2554688 2647849 1377794 103970 650000 1200000 280000 611987 827195 2770000 643382 920000 511248 1250010 1230000 2010000 586667 930000 962586 1240010 800000 2537110 2640314 1366307 97693 650000 1200000 280000 627690 820374 2720000 669118 900000 526588 1180010 1180000 2170000 586667 900000 969898 1240010 760000
231445 234375 216796 222656 3 2554688 2647063 1381205 106068 650000 1200000 280000 611318 829355 2780000 643382 920000 508999 1250010 1240000 2010000 586667 930000 964924 1240010 820000 2531250 2637037 1365820 97659 650000 1200000 280000 629503 820374 2700000 669118 890000 535003 1180010 1160000 2080000 586667 890000 974103 1240010 760000
222656 228515 222656 228515 3 2542970 2641955 1373438 101820 650000 1200000 280000 624405 824979 2740000 658088 910000 517966 1210010 1210000 2240000 586667 940000 969892 1240010 760000 2542970 2641955 1373438 101820 650000 1200000 280000 624405 824979 2740000 658088 910000 517966 1210010 1210000 2240000 586667 940000 969892 1240010 760000
228515 234375 222656 228515 3 2542970 2640319 1380213 105991 650000 1200000 280000 622903 829355 2760000 650735 910000 516302 1230010 1220000 2240000 586667 940000 974660 1240010 760000 2531250 2635325 1372453 101747 650000 1200000 280000 628080 824979 2710000 665441 890000 532073 1190010 1190000 2080000 586667 890000 979290 1240010 760000
228515 234375 228515 234375 3 2531250 2633626 1379214 105915 650000 1200000 280000 626620 829355 2720000 658088 900000 530368 1210010 1200000 2080000 586667 890000 984099 1240010 760000 2531250 2633626 1379214 105915 650000 1200000 280000 626620 829355 2720000 658088 900000 530368 1210010 1200000 2080000 586667 890000 984099 1240010 760000
234375 237304 187500 193359 3 2613282 2680874 1389529 108566 650000 1200000 280000 591637 831461 2890000 643382 960000 456650 1250010 1260000 2010000 586667 970000 955296 1240010 1240000 2525392 2642681 1333985 78289 650000 1200000 280000 637696 793157 2590000 698529 850000 544928 1100010 1100000 2010000 586667 900000 943696 1240010 760000
237304 240234 187500 193359 2 2613282 2613282 1393042 110714 0 0 0 646279 646279 2990000 586667 1000000 572396 1240010 1240000 2990000 586667 1000000 572396 1240010 1240000
234375 237304 193359 199218 3 2601564 2673866 1388567 108491 650000 1200000 280000 595485 831461 2860000 643382 950000 462712 1250010 1250000 2010000 586667 980000 953187 1240010 1240000 2525392 2640876 1340027 82015 650000 1200000 280000 636496 799241 2600000 691176 850000 544635 1120010 1110000 2010000 586667 900000 951269 1240010 760000
237304 240234 193359 199218 3 2601564 2673204 1392074 110637 650000 1200000 280000 594708 833517 2870000 643382 950000 462611 1250010 1250000 2010000 586667 980000 956271 1240010 1240000 2519532 2637757 1339563 81987 650000 1200000 280000 638207 799241 2590000 691176 840000 553048 1120010 1120000 2010000 586667 900000 954129 1240010 760000
240234 246093 187500 193359 2 2613282 2613282 1400170 115071 0 0 0 638397 638397 2990000 586667 1000000 548084 1240010 1240000 2990000 586667 1000000 548084 1240010 1240000
240234 243163 193359 199218 3 2601564 2672545 1395613 112803 650000 1200000 280000 593913 835522 2870000 643382 960000 462472 1250010 1260000 2010000 586667 980000 959279 1240010 1240000 2513674 2634654 1339098 81959 650000 1200000 280000 639910 799241 2580000 694853 840000 559672 1110010 1100000 2010000 586667 850000 956986 1240010 910000
243163 246093 193359 199218 2 2601564 2601564 1399188 114991 0 0 0 654802 654802 2990000 586667 1000000 589262 1240010 1240000 2990000 586667 1000000 589262 1240010 1240000
234375 237304 199218 205077 3 2589846 2666901 1387599 108415 650000 1200000 280000 599310 831461 2840000 643382 940000 474084 1250010 1250000 2010000 586667 980000 951078 1240010 1240000 2525392 2639084 1346179 85810 650000 1200000 280000 635257 804976 2620000 683824 860000 544308 1140010 1130000 2010000 586667 900000 958292 1240010 760000
237304 240234 199218 205077 3 2589846 2666211 1391098 110559 650000 1200000 280000 598554 833517 2850000 643382 950000 473979 1250010 1250000 2010000 586667 980000 954161 1240010 1240000 2519532 2635932 1345709 85780 650000 1200000 280000 636990 804976 2610000 683824 850000 552699 1140010 1130000 2010000 586667 900000 961171 1240010 760000
240234 243163 199218 205077 3 2589846 2665524 1394629 112723 650000 1200000 280000 597779 835522 2850000 643382 950000 473838 1250010 1250000 2010000 586667 980000 957169 1240010 1240000 2513674 2632797 1345237 85750 650000 1200000 280000 638713 804976 2590000 691176 850000 557792 1120010 1120000 2010000 586667 870000 964046 1240010 910000
243163 246093 199218 205077 3 2589846 2664840 1398197 114909 650000 1200000 280000 596995 837481 2860000 643382 950000 473659 1250010 1250000 2010000 586667 980000 960107 1240010 1240000 2507814 2629676 1344763 85720 650000 1200000 280000 640429 804976 2580000 691176 840000 564791 1120010 1120000 2010000 586667 860000 966919 1240010 910000
234375 237304 205077 208007 3 2583986 2663435 1387112 108377 650000 1200000 280000 601214 831461 2840000 643382 940000 480177 1250010 1250000 2010000 586667 980000 950023 1240010 1240000 2525392 2638191 1349298 87734 650000 1200000 280000 625559 807723 2630000 680147 860000 544129 1150010 1140000 2010000 586667 900000 961612 1240010 760000
237304 240234 205077 208007 3 2583986 2662730 1390607 110520 650000 1200000 280000 600468 833517 2840000 643382 940000 480069 1250010 1250000 2010000 586667 980000 953106 1240010 1240000 2519532 2635023 1348825 87703 650000 1200000 280000 627277 807723 2610000 683824 850000 550710 1140010 1130000 2010000 586667 900000 964500 1240010 760000
234375 237304 208007 210937 3 2578126 2659980 1386622 108339 650000 1200000 280000 603111 831461 2820000 643382 940000 486267 1250010 1250000 2010000 586667 980000 949011 1240010 1240000 2525392 2637302 1352446 89676 650000 1200000 280000 625052 810394 2640000 680147 860000 542211 1150010 1150000 2010000 586667 900000 964810 1240010 760000
237304 240234 208007 210937 3 2578126 2659261 1390114 110481 650000 1200000 280000 602375 833517 2830000 643382 940000 486157 1250010 1250000 2010000 586667 980000 952052 1240010 1240000 2519532 2634118 1351969 89644 650000 1200000 280000 626781 810394 2620000 680147 860000 550510 1150010 1150000 2010000 586667 900000 967707 1240010 760000
240234 243163 205077 208007 3 2583986 2662029 1394135 112683 650000 1200000 280000 599703 835522 2840000 643382 940000 479924 1250010 1250000 2010000 586667 980000 956115 1240010 1240000 2513674 2631872 1348350 87672 650000 1200000 280000 628986 807723 2600000 683824 850000 559103 1140010 1130000 2010000 586667 890000 967385 1240010 910000
243163 246093 205077 208007 3 2583986 2661331 1397699 114868 650000 1200000 280000 598930 837481 2850000 643382 950000 479743 1250010 1250000 2010000 586667 980000 959052 1240010 1240000 2507814 2628735 1347872 87641 650000 1200000 280000 630688 807723 2590000 683824 840000 566471 1140010 1130000 2010000 586667 860000 970267 1240010 910000
240234 243163 208007 210937 3 2578126 2658545 1393639 112643 650000 1200000 280000 601622 835522 2840000 643382 940000 486009 1250010 1250000 2010000 586667 980000 955060 1240010 1240000 2513674 2630950 1351491 89612 650000 1200000 280000 628501 810394 2610000 683824 850000 557122 1140010 1140000 2010000 586667 900000 970601 1240010 900000
243163 246093 208007 210937 3 2578126 2657833 1397199 114827 650000 1200000 280000 600859 837481 2840000 643382 940000 485824 1250010 1250000 2010000 586667 990000 957997 1240010 1240000 2507814 2627797 1351010 89580 650000 1200000 280000 630213 810394 2600000 683824 850000 564383 1140010 1130000 2010000 586667 860000 973493 1240010 910000
246093 257812 187500 199218 2 2601564 2601564 1413844 123960 0 0 0 647006 647006 2990000 586667 1000000 542687 1240010 1240000 2990000 586667 1000000 542687 1240010 1240000
246093 249022 199218 205077 3 2589846 2664161 1401799 117116 650000 1200000 280000 596193 839392 2870000 643382 950000 473445 1250010 1260000 2010000 586667 980000 962974 1240010 1240000 2501956 2626572 1344287 85690 650000 1200000 280000 642135 804976 2570000 683824 830000 569593 1140010 1120000 2010000 603333 860000 953251 1190010 910000
249022 251952 199218 205077 3 2589846 2663484 1405437 119345 650000 1200000 280000 595382 841260 2870000 639706 950000 471268 1260010 1260000 2010000 586667 980000 965776 1240010 1240000 2496096 2623484 1343810 85659 650000 1200000 280000 643833 804976 2560000 683824 820000 572033 1140010 1130000 2010000 630000 860000 931357 1110010 910000
246093 249022 205077 208007 3 2583986 2660637 1401297 117074 650000 1200000 280000 598138 839392 2850000 643382 950000 479525 1250010 1250000 2010000 586667 980000 961919 1240010 1240000 2501956 2625615 1347393 87610 650000 1200000 280000 632380 807723 2580000 683824 840000 568396 1140010 1130000 2010000 600000 860000 959802 1200010 910000
249022 251952 205077 208007 3 2583986 2659946 1404931 119302 650000 1200000 280000 597338 841260 2860000 643382 950000 479272 1250010 1260000 2010000 586667 980000 964721 1240010 1240000 2496096 2622510 1346912 87579 650000 1200000 280000 634065 807723 2560000 683824 830000 570015 1140010 1130000 2010000 623333 860000 940809 1130010 910000
246093 249022 208007 210937 3 2578126 2657124 1400793 117032 650000 1200000 280000 600078 839392 2850000 643382 950000 485603 1250010 1250000 2010000 586667 990000 960865 1240010 1240000 2501956 2624660 1350528 89548 650000 1200000 280000 631917 810394 2580000 683824 840000 567201 1140010 1130000 2010000 596667 860000 966378 1210010 910000
249022 251952 208007 210937 3 2578126 2656419 1404424 119259 650000 1200000 280000 599288 841260 2850000 643382 950000 485347 1250010 1250000 2010000 586667 990000 963666 1240010 1240000 2496096 2621539 1350043 89516 650000 1200000 280000 633612 810394 2570000 683824 840000 568184 1140010 1140000 2010000 616667 860000 950353 1150010 910000
251952 257812 199218 205077 2 2589846 2589846 1412823 123871 0 0 0 655215 655215 2990000 586667 1000000 585907 1240010 1240000 2990000 586667 1000000 585907 1240010 1240000
251952 254882 205077 210937 3 2578126 2655717 1408091 121509 650000 1200000 280000 598481 843085 2850000 643382 950000 485301 1250010 1260000 2010000 586667 990000 966403 1240010 1240000 2490236 2618433 1349557 89484 650000 1200000 280000 644375 810394 2550000 683824 830000 572910 1140010 1140000 2010000 640000 870000 931894 1080010 910000
254882 257812 205077 210937 3 2578126 2655019 1411794 123781 650000 1200000 280000 597661 844868 2860000 639706 950000 483871 1260010 1260000 2010000 586667 980000 969078 1240010 1240000 2484376 2615344 1349069 89452 650000 1200000 280000 646077 810394 2540000 683824 820000 578609 1140010 1130000 2510000 663333 870000 914487 1010010 900000
234375 237304 210937 216796 3 2566408 2653107 1385639 108262 650000 1200000 280000 606885 831461 2800000 643382 930000 497033 1250010 1250000 2010000 586667 970000 955020 1240010 1100000 2525392 2635533 1358829 93612 650000 1200000 280000 632661 815518 2650000 672794 870000 542385 1170010 1160000 2010000 586667 890000 970857 1240010 760000
237304 240234 210937 216796 3 2566408 2652358 1389123 110402 650000 1200000 280000 606171 833517 2810000 643382 930000 496817 1250010 1250000 2010000 586667 990000 957191 1240010 1110000 2519532 2632317 1358345 93579 650000 1200000 280000 634436 815518 2640000 672794 870000 550076 1170010 1150000 2010000 586667 900000 973774 1240010 760000
240234 243163 210937 216796 3 2566408 2651613 1392640 112562 650000 1200000 280000 605438 835522 2810000 643382 930000 496566 1250010 1250000 2010000 586667 1000000 959278 1240010 1130000 2513674 2629116 1357860 93546 650000 1200000 280000 636203 815518 2630000 680147 860000 555043 1150010 1160000 2010000 586667 900000 976687 1240010 900000
243163 246093 210937 216796 3 2566408 2650871 1396193 114744 650000 1200000 280000 604697 837481 2820000 643382 930000 496279 1250010 1250000 2010000 586667 1000000 961286 1240010 1140000 2507814 2625930 1357372 93512 650000 1200000 280000 637961 815518 2610000 680147 850000 562063 1150010 1150000 2010000 586667 870000 979598 1240010 900000
234375 237304 216796 219726 3 2560548 2649688 1385144 108223 650000 1200000 280000 608763 831461 2790000 643382 930000 501680 1250010 1250000 2010000 586667 930000 962018 1240010 970000 2525392 2634653 1362065 95609 650000 1200000 280000 623449 817978 2670000 665441 870000 543722 1190010 1160000 2010000 586667 890000 973716 1240010 760000
237304 240234 216796 219726 3 2560548 2648924 1388625 110363 650000 1200000 280000 608059 833517 2800000 643382 930000 499680 1250010 1250000 2010000 586667 930000 963479 1240010 980000 2519532 2631420 1361578 95574 650000 1200000 280000 625211 817978 2650000 672794 870000 548040 1170010 1160000 2010000 586667 900000 976642 1240010 760000
234375 237304 219726 222656 3 2554688 2646281 1384647 108185 650000 1200000 280000 610634 831461 2790000 643382 920000 506734 1250010 1240000 2010000 586667 930000 967173 1240010 850000 2525392 2633776 1365332 97624 650000 1200000 280000 622888 820374 2680000 661765 880000 543796 1200010 1170000 2010000 586667 890000 976470 1240010 760000
237304 240234 219726 222656 3 2554688 2645502 1388125 110323 650000 1200000 280000 609941 833517 2790000 643382 930000 504450 1250010 1250000 2010000 586667 930000 969336 1240010 870000 2519532 2630527 1364841 97589 650000 1200000 280000 624661 820374 2660000 672794 870000 545991 1170010 1170000 2010000 586667 900000 979406 1240010 760000
240234 243163 216796 219726 3 2560548 2648164 1392138 112522 650000 1200000 280000 607337 835522 2810000 643382 930000 499440 1250010 1250000 2330000 586667 930000 964561 1240010 1000000 2513674 2628204 1361089 95540 650000 1200000 280000 626964 817978 2630000 672794 860000 556420 1170010 1160000 2010000 586667 900000 979565 1240010 900000
243163 246093 216796 219726 3 2560548 2647407 1395687 114703 650000 1200000 280000 606607 837481 2810000 643382 930000 499322 1250010 1250000 2740000 586667 940000 965543 1240010 1030000 2507814 2625002 1360599 95506 650000 1200000 280000 628709 817978 2620000 680147 860000 560841 1150010 1150000 2010000 586667 880000 982486 1240010 900000
240234 243163 219726 222656 3 2554688 2644727 1391634 112481 650000 1200000 280000 609230 835522 2790000 643382 930000 502439 1250010 1250000 2010000 586667 930000 971415 1240010 880000 2513674 2627295 1364349 97553 650000 1200000 280000 626425 820374 2650000 672794 870000 554391 1170010 1160000 2010000 586667 900000 982339 1240010 900000
243163 246093 219726 222656 3 2554688 2643955 1395180 114661 650000 1200000 280000 608510 837481 2800000 643382 930000 502488 1250010 1250000 2010000 586667 930000 973415 1240010 900000 2507814 2624076 1363855 97518 650000 1200000 280000 628181 820374 2630000 672794 860000 561586 1170010 1160000 2010000 586667 890000 985269 1240010 900000
246093 249022 210937 216796 3 2566408 2650133 1399780 116947 650000 1200000 280000 603937 839392 2820000 643382 940000 496143 1250010 1250000 2010000 586667 1000000 963215 1240010 1170000 2501956 2622761 1356883 93478 650000 1200000 280000 639710 815518 2600000 680147 850000 566645 1150010 1150000 2010000 586667 860000 982111 1240010 900000
249022 251952 210937 216796 3 2566408 2649398 1403403 119173 650000 1200000 280000 603169 841260 2830000 643382 940000 496100 1250010 1250000 2010000 586667 990000 965068 1240010 1180000 2496096 2619606 1356392 93444 650000 1200000 280000 641452 815518 2580000 680147 840000 567628 1150010 1150000 2010000 606667 860000 965943 1180010 910000
246093 249022 216796 219726 3 2560548 2646654 1399270 116905 650000 1200000 280000 605858 839392 2810000 643382 930000 499324 1250010 1250000 2900000 586667 970000 966426 1240010 1090000 2501956 2621815 1360106 95471 650000 1200000 280000 630445 817978 2600000 680147 850000 564957 1150010 1150000 2010000 586667 860000 985403 1240010 910000
249022 251952 216796 219726 3 2560548 2645905 1402889 119129 650000 1200000 280000 605100 841260 2820000 643382 930000 499289 1250010 1250000 2010000 586667 980000 968122 1240010 1110000 2496096 2618644 1359611 95436 650000 1200000 280000 632174 817978 2590000 680147 850000 567463 1150010 1150000 2010000 600000 860000 975149 1200010 900000
246093 249022 219726 222656 3 2554688 2643187 1398759 116862 650000 1200000 280000 607772 839392 2810000 643382 930000 502499 1250010 1250000 2010000 586667 930000 975335 1240010 920000 2501956 2620873 1363359 97483 650000 1200000 280000 629929 820374 2610000 672794 850000 566535 1170010 1160000 2010000 586667 860000 988196 1240010 900000
249022 251952 219726 222656 3 2554688 2642422 1402374 119085 650000 1200000 280000 607025 841260 2810000 643382 930000 502473 1250010 1250000 2010000 586667 930000 977180 1240010 940000 2496096 2617685 1362861 97447 650000 1200000 280000 631668 820374 2600000 672794 850000 568857 1170010 1160000 2010000 596667 860000 981101 1210010 900000
251952 254882 210937 216796 3 2566408 2648668 1407062 121420 650000 1200000 280000 602384 843085 2840000 643382 940000 496020 1250010 1250000 2010000 586667 990000 966847 1240010 1200000 2490236 2616467 1355899 93410 650000 1200000 280000 643184 815518 2570000 676471 840000 573535 1160010 1150000 2010000 630000 860000 947372 1110010 910000
254882 257812 210937 216796 3 2566408 2647940 1410758 123690 650000 1200000 280000 601586 844868 2840000 643382 940000 495905 1250010 1260000 2010000 586667 990000 968555 1240010 1220000 2484376 2613344 1355404 93376 650000 1200000 280000 644908 815518 2550000 683824 830000 575120 1140010 1140000 2510000 653333 870000 929857 1040010 900000
251952 254882 216796 222656 3 2554688 2641661 1406025 121330 650000 1200000 280000 606262 843085 2810000 643382 930000 502412 1250010 1250000 2010000 586667 940000 978951 1240010 960000 2490236 2614512 1362360 97411 650000 1200000 280000 641960 820374 2590000 672794 840000 571808 1170010 1160000 2010000 620000 860000 962417 1140010 900000
254882 257812 216796 222656 3 2554688 2640904 1409713 123598 650000 1200000 280000 605486 844868 2820000 643382 930000 502316 1250010 1250000 2010000 586667 940000 980650 1240010 980000 2484376 2611355 1361858 97375 650000 1200000 280000 643706 820374 2570000 680147 840000 574071 1150010 1150000 2500000 643333 870000 944796 1070010 900000
234375 237304 222656 228515 3 2542970 2639506 1383649 108107 650000 1200000 280000 614354 831461 2760000 650735 910000 514100 1230010 1230000 2010000 586667 940000 976909 1240010 760000 2525392 2632032 1371957 101710 650000 1200000 280000 629905 824979 2690000 650735 880000 545185 1230010 1180000 2010000 586667 890000 981924 1240010 760000
237304 240234 222656 228515 3 2542970 2638696 1387118 110243 650000 1200000 280000 613683 833517 2770000 650735 920000 512389 1230010 1240000 2010000 586667 940000 979073 1240010 760000 2519532 2628751 1371460 101674 650000 1200000 280000 631723 824979 2680000 665441 880000 545449 1190010 1190000 2010000 586667 900000 984633 1240010 760000
240234 243163 222656 228515 3 2542970 2637890 1390621 112399 650000 1200000 280000 612994 835522 2770000 643382 920000 512335 1250010 1240000 2010000 586667 940000 981153 1240010 760000 2513674 2625486 1370961 101637 650000 1200000 280000 633533 824979 2660000 669118 870000 552059 1180010 1180000 2010000 586667 900000 987585 1240010 900000
243163 246093 222656 228515 3 2542970 2637088 1394158 114577 650000 1200000 280000 612296 837481 2780000 643382 920000 510080 1250010 1250000 2010000 586667 940000 983153 1240010 760000 2507814 2622235 1370459 101599 650000 1200000 280000 635335 824979 2650000 669118 870000 559184 1180010 1170000 2010000 586667 910000 990536 1240010 900000
234375 240234 228515 234375 3 2531250 2631941 1386104 110162 650000 1200000 280000 625114 833517 2740000 650735 900000 528597 1230010 1220000 2080000 586667 920000 988553 1240010 760000 2519532 2626988 1378206 105837 650000 1200000 280000 630308 829355 2700000 661765 890000 543372 1200010 1200000 2010000 586667 900000 989483 1240010 760000
240234 243163 228515 231445 3 2537110 2634491 1390111 112358 650000 1200000 280000 614866 835522 2760000 650735 910000 518174 1230010 1240000 2170000 586667 950000 986309 1240010 760000 2513674 2624587 1374314 103708 650000 1200000 280000 624728 827195 2670000 665441 880000 551756 1190010 1190000 2010000 586667 900000 990066 1240010 900000
243163 246093 228515 231445 3 2537110 2633673 1393645 114535 650000 1200000 280000 614179 837481 2760000 643382 910000 518393 1250010 1250000 2010000 586667 950000 988309 1240010 760000 2507814 2621319 1373809 103669 650000 1200000 280000 626518 827195 2650000 665441 870000 558905 1190010 1180000 2010000 586667 910000 993026 1240010 900000
240234 243163 231445 234375 3 2531250 2631104 1389599 112317 650000 1200000 280000 616731 835522 2740000 650735 910000 526399 1230010 1230000 2080000 586667 930000 990654 1240010 760000 2513674 2623691 1377700 105798 650000 1200000 280000 624137 829355 2680000 661765 880000 551437 1200010 1190000 2010000 586667 900000 992455 1240010 900000
243163 246093 231445 234375 3 2531250 2630270 1393129 114493 650000 1200000 280000 616055 837481 2750000 650735 910000 524713 1230010 1240000 2080000 586667 940000 992675 1240010 760000 2507814 2620407 1377191 105759 650000 1200000 280000 625938 829355 2670000 665441 870000 556733 1190010 1180000 2010000 586667 910000 995426 1240010 900000
246093 249022 222656 228515 3 2542970 2636289 1397730 116776 650000 1200000 280000 611580 839392 2790000 643382 920000 508828 1250010 1250000 2010000 586667 940000 985074 1240010 760000 2501956 2618999 1369956 101562 650000 1200000 280000 637128 824979 2630000 672794 860000 562319 1170010 1170000 2010000 586667 860000 993482 1240010 900000
249022 251952 222656 228515 3 2542970 2635494 1401337 118997 650000 1200000 280000 610855 841260 2790000 643382 930000 508822 1250010 1250000 2010000 586667 940000 987012 1240010 760000 2496096 2615777 1369451 101525 650000 1200000 280000 638914 824979 2620000 672794 850000 566498 1170010 1160000 2010000 586667 860000 995855 1240010 900000
246093 249022 228515 231445 3 2537110 2632858 1397212 116733 650000 1200000 280000 613474 839392 2760000 643382 910000 516139 1250010 1250000 2010000 586667 940000 990231 1240010 760000 2501956 2618067 1373302 103631 650000 1200000 280000 628300 827195 2640000 669118 860000 562028 1180010 1170000 2010000 586667 870000 995983 1240010 900000
249022 251952 228515 231445 3 2537110 2632048 1400816 118953 650000 1200000 280000 612761 841260 2770000 643382 920000 515171 1250010 1250000 2010000 586667 940000 992077 1240010 760000 2496096 2614829 1372793 103593 650000 1200000 280000 630073 827195 2630000 669118 860000 567014 1180010 1170000 2010000 586667 860000 998937 1240010 900000
246093 249022 231445 234375 3 2531250 2629440 1396692 116689 650000 1200000 280000 615361 839392 2760000 643382 910000 524521 1250010 1250000 2090000 586667 950000 994618 1240010 760000 2501956 2617138 1376681 105720 650000 1200000 280000 627730 829355 2650000 665441 870000 561724 1190010 1180000 2010000 586667 880000 998393 1240010 900000
249022 251952 231445 234375 3 2531250 2628614 1400292 118908 650000 1200000 280000 614659 841260 2760000 643382 910000 522266 1250010 1250000 2090000 586667 950000 996485 1240010 760000 2496096 2613883 1376168 105681 650000 1200000 280000 629516 829355 2630000 669118 860000 564909 1180010 1180000 2010000 586667 860000 1001357 1240010 900000
251952 254882 222656 228515 3 2542970 2634703 1404981 121240 650000 1200000 280000 610115 843085 2790000 643382 930000 508779 1250010 1250000 2010000 586667 940000 989263 1240010 760000 2490236 2612571 1368943 101487 650000 1200000 280000 640691 824979 2610000 672794 850000 568169 1170010 1170000 2010000 610000 860000 977059 1170010 900000
254882 257812 222656 228515 3 2542970 2633915 1408661 123506 650000 1200000 280000 609360 844868 2800000 643382 930000 508702 1250010 1250000 2010000 586667 940000 990963 1240010 760000 2484376 2609380 1368434 101449 650000 1200000 280000 642459 824979 2590000 672794 840000 573479 1170010 1160000 2010000 633333 870000 959331 1100010 900000
251952 254882 228515 234375 3 2531250 2627791 1403928 121150 650000 1200000 280000 613941 843085 2770000 643382 920000 521529 1250010 1250000 2010000 586667 950000 998278 1240010 760000 2490236 2610643 1375653 105641 650000 1200000 280000 639387 829355 2620000 665441 860000 568628 1190010 1180000 2010000 600000 860000 991326 1200010 900000
254882 257812 228515 234375 3 2531250 2626973 1407600 123413 650000 1200000 280000 613209 844868 2770000 643382 920000 521443 1250010 1250000 2010000 586667 950000 1000000 1240010 760000 2484376 2607418 1375136 105602 650000 1200000 280000 641178 829355 2600000 672794 850000 571466 1170010 1170000 2010000 623333 870000 973031 1130010 900000
257812 269531 187500 210937 2 2578126 2578126 1426985 133099 0 0 0 663051 663051 2990000 586667 1000000 583874 1240010 1240000 2990000 586667 1000000 583874 1240010 1240000
269531 281250 187500 210937 2 2578126 2578126 1442807 142806 0 0 0 634223 634223 2990000 586667 1000000 540963 1240010 1240000 2990000 586667 1000000 540963 1240010 1240000
257812 260741 210937 216796 3 2566408 2647217 1414489 125982 650000 1200000 280000 600771 846611 2850000 639706 950000 494426 1260010 1260000 2010000 586667 990000 970193 1240010 1230000 2478518 2610238 1354907 93342 650000 1200000 280000 646622 815518 2530000 683824 820000 583086 1140010 1120000 2470000 676667 860000 914332 970010 860000
260741 263671 210937 216796 3 2566408 2646498 1418260 128297 650000 1200000 280000 599948 848315 2850000 639706 950000 494242 1260010 1260000 2010000 586667 990000 972140 1240010 1240000 2472658 2607148 1354408 93308 650000 1200000 280000 648327 815518 2510000 691176 820000 586181 1120010 1120000 2420000 693333 830000 904345 920010 810000
257812 260741 216796 219726 3 2560548 2643679 1413964 125935 650000 1200000 280000 602736 846611 2840000 643382 940000 498973 1250010 1260000 2010000 586667 1000000 973280 1240010 1160000 2478518 2609225 1358115 95331 650000 1200000 280000 637307 817978 2530000 683824 820000 581120 1140010 1130000 2460000 670000 870000 923327 990010 860000
260741 263671 216796 219726 3 2560548 2642945 1417730 128249 650000 1200000 280000 601923 848315 2840000 639706 940000 497423 1260010 1260000 2010000 586667 1000000 974862 1240010 1180000 2472658 2606118 1357613 95296 650000 1200000 280000 639001 817978 2500000 691176 820000 585117 1120010 1110000 2410000 693333 830000 908152 920010 810000
257812 260741 219726 222656 3 2554688 2640152 1413437 125888 650000 1200000 280000 604694 846611 2820000 643382 940000 502185 1250010 1250000 2010000 586667 940000 982279 1240010 1000000 2478518 2608216 1361354 97339 650000 1200000 280000 636836 820374 2540000 683824 820000 579145 1140010 1140000 2460000 670000 870000 926432 990010 860000
260741 263671 219726 222656 3 2554688 2639402 1417199 128201 650000 1200000 280000 603892 848315 2830000 643382 940000 502020 1250010 1260000 2010000 586667 960000 983840 1240010 1020000 2472658 2605091 1360848 97303 650000 1200000 280000 638541 820374 2510000 691176 820000 583238 1120010 1120000 2410000 690000 830000 913982 930010 810000
263671 266601 210937 216796 2 2566408 2566408 1422068 130637 0 0 0 670539 670539 2990000 586667 1000000 638346 1240010 1240000 2990000 586667 1000000 638346 1240010 1240000
266601 269531 210937 216796 2 2566408 2566408 1425916 133000 0 0 0 663169 663169 2990000 586667 1000000 626735 1240010 1240000 2990000 586667 1000000 626735 1240010 1240000
263671 266601 216796 222656 3 2554688 2638657 1420999 130538 650000 1200000 280000 603075 849982 2840000 639706 940000 500401 1260010 1260000 2010000 586667 980000 984242 1240010 1040000 2466798 2601984 1360340 97267 650000 1200000 280000 648889 820374 2510000 691176 820000 588558 1120010 1110000 2360000 606667 830000 991350 1180010 760000
266601 269531 216796 222656 3 2554688 2637916 1424838 132899 650000 1200000 280000 602243 851613 2840000 639706 940000 500170 1260010 1260000 2260000 586667 990000 984529 1240010 1060000 2460938 2598893 1359830 97230 650000 1200000 280000 650598 820374 2500000 691176 830000 593456 1120010 1120000 2290000 623333 830000 978170 1130010 760000
257812 260741 222656 228515 3 2542970 2633132 1412376 125793 650000 1200000 280000 608590 846611 2810000 643382 930000 508590 1250010 1250000 2010000 586667 940000 992593 1240010 760000 2478518 2606206 1367923 101411 650000 1200000 280000 644218 824979 2550000 680147 830000 577407 1150010 1150000 2460000 653333 870000 946666 1040010 850000
260741 263671 222656 228515 3 2542970 2632352 1416130 128105 650000 1200000 280000 607811 848315 2810000 643382 930000 508444 1250010 1250000 2010000 586667 940000 994155 1240010 760000 2472658 2603048 1367409 101373 650000 1200000 280000 645969 824979 2530000 683824 820000 583655 1140010 1130000 2410000 680000 850000 928342 960010 810000
257812 260741 228515 231445 3 2537110 2629639 1411843 125746 650000 1200000 280000 610529 846611 2790000 643382 930000 514926 1250010 1250000 2010000 586667 940000 997179 1240010 760000 2478518 2605207 1371254 103477 650000 1200000 280000 635344 827195 2570000 680147 830000 576810 1150010 1150000 2450000 653333 870000 949231 1040010 850000
260741 263671 228515 231445 3 2537110 2628844 1415593 128056 650000 1200000 280000 609762 848315 2790000 643382 930000 514776 1250010 1250000 2010000 586667 940000 998741 1240010 760000 2472658 2602031 1370737 103438 650000 1200000 280000 637083 827195 2540000 683824 820000 581667 1140010 1140000 2410000 673333 860000 936884 980010 810000
257812 260741 231445 234375 3 2531250 2626158 1411307 125698 650000 1200000 280000 612462 846611 2780000 643382 920000 521322 1250010 1250000 2010000 586667 950000 1001652 1240010 760000 2478518 2604210 1374618 105562 650000 1200000 280000 634821 829355 2570000 672794 840000 577867 1170010 1160000 2450000 643333 870000 960740 1070010 850000
260741 263671 231445 234375 3 2531250 2625347 1415053 128007 650000 1200000 280000 611705 848315 2790000 643382 930000 521168 1250010 1250000 2010000 586667 950000 1003237 1240010 760000 2472658 2601017 1374097 105522 650000 1200000 280000 636572 829355 2540000 680147 820000 581882 1150010 1150000 2410000 670000 870000 942328 990010 810000
263671 266601 222656 228515 3 2542970 2631577 1419922 130439 650000 1200000 280000 607016 849982 2810000 643382 930000 508264 1250010 1250000 2010000 586667 940000 995650 1240010 780000 2466798 2599905 1366894 101335 650000 1200000 280000 647711 824979 2500000 691176 820000 587430 1120010 1120000 2360000 596667 830000 1007408 1210010 760000
266601 269531 222656 228515 3 2542970 2630805 1423753 132798 650000 1200000 280000 606207 851613 2820000 643382 940000 508052 1250010 1260000 2010000 586667 940000 997081 1240010 800000 2460938 2596779 1366376 101297 650000 1200000 280000 649443 824979 2500000 683824 820000 595272 1140010 1130000 2290000 616667 830000 990947 1150010 760000
263671 266601 228515 234375 3 2531250 2624541 1418837 130340 650000 1200000 280000 610933 849982 2790000 643382 930000 520979 1250010 1250000 2010000 586667 950000 1004755 1240010 760000 2466798 2597840 1373574 105482 650000 1200000 280000 646499 829355 2520000 683824 820000 588185 1140010 1130000 2350000 586667 830000 1022621 1240010 760000
266601 269531 228515 234375 3 2531250 2623738 1422659 132696 650000 1200000 280000 610147 851613 2800000 643382 930000 520758 1250010 1250000 2010000 586667 950000 1006209 1240010 760000 2460938 2594679 1373049 105441 650000 1200000 280000 648255 829355 2500000 683824 820000 593167 1140010 1140000 2290000 606667 830000 1006557 1180010 760000
269531 275390 210937 216796 2 2566408 2566408 1433728 137798 0 0 0 655960 655960 2990000 586667 1000000 604184 1240010 1240000 2990000 586667 1000000 604184 1240010 1240000
269531 275390 216796 219726 2 2560548 2560548 1433182 137745 0 0 0 666831 666831 2990000 586667 1000000 624617 1240010 1240000 2990000 586667 1000000 624617 1240010 1240000
269531 272460 219726 222656 3 2554688 2637179 1428715 135283 650000 1200000 280000 601396 853208 2850000 639706 950000 499906 1260010 1260000 2450000 586667 990000 984730 1240010 1100000 2455080 2595821 1359318 97194 650000 1200000 280000 643599 820374 2490000 691176 830000 601162 1120010 1120000 2220000 646667 840000 959201 1060010 760000
272460 275390 219726 222656 2 2554688 2554688 1432634 137693 0 0 0 670416 670416 2990000 586667 1000000 643463 1240010 1180000 2990000 586667 1000000 643463 1240010 1180000
275390 281250 210937 222656 2 2554688 2554688 1440592 142587 0 0 0 663283 663283 2990000 586667 1000000 621148 1240010 1200000 2990000 586667 1000000 621148 1240010 1200000
269531 272460 222656 228515 3 2542970 2630038 1427621 135180 650000 1200000 280000 605382 853208 2830000 639706 940000 506296 1260010 1260000 2010000 586667 940000 998449 1240010 820000 2455080 2593672 1365857 101258 650000 1200000 280000 651166 824979 2510000 683824 830000 602743 1140010 1130000 2220000 640000 840000 971921 1080010 760000
272460 275390 222656 228515 3 2542970 2629275 1431531 137587 650000 1200000 280000 604548 854770 2840000 639706 940000 506020 1260010 1260000 2010000 586667 940000 999756 1240010 850000 2449220 2590580 1365335 101219 650000 1200000 280000 652879 824979 2520000 683824 830000 610187 1140010 1120000 2140000 660000 840000 954101 1020010 760000
269531 272460 228515 231445 3 2537110 2626484 1427071 135128 650000 1200000 280000 607367 853208 2820000 643382 930000 514126 1250010 1260000 2010000 586667 940000 1003608 1240010 760000 2455080 2592602 1369174 103320 650000 1200000 280000 642248 827195 2500000 683824 830000 600818 1140010 1140000 2220000 633333 840000 981173 1100010 760000
272460 275390 228515 231445 3 2537110 2625705 1430976 137533 650000 1200000 280000 606544 854770 2820000 639706 940000 512304 1260010 1260000 2010000 586667 940000 1004916 1240010 760000 2449220 2589492 1368648 103280 650000 1200000 280000 643951 827195 2520000 683824 830000 608179 1140010 1130000 2140000 656667 840000 960360 1030010 760000
269531 272460 231445 234375 3 2531250 2622940 1426519 135075 650000 1200000 280000 609345 853208 2810000 643382 930000 520504 1250010 1250000 2010000 586667 950000 1007600 1240010 760000 2455080 2591535 1372522 105401 650000 1200000 280000 641772 829355 2510000 683824 830000 600127 1140010 1140000 2220000 630000 840000 987424 1110010 760000
272460 275390 231445 234375 3 2531250 2622146 1430420 137480 650000 1200000 280000 608534 854770 2810000 643382 930000 520218 1250010 1260000 2010000 586667 950000 1008930 1240010 760000 2449220 2588408 1371993 105360 650000 1200000 280000 643487 829355 2520000 683824 830000 606162 1140010 1140000 2140000 653333 840000 966708 1040010 760000
275390 278320 222656 228515 3 2542970 2628516 1435481 140019 650000 1200000 280000 603697 856299 2840000 639706 940000 505712 1260010 1260000 2010000 586667 940000 1001003 1240010 870000 2443360 2587506 1364811 101181 650000 1200000 280000 654583 824979 2510000 687500 810000 612210 1130010 1120000 2040000 683333 840000 933215 950010 760000
278320 281250 222656 228515 2 2542970 2542970 1439472 142476 0 0 0 677352 677352 2840000 586667 980000 658655 1240010 1060000 2840000 586667 980000 658655 1240010 1060000
275390 278320 228515 234375 3 2531250 2621357 1434361 139909 650000 1200000 280000 607706 856299 2820000 639706 930000 518329 1260010 1260000 2010000 586667 940000 1010930 1240010 760000 2443360 2585298 1371461 105319 650000 1200000 280000 653466 829355 2530000 683824 810000 611016 1140010 1140000 2040000 676667 840000 945741 970010 760000
278320 281250 228515 234375 3 2531250 2620572 1438343 142364 650000 1200000 280000 606864 857796 2820000 639706 940000 517980 1260010 1260000 2010000 586667 940000 1012512 1240010 760000 2437500 2582205 1370928 105278 650000 1200000 280000 655183 829355 2520000 683824 810000 615847 1140010 1130000 2010000 693333 810000 931959 920010 760000
234375 240234 234375 240234 3 2519532 2625239 1385082 110081 650000 1200000 280000 628845 833517 2710000 650735 890000 544635 1230010 1210000 2010000 586667 900000 993979 1240010 760000 2519532 2625239 1385082 110081 650000 1200000 280000 628845 833517 2710000 650735 890000 544635 1230010 1210000 2010000 586667 900000 993979 1240010 760000
240234 246093 234375 240234 3 2519532 2623505 1392092 114407 650000 1200000 280000 627342 837481 2730000 643382 900000 543441 1250010 1220000 2010000 586667 900000 998714 1240010 760000 2507814 2618593 1384052 109999 650000 1200000 280000 632545 833517 2680000 658088 880000 556107 1210010 1200000 2010000 586667 910000 999963 1240010 900000
240234 246093 240234 246093 3 2507814 2616793 1391046 114321 650000 1200000 280000 631087 837481 2690000 650735 890000 555420 1230010 1210000 2010000 586667 910000 1004170 1240010 900000 2507814 2616793 1391046 114321 650000 1200000 280000 631087 837481 2690000 650735 890000 555420 1230010 1210000 2010000 586667 910000 1004170 1240010 900000
246093 251952 234375 240234 3 2519532 2621785 1399240 118819 650000 1200000 280000 625795 841260 2740000 643382 910000 539030 1250010 1240000 2010000 586667 900000 1002567 1240010 760000 2496096 2612003 1383014 109917 650000 1200000 280000 636214 833517 2650000 661765 870000 564236 1200010 1190000 2010000 586667 860000 1005936 1240010 900000
246093 251952 240234 246093 3 2507814 2615008 1398178 118729 650000 1200000 280000 629586 841260 2710000 650735 900000 550907 1230010 1230000 2010000 586667 900000 1008066 1240010 900000 2496096 2610137 1389993 114235 650000 1200000 280000 634801 837481 2670000 658088 870000 561715 1210010 1200000 2010000 586667 880000 1010184 1240010 900000
251952 254882 234375 240234 3 2519532 2620931 1402867 121058 650000 1200000 280000 617739 843085 2740000 643382 910000 536795 1250010 1250000 2010000 586667 900000 1004383 1240010 760000 2490236 2608729 1382491 109875 650000 1200000 280000 638037 833517 2630000 661765 860000 568027 1200010 1180000 2010000 586667 860000 1008346 1240010 900000
254882 257812 234375 240234 3 2519532 2620080 1406531 123319 650000 1200000 280000 617030 844868 2750000 643382 910000 534540 1250010 1250000 2010000 586667 900000 1006127 1240010 760000 2484376 2605471 1381967 109833 650000 1200000 280000 639851 833517 2610000 665441 850000 569834 1190010 1190000 2010000 610000 870000 989895 1170010 900000
251952 257812 240234 246093 3 2507814 2613239 1405454 123225 650000 1200000 280000 628042 844868 2730000 643382 900000 550083 1250010 1240000 2010000 586667 900000 1011669 1240010 890000 2484376 2603537 1388930 114148 650000 1200000 280000 638484 837481 2630000 661765 860000 567929 1200010 1200000 2010000 600000 860000 1003370 1200010 900000
246093 251952 246093 251952 3 2496096 2608286 1397109 118638 650000 1200000 280000 633346 841260 2680000 650735 880000 560919 1230010 1210000 2010000 586667 900000 1014123 1240010 900000 2496096 2608286 1397109 118638 650000 1200000 280000 633346 841260 2680000 650735 880000 560919 1230010 1210000 2010000 586667 900000 1014123 1240010 900000
251952 257812 246093 251952 3 2496096 2606451 1404368 123130 650000 1200000 280000 631849 844868 2690000 650735 890000 556474 1230010 1230000 2010000 586667 910000 1017770 1240010 900000 2484376 2601619 1396031 118547 650000 1200000 280000 637076 841260 2650000 658088 870000 566756 1210010 1210000 2010000 590000 860000 1016536 1230010 900000
251952 257812 251952 257812 3 2484376 2599716 1403274 123034 650000 1200000 280000 635626 844868 2660000 658088 870000 564436 1210010 1210000 2010000 586667 860000 1023859 1240010 900000 2484376 2599716 1403274 123034 650000 1200000 280000 635626 844868 2660000 658088 870000 564436 1210010 1210000 2010000 586667 860000 1023859 1240010 900000
257812 260741 234375 240234 3 2519532 2619234 1410230 125602 650000 1200000 280000 616305 846611 2760000 643382 910000 534106 1250010 1250000 2010000 586667 900000 1007801 1240010 760000 2478518 2602228 1381441 109792 650000 1200000 280000 641656 833517 2590000 672794 840000 573787 1170010 1170000 2010000 636667 870000 971426 1090010 850000
260741 263671 234375 240234 3 2519532 2618392 1413968 127909 650000 1200000 280000 615572 848315 2760000 643382 910000 533942 1250010 1250000 2010000 586667 910000 1009408 1240010 760000 2472658 2599000 1380912 109750 650000 1200000 280000 643453 833517 2560000 680147 830000 579269 1150010 1150000 2410000 656667 870000 958968 1030010 810000
257812 263671 240234 246093 3 2507814 2611486 1412874 127810 650000 1200000 280000 626448 848315 2740000 643382 910000 545423 1250010 1250000 2010000 586667 900000 1014995 1240010 890000 2472658 2596998 1387860 114060 650000 1200000 280000 642134 837481 2570000 672794 840000 578179 1170010 1160000 2410000 646667 870000 972274 1060010 810000
263671 266601 234375 240234 3 2519532 2617553 1417743 130239 650000 1200000 280000 614823 849982 2770000 643382 920000 533745 1250010 1250000 2010000 586667 920000 1010949 1240010 760000 2466798 2595788 1380382 109707 650000 1200000 280000 645241 833517 2530000 680147 820000 586374 1150010 1150000 2350000 586667 840000 1027237 1240010 760000
266601 269531 234375 240234 3 2519532 2616719 1421557 132593 650000 1200000 280000 614060 851613 2770000 643382 920000 533514 1250010 1250000 2010000 586667 940000 1012427 1240010 760000 2460938 2592592 1379849 109665 650000 1200000 280000 647021 833517 2510000 680147 820000 593202 1150010 1150000 2290000 596667 830000 1021849 1210010 760000
263671 266601 240234 246093 3 2507814 2610615 1416641 130138 650000 1200000 280000 618685 849982 2750000 643382 910000 545003 1250010 1250000 2010000 586667 900000 1016903 1240010 890000 2466798 2593751 1387322 114015 650000 1200000 280000 643946 837481 2540000 672794 820000 586692 1170010 1160000 2350000 586667 870000 1031525 1240010 760000
266601 269531 240234 246093 3 2507814 2609749 1420446 132489 650000 1200000 280000 617946 851613 2750000 647059 910000 546232 1240010 1250000 2010000 586667 900000 1018631 1240010 900000 2460938 2590520 1386781 113971 650000 1200000 280000 645749 837481 2520000 672794 820000 595190 1170010 1150000 2290000 586667 830000 1036665 1240010 760000
257812 263671 246093 251952 3 2496096 2604631 1411771 127710 650000 1200000 280000 630302 848315 2710000 643382 900000 555535 1250010 1240000 2010000 586667 910000 1021141 1240010 890000 2472658 2595011 1394944 118454 650000 1200000 280000 640772 841260 2590000 665441 840000 578451 1190010 1180000 2400000 636667 870000 985270 1090010 800000
257812 263671 251952 257812 3 2484376 2597829 1410660 127610 650000 1200000 280000 634126 848315 2680000 650735 880000 562958 1230010 1230000 2010000 586667 860000 1027274 1240010 900000 2472658 2593040 1402171 122937 650000 1200000 280000 639370 844868 2610000 661765 850000 576441 1200010 1190000 2010000 623333 870000 1000981 1130010 800000
263671 269531 246093 251952 3 2496096 2602828 1419326 132385 650000 1200000 280000 628714 851613 2730000 643382 900000 550937 1250010 1250000 2010000 586667 910000 1024251 1240010 890000 2460938 2588463 1393849 118361 650000 1200000 280000 644435 841260 2530000 672794 820000 591118 1170010 1170000 2290000 586667 840000 1040644 1240010 760000
263671 269531 251952 257812 3 2484376 2595959 1418198 132280 650000 1200000 280000 632586 851613 2700000 643382 890000 561902 1250010 1240000 2010000 586667 870000 1030430 1240010 890000 2460938 2586421 1401059 122839 650000 1200000 280000 643081 844868 2550000 665441 820000 591292 1190010 1180000 2290000 586667 860000 1044332 1240010 760000
269531 272460 234375 240234 3 2519532 2615890 1425408 134970 650000 1200000 280000 613282 853208 2780000 643382 920000 533251 1250010 1250000 2010000 586667 950000 1013841 1240010 760000 2455080 2589413 1379314 109623 650000 1200000 280000 648791 833517 2520000 680147 830000 599609 1150010 1160000 2220000 616667 840000 1005537 1150010 760000
272460 275390 234375 240234 3 2519532 2615064 1429300 137372 650000 1200000 280000 612493 854770 2790000 643382 930000 532955 1250010 1250000 2010000 586667 960000 1015195 1240010 760000 2449220 2586250 1378777 109580 650000 1200000 280000 650552 833517 2530000 680147 830000 605426 1150010 1160000 2140000 643333 840000 982181 1070010 760000
269531 272460 240234 246093 3 2507814 2608887 1424288 134864 650000 1200000 280000 617191 853208 2760000 643382 910000 544333 1250010 1250000 2010000 586667 900000 1020069 1240010 920000 2455080 2587306 1386238 113926 650000 1200000 280000 647543 837481 2530000 672794 820000 599792 1170010 1160000 2220000 606667 840000 1020417 1180010 760000
272460 275390 240234 246093 3 2507814 2608029 1428172 137264 650000 1200000 280000 616427 854770 2760000 643382 910000 543951 1250010 1250000 2010000 586667 900000 1021446 1240010 930000 2449220 2584107 1385694 113882 650000 1200000 280000 649328 837481 2530000 672794 830000 606404 1170010 1160000 2140000 630000 840000 1000372 1110010 760000
275390 278320 234375 240234 3 2519532 2614243 1433232 139799 650000 1200000 280000 611689 856299 2790000 643382 930000 532627 1250010 1250000 2010000 586667 950000 1016489 1240010 760000 2443360 2583104 1378238 109537 650000 1200000 280000 652303 833517 2540000 676471 830000 612543 1160010 1150000 2040000 666667 840000 961082 1000010 760000
278320 281250 234375 240234 3 2519532 2613426 1437205 142251 650000 1200000 280000 610871 857796 2800000 643382 930000 532268 1250010 1260000 2010000 586667 950000 1017725 1240010 760000 2437500 2579975 1377697 109494 650000 1200000 280000 654045 833517 2530000 683824 810000 613652 1140010 1150000 2010000 690000 830000 940597 930010 760000
275390 278320 240234 246093 3 2507814 2607176 1432095 139688 650000 1200000 280000 615647 856299 2770000 643382 920000 543538 1250010 1250000 2010000 586667 900000 1022764 1240010 950000 2443360 2580924 1385146 113837 650000 1200000 280000 651104 837481 2540000 672794 830000 611265 1170010 1160000 2050000 653333 840000 979097 1040010 760000
278320 281250 240234 246093 3 2507814 2606327 1436059 142138 650000 1200000 280000 614852 857796 2780000 643382 920000 543094 1250010 1250000 2010000 586667 900000 1024024 1240010 970000 2437500 2577759 1384597 113791 650000 1200000 280000 652870 837481 2540000 680147 820000 612835 1150010 1150000 2010000 676667 850000 958479 970010 760000
269531 275390 246093 251952 3 2496096 2601043 1427035 137155 650000 1200000 280000 627074 854770 2740000 647059 910000 551726 1240010 1250000 2010000 586667 910000 1027112 1240010 890000 2449220 2581978 1392745 118268 650000 1200000 280000 648063 841260 2540000 672794 830000 603737 1170010 1170000 2140000 616667 840000 1018649 1150010 760000
269531 275390 251952 257812 3 2484376 2594106 1425888 137044 650000 1200000 280000 630995 854770 2710000 643382 890000 557360 1250010 1250000 2010000 586667 890000 1033337 1240010 890000 2449220 2579865 1399938 122741 650000 1200000 280000 646758 844868 2540000 665441 830000 603632 1190010 1180000 2140000 610000 840000 1029932 1170010 760000
275390 281250 246093 251952 3 2496096 2599275 1434904 142024 650000 1200000 280000 625391 857796 2760000 643382 910000 549276 1250010 1250000 2010000 586667 910000 1029738 1240010 890000 2437500 2575558 1391633 118173 650000 1200000 280000 651655 841260 2560000 672794 830000 612090 1170010 1160000 2010000 666667 840000 973079 1000010 760000
275390 281250 251952 257812 3 2484376 2592271 1433739 141908 650000 1200000 280000 629360 857796 2730000 643382 900000 555258 1250010 1250000 2010000 586667 920000 1036010 1240010 890000 2437500 2573372 1398809 122642 650000 1200000 280000 650399 844868 2570000 672794 840000 610758 1170010 1170000 2010000 656667 840000 987468 1030010 760000
257812 263671 257812 263671 3 2472658 2591084 1409540 127509 650000 1200000 280000 637919 848315 2620000 658088 860000 574359 1210010 1210000 2010000 613333 870000 1013411 1160010 800000 2472658 2591084 1409540 127509 650000 1200000 280000 637919 848315 2620000 658088 860000 574359 1210010 1210000 2010000 613333 870000 1013411 1160010 800000
263671 269531 257812 263671 3 2472658 2589145 1417061 132174 650000 1200000 280000 636427 851613 2630000 650735 860000 574415 1230010 1220000 2010000 603333 870000 1025581 1190010 800000 2460938 2584396 1408412 127407 650000 1200000 280000 641679 848315 2570000 661765 840000 589238 1200010 1190000 2280000 586667 880000 1047744 1240010 760000
263671 269531 263671 269531 3 2460938 2582387 1415914 132067 650000 1200000 280000 640237 851613 2590000 658088 840000 587108 1210010 1210000 2290000 586667 880000 1050897 1240010 760000 2460938 2582387 1415914 132067 650000 1200000 280000 640237 851613 2590000 658088 840000 587108 1210010 1210000 2290000 586667 880000 1050897 1240010 760000
269531 275390 257812 263671 3 2472658 2587224 1424733 136933 650000 1200000 280000 634884 854770 2650000 650735 870000 570315 1230010 1230000 2010000 590000 870000 1040509 1230010 800000 2449220 2577768 1407274 127304 650000 1200000 280000 645405 848315 2550000 661765 830000 602777 1200010 1190000 2140000 600000 840000 1044236 1200010 760000
269531 275390 263671 269531 3 2460938 2580395 1423569 136821 650000 1200000 280000 638744 854770 2610000 650735 850000 587054 1230010 1220000 2290000 586667 880000 1053802 1240010 760000 2449220 2575688 1414759 131959 650000 1200000 280000 644013 851613 2550000 661765 830000 600402 1200010 1200000 2140000 586667 840000 1060923 1240010 760000
275390 281250 257812 263671 3 2472658 2585320 1432566 141792 650000 1200000 280000 633299 857796 2670000 643382 870000 569848 1250010 1250000 2010000 586667 870000 1046756 1240010 800000 2437500 2571202 1406127 127200 650000 1200000 280000 649097 848315 2570000 665441 840000 609316 1190010 1190000 2010000 643333 840000 1004732 1070010 760000
275390 281250 263671 269531 3 2460938 2578422 1431383 141675 650000 1200000 280000 637209 857796 2630000 650735 860000 583642 1230010 1240000 2010000 586667 880000 1056472 1240010 760000 2437500 2569048 1413594 131850 650000 1200000 280000 647755 851613 2580000 661765 840000 607832 1200010 1200000 2010000 633333 840000 1018477 1100010 760000
269531 275390 269531 275390 3 2449220 2573625 1422396 136709 650000 1200000 280000 642570 854770 2570000 658088 840000 598668 1210010 1210000 2140000 586667 840000 1064086 1240010 760000 2449220 2573625 1422396 136709 650000 1200000 280000 642570 854770 2570000 658088 840000 598668 1210010 1210000 2140000 586667 840000 1064086 1240010 760000
275390 281250 269531 275390 3 2449220 2571580 1430191 141557 650000 1200000 280000 641086 857796 2590000 650735 840000 598430 1230010 1220000 2150000 586667 850000 1066758 1240010 760000 2437500 2566913 1421213 136595 650000 1200000 280000 646364 854770 2580000 658088 840000 606276 1210010 1210000 2010000 623333 840000 1032202 1130010 760000
275390 281250 275390 281250 3 2437500 2564795 1428990 141438 650000 1200000 280000 644932 857796 2580000 650735 840000 607356 1230010 1220000 2010000 610000 840000 1048660 1170010 760000 2437500 2564795 1428990 141438 650000 1200000 280000 644932 857796 2580000 650735 840000 607356 1230010 1220000 2010000 610000 840000 1048660 1170010 760000
281250 304687 187500 210937 2 2578126 2578126 1476513 163483 0 0 0 607796 607796 2990000 586667 1000000 464438 1240010 1240000 2990000 586667 1000000 464438 1240010 1240000
281250 304687 210937 222656 2 2554688 2554688 1474147 163221 0 0 0 649464 649464 2990000 586667 1000000 540102 1240010 1240000 2990000 586667 1000000 540102 1240010 1240000
281250 292968 222656 228515 2 2542970 2542970 1455856 152563 0 0 0 670296 670296 2990000 586667 1000000 615268 1240010 1130000 2990000 586667 1000000 615268 1240010 1130000
281250 284179 228515 231445 2 2537110 2537110 1442935 144901 0 0 0 680713 680713 2710000 586667 990000 668059 1240010 1010000 2710000 586667 990000 668059 1240010 1010000
284179 287109 228515 231445 2 2537110 2537110 1447006 147408 0 0 0 673697 673697 2750000 586667 990000 656958 1240010 1020000 2750000 586667 990000 656958 1240010 1020000
281250 284179 231445 234375 3 2531250 2619791 1442365 144843 650000 1200000 280000 606007 859262 2830000 639706 940000 517600 1260010 1260000 2010000 586667 950000 1013643 1240010 760000 2431642 2579132 1370392 105237 650000 1200000 280000 648575 829355 2520000 683824 810000 616645 1140010 1140000 2010000 693333 810000 932293 920010 760000
284179 287109 231445 234375 3 2531250 2619015 1446431 147350 650000 1200000 280000 605139 860698 2840000 639706 940000 517190 1260010 1260000 2010000 586667 950000 1014718 1240010 760000 2425782 2576075 1369854 105196 650000 1200000 280000 650251 829355 2520000 683824 810000 620906 1140010 1130000 2010000 693333 810000 932622 920010 760000
287109 292968 228515 234375 2 2531250 2531250 1454690 152441 0 0 0 677027 677027 2670000 586667 990000 655475 1240010 990000 2670000 586667 990000 655475 1240010 990000
292968 304687 222656 234375 2 2531250 2531250 1471746 162955 0 0 0 663488 663488 2820000 586667 990000 613888 1240010 1060000 2820000 586667 990000 613888 1240010 1060000
304687 328125 187500 234375 2 2531250 2531250 1508174 185410 0 0 0 637968 637968 2990000 586667 1000000 538469 1240010 1210000 2990000 586667 1000000 538469 1240010 1210000
281250 284179 234375 240234 3 2519532 2612615 1441218 144728 650000 1200000 280000 610037 859262 2810000 639706 930000 530249 1260010 1260000 2010000 586667 950000 1018904 1240010 760000 2431642 2576864 1377153 109451 650000 1200000 280000 655777 833517 2530000 683824 820000 617152 1140010 1150000 2010000 693333 810000 938826 920010 760000
284179 287109 234375 240234 3 2519532 2611807 1445275 147232 650000 1200000 280000 609193 860698 2810000 639706 930000 529827 1260010 1260000 2010000 586667 950000 1020028 1240010 760000 2425782 2573771 1376608 109407 650000 1200000 280000 657500 833517 2530000 683824 820000 619898 1140010 1150000 2010000 693333 810000 939154 920010 760000
281250 284179 240234 246093 3 2507814 2605483 1440063 144612 650000 1200000 280000 614042 859262 2790000 643382 920000 542620 1250010 1250000 2010000 586667 900000 1025227 1240010 980000 2431642 2574612 1384046 113746 650000 1200000 280000 654627 837481 2530000 680147 820000 616312 1150010 1160000 2010000 693333 800000 945067 920010 760000
284179 287109 240234 246093 3 2507814 2604644 1444110 147113 650000 1200000 280000 613222 860698 2790000 643382 930000 542116 1250010 1260000 2010000 586667 900000 1026375 1240010 1000000 2425782 2571481 1383492 113701 650000 1200000 280000 656374 837481 2540000 680147 820000 619060 1150010 1160000 2010000 693333 810000 945394 920010 760000
287109 290038 234375 240234 3 2519532 2611005 1449373 149761 650000 1200000 280000 608330 862105 2820000 639706 930000 529375 1260010 1260000 2010000 586667 950000 1021097 1240010 760000 2419924 2570696 1376060 109364 650000 1200000 280000 659211 833517 2510000 687500 810000 623165 1130010 1130000 2010000 693333 810000 939482 920010 760000
290038 292968 234375 240234 3 2519532 2610665 1453515 152318 650000 1200000 280000 607305 862584 2820000 639706 940000 528402 1260010 1260000 2010000 586667 950000 1020763 1240010 760000 2414064 2567200 1375510 109320 650000 1200000 280000 661061 834615 2490000 691176 800000 627655 1120010 1120000 2010000 693333 810000 941456 920010 760000
287109 290038 240234 246093 3 2507814 2603809 1448198 149640 650000 1200000 280000 612384 862105 2790000 639706 930000 540035 1260010 1260000 2010000 586667 920000 1027469 1240010 1030000 2419924 2568369 1382936 113655 650000 1200000 280000 658111 837481 2520000 683824 810000 622358 1140010 1140000 2010000 693333 810000 945722 920010 760000
290038 292968 240234 246093 3 2507814 2602979 1452331 152194 650000 1200000 280000 611535 863484 2800000 639706 930000 539472 1260010 1260000 2010000 586667 930000 1028510 1240010 1040000 2414064 2565274 1382378 113609 650000 1200000 280000 659838 837481 2500000 687500 800000 627194 1130010 1120000 2010000 693333 810000 946050 920010 760000
281250 287109 246093 251952 3 2496096 2597526 1442936 146994 650000 1200000 280000 623653 860698 2760000 643382 910000 548344 1250010 1250000 2010000 586667 910000 1032138 1240010 890000 2425782 2569205 1390511 118078 650000 1200000 280000 655208 841260 2540000 672794 820000 621091 1170010 1160000 2010000 696667 810000 947956 910010 760000
287109 292968 246093 251952 3 2496096 2595796 1451138 152069 650000 1200000 280000 621867 863484 2780000 643382 920000 547293 1250010 1260000 2010000 586667 910000 1034894 1240010 900000 2414064 2562923 1389380 117982 650000 1200000 280000 658723 841260 2510000 683824 810000 626550 1140010 1130000 2010000 693333 810000 952019 920010 760000
281250 287109 251952 257812 3 2484376 2590455 1441753 146873 650000 1200000 280000 627672 860698 2740000 643382 910000 554375 1250010 1250000 2010000 586667 920000 1038459 1240010 890000 2425782 2566945 1397670 122542 650000 1200000 280000 654003 844868 2540000 672794 820000 619071 1170010 1160000 2010000 696667 810000 953676 910010 760000
287109 292968 251952 257812 3 2484376 2588659 1449936 151943 650000 1200000 280000 625935 863484 2750000 643382 910000 553492 1250010 1250000 2010000 586667 920000 1040693 1240010 880000 2414064 2560587 1396523 122442 650000 1200000 280000 657569 844868 2520000 683824 810000 625008 1140010 1150000 2010000 696667 810000 954417 910010 760000
292968 298827 234375 240234 2 2519532 2519532 1461932 157513 0 0 0 683486 683486 2480000 586667 1000000 673404 1240010 890000 2480000 586667 1000000 673404 1240010 890000
292968 298827 240234 246093 3 2507814 2603620 1460728 157383 650000 1200000 280000 615123 861749 2810000 639706 930000 536005 1260010 1260000 2010000 586667 960000 1023820 1240010 1080000 2402346 2556951 1381255 113517 650000 1200000 280000 663991 842838 2470000 691176 780000 639691 1120010 1110000 2500000 696667 800000 951812 910010 760000
298827 304687 234375 246093 2 2507814 2507814 1469308 162685 0 0 0 689692 689692 2980000 586667 1000000 691485 1240010 1110000 2980000 586667 1000000 691485 1240010 1110000
292968 298827 246093 251952 3 2496096 2594086 1459516 157252 650000 1200000 280000 620029 866161 2790000 639706 930000 544487 1260010 1260000 2010000 586667 910000 1036872 1240010 930000 2402346 2556713 1388241 117885 650000 1200000 280000 662197 841260 2470000 691176 790000 637449 1120010 1110000 2010000 700000 820000 946713 900010 760000
292968 298827 251952 257812 3 2484376 2586882 1458293 157120 650000 1200000 280000 624147 866161 2760000 643382 910000 552935 1250010 1250000 2010000 586667 910000 1042721 1240010 890000 2402346 2554300 1395366 122340 650000 1200000 280000 661095 844868 2480000 687500 790000 636786 1130010 1130000 2010000 700000 820000 952125 900010 760000
298827 304687 246093 251952 3 2496096 2596501 1468075 162548 650000 1200000 280000 616775 860946 2790000 639706 930000 539212 1260010 1260000 2010000 586667 910000 1026969 1240010 960000 2390626 2546646 1387091 117787 650000 1200000 280000 666933 850679 2460000 683824 780000 654182 1140010 1140000 2430000 700000 800000 964174 900010 840000
298827 304687 251952 257812 3 2484376 2587146 1466832 162411 650000 1200000 280000 621638 864888 2770000 643382 920000 549988 1250010 1260000 2010000 586667 910000 1038784 1240010 890000 2390626 2546142 1394199 122238 650000 1200000 280000 665223 849414 2460000 683824 780000 652044 1140010 1140000 2430000 700000 800000 962345 900010 840000
281250 287109 257812 263671 3 2472658 2583436 1440561 146752 650000 1200000 280000 631661 860698 2680000 643382 880000 567334 1250010 1250000 2010000 586667 870000 1049200 1240010 800000 2425782 2564701 1404971 127095 650000 1200000 280000 652752 848315 2560000 672794 820000 617029 1170010 1170000 2010000 693333 820000 961353 920010 760000
287109 292968 257812 263671 3 2472658 2581571 1448724 151816 650000 1200000 280000 629975 863484 2700000 643382 890000 566870 1250010 1250000 2010000 586667 870000 1051430 1240010 800000 2414064 2558267 1403806 126990 650000 1200000 280000 656369 848315 2530000 680147 820000 623803 1150010 1160000 2010000 696667 810000 959900 910010 760000
281250 287109 263671 269531 3 2460938 2576467 1439359 146629 650000 1200000 280000 635621 860698 2650000 643382 870000 582370 1250010 1250000 2010000 586667 870000 1058918 1240010 760000 2425782 2562473 1412421 131741 650000 1200000 280000 651461 851613 2570000 665441 830000 616859 1190010 1180000 2010000 683333 850000 975021 950010 760000
287109 292968 263671 269531 3 2460938 2574532 1447503 151688 650000 1200000 280000 633986 863484 2660000 643382 870000 580246 1250010 1250000 2010000 586667 870000 1061149 1240010 760000 2414064 2555964 1411237 131631 650000 1200000 280000 655131 851613 2530000 672794 820000 624274 1170010 1160000 2010000 696667 810000 965165 910010 760000
292968 298827 257812 263671 3 2472658 2579726 1457062 156988 650000 1200000 280000 628238 866161 2720000 643382 900000 566286 1250010 1250000 2010000 586667 890000 1053144 1240010 800000 2402346 2551903 1402631 126884 650000 1200000 280000 659947 848315 2490000 683824 800000 636209 1140010 1140000 2010000 696667 820000 960641 910010 760000
292968 298827 263671 269531 3 2460938 2572618 1455820 156854 650000 1200000 280000 632301 866161 2680000 643382 880000 579636 1250010 1250000 2010000 586667 870000 1063175 1240010 760000 2402346 2549523 1410045 131519 650000 1200000 280000 658762 851613 2500000 676471 800000 638366 1160010 1150000 2010000 696667 820000 965905 910010 760000
298827 304687 257812 263671 3 2472658 2577902 1465580 162272 650000 1200000 280000 626450 868735 2740000 643382 910000 565583 1250010 1250000 2370000 586667 920000 1053223 1240010 800000 2390626 2545610 1401447 126777 650000 1200000 280000 663485 848315 2470000 683824 780000 649927 1140010 1140000 2430000 700000 800000 960829 900010 840000
298827 304687 263671 269531 3 2460938 2570724 1464318 162132 650000 1200000 280000 630565 868735 2700000 643382 890000 578906 1250010 1250000 2010000 586667 870000 1065575 1240010 760000 2390626 2543151 1408842 131407 650000 1200000 280000 662353 851613 2480000 676471 790000 653196 1160010 1150000 2420000 700000 800000 966164 900010 820000
281250 287109 269531 275390 3 2449220 2569554 1438148 146506 650000 1200000 280000 639550 860698 2600000 650735 850000 595358 1230010 1240000 2150000 586667 880000 1069205 1240010 760000 2425782 2560263 1420021 136480 650000 1200000 280000 650122 854770 2580000 661765 840000 615361 1200010 1190000 2010000 670000 850000 991346 990010 760000
287109 292968 269531 275390 3 2449220 2567548 1446272 151559 650000 1200000 280000 637967 863484 2630000 643382 860000 593631 1250010 1250000 2150000 586667 880000 1071437 1240010 760000 2414064 2553678 1418819 136365 650000 1200000 280000 653844 854770 2540000 672794 820000 621896 1170010 1160000 2010000 696667 810000 970226 910010 760000
281250 287109 275390 281250 3 2437500 2562696 1436927 146382 650000 1200000 280000 643447 860698 2590000 650735 840000 602927 1230010 1230000 2010000 600000 840000 1062012 1200010 760000 2425782 2558071 1427779 141318 650000 1200000 280000 648742 857796 2590000 661765 850000 612439 1200010 1200000 2010000 660000 850000 1004588 1020010 760000
287109 292968 275390 281250 3 2437500 2560617 1445031 151429 650000 1200000 280000 641917 863484 2590000 650735 850000 601333 1230010 1240000 2010000 586667 840000 1078119 1240010 760000 2414064 2551410 1426558 141198 650000 1200000 280000 652517 857796 2540000 672794 820000 620762 1170010 1170000 2010000 696667 810000 975096 910010 760000
292968 298827 269531 275390 3 2449220 2565562 1454569 156719 650000 1200000 280000 636334 866161 2650000 643382 870000 591565 1250010 1250000 2010000 586667 880000 1073465 1240010 760000 2402346 2547160 1417608 136249 650000 1200000 280000 657528 854770 2510000 672794 810000 637514 1170010 1160000 2010000 696667 820000 970965 910010 760000
292968 298827 275390 281250 3 2437500 2558558 1453308 156583 650000 1200000 280000 640337 866161 2600000 643382 850000 599228 1250010 1250000 2010000 586667 840000 1080637 1240010 760000 2402346 2544814 1425328 141076 650000 1200000 280000 656255 857796 2520000 672794 810000 634524 1170010 1170000 2010000 696667 820000 975835 910010 760000
298827 304687 269531 275390 3 2449220 2563596 1463046 161992 650000 1200000 280000 634650 868735 2660000 643382 870000 590687 1250010 1250000 2010000 586667 880000 1075295 1240010 760000 2390626 2540709 1416386 136131 650000 1200000 280000 661174 854770 2490000 680147 800000 649603 1150010 1160000 2420000 700000 810000 971061 900010 820000
298827 304687 275390 281250 3 2437500 2556520 1461764 161850 650000 1200000 280000 638707 868735 2630000 643382 860000 597215 1250010 1250000 2010000 586667 850000 1082552 1240010 760000 2390626 2538284 1424087 140953 650000 1200000 280000 659956 857796 2500000 672794 800000 649613 1170010 1160000 2420000 700000 820000 975894 900010 820000
304687 316406 234375 246093 2 2507814 2507814 1487035 173640 0 0 0 676427 676427 2990000 586667 1000000 650454 1240010 1200000 2990000 586667 1000000 650454 1240010 1200000
304687 310546 246093 251952 3 2496096 2599352 1476820 167959 650000 1200000 280000 613330 855173 2790000 639706 930000 533539 1260010 1260000 2010000 586667 910000 1016184 1240010 1000000 2378908 2536302 1385933 117689 650000 1200000 280000 671737 861028 2460000 680147 780000 666380 1150010 1160000 2330000 700000 800000 983870 900010 760000
304687 310546 251952 257812 3 2484376 2589306 1475556 167816 650000 1200000 280000 618453 860174 2770000 643382 920000 544923 1250010 1260000 2010000 586667 910000 1029638 1240010 870000 2378908 2536286 1393023 122135 650000 1200000 280000 669890 858163 2460000 680147 780000 663406 1150010 1150000 2330000 700000 800000 979601 900010 760000
310546 316406 246093 251952 2 2496096 2496096 1485760 173491 0 0 0 682532 682532 2800000 586667 950000 686131 1240010 1040000 2800000 586667 950000 686131 1240010 1040000
310546 316406 251952 257812 3 2484376 2591800 1484474 173341 650000 1200000 280000 615117 855078 2780000 643382 920000 539538 1250010 1260000 2010000 586667 910000 1020446 1240010 890000 2367188 2526247 1391837 122031 650000 1200000 280000 674592 867595 2450000 672794 780000 676782 1170010 1160000 2190000 700000 800000 995282 900010 760000
316406 328125 234375 257812 2 2484376 2484376 1502911 184763 0 0 0 688412 688412 2640000 586667 960000 680622 1240010 970000 2640000 586667 960000 680622 1240010 970000
304687 310546 257812 263671 3 2472658 2579323 1474283 167671 650000 1200000 280000 623539 865173 2740000 643382 910000 561189 1250010 1260000 2010000 586667 920000 1043647 1240010 890000 2378908 2536292 1400253 126669 650000 1200000 280000 668001 855426 2460000 680147 780000 660424 1150010 1150000 2330000 700000 800000 975533 900010 760000
304687 310546 263671 269531 3 2460938 2569906 1472999 167525 650000 1200000 280000 628424 869230 2710000 643382 900000 576887 1250010 1250000 2010000 586667 870000 1064242 1240010 760000 2378908 2535835 1407630 131294 650000 1200000 280000 666237 853896 2470000 680147 780000 658052 1150010 1160000 2320000 700000 800000 973581 900010 760000
310546 316406 257812 263671 3 2472658 2582035 1483179 173189 650000 1200000 280000 620163 859430 2750000 643382 910000 555409 1250010 1250000 2010000 586667 920000 1032965 1240010 870000 2367188 2525867 1399050 126560 650000 1200000 280000 672856 865316 2450000 680147 780000 672007 1150010 1150000 2190000 700000 800000 991862 900010 760000
310546 316406 263671 269531 3 2460938 2571826 1481874 173037 650000 1200000 280000 625340 864708 2720000 643382 900000 571821 1250010 1250000 2010000 586667 870000 1055336 1240010 760000 2367188 2525991 1406408 131180 650000 1200000 280000 670929 862048 2450000 680147 780000 668723 1150010 1160000 2190000 700000 800000 987235 900010 760000
304687 310546 269531 275390 3 2449220 2561653 1471706 167378 650000 1200000 280000 632910 871211 2680000 643382 880000 589694 1250010 1250000 2010000 586667 880000 1076935 1240010 760000 2378908 2534331 1415155 136013 650000 1200000 280000 664779 854770 2470000 672794 790000 658753 1170010 1160000 2320000 700000 800000 975243 900010 760000
304687 310546 275390 281250 3 2437500 2554504 1470403 167230 650000 1200000 280000 637021 871211 2640000 643382 870000 596269 1250010 1250000 2010000 586667 880000 1084279 1240010 760000 2378908 2531826 1422837 140829 650000 1200000 280000 663616 857796 2490000 672794 790000 655227 1170010 1170000 2320000 700000 800000 980140 900010 760000
310546 316406 269531 275390 3 2449220 2562187 1480558 172883 650000 1200000 280000 630314 869059 2690000 643382 880000 586079 1250010 1250000 2010000 586667 880000 1071587 1240010 760000 2367188 2525656 1413914 135894 650000 1200000 280000 669116 859983 2450000 680147 780000 666046 1150010 1160000 2190000 700000 800000 984459 900010 760000
310546 316406 275390 281250 3 2437500 2552511 1479232 172728 650000 1200000 280000 635284 873596 2660000 643382 870000 595210 1250010 1250000 2010000 586667 890000 1085824 1240010 760000 2367188 2525440 1421576 140704 650000 1200000 280000 667235 857796 2450000 680147 780000 663224 1150010 1160000 2190000 700000 800000 981507 900010 760000
316406 322265 257812 263671 3 2472658 2584678 1492272 178830 650000 1200000 280000 616762 854076 2760000 643382 910000 549762 1250010 1250000 2010000 586667 910000 1022824 1240010 870000 2355470 2515653 1397836 126450 650000 1200000 280000 677615 874982 2420000 680147 760000 681139 1150010 1160000 2020000 700000 800000 1007241 900010 760000
316406 322265 263671 269531 3 2460938 2574232 1490943 178671 650000 1200000 280000 622050 859531 2730000 643382 900000 566270 1250010 1250000 2010000 586667 890000 1045402 1240010 760000 2355470 2515823 1405176 131065 650000 1200000 280000 675700 871178 2420000 676471 760000 680289 1160010 1150000 2020000 700000 800000 1001831 900010 760000
322265 328125 257812 263671 2 2472658 2472658 1501570 184598 0 0 0 694077 694077 2460000 606667 970000 708283 1180010 880000 2460000 606667 970000 708283 1180010 880000
322265 328125 263671 269531 3 2460938 2576973 1500219 184432 650000 1200000 280000 618607 854004 2740000 643382 900000 560409 1250010 1250000 2310000 586667 920000 1030911 1240010 760000 2343750 2505479 1403934 130949 650000 1200000 280000 680502 880961 2390000 676471 750000 695804 1160010 1160000 2010000 700000 800000 1017313 900010 760000
316406 322265 269531 275390 3 2449220 2564253 1489605 178510 650000 1200000 280000 627168 864258 2690000 643382 890000 580905 1250010 1250000 2010000 586667 870000 1062218 1240010 760000 2355470 2515631 1412663 135773 650000 1200000 280000 673869 868387 2420000 683824 760000 675632 1140010 1150000 2020000 700000 800000 998072 900010 760000
316406 322265 275390 281250 3 2437500 2554038 1488256 178349 650000 1200000 280000 632347 869531 2670000 643382 870000 590512 1250010 1250000 2010000 586667 890000 1077649 1240010 760000 2355470 2515752 1420305 140579 650000 1200000 280000 671908 865088 2420000 683824 760000 672262 1140010 1140000 2020000 700000 800000 993559 900010 760000
322265 328125 269531 275390 3 2449220 2566353 1498857 184265 650000 1200000 280000 623968 859629 2700000 643382 890000 575722 1250010 1250000 2010000 586667 870000 1053629 1240010 760000 2343750 2505715 1411401 135652 650000 1200000 280000 678560 876792 2390000 676471 750000 693568 1160010 1150000 2010000 700000 800000 1011486 900010 760000
322265 328125 275390 281250 3 2437500 2556199 1497485 184096 650000 1200000 280000 629161 864540 2670000 643382 880000 585198 1250010 1250000 2010000 586667 880000 1068038 1240010 760000 2343750 2505591 1419024 140452 650000 1200000 280000 676708 873629 2390000 683824 750000 687089 1140010 1150000 2010000 700000 800000 1007178 900010 760000
328125 375000 187500 234375 2 2531250 2531250 1591900 237022 0 0 0 592398 592398 2990000 586667 1000000 411728 1240010 1240000 2990000 586667 1000000 411728 1240010 1240000
328125 351562 234375 257812 2 2484376 2484376 1542395 209225 0 0 0 663825 663825 2990000 586667 1000000 607086 1240010 1130000 2990000 586667 1000000 607086 1240010 1130000
328125 351562 257812 269531 2 2460938 2460938 1539502 208833 0 0 0 699540 699540 2440000 600000 970000 671120 1200010 870000 2440000 600000 970000 671120 1200010 870000
328125 333984 269531 275390 3 2449220 2569192 1508318 190149 650000 1200000 280000 620477 853933 2710000 643382 890000 569839 1250010 1250000 2010000 586667 870000 1042820 1240010 760000 2332032 2495244 1410130 135530 650000 1200000 280000 683403 886685 2370000 672794 740000 711061 1170010 1160000 2010000 703333 800000 1024777 890010 760000
333984 339843 269531 275390 2 2449220 2449220 1517997 196169 0 0 0 704811 704811 2450000 676667 930000 708768 970010 880000 2450000 676667 930000 708768 970010 880000
328125 333984 275390 281250 3 2437500 2558846 1506922 189973 650000 1200000 280000 625768 858934 2670000 643382 880000 579435 1250010 1250000 2010000 586667 880000 1057458 1240010 760000 2332032 2495112 1417732 140324 650000 1200000 280000 681583 883108 2370000 672794 740000 709273 1170010 1160000 2010000 700000 800000 1022201 900010 760000
333984 339843 275390 281250 3 2437500 2561329 1516575 195985 650000 1200000 280000 622381 853866 2680000 643382 880000 573865 1250010 1250000 2010000 586667 870000 1047634 1240010 760000 2320314 2484944 1416429 140195 650000 1200000 280000 686329 892171 2400000 665441 750000 721016 1190010 1180000 2490000 703333 800000 1033972 890010 760000
339843 351562 269531 281250 2 2437500 2437500 1536565 208434 0 0 0 709903 709903 2480000 703333 930000 692768 890010 870000 2480000 703333 930000 692768 890010 870000
351562 375000 234375 281250 2 2437500 2437500 1579504 235176 0 0 0 686239 686239 2430000 643333 950000 647923 1070010 860000 2430000 643333 950000 647923 1070010 860000
281250 287109 281250 287109 3 2425782 2555898 1435697 146256 650000 1200000 280000 647311 860698 2600000 658088 850000 610659 1210010 1220000 2010000 650000 850000 1017676 1050010 760000 2425782 2555898 1435697 146256 650000 1200000 280000 647311 860698 2600000 658088 850000 610659 1210010 1220000 2010000 650000 850000 1017676 1050010 760000
287109 292968 281250 287109 3 2425782 2553744 1443781 151298 650000 1200000 280000 645834 863484 2610000 650735 850000 610393 1230010 1220000 2010000 633333 850000 1036562 1100010 760000 2414064 2549161 1434456 146130 650000 1200000 280000 651140 860698 2550000 665441 820000 621658 1190010 1180000 2010000 693333 810000 981925 920010 760000
287109 292968 287109 292968 3 2414064 2546931 1442521 151166 650000 1200000 280000 649717 863484 2570000 661765 830000 619957 1200010 1190000 2010000 683333 840000 994295 950010 760000 2414064 2546931 1442521 151166 650000 1200000 280000 649717 863484 2570000 661765 830000 619957 1200010 1190000 2010000 683333 840000 994295 950010 760000
292968 298827 281250 287109 3 2425782 2551611 1452037 156446 650000 1200000 280000 644308 866161 2600000 650735 850000 606742 1230010 1230000 2010000 623333 850000 1049026 1130010 760000 2402346 2542487 1433206 146002 650000 1200000 280000 654932 860698 2530000 665441 820000 635581 1190010 1180000 2010000 703333 820000 974353 890010 760000
292968 298827 287109 292968 3 2414064 2544722 1450756 156308 650000 1200000 280000 648245 866161 2580000 658088 840000 618166 1210010 1200000 2010000 670000 850000 1009783 990010 760000 2402346 2540180 1441250 151033 650000 1200000 280000 653565 863484 2540000 661765 820000 634492 1200010 1190000 2010000 703333 820000 978585 890010 760000
298827 304687 281250 287109 3 2425782 2549498 1460472 161707 650000 1200000 280000 642732 868735 2610000 643382 850000 606635 1250010 1250000 2010000 610000 850000 1064541 1170010 760000 2390626 2535879 1431946 145874 650000 1200000 280000 658688 860698 2510000 672794 810000 647918 1170010 1170000 2420000 700000 820000 980547 900010 820000
298827 304687 287109 292968 3 2414064 2542533 1459170 161562 650000 1200000 280000 646725 868735 2590000 650735 850000 618851 1230010 1220000 2010000 660000 850000 1021758 1020010 760000 2390626 2533492 1439970 150898 650000 1200000 280000 657376 863484 2520000 665441 810000 647623 1190010 1180000 2420000 700000 820000 985032 900010 820000
292968 298827 292968 298827 3 2402346 2537893 1449465 156169 650000 1200000 280000 652149 866161 2540000 661765 820000 631655 1200010 1200000 2010000 700000 820000 986184 900010 760000 2402346 2537893 1449465 156169 650000 1200000 280000 652149 866161 2540000 661765 820000 631655 1200010 1200000 2010000 700000 820000 986184 900010 760000
298827 304687 292968 298827 3 2402346 2535627 1457857 161417 650000 1200000 280000 650685 868735 2540000 658088 820000 630452 1210010 1210000 2010000 706667 820000 984890 880010 760000 2390626 2531126 1448163 156029 650000 1200000 280000 656016 866161 2530000 661765 820000 646506 1200010 1190000 2420000 700000 820000 989359 900010 820000
298827 304687 298827 304687 3 2390626 2528780 1456534 161271 650000 1200000 280000 654610 868735 2550000 658088 820000 645299 1210010 1200000 2410000 706667 820000 987876 880010 820000 2390626 2528780 1456534 161271 650000 1200000 280000 654610 868735 2550000 658088 820000 645299 1210010 1200000 2410000 706667 820000 987876 880010 820000
304687 310546 281250 287109 3 2425782 2547408 1469089 167080 650000 1200000 280000 641101 871211 2610000 643382 850000 602360 1250010 1250000 2010000 600000 840000 1076943 1200010 760000 2378908 2529340 1430676 145745 650000 1200000 280000 662404 860698 2500000 672794 800000 655208 1170010 1180000 2320000 700000 800000 984858 900010 760000
304687 310546 287109 292968 3 2414064 2540367 1467765 166930 650000 1200000 280000 645150 871211 2600000 650735 850000 614292 1230010 1230000 2010000 650000 850000 1033922 1050010 760000 2378908 2526873 1438679 150763 650000 1200000 280000 661149 863484 2500000 665441 800000 656170 1190010 1180000 2320000 706667 790000 983820 880010 760000
310546 316406 281250 287109 3 2425782 2545340 1477896 172572 650000 1200000 280000 639420 873596 2610000 643382 850000 601353 1250010 1250000 2010000 586667 840000 1092117 1240010 760000 2367188 2522872 1429395 145614 650000 1200000 280000 666080 860698 2470000 672794 780000 663557 1170010 1160000 2190000 700000 800000 986196 900010 760000
310546 316406 287109 292968 3 2414064 2538223 1476549 172415 650000 1200000 280000 643525 873596 2600000 643382 850000 614772 1250010 1250000 2010000 633333 850000 1051799 1100010 760000 2367188 2520322 1437377 150627 650000 1200000 280000 664882 863484 2470000 672794 790000 661192 1170010 1170000 2190000 700000 800000 990716 900010 760000
304687 310546 292968 298827 3 2402346 2533383 1466430 166778 650000 1200000 280000 649166 871211 2560000 650735 830000 631809 1230010 1220000 2010000 696667 820000 996406 910010 760000 2378908 2524426 1446852 155888 650000 1200000 280000 659846 866161 2520000 665441 810000 653518 1190010 1190000 2320000 700000 800000 993136 900010 760000
304687 310546 298827 304687 3 2390626 2526457 1465085 166625 650000 1200000 280000 653148 871211 2550000 658088 830000 643095 1210010 1220000 2010000 706667 820000 991673 880010 820000 2378908 2521999 1455201 161123 650000 1200000 280000 658497 868735 2520000 661765 810000 652398 1200010 1190000 2320000 706667 830000 991758 880010 760000
310546 316406 292968 298827 3 2402346 2531161 1475192 172257 650000 1200000 280000 647598 873596 2570000 650735 840000 627692 1230010 1230000 2010000 683333 840000 1011038 950010 760000 2367188 2517792 1445529 155745 650000 1200000 280000 663638 866161 2490000 665441 800000 662855 1190010 1180000 2200000 706667 800000 989050 880010 760000
310546 316406 298827 304687 3 2390626 2524156 1473824 172097 650000 1200000 280000 651639 873596 2570000 650735 830000 642599 1230010 1220000 2010000 706667 820000 995334 880010 820000 2367188 2515283 1453856 160974 650000 1200000 280000 662348 868735 2500000 665441 800000 658820 1190010 1190000 2200000 706667 790000 992911 880010 760000
316406 322265 281250 287109 3 2425782 2544193 1486897 178186 650000 1200000 280000 637388 874258 2630000 643382 860000 599330 1250010 1250000 2010000 586667 840000 1091314 1240010 760000 2355470 2515609 1428104 145483 650000 1200000 280000 669995 862535 2420000 683824 770000 670151 1140010 1140000 2020000 700000 800000 990034 900010 760000
316406 322265 287109 292968 3 2414064 2536103 1485527 178022 650000 1200000 280000 641841 875895 2610000 643382 850000 611245 1250010 1250000 2010000 623333 850000 1063442 1130010 760000 2355470 2513845 1436066 150489 650000 1200000 280000 668573 863484 2430000 683824 770000 668168 1140010 1140000 2030000 700000 800000 991539 900010 760000
322265 328125 281250 287109 3 2425782 2546162 1496102 183926 650000 1200000 280000 634299 869361 2630000 643382 860000 594144 1250010 1250000 2010000 586667 850000 1081899 1240010 760000 2343750 2505443 1426802 145350 650000 1200000 280000 674827 870698 2390000 683824 750000 683726 1140010 1150000 2010000 700000 800000 1003225 900010 760000
322265 328125 287109 292968 3 2414064 2536095 1494708 183755 650000 1200000 280000 639429 874361 2600000 643382 850000 608133 1250010 1250000 2010000 610000 850000 1072397 1170010 760000 2343750 2505418 1434743 150351 650000 1200000 280000 672875 867684 2400000 683824 750000 680238 1140010 1140000 2010000 706667 790000 993445 880010 760000
316406 322265 292968 298827 3 2402346 2528964 1484147 177856 650000 1200000 280000 645972 875895 2590000 643382 840000 627601 1250010 1250000 2010000 670000 860000 1025498 990010 760000 2355470 2511231 1444196 155602 650000 1200000 280000 667388 866161 2440000 676471 770000 669774 1160010 1150000 2030000 706667 800000 990105 880010 760000
316406 322265 298827 304687 3 2390626 2521879 1482755 177689 650000 1200000 280000 650072 875895 2570000 650735 840000 639991 1230010 1240000 2010000 706667 820000 998946 880010 820000 2355470 2508637 1452501 160824 650000 1200000 280000 666157 868735 2450000 680147 780000 666789 1150010 1150000 2030000 706667 800000 993966 880010 760000
322265 328125 292968 298827 3 2402346 2526791 1493304 183582 650000 1200000 280000 644294 878111 2600000 643382 850000 624471 1250010 1250000 2010000 663333 860000 1033921 1010010 760000 2343750 2504743 1442851 155457 650000 1200000 280000 671096 866161 2390000 683824 750000 677686 1140010 1140000 2010000 706667 790000 991160 880010 760000
322265 328125 298827 304687 3 2390626 2519626 1491888 183408 650000 1200000 280000 648453 878111 2580000 643382 840000 639477 1250010 1250000 2010000 706667 820000 1002619 880010 810000 2343750 2502063 1451134 160673 650000 1200000 280000 669926 868735 2410000 683824 760000 677835 1140010 1150000 2010000 706667 790000 995021 880010 760000
304687 310546 304687 310546 3 2378908 2519594 1463729 166471 650000 1200000 280000 657094 871211 2540000 658088 820000 651187 1210010 1210000 2320000 706667 830000 995505 880010 760000 2378908 2519594 1463729 166471 650000 1200000 280000 657094 871211 2540000 658088 820000 651187 1210010 1210000 2320000 706667 830000 995505 880010 760000
310546 316406 304687 310546 3 2378908 2517212 1472445 171936 650000 1200000 280000 655644 873596 2550000 650735 830000 652945 1230010 1220000 2320000 706667 830000 999115 880010 760000 2367188 2512795 1462362 166315 650000 1200000 280000 661004 871211 2510000 661765 810000 658256 1200010 1190000 2200000 706667 790000 996626 880010 760000
310546 316406 310546 316406 3 2367188 2510330 1471055 171774 650000 1200000 280000 659613 873596 2520000 661765 810000 656703 1200010 1200000 2200000 706667 790000 1000204 880010 760000 2367188 2510330 1471055 171774 650000 1200000 280000 659613 873596 2520000 661765 810000 656703 1200010 1200000 2200000 706667 790000 1000204 880010 760000
316406 322265 304687 310546 3 2378908 2514853 1481352 177521 650000 1200000 280000 654137 875895 2560000 650735 830000 648466 1230010 1230000 2320000 706667 830000 1002634 880010 760000 2355470 2506065 1460984 166158 650000 1200000 280000 664874 871211 2460000 672794 780000 665335 1170010 1160000 2040000 706667 800000 997681 880010 760000
316406 322265 310546 316406 3 2367188 2507888 1479938 177352 650000 1200000 280000 658167 875895 2530000 658088 820000 655561 1210010 1210000 2200000 706667 800000 1003651 880010 760000 2355470 2503515 1469654 171610 650000 1200000 280000 663544 873596 2470000 672794 790000 663964 1170010 1170000 2040000 706667 800000 1001259 880010 760000
322265 328125 304687 310546 3 2378908 2512520 1490460 183232 650000 1200000 280000 652578 878111 2570000 650735 830000 646183 1230010 1240000 2320000 706667 830000 1006220 880010 760000 2343750 2499404 1459595 166000 650000 1200000 280000 668704 871211 2420000 676471 760000 679576 1160010 1150000 2010000 706667 790000 998736 880010 760000
322265 328125 310546 316406 3 2367188 2505471 1489022 183056 650000 1200000 280000 656669 878111 2540000 650735 820000 657110 1230010 1220000 2200000 690000 830000 1023146 930010 760000 2343750 2496767 1468241 171445 650000 1200000 280000 667436 873596 2420000 672794 770000 679022 1170010 1160000 2010000 706667 810000 1002314 880010 760000
316406 322265 316406 322265 3 2355470 2500988 1478513 177181 650000 1200000 280000 662159 875895 2490000 665441 790000 664019 1190010 1180000 2040000 706667 800000 1004706 880010 760000 2355470 2500988 1478513 177181 650000 1200000 280000 662159 875895 2490000 665441 790000 664019 1190010 1180000 2040000 706667 800000 1004706 880010 760000
322265 328125 316406 322265 3 2355470 2498486 1487572 182877 650000 1200000 280000 660724 878111 2500000 665441 800000 660694 1190010 1190000 2040000 706667 800000 1008355 880010 760000 2343750 2494154 1477076 177009 650000 1200000 280000 666113 875895 2440000 669118 770000 678370 1180010 1170000 2010000 706667 810000 1005761 880010 760000
322265 328125 322265 328125 3 2343750 2491564 1486110 182698 650000 1200000 280000 664742 878111 2450000 665441 780000 677613 1190010 1180000 2010000 706667 800000 1009347 880010 760000 2343750 2491564 1486110 182698 650000 1200000 280000 664742 878111 2450000 665441 780000 677613 1190010 1180000 2010000 706667 800000 1009347 880010 760000
328125 333984 281250 287109 3 2425782 2548068 1505514 189796 650000 1200000 280000 631181 864811 2640000 643382 860000 589048 1250010 1250000 2010000 586667 880000 1072959 1240010 760000 2332032 2495485 1425490 145216 650000 1200000 280000 679565 878657 2370000 680147 740000 702571 1150010 1150000 2010000 700000 800000 1015968 900010 760000
328125 333984 287109 292968 3 2414064 2537857 1504096 189617 650000 1200000 280000 636393 869811 2590000 643382 840000 603015 1250010 1250000 2010000 596667 850000 1076833 1210010 760000 2332032 2495405 1433410 150211 650000 1200000 280000 677662 875384 2370000 680147 740000 699093 1150010 1160000 2010000 706667 790000 1006050 880010 760000
333984 339843 281250 287109 3 2425782 2550359 1515142 195800 650000 1200000 280000 627893 859814 2640000 643382 870000 583597 1250010 1250000 2010000 586667 890000 1063301 1240010 760000 2320314 2485305 1424167 145082 650000 1200000 280000 684346 887331 2390000 669118 750000 714675 1180010 1170000 2480000 703333 800000 1026712 890010 760000
333984 339843 287109 292968 3 2414064 2539856 1513698 195613 650000 1200000 280000 633236 865072 2580000 643382 840000 597687 1250010 1250000 2010000 586667 840000 1077915 1240010 760000 2320314 2485310 1432065 150070 650000 1200000 280000 682447 883484 2380000 672794 740000 710671 1170010 1170000 2480000 703333 790000 1020942 890010 760000
328125 333984 292968 298827 3 2402346 2527618 1502666 189436 650000 1200000 280000 641596 874986 2610000 643382 850000 620242 1250010 1250000 2010000 646667 860000 1042803 1060010 760000 2332032 2495447 1441496 155311 650000 1200000 280000 675685 872043 2370000 676471 740000 697935 1160010 1150000 2010000 706667 790000 1001038 880010 760000
333984 339843 292968 298827 3 2402346 2529471 1512243 195425 650000 1200000 280000 638522 870245 2590000 643382 850000 614892 1250010 1250000 2010000 633333 850000 1046606 1100010 760000 2320314 2485295 1440130 155164 650000 1200000 280000 680522 879886 2370000 672794 740000 709817 1170010 1160000 2480000 703333 790000 1015555 890010 760000
328125 333984 298827 304687 3 2390626 2517647 1501225 189255 650000 1200000 280000 646694 879811 2590000 643382 840000 636179 1250010 1250000 2010000 700000 820000 1010414 900010 810000 2332032 2495324 1449757 160520 650000 1200000 280000 673728 869215 2370000 676471 740000 695021 1160010 1150000 2010000 706667 790000 996797 880010 760000
333984 339843 298827 304687 3 2390626 2519057 1510776 195236 650000 1200000 280000 643799 875590 2590000 643382 850000 631318 1250010 1250000 2330000 683333 840000 1016866 950010 810000 2320314 2485403 1448369 160367 650000 1200000 280000 678525 876235 2360000 680147 740000 704339 1150010 1160000 2470000 703333 790000 1010546 890010 760000
339843 345702 281250 287109 3 2425782 2553388 1524994 201944 650000 1200000 280000 624317 853800 2650000 643382 870000 577464 1250010 1250000 2010000 586667 880000 1052066 1240010 760000 2308596 2474578 1422833 144946 650000 1200000 280000 689273 897432 2410000 669118 760000 725659 1180010 1180000 2450000 703333 800000 1044072 890010 760000
339843 345702 287109 292968 3 2414064 2542240 1523524 201749 650000 1200000 280000 629905 859902 2580000 643382 840000 591989 1250010 1250000 2010000 586667 840000 1068005 1240010 760000 2308596 2474998 1430710 149928 650000 1200000 280000 687273 892284 2390000 669118 750000 723982 1180010 1170000 2450000 703333 790000 1036439 890010 760000
345702 351562 281250 287109 2 2425782 2425782 1535079 208233 0 0 0 714820 714820 2450000 633333 940000 750228 1100010 870000 2450000 633333 940000 750228 1100010 870000
345702 351562 287109 292968 3 2414064 2544865 1533582 208030 650000 1200000 280000 626447 854570 2590000 643382 850000 586093 1250010 1250000 2010000 586667 850000 1057802 1240010 760000 2296876 2464616 1429343 149785 650000 1200000 280000 692091 901484 2380000 672794 750000 734960 1170010 1160000 2360000 703333 790000 1054213 890010 760000
339843 345702 292968 298827 3 2402346 2531561 1522042 201553 650000 1200000 280000 635323 865325 2580000 643382 840000 609335 1250010 1250000 2010000 620000 850000 1050149 1140010 760000 2308596 2475065 1438753 155015 650000 1200000 280000 685355 888121 2390000 672794 750000 717769 1170010 1170000 2450000 703333 790000 1030287 890010 760000
339843 345702 298827 304687 3 2390626 2520654 1520549 201355 650000 1200000 280000 640797 871258 2600000 643382 850000 626294 1250010 1250000 2010000 670000 860000 1019389 990010 860000 2308596 2475447 1446969 160212 650000 1200000 280000 683305 883542 2370000 672794 740000 715306 1170010 1160000 2440000 703333 790000 1023911 890010 760000
345702 351562 292968 298827 3 2402346 2533591 1532073 207825 650000 1200000 280000 632095 860736 2570000 643382 840000 603896 1250010 1250000 2010000 606667 850000 1054194 1180010 760000 2296876 2465047 1437364 154866 650000 1200000 280000 690091 896161 2380000 680147 740000 727652 1150010 1160000 2360000 703333 790000 1046273 890010 760000
345702 351562 298827 304687 3 2390626 2522784 1530552 207619 650000 1200000 280000 637575 866237 2600000 643382 850000 620756 1250010 1250000 2010000 656667 860000 1022349 1030010 860000 2296876 2465126 1445557 160055 650000 1200000 280000 688172 891812 2370000 676471 740000 726888 1160010 1150000 2360000 703333 790000 1040112 890010 760000
328125 333984 304687 310546 3 2378908 2510212 1499773 189072 650000 1200000 280000 650960 880249 2580000 643382 840000 645312 1250010 1250000 2310000 706667 820000 1009693 880010 760000 2332032 2492818 1458194 165841 650000 1200000 280000 672491 871211 2380000 680147 740000 691757 1150010 1160000 2010000 706667 790000 999790 880010 760000
333984 339843 304687 310546 3 2378908 2508670 1509298 195045 650000 1200000 280000 649048 881021 2590000 643382 840000 641554 1250010 1250000 2010000 706667 820000 1011123 880010 760000 2320314 2485588 1456783 165681 650000 1200000 280000 676463 872626 2360000 680147 740000 700490 1150010 1150000 2470000 706667 790000 1002968 880010 760000
328125 333984 310546 316406 3 2367188 2503080 1498309 188887 650000 1200000 280000 655113 880249 2550000 650735 820000 652572 1230010 1230000 2200000 680000 830000 1036166 960010 760000 2332032 2490093 1466817 171279 650000 1200000 280000 671286 873596 2400000 672794 750000 691342 1170010 1160000 2010000 703333 790000 1006677 890010 760000
333984 339843 310546 316406 3 2367188 2500716 1507808 194852 650000 1200000 280000 653500 882314 2560000 650735 830000 650421 1230010 1240000 2200000 666667 830000 1052264 1000010 760000 2320314 2483493 1465382 171111 650000 1200000 280000 675092 873596 2370000 672794 740000 701392 1170010 1160000 2010000 703333 790000 1007561 890010 760000
339843 345702 304687 310546 3 2378908 2510119 1519044 201156 650000 1200000 280000 646131 876681 2590000 643382 840000 636595 1250010 1250000 2010000 706667 820000 1004892 880010 760000 2308596 2475571 1455360 165519 650000 1200000 280000 681298 879702 2360000 672794 740000 712876 1170010 1160000 2440000 706667 790000 1015662 880010 760000
339843 345702 310546 316406 3 2367188 2499609 1517527 200955 650000 1200000 280000 651437 882190 2570000 643382 830000 649223 1250010 1250000 2200000 653333 830000 1065086 1040010 760000 2308596 2475773 1463934 170942 650000 1200000 280000 679233 875911 2350000 680147 730000 706842 1150010 1160000 2430000 706667 790000 1010074 880010 760000
345702 351562 304687 310546 3 2378908 2511754 1529019 207411 650000 1200000 280000 643106 872237 2580000 643382 840000 631474 1250010 1250000 2010000 706667 820000 998302 880010 760000 2296876 2465520 1453924 165355 650000 1200000 280000 686114 887060 2360000 683824 740000 719822 1140010 1150000 2360000 703333 790000 1033510 890010 760000
345702 351562 310546 316406 3 2367188 2501094 1527475 207201 650000 1200000 280000 648499 877737 2570000 643382 840000 644589 1250010 1240000 2010000 640000 830000 1071365 1080010 760000 2296876 2465659 1462475 170772 650000 1200000 280000 684107 883041 2350000 683824 730000 715810 1140010 1140000 2350000 706667 790000 1024605 880010 760000
328125 333984 316406 322265 3 2355470 2496010 1496833 188701 650000 1200000 280000 659230 880249 2500000 661765 800000 658896 1200010 1200000 2050000 710000 800000 1009286 870010 760000 2332032 2487390 1475628 176835 650000 1200000 280000 670026 875895 2410000 669118 760000 691479 1180010 1170000 2010000 703333 780000 1010627 890010 760000
333984 339843 316406 322265 3 2355470 2493560 1506306 194658 650000 1200000 280000 657681 882314 2520000 661765 810000 657980 1200010 1200000 2050000 710000 800000 1012383 870010 760000 2320314 2480700 1474168 176660 650000 1200000 280000 673897 875895 2380000 672794 750000 698016 1170010 1170000 2010000 703333 780000 1011511 890010 760000
328125 333984 322265 328125 3 2343750 2489001 1495346 188514 650000 1200000 280000 663312 880249 2460000 665441 780000 674034 1190010 1190000 2010000 710000 800000 1010429 870010 760000 2332032 2484712 1484637 182517 650000 1200000 280000 668719 878111 2420000 672794 760000 689833 1170010 1180000 2010000 710000 780000 1008364 870010 760000
333984 339843 322265 328125 3 2343750 2486464 1504792 194462 650000 1200000 280000 661828 882314 2470000 661765 780000 672936 1200010 1200000 2010000 710000 800000 1013526 870010 760000 2320314 2477931 1483152 182334 650000 1200000 280000 672655 878111 2390000 672794 750000 697636 1170010 1170000 2010000 703333 780000 1015348 890010 760000
339843 345702 316406 322265 3 2355470 2491138 1515998 200752 650000 1200000 280000 656074 884308 2520000 658088 810000 656859 1210010 1220000 2050000 700000 800000 1024550 900010 760000 2308596 2474086 1472696 176484 650000 1200000 280000 677724 875895 2360000 676471 730000 707394 1160010 1150000 2430000 706667 780000 1010150 880010 760000
339843 345702 322265 328125 3 2343750 2483955 1514457 200548 650000 1200000 280000 660285 884308 2480000 658088 790000 671728 1210010 1210000 2010000 710000 800000 1016518 870010 760000 2308596 2471224 1481654 182150 650000 1200000 280000 676548 878111 2360000 672794 730000 707623 1170010 1160000 2420000 706667 780000 1013648 880010 760000
345702 351562 316406 322265 3 2355470 2490462 1525918 206990 650000 1200000 280000 653862 883320 2530000 650735 820000 656568 1230010 1220000 2060000 690000 830000 1032629 930010 760000 2296876 2465876 1471212 176306 650000 1200000 280000 682033 879076 2340000 683824 730000 711755 1140010 1140000 2350000 706667 780000 1018707 880010 760000
345702 351562 322265 328125 3 2343750 2481474 1524348 206777 650000 1200000 280000 658685 886237 2490000 650735 800000 673429 1230010 1220000 2010000 710000 800000 1019597 870010 760000 2296876 2464593 1480144 181964 650000 1200000 280000 680397 878111 2340000 683824 730000 709513 1140010 1140000 2350000 706667 780000 1017317 880010 760000
351562 363281 281250 292968 2 2414064 2414064 1554421 221043 0 0 0 719571 719571 2440000 656667 930000 734295 1030010 870000 2440000 656667 930000 734295 1030010 870000
351562 357421 292968 298827 3 2402346 2536758 1542340 214245 650000 1200000 280000 628448 854495 2550000 643382 830000 597293 1250010 1250000 2010000 590000 840000 1058520 1230010 760000 2285158 2454110 1435964 154715 650000 1200000 280000 695086 906357 2370000 672794 740000 744097 1170010 1170000 2240000 703333 790000 1063795 890010 760000
351562 357421 298827 304687 3 2390626 2525304 1540791 214030 650000 1200000 280000 634174 860807 2590000 643382 850000 614868 1250010 1250000 2010000 643333 850000 1024668 1070010 860000 2285158 2454596 1444134 159898 650000 1200000 280000 693073 900754 2360000 676471 730000 739735 1160010 1160000 2240000 703333 790000 1055685 890010 760000
357421 363281 292968 298827 2 2402346 2402346 1552855 220820 0 0 0 724168 724168 2440000 703333 900000 741854 890010 870000 2440000 703333 900000 741854 890010 870000
357421 363281 298827 304687 3 2390626 2528066 1551276 220596 650000 1200000 280000 630646 855229 2570000 643382 840000 609095 1250010 1250000 2010000 626667 850000 1029814 1120010 850000 2273438 2444002 1442698 159739 650000 1200000 280000 697962 910081 2380000 669118 740000 761274 1180010 1180000 2090000 703333 790000 1070541 890010 760000
363281 375000 281250 304687 2 2390626 2390626 1573020 234211 0 0 0 728617 728617 2420000 713333 910000 729827 860010 850000 2420000 713333 910000 729827 860010 850000
351562 357421 304687 310546 3 2378908 2513925 1539229 213813 650000 1200000 280000 639857 867118 2580000 643382 840000 626008 1250010 1250000 2010000 693333 820000 1001057 920010 760000 2285158 2455112 1452478 165191 650000 1200000 280000 691014 895362 2350000 683824 730000 733576 1140010 1140000 2250000 703333 790000 1048194 890010 760000
351562 357421 310546 316406 3 2367188 2502767 1537656 213594 650000 1200000 280000 645448 873184 2580000 643382 840000 639731 1250010 1240000 2010000 643333 820000 1061700 1070010 760000 2285158 2455516 1461004 170600 650000 1200000 280000 688959 890448 2340000 687500 730000 728816 1130010 1130000 2250000 703333 790000 1041132 890010 760000
357421 363281 304687 310546 3 2378908 2516039 1549686 220369 650000 1200000 280000 636576 862326 2580000 643382 840000 620687 1250010 1250000 2050000 676667 850000 1007180 970010 760000 2273438 2444920 1451019 165025 650000 1200000 280000 695813 903476 2360000 672794 740000 755263 1170010 1160000 2090000 703333 790000 1061227 890010 760000
357421 363281 310546 316406 3 2367188 2504582 1548083 220142 650000 1200000 280000 642304 868616 2570000 643382 840000 634636 1250010 1240000 2010000 643333 820000 1055146 1070010 760000 2273438 2445396 1459520 170427 650000 1200000 280000 693774 898041 2350000 680147 730000 748971 1150010 1160000 2090000 706667 790000 1050165 880010 760000
351562 357421 316406 322265 3 2355470 2491689 1536070 213374 650000 1200000 280000 650994 879249 2540000 650735 820000 651863 1230010 1220000 2060000 676667 840000 1039191 970010 760000 2285158 2455953 1469716 176127 650000 1200000 280000 686855 885713 2340000 687500 720000 723919 1130010 1130000 2250000 706667 780000 1030618 880010 760000
351562 357421 322265 328125 3 2343750 2480982 1534472 213152 650000 1200000 280000 656400 884823 2500000 650735 800000 668763 1230010 1220000 2010000 710000 800000 1017910 870010 760000 2285158 2456136 1478623 181777 650000 1200000 280000 684796 881682 2330000 687500 740000 720729 1130010 1120000 2250000 706667 780000 1024573 880010 760000
357421 363281 316406 322265 3 2355470 2493350 1546467 219912 650000 1200000 280000 647939 874665 2540000 650735 820000 646946 1230010 1220000 2010000 663333 830000 1044990 1010010 760000 2273438 2445762 1468207 175946 650000 1200000 280000 691730 893077 2340000 676471 720000 747229 1160010 1150000 2090000 706667 780000 1042719 880010 760000
357421 363281 322265 328125 3 2343750 2482194 1544839 219680 650000 1200000 280000 653529 880713 2500000 650735 800000 665148 1230010 1220000 2010000 710000 800000 1012005 870010 760000 2273438 2446161 1477088 181589 650000 1200000 280000 689644 888289 2330000 683824 710000 739628 1140010 1140000 2090000 706667 780000 1035538 880010 760000
363281 366210 304687 310546 3 2378908 2517336 1555007 223706 650000 1200000 280000 629716 859627 2590000 643382 840000 617943 1250010 1250000 2350000 676667 860000 999911 970010 780000 2267580 2439660 1450285 164942 650000 1200000 280000 698251 907957 2380000 672794 740000 760654 1170010 1170000 2010000 703333 790000 1068379 890010 760000
366210 369140 304687 307616 2 2384768 2384768 1561206 227202 0 0 0 730787 730787 2430000 710000 910000 760194 870010 870000 2430000 710000 910000 760194 870010 870000
366210 369140 307616 310546 3 2378908 2518794 1560394 227084 650000 1200000 280000 627971 856733 2590000 643382 840000 615138 1250010 1250000 2010000 670000 860000 998626 990010 850000 2261720 2434291 1449548 164858 650000 1200000 280000 694044 912721 2390000 669118 750000 767551 1180010 1180000 2010000 703333 790000 1075956 890010 760000
363281 369140 310546 316406 3 2367188 2507133 1558760 226846 650000 1200000 280000 638869 863083 2560000 650735 830000 626482 1230010 1240000 2010000 643333 820000 1047151 1070010 760000 2261720 2434739 1458025 170252 650000 1200000 280000 698723 906930 2390000 672794 750000 762593 1170010 1170000 2010000 706667 790000 1064553 880010 760000
369140 375000 304687 310546 2 2378908 2378908 1571367 233965 0 0 0 732924 732924 2430000 710000 920000 756217 870010 850000 2430000 710000 920000 756217 870010 850000
369140 372070 310546 313476 3 2373048 2514372 1565024 230382 650000 1198927 280000 629131 857074 2580000 643382 840000 618235 1250010 1250000 2010000 676667 840000 1001689 970010 760000 2255860 2429168 1453017 167454 650000 1198927 280000 695557 914471 2390000 669118 750000 771493 1180010 1180000 2010000 706667 790000 1076393 880010 760000
369140 372070 313476 316406 3 2367188 2508450 1564198 230261 650000 1198927 280000 632063 860342 2550000 650735 820000 623453 1230010 1240000 2010000 643333 820000 1043108 1070010 760000 2255860 2429436 1457272 170164 650000 1198927 280000 694623 911421 2380000 669118 750000 770265 1180010 1170000 2010000 706667 790000 1071817 880010 760000
372070 375000 310546 313476 2 2373048 2373048 1570536 233841 0 0 0 735028 735028 2430000 710000 870000 768449 870010 850000 2430000 710000 870000 768449 870010 850000
372070 375000 313476 316406 3 2367188 2509929 1569702 233717 650000 1187500 280000 630301 857410 2560000 650735 830000 620280 1230010 1240000 2010000 643333 820000 1037532 1070010 760000 2250000 2424025 1456517 170076 650000 1187500 280000 697079 916189 2380000 669118 750000 774481 1180010 1170000 2470000 706667 790000 1079497 880010 760000
363281 369140 316406 322265 3 2355470 2495154 1557114 226607 650000 1200000 280000 644783 870067 2540000 650735 820000 641791 1230010 1220000 2010000 646667 830000 1053870 1060010 760000 2261720 2435598 1466686 175764 650000 1200000 280000 696564 900622 2370000 672794 740000 759753 1170010 1160000 2010000 706667 780000 1055092 880010 760000
363281 369140 322265 328125 3 2343750 2483498 1555454 226365 650000 1200000 280000 650573 876654 2500000 650735 800000 660158 1230010 1220000 2010000 700000 810000 1015070 900010 760000 2261720 2436255 1475541 181398 650000 1200000 280000 694438 894986 2360000 676471 730000 753278 1160010 1160000 2010000 706667 790000 1046637 880010 760000
369140 375000 316406 322265 3 2355470 2497694 1568023 233467 650000 1187500 280000 641342 864519 2540000 658088 820000 632204 1210010 1220000 2010000 630000 830000 1061333 1110010 760000 2250000 2424899 1465152 175580 650000 1187500 280000 701532 909440 2370000 672794 740000 770997 1170010 1160000 2470000 706667 790000 1069374 880010 760000
369140 375000 322265 328125 3 2343750 2485634 1566332 233215 650000 1187500 280000 647304 871472 2510000 650735 800000 654954 1230010 1220000 2010000 683333 840000 1022641 950010 760000 2250000 2425713 1473981 181207 650000 1187500 280000 699397 903111 2360000 676471 730000 766144 1160010 1150000 2010000 706667 780000 1059880 880010 760000
328125 333984 328125 333984 3 2332032 2482059 1493847 188325 650000 1200000 280000 667354 880249 2430000 665441 770000 690468 1190010 1180000 2010000 703333 790000 1017486 890010 760000 2332032 2482059 1493847 188325 650000 1200000 280000 667354 880249 2430000 665441 770000 690468 1190010 1180000 2010000 703333 790000 1017486 890010 760000
333984 339843 328125 333984 3 2332032 2479433 1503267 194265 650000 1200000 280000 665936 882314 2440000 661765 770000 689609 1200010 1190000 2010000 710000 810000 1014668 870010 760000 2320314 2475187 1492336 188134 650000 1200000 280000 671356 880249 2410000 665441 760000 697512 1190010 1180000 2010000 710000 780000 1012714 870010 760000
333984 339843 333984 339843 3 2320314 2472469 1501729 194066 643243 1200000 280000 670005 882314 2420000 661765 760000 697342 1200010 1190000 2010000 710000 780000 1015811 870010 760000 2320314 2472469 1501729 194066 643243 1200000 280000 670005 882314 2420000 661765 760000 697342 1200010 1190000 2010000 710000 780000 1015811 870010 760000
339843 345702 328125 333984 3 2332032 2476834 1512903 200342 650000 1200000 280000 664460 884308 2450000 661765 780000 686432 1200010 1200000 2010000 710000 810000 1017660 870010 760000 2308596 2468386 1490812 187942 650000 1200000 280000 675316 880249 2370000 672794 740000 703735 1170010 1160000 2420000 706667 780000 1017352 880010 760000
339843 345702 333984 339843 3 2320314 2469778 1511338 200135 643243 1200000 280000 668596 884308 2430000 661765 770000 694105 1200010 1200000 2010000 710000 780000 1018803 870010 760000 2308596 2465575 1500178 193866 643243 1200000 280000 674032 882314 2380000 672794 740000 702646 1170010 1170000 2420000 706667 780000 1020958 880010 760000
345702 351562 328125 333984 3 2332032 2474264 1522767 206563 650000 1200000 280000 662926 886237 2470000 658088 780000 685082 1210010 1210000 2010000 710000 810000 1020671 870010 760000 2296876 2461661 1489276 187748 650000 1200000 280000 679233 880249 2340000 683824 730000 709163 1140010 1150000 2340000 706667 780000 1021097 880010 760000
345702 351562 333984 339843 3 2320314 2467116 1521172 206346 643243 1200000 280000 667131 886237 2440000 658088 770000 694048 1210010 1200000 2010000 710000 780000 1021762 870010 760000 2296876 2458753 1498615 193664 643243 1200000 280000 678018 882314 2340000 683824 730000 708707 1140010 1150000 2340000 706667 780000 1024780 880010 760000
339843 345702 339843 345702 3 2308596 2462790 1509759 199926 634162 1200000 280000 672693 884308 2400000 665441 750000 703469 1190010 1180000 2420000 710000 780000 1021009 870010 760000 2308596 2462790 1509759 199926 634162 1200000 280000 672693 884308 2400000 665441 750000 703469 1190010 1180000 2420000 710000 780000 1021009 870010 760000
345702 351562 339843 345702 3 2308596 2460034 1519565 206128 634162 1200000 280000 671297 886237 2400000 665441 760000 700003 1190010 1190000 2420000 710000 780000 1024013 870010 760000 2296876 2455873 1508168 199715 634162 1200000 280000 676748 884308 2340000 676471 730000 710031 1160010 1150000 2340000 706667 780000 1027969 880010 760000
345702 351562 345702 351562 3 2296876 2453020 1517945 205908 625079 1200000 280000 675423 886237 2360000 680147 730000 706851 1150010 1160000 2340000 710000 790000 1027581 870010 760000 2296876 2453020 1517945 205908 625079 1200000 280000 675423 886237 2360000 680147 730000 706851 1150010 1160000 2340000 710000 790000 1027581 870010 760000
351562 357421 328125 333984 3 2332032 2471724 1532861 212928 650000 1200000 280000 661328 888102 2470000 650735 790000 686304 1230010 1230000 2010000 710000 810000 1023901 870010 760000 2285158 2455015 1487727 187553 650000 1200000 280000 683103 880249 2330000 687500 740000 717579 1130010 1120000 2250000 706667 780000 1022865 880010 760000
351562 357421 333984 339843 3 2320314 2464484 1531237 212703 643243 1200000 280000 665602 888102 2450000 658088 780000 691793 1210010 1210000 2010000 710000 790000 1024974 870010 760000 2285158 2452010 1497039 193460 643243 1200000 280000 681958 882314 2330000 687500 740000 716737 1130010 1130000 2250000 706667 780000 1026494 880010 760000
357421 363281 328125 333984 3 2332032 2471169 1543197 219447 650000 1200000 280000 659055 886681 2490000 650735 790000 681693 1230010 1220000 2010000 710000 810000 1022213 870010 760000 2273438 2446546 1486166 187356 650000 1200000 280000 687519 883758 2310000 687500 710000 735148 1130010 1130000 2100000 706667 780000 1029182 880010 760000
357421 363281 333984 339843 3 2320314 2461883 1541543 219212 643243 1200000 280000 664013 889907 2470000 650735 780000 692605 1230010 1230000 2010000 710000 810000 1028123 870010 760000 2273438 2445346 1495450 193255 643243 1200000 280000 685852 882314 2320000 687500 710000 732562 1130010 1130000 2100000 706667 780000 1027458 880010 760000
351562 357421 339843 345702 3 2308596 2457308 1529600 212475 634162 1200000 280000 669838 888102 2420000 661765 760000 698813 1200010 1190000 2410000 710000 780000 1027337 870010 760000 2285158 2449031 1506564 199503 634162 1200000 280000 680759 884308 2330000 683824 740000 716312 1140010 1140000 2250000 706667 780000 1030030 880010 760000
351562 357421 345702 351562 3 2296876 2450197 1527950 212246 625079 1200000 280000 674036 888102 2360000 672794 740000 705579 1170010 1160000 2340000 710000 790000 1030775 870010 760000 2285158 2446080 1516312 205687 625079 1200000 280000 679506 886237 2330000 676471 740000 719149 1160010 1150000 2250000 710000 780000 1029194 870010 760000
357421 363281 339843 345702 3 2308596 2454612 1539876 218974 634162 1200000 280000 668320 889907 2430000 658088 770000 698251 1210010 1210000 2410000 710000 780000 1030602 870010 760000 2273438 2442267 1504946 199289 634162 1200000 280000 684725 884308 2320000 683824 730000 732267 1140010 1140000 2110000 706667 780000 1030992 880010 760000
357421 363281 345702 351562 3 2296876 2447405 1538195 218735 625079 1200000 280000 672591 889907 2370000 672794 740000 703949 1170010 1170000 2330000 710000 790000 1033979 870010 760000 2273438 2439214 1514665 205464 625079 1200000 280000 683545 886237 2320000 683824 740000 731710 1140010 1140000 2110000 710000 780000 1030337 870010 760000
363281 369140 328125 333984 3 2332032 2472317 1553782 226122 650000 1200000 280000 656191 882607 2480000 650735 800000 677087 1230010 1220000 2010000 710000 800000 1016555 870010 760000 2261720 2436567 1484592 187158 650000 1200000 280000 692378 890249 2340000 676471 730000 751338 1160010 1150000 2010000 706667 780000 1039861 880010 760000
363281 369140 333984 339843 3 2320314 2461022 1552096 225876 643243 1200000 280000 661822 888876 2470000 650735 790000 688024 1230010 1230000 2010000 710000 810000 1027030 870010 760000 2261720 2437105 1493848 193048 643243 1200000 280000 690211 885331 2330000 683824 720000 742854 1140010 1140000 2010000 706667 780000 1033144 880010 760000
369140 375000 328125 333984 3 2332032 2473901 1564627 232961 650000 1187500 280000 653140 878035 2490000 650735 800000 672274 1230010 1220000 2010000 713333 800000 1006672 860010 760000 2250000 2426326 1483005 186958 650000 1187500 280000 697285 897442 2360000 683824 730000 758104 1140010 1140000 2010000 706667 780000 1051592 880010 760000
369140 375000 333984 339843 3 2320314 2462055 1562909 232705 643243 1187500 280000 658987 884909 2470000 650735 790000 683458 1230010 1220000 2010000 713333 810000 1018141 860010 760000 2250000 2427165 1492233 192839 643243 1187500 280000 695069 891624 2340000 683824 720000 753218 1140010 1130000 2010000 706667 780000 1043524 880010 760000
363281 369140 339843 345702 3 2308596 2451950 1550397 225629 634162 1200000 280000 666735 891654 2440000 658088 770000 695866 1210010 1210000 2400000 713333 780000 1030306 860010 760000 2261720 2435586 1503316 199073 634162 1200000 280000 688642 884308 2330000 683824 710000 740542 1140010 1140000 2010000 706667 780000 1032287 880010 760000
363281 369140 345702 351562 3 2296876 2444645 1548684 225380 625079 1200000 280000 671079 891654 2390000 665441 750000 704467 1190010 1180000 2330000 710000 790000 1037108 870010 760000 2261720 2432430 1513005 205238 625079 1200000 280000 687536 886237 2330000 683824 710000 740179 1140010 1140000 2010000 710000 780000 1031480 870010 760000
369140 375000 339843 345702 3 2308596 2450781 1561177 232447 634162 1187500 280000 664633 891003 2450000 658088 780000 693177 1210010 1220000 2390000 713333 780000 1029487 860010 760000 2250000 2427568 1501672 198855 634162 1187500 280000 692948 886851 2330000 687500 720000 748165 1130010 1130000 2010000 706667 780000 1037038 880010 760000
369140 375000 345702 351562 3 2296876 2441920 1559431 232187 625079 1187500 280000 669505 893347 2400000 665441 750000 700622 1190010 1190000 2330000 710000 790000 1040168 870010 760000 2250000 2425728 1511331 205011 625079 1187500 280000 691478 886237 2330000 687500 720000 746141 1130010 1130000 2010000 710000 780000 1032622 870010 760000
351562 357421 351562 357421 3 2285158 2443158 1526287 212015 615997 1200000 280000 678191 888102 2330000 680147 730000 715342 1150010 1160000 2250000 710000 770000 1032351 870010 760000 2285158 2443158 1526287 212015 615997 1200000 280000 678191 888102 2330000 680147 730000 715342 1150010 1160000 2250000 710000 770000 1032351 870010 760000
357421 363281 351562 357421 3 2285158 2440266 1536500 218494 615997 1200000 280000 676820 889907 2330000 680147 730000 714798 1150010 1150000 2250000 710000 770000 1035642 870010 760000 2273438 2436191 1524610 211782 615997 1200000 280000 682304 888102 2320000 676471 740000 733309 1160010 1150000 2110000 710000 770000 1033398 870010 760000
357421 363281 357421 363281 3 2273438 2433197 1534792 218252 606914 1200000 280000 681008 889907 2320000 672794 740000 733648 1170010 1160000 2120000 710000 770000 1036687 870010 760000 2273438 2433197 1534792 218252 606914 1200000 280000 681008 889907 2320000 672794 740000 733648 1170010 1160000 2120000 710000 770000 1036687 870010 760000
363281 369140 351562 357421 3 2285158 2437407 1546958 225129 615997 1200000 280000 675383 891654 2330000 672794 730000 715455 1170010 1160000 2250000 710000 790000 1038476 870010 760000 2261720 2429303 1522919 211547 615997 1200000 280000 686370 888102 2330000 683824 710000 739711 1140010 1150000 2010000 710000 770000 1034444 870010 760000
363281 369140 357421 363281 3 2273438 2430236 1545217 224875 606914 1200000 280000 679646 891654 2320000 672794 740000 729445 1170010 1170000 2120000 710000 770000 1039904 870010 760000 2261720 2426205 1533070 218007 606914 1200000 280000 685150 889907 2330000 680147 720000 738914 1150010 1160000 2010000 710000 770000 1037731 870010 760000
369140 375000 351562 357421 3 2285158 2434581 1557672 231926 615997 1187500 280000 673884 893347 2350000 669118 730000 714768 1180010 1170000 2250000 710000 790000 1041474 870010 760000 2250000 2422495 1521215 211310 615997 1187500 280000 690389 888102 2330000 683824 720000 745483 1140010 1140000 2010000 710000 770000 1035506 870010 760000
369140 375000 357421 363281 3 2273438 2427308 1555898 231661 606914 1187500 280000 678225 893347 2320000 669118 740000 729478 1180010 1170000 2120000 713333 770000 1038880 860010 760000 2250000 2419290 1531334 217760 606914 1187500 280000 689247 889907 2320000 683824 720000 744982 1140010 1140000 2010000 710000 770000 1038937 870010 760000
363281 369140 363281 369140 3 2261720 2423139 1543463 224620 597833 1200000 280000 683866 891654 2340000 672794 740000 740514 1170010 1160000 2010000 710000 770000 1040946 870010 760000 2261720 2423139 1543463 224620 597833 1200000 280000 683866 891654 2340000 672794 740000 740514 1170010 1160000 2010000 710000 770000 1040946 870010 760000
369140 375000 363281 369140 3 2261720 2420106 1554110 231395 597833 1187500 280000 682523 893347 2340000 672794 750000 737007 1170010 1170000 2010000 713333 770000 1040111 860010 760000 2250000 2416117 1541694 224363 597833 1187500 280000 688042 891654 2320000 683824 720000 744380 1140010 1150000 2010000 713333 770000 1038802 860010 760000
369140 375000 369140 375000 3 2250000 2412976 1552307 231127 588750 1187500 280000 686778 893347 2320000 676471 720000 747101 1160010 1150000 2010000 713333 770000 1041341 860010 760000 2250000 2412976 1552307 231127 588750 1187500 280000 686778 893347 2320000 676471 720000 747101 1160010 1150000 2010000 713333 770000 1041341 860010 760000
375000 562500 0 187500 2 2625000 2625000 1890000 526687 0 0 0 393349 393349 2990000 583333 1000000 -64464 1250010 1250000 2990000 583333 1000000 -64464 1250010 1250000
375000 468750 187500 281250 2 2437500 2437500 1804075 375035 0 0 0 643349 643349 2990000 586667 1000000 442310 1240010 1240000 2990000 586667 1000000 442310 1240010 1240000
375000 398437 281250 304687 2 2390626 2390626 1619876 263551 0 0 0 705847 705847 2410000 670000 900000 687697 990010 850000 2410000 670000 900000 687697 990010 850000
375000 386718 304687 316406 2 2367188 2367188 1592406 247973 0 0 0 737098 737098 2420000 713333 880000 747762 860010 860000 2420000 713333 880000 747762 860010 860000
386718 398437 304687 316406 2 2367188 2367188 1616283 262966 0 0 0 714763 714763 2400000 716667 920000 716118 850010 850000 2400000 716667 920000 716118 850010 850000
375000 377929 316406 322265 3 2355470 2499007 1573577 236959 650000 1176077 280000 634588 861771 2540000 658088 820000 629087 1210010 1210000 2010000 623333 820000 1063559 1130010 760000 2244142 2419577 1464381 175487 650000 1176077 280000 703993 913895 2370000 672794 740000 775362 1170010 1160000 2470000 706667 780000 1076583 880010 760000
377929 380859 316406 319335 2 2361330 2361330 1580059 240626 0 0 0 739135 739135 2420000 713333 880000 776862 860010 860000 2420000 713333 880000 776862 860010 860000
377929 380859 319335 322265 3 2355470 2500481 1579202 240496 650000 1164650 280000 632821 858834 2540000 658088 820000 625814 1210010 1210000 2010000 613333 820000 1068608 1160010 760000 2238282 2414148 1463606 175395 650000 1164650 280000 699999 918622 2370000 680147 740000 778344 1150010 1150000 2470000 706667 790000 1084201 880010 760000
380859 386718 316406 322265 2 2355470 2355470 1590661 247701 0 0 0 741142 741142 2420000 713333 880000 774024 860010 860000 2420000 713333 880000 774024 860010 860000
375000 380859 322265 328125 3 2343750 2487720 1577477 240233 650000 1164650 280000 643991 866603 2510000 650735 810000 649487 1230010 1220000 2010000 670000 830000 1027683 990010 760000 2238282 2415396 1472408 181013 650000 1164650 280000 704251 911057 2360000 683824 730000 772258 1140010 1150000 2470000 706667 790000 1072854 880010 760000
380859 386718 322265 328125 3 2343750 2490448 1588901 247427 650000 1141800 280000 640419 860973 2510000 658088 810000 639345 1210010 1210000 2010000 656667 830000 1031591 1030010 760000 2226564 2404653 1470822 180818 650000 1141800 280000 709201 920075 2370000 683824 740000 784869 1140010 1140000 2450000 706667 790000 1087775 880010 760000
386718 398437 316406 328125 2 2343750 2343750 1612635 262373 0 0 0 745067 745067 2400000 716667 890000 764459 850010 850000 2400000 716667 890000 764459 850010 850000
398437 421875 281250 328125 2 2343750 2343750 1663965 294696 0 0 0 723152 723152 2390000 690000 880000 721306 930010 830000 2390000 690000 880000 721306 930010 830000
375000 380859 328125 333984 3 2332032 2475631 1575739 239969 650000 1164650 280000 649983 873449 2490000 650735 800000 667038 1230010 1220000 2010000 713333 800000 1000270 860010 760000 2238282 2416117 1481405 186756 650000 1164650 280000 702149 904811 2340000 683824 720000 766724 1140010 1140000 2460000 706667 780000 1063605 880010 760000
375000 380859 333984 339843 3 2320314 2463526 1573987 239702 643243 1164650 280000 655958 880449 2480000 650735 790000 678683 1230010 1220000 2010000 713333 810000 1011925 860010 760000 2238282 2416968 1490605 192629 643243 1164650 280000 699972 898607 2330000 687500 710000 762210 1130010 1120000 2450000 706667 780000 1055088 880010 760000
380859 386718 328125 333984 3 2332032 2477657 1587129 247151 650000 1141800 280000 646678 868624 2500000 650735 800000 662600 1230010 1220000 2010000 710000 800000 996052 870010 760000 2226564 2405803 1479791 186553 650000 1141800 280000 707009 912617 2350000 687500 730000 777895 1130010 1130000 2450000 706667 780000 1076708 880010 760000
380859 386718 333984 339843 3 2320314 2465144 1585342 246873 643243 1141800 280000 652827 875973 2480000 650735 790000 673653 1230010 1220000 2010000 713333 800000 1005697 860010 760000 2226564 2406803 1488963 192417 643243 1141800 280000 704830 905762 2330000 691176 710000 771279 1120010 1120000 2450000 706667 780000 1067187 880010 760000
375000 380859 339843 345702 3 2308596 2451699 1572221 239433 634162 1164650 280000 661821 887142 2450000 658088 780000 688326 1210010 1210000 2010000 713333 810000 1024136 860010 760000 2238282 2417668 1500015 198636 634162 1164650 280000 697804 892953 2320000 691176 710000 758046 1120010 1120000 2450000 710000 780000 1043839 870010 760000
380859 386718 339843 345702 3 2308596 2453056 1583542 246593 634162 1141800 280000 658819 882791 2450000 658088 780000 683061 1210010 1210000 2010000 713333 810000 1018063 860010 760000 2226564 2407512 1498344 198414 634162 1141800 280000 702705 899732 2320000 694853 710000 764998 1110010 1120000 2450000 710000 780000 1055279 870010 760000
375000 380859 345702 351562 3 2296876 2439958 1570441 239162 625079 1164650 280000 667634 893834 2410000 661765 750000 699004 1200010 1190000 2330000 713333 780000 1037591 860010 760000 2238282 2418406 1509644 204782 625079 1164650 280000 695586 887487 2310000 694853 700000 751791 1110010 1100000 2440000 710000 780000 1035640 870010 760000
380859 386718 345702 351562 3 2296876 2440954 1581727 246310 625079 1141800 280000 664791 889761 2410000 661765 760000 694408 1200010 1190000 2320000 713333 780000 1031971 860010 760000 2226564 2408354 1507943 204552 625079 1141800 280000 700502 893737 2300000 694853 700000 762126 1110010 1100000 2440000 710000 780000 1046414 870010 760000
386718 389647 328125 333984 3 2332032 2478910 1592931 250810 650000 1130377 280000 640042 865928 2500000 658088 800000 656020 1210010 1220000 2010000 700000 810000 1000930 900010 760000 2220706 2400487 1478979 186450 650000 1130377 280000 709473 916915 2360000 683824 730000 785718 1140010 1140000 2420000 706667 780000 1085021 880010 760000
389647 392577 328125 331054 2 2337892 2337892 1599714 254661 0 0 0 746983 746983 2410000 713333 890000 793898 860010 850000 2410000 713333 890000 793898 860010 850000
389647 391112 331054 333984 2 2332032 2332032 1595860 252658 0 0 0 754503 754503 2420000 713333 850000 809641 860010 850000 2420000 713333 850000 809641 860010 850000
391112 392577 331054 333984 2 2332032 2332032 1598808 254517 0 0 0 751676 751676 2420000 713333 850000 805644 860010 850000 2420000 713333 850000 805644 860010 850000
386718 392577 333984 339843 3 2320314 2467499 1596985 254227 643243 1118950 280000 649406 870585 2480000 650735 790000 668406 1230010 1220000 2010000 713333 800000 998115 860010 760000 2214846 2396115 1487307 192203 643243 1118950 280000 709812 914124 2360000 683824 730000 787772 1140010 1140000 2370000 706667 780000 1083296 880010 760000
392577 398437 328125 333984 2 2332032 2332032 1610789 262073 0 0 0 748871 748871 2410000 716667 870000 787702 850010 850000 2410000 716667 870000 787702 850010 850000
392577 395507 333984 339843 3 2320314 2468722 1602919 257974 643243 1107523 280000 642827 867914 2490000 650735 790000 665675 1230010 1220000 2010000 716667 800000 990960 850010 760000 2208986 2390800 1486474 192095 643243 1107523 280000 712280 918348 2360000 676471 740000 798498 1160010 1150000 2330000 710000 780000 1088702 870010 760000
395507 398437 333984 339843 2 2320314 2320314 1608930 261770 0 0 0 758138 758138 2410000 713333 860000 813832 860010 850000 2410000 713333 860000 813832 860010 850000
386718 392577 339843 345702 3 2308596 2454561 1595149 253934 634162 1118950 280000 655711 878421 2450000 658088 780000 677682 1210010 1210000 2010000 713333 810000 1011020 860010 760000 2214846 2397391 1496659 198191 634162 1118950 280000 707560 906681 2340000 691176 720000 779668 1120010 1120000 2370000 710000 780000 1069391 870010 760000
386718 392577 345702 351562 3 2296876 2442146 1593297 253639 625079 1118950 280000 661829 885585 2410000 665441 760000 688562 1190010 1190000 2010000 713333 780000 1026204 860010 760000 2214846 2398285 1506227 204319 625079 1118950 280000 705388 900237 2330000 694853 720000 773381 1110010 1120000 2370000 710000 780000 1059795 870010 760000
392577 398437 339843 345702 3 2308596 2456804 1607055 261465 634162 1096096 280000 652314 873150 2460000 658088 780000 671673 1210010 1210000 2010000 716667 810000 1000309 850010 760000 2203126 2386749 1494959 197966 634162 1096096 280000 712535 914817 2360000 680147 730000 794951 1150010 1150000 2280000 710000 780000 1084135 870010 760000
392577 398437 345702 351562 3 2296876 2443878 1605166 261158 625079 1096096 280000 658641 880797 2420000 665441 760000 684062 1190010 1190000 2010000 716667 780000 1015444 850010 760000 2203126 2387876 1504498 204084 625079 1096096 280000 710341 907570 2350000 687500 730000 788122 1130010 1130000 2280000 710000 780000 1073264 870010 760000
375000 380859 351562 357421 3 2285158 2431791 1568648 238889 615997 1164650 280000 672315 894988 2350000 665441 740000 713933 1190010 1180000 2240000 710000 790000 1044406 870010 760000 2238282 2415774 1519497 211072 615997 1164650 280000 694357 888102 2310000 694853 720000 750254 1110010 1120000 2440000 710000 770000 1036562 870010 760000
380859 386718 351562 357421 3 2285158 2429039 1579897 246025 615997 1141800 280000 670678 896579 2370000 661765 740000 712942 1200010 1190000 2240000 716667 790000 1040287 850010 760000 2226564 2409143 1517764 210831 615997 1141800 280000 698272 888102 2280000 698529 700000 753653 1100010 1090000 2430000 710000 770000 1038091 870010 760000
375000 380859 357421 363281 3 2273438 2424415 1566839 238613 606914 1164650 280000 676734 894988 2320000 665441 740000 730500 1190010 1180000 2130000 713333 770000 1041732 860010 760000 2238282 2412460 1529584 217511 606914 1164650 280000 693294 889907 2310000 691176 720000 749849 1120010 1120000 2440000 710000 770000 1039954 870010 760000
380859 386718 357421 363281 3 2273438 2421559 1578053 245738 606914 1141800 280000 675176 896579 2320000 665441 740000 728082 1190010 1180000 2130000 713333 770000 1044502 860010 760000 2226564 2405717 1527820 217260 606914 1141800 280000 697289 889907 2280000 698529 700000 752477 1100010 1100000 2430000 713333 770000 1038585 860010 760000
386718 392577 351562 357421 3 2285158 2429819 1591431 253342 615997 1118950 280000 667893 892749 2370000 661765 740000 708290 1200010 1190000 2240000 713333 790000 1038100 860010 760000 2214846 2399219 1516018 210589 615997 1118950 280000 703162 894003 2320000 698529 710000 767180 1100010 1100000 2360000 710000 770000 1050518 870010 760000
386718 392577 357421 363281 3 2273438 2418742 1589550 253043 606914 1118950 280000 673547 898122 2330000 661765 740000 727016 1200010 1190000 2130000 713333 800000 1047310 860010 760000 2214846 2399065 1526041 217007 606914 1118950 280000 701229 889907 2300000 698529 700000 762278 1100010 1100000 2360000 713333 770000 1042159 860010 760000
392577 398437 351562 357421 3 2285158 2430797 1603262 260848 615997 1096096 280000 664988 888812 2370000 665441 740000 700490 1190010 1190000 2240000 713333 790000 1032701 860010 760000 2203126 2389279 1514256 210344 615997 1096096 280000 708022 900151 2330000 691176 720000 782653 1120010 1120000 2280000 710000 770000 1062135 870010 760000
392577 398437 357421 363281 3 2273438 2418290 1601343 260536 606914 1096096 280000 671132 896091 2340000 661765 740000 722219 1200010 1200000 2130000 713333 790000 1044769 860010 760000 2203126 2390256 1524247 216752 606914 1096096 280000 705796 893778 2320000 698529 710000 774877 1100010 1100000 2280000 710000 770000 1052879 870010 760000
375000 380859 363281 369140 3 2261720 2417107 1565017 238336 597833 1164650 280000 681112 894988 2340000 669118 750000 736484 1180010 1170000 2010000 713333 770000 1042859 860010 760000 2238282 2409177 1539911 224103 597833 1164650 280000 692168 891654 2310000 691176 720000 749063 1120010 1120000 2440000 713333 770000 1040032 860010 760000
380859 386718 363281 369140 3 2261720 2414145 1576195 245449 597833 1141800 280000 679634 896579 2340000 665441 740000 736423 1190010 1180000 2010000 713333 770000 1045884 860010 760000 2226564 2402321 1538114 223842 597833 1141800 280000 696245 891654 2280000 698529 700000 751207 1100010 1100000 2420000 713333 770000 1041343 860010 760000
375000 380859 369140 375000 3 2250000 2409869 1563179 238056 588750 1164650 280000 685448 894988 2330000 680147 720000 742603 1150010 1160000 2010000 713333 770000 1043984 860010 760000 2238282 2405925 1550490 230856 588750 1164650 280000 690986 893347 2310000 687500 720000 748185 1130010 1130000 2430000 713333 770000 1042572 860010 760000
380859 386718 369140 375000 3 2250000 2406798 1574321 245157 588750 1141800 280000 684052 896579 2340000 672794 720000 743958 1170010 1160000 2010000 713333 770000 1047007 860010 760000 2226564 2398955 1548658 230583 588750 1141800 280000 695146 893347 2290000 694853 700000 756325 1110010 1100000 2420000 713333 770000 1044023 860010 760000
386718 392577 363281 369140 3 2261720 2411222 1587655 252741 597833 1118950 280000 678087 898122 2340000 661765 740000 736208 1200010 1190000 2010000 713333 770000 1048854 860010 760000 2214846 2395554 1536301 223578 597833 1118950 280000 700268 891654 2300000 694853 700000 763868 1110010 1100000 2360000 713333 770000 1044856 860010 760000
386718 392577 369140 375000 3 2250000 2403766 1585744 252437 588750 1118950 280000 682588 898122 2340000 672794 750000 740148 1170010 1170000 2010000 713333 770000 1049975 860010 760000 2214846 2392072 1546812 230309 588750 1118950 280000 699253 893347 2300000 694853 700000 762476 1110010 1100000 2360000 713333 770000 1047474 860010 760000
392577 398437 363281 369140 3 2261720 2408338 1599409 260221 597833 1096096 280000 676468 899621 2340000 661765 740000 732157 1200010 1200000 2010000 716667 770000 1047487 850010 760000 2203126 2388879 1534474 223312 597833 1096096 280000 704237 891654 2320000 698529 710000 771808 1100010 1100000 2280000 713333 770000 1047009 860010 760000
392577 398437 369140 375000 3 2250000 2400772 1597459 259904 588750 1096096 280000 681053 899621 2340000 669118 750000 739343 1180010 1170000 2010000 716667 770000 1048805 850010 760000 2203126 2385279 1544949 230031 588750 1096096 280000 703308 893347 2320000 691176 710000 776743 1120010 1100000 2270000 713333 770000 1049549 860010 760000
398437 410156 328125 339843 2 2320314 2320314 1633760 277452 0 0 0 752562 752562 2400000 720000 850000 778723 840010 850000 2400000 720000 850000 778723 840010 850000
398437 401366 339843 345702 3 2308596 2457972 1613122 265302 634162 1084673 280000 645792 870536 2460000 658088 780000 668934 1210010 1210000 2010000 716667 810000 996648 850010 760000 2197268 2381460 1494105 197853 634162 1084673 280000 714998 918927 2380000 680147 740000 801059 1150010 1150000 2220000 710000 780000 1090871 870010 760000
401366 404296 339843 345702 2 2308596 2308596 1619269 269190 0 0 0 761668 761668 2400000 720000 860000 818321 840010 850000 2400000 720000 860000 818321 840010 850000
398437 404296 345702 351562 3 2296876 2446008 1617341 268870 625079 1073246 280000 655264 875641 2420000 665441 760000 678726 1190010 1180000 2010000 716667 810000 1008057 850010 760000 2191408 2377281 1502753 203848 625079 1073246 280000 715310 915487 2360000 687500 730000 798813 1130010 1130000 2160000 710000 780000 1086281 870010 760000
404296 410156 339843 345702 2 2308596 2308596 1631807 277120 0 0 0 756148 756148 2400000 720000 860000 802259 840010 850000 2400000 720000 860000 802259 840010 850000
404296 407226 345702 351562 3 2296876 2447120 1623549 272802 625079 1061819 280000 648803 873082 2420000 665441 760000 675949 1190010 1180000 2010000 716667 810000 1004397 850010 760000 2185548 2372014 1501876 203729 625079 1061819 280000 717770 919487 2360000 687500 730000 804239 1130010 1120000 2080000 710000 780000 1092853 870010 760000
407226 410156 345702 351562 2 2296876 2296876 1629838 276786 0 0 0 765098 765098 2400000 720000 870000 826108 840010 850000 2400000 720000 870000 826108 840010 850000
410156 421875 328125 351562 2 2296876 2296876 1655842 293258 0 0 0 759632 759632 2390000 720000 870000 795588 840010 840000 2390000 720000 870000 795588 840010 840000
398437 404296 351562 357421 3 2285158 2432316 1615398 268547 615997 1073246 280000 661852 884264 2380000 665441 740000 694728 1190010 1190000 2240000 716667 780000 1022475 850010 760000 2191408 2379004 1512480 210097 615997 1073246 280000 712945 907118 2340000 691176 720000 791318 1120010 1120000 2160000 710000 770000 1073728 870010 760000
398437 404296 357421 363281 3 2273438 2419344 1613439 268221 606914 1073246 280000 668191 891945 2340000 661765 740000 717285 1200010 1200000 2130000 716667 790000 1035231 850010 760000 2191408 2380164 1522438 216495 606914 1073246 280000 710715 900068 2320000 698529 710000 784634 1100010 1100000 2160000 710000 770000 1063362 870010 760000
404296 410156 351562 357421 3 2285158 2434234 1627854 276449 615997 1050392 280000 658531 879346 2380000 665441 740000 690719 1190010 1180000 2010000 716667 780000 1015631 850010 760000 2179688 2368543 1510689 209848 615997 1050392 280000 717884 914659 2340000 698529 720000 800137 1100010 1100000 2010000 710000 780000 1086183 870010 760000
404296 410156 357421 363281 3 2273438 2420649 1625855 276109 606914 1050392 280000 665112 887632 2350000 661765 740000 712084 1200010 1190000 2140000 720000 790000 1026063 840010 760000 2179688 2370019 1520614 216235 606914 1050392 280000 715611 906681 2320000 702206 710000 792961 1090010 1100000 2010000 710000 770000 1074268 870010 760000
398437 404296 363281 369140 3 2261720 2406368 1611465 267893 597833 1073246 280000 674504 899771 2330000 661765 740000 729939 1200010 1200000 2010000 716667 760000 1048368 850010 760000 2191408 2381461 1532631 223044 597833 1073246 280000 708400 893083 2310000 702206 700000 776595 1090010 1090000 2160000 713333 770000 1050383 860010 760000
398437 404296 369140 375000 3 2250000 2397822 1609476 267562 588750 1073246 280000 679440 901075 2330000 665441 750000 738923 1190010 1180000 2010000 716667 770000 1051529 850010 760000 2191408 2378582 1543072 229752 588750 1073246 280000 707304 893347 2300000 702206 700000 774060 1090010 1090000 2160000 713333 770000 1050779 860010 760000
404296 410156 363281 369140 3 2261720 2407108 1623840 275767 597833 1050392 280000 671651 895989 2330000 661765 740000 724917 1200010 1190000 2010000 716667 790000 1043061 850010 760000 2179688 2371586 1530773 222773 597833 1050392 280000 713269 898876 2300000 702206 700000 786967 1090010 1080000 2010000 713333 770000 1060304 860010 760000
404296 410156 369140 375000 3 2250000 2394915 1621808 275422 588750 1050392 280000 677752 902489 2330000 661765 740000 738326 1200010 1190000 2010000 716667 770000 1054354 850010 760000 2179688 2371985 1541179 229470 588750 1050392 280000 711241 893347 2280000 705882 690000 774245 1080010 1080000 2010000 713333 770000 1052010 860010 760000
410156 413085 351562 357421 3 2285158 2435704 1634204 280477 615997 1038968 280000 651996 876230 2380000 672794 740000 685412 1170010 1170000 2010000 716667 780000 1011230 850010 760000 2173830 2362904 1509789 209723 615997 1038968 280000 720459 919249 2330000 698529 720000 805196 1100010 1100000 2010000 713333 780000 1091478 860010 760000
413085 416015 351562 357421 2 2285158 2285158 1640640 284560 0 0 0 768430 768430 2390000 716667 830000 835348 850010 830000 2390000 716667 830000 835348 850010 830000
410156 416015 357421 363281 3 2273438 2422792 1638598 284206 606914 1027541 280000 661708 882313 2350000 665441 740000 703452 1190010 1190000 2140000 720000 790000 1018085 840010 760000 2167970 2359274 1518775 215974 606914 1027541 280000 720645 914584 2310000 702206 700000 802771 1090010 1090000 2440000 713333 770000 1085095 860010 760000
416015 421875 351562 357421 2 2285158 2285158 1653773 292891 0 0 0 763017 763017 2390000 720000 830000 817678 840010 840000 2390000 720000 830000 817678 840010 840000
416015 418945 357421 363281 3 2273438 2423718 1645098 288336 606914 1016114 280000 655379 879954 2350000 665441 740000 700351 1190010 1190000 2010000 720000 790000 1014765 840010 760000 2162110 2354120 1517850 215842 606914 1016114 280000 723080 918253 2310000 702206 700000 810720 1090010 1100000 2440000 713333 770000 1091215 860010 760000
418945 421875 357421 363281 2 2273438 2273438 1651686 292522 0 0 0 771669 771669 2390000 716667 840000 843132 850010 840000 2390000 716667 840000 843132 850010 840000
410156 416015 363281 369140 3 2261720 2408489 1636540 283849 597833 1027541 280000 668536 891468 2340000 661765 740000 720056 1200010 1200000 2010000 716667 800000 1036823 850010 760000 2167970 2361290 1528900 222501 597833 1027541 280000 718224 905622 2290000 709559 690000 785231 1070010 1070000 2440000 713333 770000 1071653 860010 760000
410156 416015 369140 375000 3 2250000 2394762 1634466 283489 588750 1027541 280000 675159 899919 2330000 661765 750000 733584 1200010 1190000 2010000 716667 770000 1051222 850010 760000 2167970 2362888 1539270 229186 588750 1027541 280000 715893 897722 2280000 713235 690000 774101 1060010 1060000 2010000 713333 770000 1059803 860010 760000
416015 421875 363281 369140 3 2261720 2410369 1649584 292150 597833 1004688 280000 665203 886447 2340000 661765 740000 714935 1200010 1200000 2010000 716667 790000 1029852 850010 760000 2156250 2350721 1527011 222226 597833 1004688 280000 723217 913083 2290000 702206 700000 809447 1090010 1090000 2440000 713333 770000 1084075 860010 760000
416015 421875 369140 375000 3 2250000 2395829 1647465 291774 588750 1004688 280000 672131 895753 2310000 665441 740000 726644 1190010 1190000 2010000 723333 760000 1039111 830010 760000 2156250 2352808 1537345 228899 588750 1004688 280000 720798 903972 2270000 709559 690000 789986 1070010 1070000 2440000 713333 770000 1070408 860010 760000
421875 468750 281250 328125 2 2343750 2343750 1785367 371146 0 0 0 682977 682977 2340000 670000 920000 628698 990010 810000 2340000 670000 920000 628698 990010 810000
421875 445312 328125 351562 2 2296876 2296876 1712301 329021 0 0 0 738531 738531 2370000 723333 860000 738057 830010 820000 2370000 723333 860000 738057 830010 820000
421875 445312 351562 363281 2 2273438 2273438 1707759 328148 0 0 0 766309 766309 2370000 723333 840000 780657 830010 820000 2370000 723333 840000 780657 830010 820000
421875 424804 363281 369140 3 2261720 2411626 1656236 296383 597833 993264 280000 658805 883575 2340000 661765 740000 712283 1200010 1190000 2010000 716667 790000 1025829 850010 760000 2150392 2345218 1526061 222088 597833 993264 280000 725761 917289 2310000 702206 700000 822006 1090010 1100000 2440000 713333 770000 1090999 860010 760000
424804 427734 363281 369140 2 2261720 2261720 1662982 300675 0 0 0 774818 774818 2390000 723333 850000 845467 830010 840000 2390000 723333 850000 845467 830010 840000
427734 433593 363281 369140 2 2261720 2261720 1676749 309436 0 0 0 769510 769510 2380000 723333 840000 829870 830010 820000 2380000 723333 840000 829870 830010 820000
421875 427734 369140 375000 3 2250000 2397396 1660816 300283 588750 981837 280000 668879 891085 2310000 665441 740000 722706 1190010 1180000 2010000 723333 770000 1032109 830010 760000 2144532 2342460 1535405 228610 588750 981837 280000 725738 910925 2300000 702206 700000 820060 1090010 1090000 2430000 713333 770000 1082068 860010 760000
427734 433593 369140 375000 3 2250000 2399810 1674536 309028 588750 958987 280000 665300 885463 2320000 665441 740000 717302 1190010 1180000 2010000 723333 800000 1023675 830010 760000 2132814 2331532 1533448 228319 588750 958987 280000 730802 919128 2300000 702206 700000 830871 1090010 1080000 2390000 713333 770000 1097215 860010 760000
433593 445312 363281 375000 2 2250000 2250000 1703146 327262 0 0 0 772627 772627 2370000 723333 850000 823719 830010 820000 2370000 723333 850000 823719 830010 820000
445312 468750 328125 375000 2 2250000 2250000 1765533 367023 0 0 0 752294 752294 2340000 726667 840000 765839 820010 800000 2340000 726667 840000 765839 820010 800000
468750 562500 187500 375000 2 2250000 2250000 1890000 526687 0 0 0 714679 714679 2290000 656667 930000 622397 1030010 780000 2290000 656667 930000 622397 1030010 780000
562500 750000 0 375000 2 2250000 2250000 1849305 875346 0 0 0 595566 595566 2990000 586667 1000000 352868 1240010 1240000 2990000 586667 1000000 352868 1240010 1240000
375000 380859 375000 380859 3 2238282 2402707 1561327 237774 579669 1164650 280000 689738 894988 2310000 683824 720000 748088 1140010 1130000 2420000 713333 770000 1045128 860010 760000 2238282 2402707 1561327 237774 579669 1164650 280000 689738 894988 2310000 683824 720000 748088 1140010 1130000 2420000 713333 770000 1045128 860010 760000
380859 386718 375000 380859 3 2238282 2399524 1572433 244863 579669 1141800 280000 688426 896579 2300000 683824 720000 746384 1140010 1140000 2420000 713333 760000 1048307 860010 760000 2226564 2395624 1559460 237489 579669 1141800 280000 693981 894988 2290000 694853 730000 752418 1110010 1100000 2420000 713333 770000 1046627 860010 760000
380859 386718 380859 386718 3 2226564 2392327 1570529 244567 570587 1141800 280000 692755 896579 2290000 691176 730000 753669 1120010 1120000 2410000 713333 760000 1049763 860010 760000 2226564 2392327 1570529 244567 570587 1141800 280000 692755 896579 2290000 691176 730000 753669 1120010 1120000 2410000 713333 760000 1049763 860010 760000
386718 392577 375000 380859 3 2238282 2396380 1583818 252130 579669 1118950 280000 687047 898122 2310000 683824 720000 745460 1140010 1140000 2420000 713333 760000 1051436 860010 760000 2214846 2388624 1557577 237203 579669 1118950 280000 698174 894988 2290000 694853 700000 761736 1110010 1100000 2360000 713333 770000 1050015 860010 760000
386718 392577 380859 386718 3 2226564 2389067 1581876 251821 570587 1118950 280000 691461 898122 2290000 691176 730000 750741 1120010 1120000 2410000 716667 760000 1049280 850010 760000 2214846 2385209 1568610 244268 570587 1118950 280000 697035 896579 2290000 694853 700000 760975 1110010 1100000 2360000 713333 760000 1053098 860010 760000
392577 398437 375000 380859 3 2238282 2393274 1595494 259584 579669 1096096 280000 685598 899621 2300000 683824 720000 744431 1140010 1140000 2410000 716667 770000 1050124 850010 760000 2203126 2381710 1555679 236914 579669 1096096 280000 702316 894988 2320000 694853 710000 771155 1110010 1120000 2270000 713333 770000 1052010 860010 760000
392577 398437 380859 386718 3 2226564 2385845 1593514 259262 570587 1096096 280000 690100 899621 2290000 687500 730000 750158 1130010 1120000 2410000 716667 760000 1051682 850010 760000 2203126 2378175 1566674 243966 570587 1096096 280000 701264 896579 2320000 691176 710000 770732 1120010 1120000 2270000 713333 760000 1054873 860010 760000
386718 392577 386718 392577 3 2214846 2381831 1579919 251510 561506 1118950 280000 695829 898122 2300000 691176 700000 762058 1120010 1120000 2350000 720000 760000 1050305 840010 760000 2214846 2381831 1579919 251510 561506 1118950 280000 695829 898122 2300000 691176 700000 762058 1120010 1120000 2350000 720000 760000 1050305 840010 760000
392577 398437 386718 392577 3 2214846 2378490 1591517 258937 561506 1096096 280000 694558 899621 2310000 691176 710000 759894 1120010 1120000 2350000 716667 760000 1054928 850010 760000 2203126 2374676 1577945 251196 561506 1096096 280000 700149 898122 2310000 687500 700000 771692 1130010 1120000 2270000 720000 760000 1051951 840010 760000
392577 398437 392577 398437 3 2203126 2371212 1589503 258609 552423 1096096 280000 698969 899621 2310000 687500 700000 770379 1130010 1120000 2270000 716667 760000 1056579 850010 760000 2203126 2371212 1589503 258609 552423 1096096 280000 698969 899621 2310000 687500 700000 770379 1130010 1120000 2270000 716667 760000 1056579 850010 760000
398437 404296 375000 380859 3 2238282 2390210 1607470 267229 579669 1073246 280000 684072 901075 2320000 676471 720000 745651 1160010 1150000 2410000 716667 780000 1052733 850010 760000 2191408 2374891 1553766 236622 579669 1073246 280000 706401 894988 2300000 698529 700000 779144 1100010 1090000 2160000 713333 770000 1053240 860010 760000
398437 404296 380859 386718 3 2226564 2382664 1605449 266893 570587 1073246 280000 688664 901075 2290000 687500 720000 749316 1130010 1130000 2400000 716667 760000 1054334 850010 760000 2191408 2371232 1564724 243663 570587 1073246 280000 705439 896579 2310000 698529 700000 776692 1100010 1100000 2160000 713333 770000 1055964 860010 760000
404296 410156 375000 380859 3 2238282 2387189 1619761 275075 579669 1050392 280000 682473 902489 2320000 680147 740000 741792 1150010 1160000 2400000 716667 780000 1055555 850010 760000 2179688 2368168 1551836 236328 579669 1050392 280000 710428 894988 2280000 705882 690000 772016 1080010 1080000 2010000 713333 770000 1054471 860010 760000
404296 410156 380859 386718 3 2226564 2379527 1617698 274724 570587 1050392 280000 687155 902489 2290000 683824 720000 749344 1140010 1140000 2390000 716667 750000 1057317 850010 760000 2179688 2364383 1562757 243356 570587 1050392 280000 709558 896579 2280000 705882 690000 771049 1080010 1080000 2010000 713333 760000 1057094 860010 760000
398437 404296 386718 392577 3 2214846 2375190 1603411 266554 561506 1073246 280000 693212 901075 2300000 687500 730000 759207 1130010 1130000 2340000 716667 750000 1057393 850010 760000 2191408 2367608 1575956 250879 561506 1073246 280000 704416 898122 2300000 698529 710000 775455 1100010 1100000 2160000 720000 760000 1053357 840010 760000
398437 404296 392577 398437 3 2203126 2367789 1601357 266213 552423 1073246 280000 697715 901075 2310000 687500 700000 769312 1130010 1120000 2270000 716667 760000 1058858 850010 760000 2191408 2364019 1587474 258279 552423 1073246 280000 703328 899621 2310000 694853 710000 775002 1110010 1100000 2170000 716667 760000 1057897 850010 760000
404296 410156 386718 392577 3 2214846 2371932 1615618 274371 561506 1050392 280000 691795 902489 2310000 683824 730000 759090 1140010 1140000 2340000 716667 750000 1060301 850010 760000 2179688 2360630 1573950 250560 561506 1050392 280000 708628 898122 2280000 705882 690000 769963 1080010 1080000 2020000 720000 760000 1054763 840010 760000
404296 410156 392577 398437 3 2203126 2364408 1613521 274015 552423 1050392 280000 696393 902489 2310000 687500 700000 767713 1130010 1130000 2270000 716667 760000 1061653 850010 760000 2179688 2356913 1585428 257946 552423 1050392 280000 707635 899621 2280000 705882 690000 768751 1080010 1080000 2020000 716667 760000 1059215 850010 760000
410156 416015 375000 380859 3 2238282 2384216 1632375 283127 579669 1027541 280000 680791 903862 2320000 672794 750000 740268 1170010 1170000 2390000 716667 770000 1058336 850010 760000 2167970 2361550 1549891 236032 579669 1027541 280000 714393 894988 2270000 713235 690000 771801 1060010 1050000 2010000 713333 770000 1055701 860010 760000
410156 416015 380859 386718 3 2226564 2376436 1630268 282761 570587 1027541 280000 685564 903862 2290000 683824 720000 747546 1140010 1140000 2380000 723333 750000 1054007 830010 760000 2167970 2357634 1560773 243047 570587 1027541 280000 713616 896579 2270000 713235 690000 768348 1060010 1060000 2010000 713333 770000 1058154 860010 760000
416015 421875 375000 380859 3 2238282 2381628 1645330 291396 579669 1004688 280000 678926 904711 2320000 669118 750000 739435 1180010 1170000 2010000 716667 770000 1060350 850010 760000 2156250 2354714 1547929 235733 579669 1004688 280000 718390 895526 2260000 713235 670000 779163 1060010 1040000 2430000 713333 770000 1057740 860010 760000
416015 421875 380859 386718 3 2226564 2373393 1643178 291015 570587 1004688 280000 683894 905198 2300000 683824 720000 746322 1140010 1150000 2380000 723333 780000 1056013 830010 760000 2156250 2350990 1558774 242736 570587 1004688 280000 717612 896579 2260000 713235 670000 778265 1060010 1040000 2420000 713333 770000 1059318 860010 760000
410156 416015 386718 392577 3 2214846 2368720 1628144 282393 561506 1027541 280000 690298 903862 2310000 683824 730000 757325 1140010 1140000 2340000 716667 750000 1063170 850010 760000 2167970 2353750 1571928 250238 561506 1027541 280000 712781 898122 2270000 709559 690000 772138 1070010 1060000 2010000 713333 760000 1061426 860010 760000
410156 416015 392577 398437 3 2203126 2361071 1626003 282021 552423 1027541 280000 694991 903862 2320000 683824 710000 767397 1140010 1140000 2270000 716667 760000 1064427 850010 760000 2167970 2349901 1583365 257611 552423 1027541 280000 711885 899621 2260000 709559 690000 768996 1070010 1070000 2010000 716667 760000 1060534 850010 760000
416015 421875 386718 392577 3 2214846 2365555 1641009 290631 561506 1004688 280000 688724 905198 2300000 676471 730000 759414 1160010 1150000 2330000 723333 750000 1058688 830010 760000 2156250 2346972 1569888 249913 561506 1004688 280000 716873 898122 2260000 713235 670000 777417 1060010 1040000 2420000 713333 760000 1062481 860010 760000
416015 421875 392577 398437 3 2203126 2357781 1638822 290244 552423 1004688 280000 693514 905198 2320000 683824 730000 765635 1140010 1140000 2270000 723333 760000 1060183 830010 760000 2156250 2342986 1581285 257272 552423 1004688 280000 716076 899621 2260000 713235 690000 776472 1060010 1050000 2420000 720000 760000 1059823 840010 760000
398437 404296 398437 404296 3 2191408 2360470 1599286 265868 543341 1073246 280000 702169 901075 2300000 694853 710000 774150 1110010 1120000 2170000 716667 760000 1060079 850010 760000 2191408 2360470 1599286 265868 543341 1073246 280000 702169 901075 2300000 694853 710000 774150 1110010 1120000 2170000 716667 760000 1060079 850010 760000
404296 410156 398437 404296 3 2191408 2356961 1611407 273656 543341 1050392 280000 700943 902489 2300000 691176 710000 773386 1120010 1120000 2170000 716667 760000 1063014 850010 760000 2179688 2353234 1597198 265521 543341 1050392 280000 706573 901075 2280000 702206 690000 774186 1090010 1080000 2030000 716667 760000 1061398 850010 760000
404296 410156 404296 410156 3 2179688 2349594 1609276 273294 534258 1050392 280000 705444 902489 2290000 702206 720000 772318 1090010 1090000 2040000 716667 760000 1064180 850010 760000 2179688 2349594 1609276 273294 534258 1050392 280000 705444 902489 2290000 702206 720000 772318 1090010 1090000 2040000 716667 760000 1064180 850010 760000
410156 416015 398437 404296 3 2191408 2353496 1623845 281647 543341 1027541 280000 699639 903862 2300000 691176 710000 772438 1120010 1120000 2180000 716667 750000 1065962 850010 760000 2167970 2346088 1595094 265171 543341 1027541 280000 710921 901075 2260000 709559 690000 767801 1070010 1070000 2010000 716667 760000 1062716 850010 760000
410156 416015 404296 410156 3 2179688 2345997 1621670 281270 534258 1027541 280000 704240 903862 2280000 698529 710000 774209 1100010 1100000 2040000 716667 750000 1067125 850010 760000 2167970 2342314 1607128 272929 534258 1027541 280000 709892 902489 2260000 709559 690000 766498 1070010 1070000 2010000 716667 760000 1065447 850010 760000
416015 421875 398437 404296 3 2191408 2350077 1636618 289853 543341 1004688 280000 698261 905198 2290000 691176 710000 771385 1120010 1120000 2180000 723333 750000 1061677 830010 760000 2156250 2339036 1592972 264819 543341 1004688 280000 715212 901075 2260000 713235 690000 773790 1060010 1060000 2410000 716667 760000 1064034 850010 760000
416015 421875 404296 410156 3 2179688 2342445 1634396 289460 534258 1004688 280000 702963 905198 2280000 694853 710000 776354 1110010 1100000 2050000 723333 750000 1063171 830010 760000 2156250 2335124 1604963 272562 534258 1004688 280000 714286 902489 2250000 709559 690000 777202 1070010 1060000 2410000 716667 760000 1066580 850010 760000
410156 416015 410156 416015 3 2167970 2338581 1619477 280890 525177 1027541 280000 708790 903862 2260000 709559 690000 765085 1070010 1070000 2010000 716667 750000 1068565 850010 760000 2167970 2338581 1619477 280890 525177 1027541 280000 708790 903862 2260000 709559 690000 765085 1070010 1070000 2010000 716667 750000 1068565 850010 760000
416015 421875 410156 416015 3 2167970 2334892 1632156 289063 525177 1004688 280000 707617 905198 2260000 705882 690000 770386 1080010 1070000 2010000 723333 750000 1064665 830010 760000 2156250 2331252 1617266 280506 525177 1004688 280000 713287 903862 2250000 709559 690000 773119 1070010 1070000 2400000 716667 750000 1069694 850010 760000
416015 421875 416015 421875 3 2156250 2327422 1629898 288663 516094 1004688 280000 712220 905198 2250000 709559 690000 771389 1070010 1070000 2390000 723333 750000 1066159 830010 760000 2156250 2327422 1629898 288663 516094 1004688 280000 712220 905198 2250000 709559 690000 771389 1070010 1070000 2390000 723333 750000 1066159 830010 760000
421875 427734 375000 380859 3 2238282 2382670 1658635 299889 579669 981837 280000 675892 900469 2310000 669118 750000 734518 1180010 1170000 2010000 723333 770000 1047679 830010 760000 2144532 2344570 1545951 235432 579669 981837 280000 723329 901757 2280000 709559 690000 799145 1070010 1070000 2430000 713333 770000 1068316 860010 760000
421875 427734 380859 386718 3 2226564 2370401 1656436 299492 570587 981837 280000 682136 906496 2300000 680147 730000 745216 1150010 1160000 2380000 723333 780000 1058137 830010 760000 2144532 2344458 1556758 242422 570587 981837 280000 721540 896579 2270000 709559 680000 793257 1070010 1060000 2420000 713333 770000 1060549 860010 760000
427734 433593 375000 380859 3 2238282 2384311 1672306 308616 579669 958987 280000 672608 895598 2290000 672794 750000 726685 1170010 1170000 2010000 723333 770000 1040372 830010 760000 2132814 2334069 1543957 235128 579669 958987 280000 728328 908834 2280000 713235 690000 804391 1060010 1060000 2380000 713333 770000 1081871 860010 760000
427734 433593 380859 386718 3 2226564 2369392 1670058 308201 570587 958987 280000 679710 905057 2300000 672794 760000 744837 1170010 1160000 2370000 723333 780000 1056159 830010 760000 2132814 2336196 1554725 242105 570587 958987 280000 725940 899609 2260000 720588 680000 786407 1040010 1040000 2380000 713333 770000 1068134 860010 760000
421875 427734 386718 392577 3 2214846 2362441 1654219 299091 561506 981837 280000 687062 906496 2300000 680147 730000 755014 1150010 1160000 2330000 723333 750000 1060636 830010 760000 2144532 2340302 1567833 249586 561506 981837 280000 720899 898122 2260000 709559 680000 791920 1070010 1060000 2420000 713333 760000 1063647 860010 760000
427734 433593 386718 392577 3 2214846 2359380 1667793 307783 561506 958987 280000 685314 907760 2300000 680147 730000 753595 1150010 1160000 2330000 723333 750000 1062532 830010 760000 2132814 2333747 1565760 249256 561506 958987 280000 724857 898122 2250000 720588 680000 784011 1040010 1040000 2380000 716667 760000 1063556 850010 760000
421875 427734 392577 398437 3 2203126 2354541 1651985 298687 552423 981837 280000 691951 906496 2320000 676471 730000 767783 1160010 1150000 2260000 723333 760000 1062131 830010 760000 2144532 2336177 1579189 256931 552423 981837 280000 720202 899621 2260000 709559 670000 791125 1070010 1060000 2420000 716667 760000 1063171 850010 760000
427734 433593 392577 398437 3 2203126 2351353 1665509 307362 552423 958987 280000 690303 907760 2320000 680147 730000 763124 1150010 1160000 2260000 723333 760000 1064026 830010 760000 2132814 2329478 1577074 256587 552423 958987 280000 724262 899621 2250000 713235 680000 794744 1060010 1040000 2370000 716667 760000 1065908 850010 760000
433593 439452 375000 380859 2 2238282 2238282 1686359 317587 0 0 0 786140 786140 2370000 723333 820000 859151 830010 820000 2370000 723333 820000 859151 830010 820000
433593 439452 380859 386718 3 2226564 2370670 1684061 317154 570587 936137 280000 676524 900589 2290000 680147 750000 735682 1150010 1150000 2360000 723333 770000 1049818 830010 760000 2121096 2325955 1552674 241786 570587 936137 280000 730878 906124 2260000 720588 670000 793204 1040010 1040000 2300000 713333 770000 1080613 860010 760000
439452 445312 375000 386718 2 2226564 2226564 1698463 326362 0 0 0 788991 788991 2370000 723333 820000 866108 830010 820000 2370000 723333 820000 866108 830010 820000
433593 439452 386718 392577 3 2214846 2356376 1681745 316718 561506 936137 280000 683473 908989 2310000 672794 730000 753427 1170010 1170000 2320000 723333 780000 1064451 830010 760000 2121096 2327312 1563669 248923 561506 936137 280000 728741 898122 2240000 724265 660000 781140 1030010 1020000 2310000 713333 760000 1068978 860010 760000
433593 439452 392577 398437 3 2203126 2348221 1679410 316278 552423 936137 280000 688565 908989 2320000 672794 730000 762683 1170010 1170000 2260000 723333 760000 1065871 830010 760000 2121096 2322897 1574943 256241 552423 936137 280000 728251 899621 2230000 727941 660000 773611 1020010 1020000 2300000 716667 760000 1068307 850010 760000
439452 445312 386718 392577 3 2214846 2356470 1696094 325907 561506 913283 280000 680631 906042 2320000 672794 730000 748278 1170010 1170000 2320000 726667 780000 1057487 820010 760000 2109376 2318110 1561561 248587 561506 913283 280000 733393 902824 2250000 727941 670000 781672 1020010 1010000 2210000 713333 760000 1077050 860010 760000
439452 445312 392577 398437 3 2203126 2345148 1693706 325448 552423 913283 280000 686733 910187 2310000 669118 730000 762142 1180010 1180000 2260000 726667 760000 1065286 820010 760000 2109376 2316438 1572793 255891 552423 913283 280000 732165 899621 2240000 727941 660000 779852 1020010 1010000 2210000 716667 760000 1069626 850010 760000
421875 427734 398437 404296 3 2191408 2346707 1649733 298280 543341 981837 280000 696799 906496 2290000 691176 710000 770226 1120010 1120000 2180000 723333 750000 1063625 830010 760000 2144532 2332087 1590832 264463 543341 981837 280000 719441 901075 2260000 713235 670000 783314 1060010 1060000 2410000 716667 760000 1065353 850010 760000
427734 433593 398437 404296 3 2191408 2343388 1663208 306937 543341 958987 280000 695253 907760 2310000 687500 710000 769041 1130010 1130000 2180000 723333 760000 1065520 830010 760000 2132814 2325243 1588675 264104 543341 958987 280000 723605 901075 2250000 713235 680000 791300 1060010 1050000 2370000 716667 760000 1068198 850010 760000
421875 427734 404296 410156 3 2179688 2338941 1647463 297869 534258 981837 280000 701604 906496 2280000 694853 710000 771595 1110010 1100000 2050000 723333 750000 1065119 830010 760000 2144532 2328032 1602779 272191 534258 981837 280000 718619 902489 2250000 713235 670000 781889 1060010 1060000 2410000 716667 760000 1067711 850010 760000
427734 433593 404296 410156 3 2179688 2335488 1660888 306509 534258 958987 280000 700164 907760 2280000 691176 710000 774783 1120010 1100000 2060000 723333 740000 1067014 830010 760000 2132814 2321043 1600578 271817 534258 958987 280000 722889 902489 2250000 713235 680000 789224 1060010 1050000 2360000 716667 760000 1070478 850010 760000
433593 439452 398437 404296 3 2191408 2340125 1677058 315835 543341 936137 280000 693619 908989 2310000 683824 730000 767744 1140010 1140000 2180000 723333 760000 1067365 830010 760000 2121096 2318514 1586501 263743 543341 936137 280000 727700 901075 2240000 724265 660000 780074 1030010 1020000 2300000 716667 760000 1070489 850010 760000
433593 439452 404296 410156 3 2179688 2332089 1674686 315389 534258 936137 280000 698637 908989 2280000 691176 710000 772712 1120010 1100000 2070000 726667 740000 1066654 820010 760000 2121096 2314163 1598359 271440 534258 936137 280000 727093 902489 2230000 724265 680000 779399 1030010 1020000 2300000 716667 760000 1072609 850010 760000
439452 445312 398437 404296 3 2191408 2336919 1691300 324986 543341 913283 280000 691894 910187 2310000 683824 740000 766251 1140010 1140000 2190000 726667 760000 1066868 820010 760000 2109376 2311902 1584307 263378 543341 913283 280000 731723 901075 2230000 735294 660000 768337 1000010 1010000 2210000 716667 760000 1071808 850010 760000
439452 445312 404296 410156 3 2179688 2328746 1688875 324520 534258 913283 280000 697019 910187 2270000 691176 710000 770500 1120010 1100000 2070000 726667 740000 1068451 820010 760000 2109376 2307397 1596121 271060 534258 913283 280000 731227 902489 2230000 735294 660000 767043 1000010 1010000 2210000 716667 760000 1073928 850010 760000
421875 427734 410156 416015 3 2167970 2331251 1645175 297455 525177 981837 280000 706363 906496 2260000 705882 700000 768736 1080010 1080000 2010000 723333 750000 1066613 830010 760000 2144532 2324016 1615037 280119 525177 981837 280000 717727 903862 2260000 709559 670000 788137 1070010 1060000 2400000 716667 750000 1070821 850010 760000
427734 433593 410156 416015 3 2167970 2327659 1658550 306077 525177 958987 280000 705030 907760 2260000 702206 720000 770975 1090010 1080000 2010000 723333 750000 1068508 830010 760000 2132814 2316880 1612790 279730 525177 958987 280000 722105 903862 2240000 713235 680000 788285 1060010 1040000 2360000 716667 750000 1073698 850010 760000
421875 427734 416015 421875 3 2156250 2323638 1642869 297039 516094 981837 280000 711074 906496 2250000 709559 690000 769900 1070010 1070000 2390000 723333 750000 1068107 830010 760000 2144532 2320042 1627622 288260 516094 981837 280000 716767 905198 2260000 709559 700000 786125 1070010 1070000 2390000 723333 750000 1067653 830010 760000
427734 433593 416015 421875 3 2156250 2319903 1656193 305642 516094 958987 280000 709851 907760 2250000 709559 690000 768287 1070010 1070000 2380000 723333 750000 1070003 830010 760000 2132814 2312756 1625328 287854 516094 958987 280000 721257 905198 2240000 713235 680000 787239 1060010 1040000 2350000 723333 750000 1069821 830010 760000
433593 439452 410156 416015 3 2167970 2324120 1672296 314938 525177 936137 280000 703612 908989 2260000 702206 720000 766153 1090010 1090000 2010000 723333 740000 1070353 830010 760000 2121096 2309848 1610525 279337 525177 936137 280000 726420 903862 2230000 724265 680000 777588 1030010 1020000 2300000 716667 750000 1075571 850010 760000
433593 439452 416015 421875 3 2156250 2316220 1669886 314485 516094 936137 280000 708544 908989 2250000 705882 690000 773288 1080010 1070000 2380000 723333 750000 1071847 830010 760000 2121096 2305571 1623014 287444 516094 936137 280000 725684 905198 2220000 724265 680000 776101 1030010 1030000 2300000 723333 750000 1071570 830010 760000
439452 445312 410156 416015 3 2167970 2320636 1686430 324050 525177 913283 280000 702106 910187 2260000 698529 710000 767487 1100010 1100000 2010000 726667 740000 1070032 820010 760000 2109376 2302927 1608240 278941 525177 913283 280000 730666 903862 2220000 735294 660000 765631 1000010 1010000 2210000 716667 760000 1076812 850010 760000
439452 445312 416015 421875 3 2156250 2312590 1683966 323576 516094 913283 280000 707152 910187 2250000 705882 690000 771412 1080010 1080000 2370000 726667 750000 1071615 820010 760000 2109376 2298492 1620682 287031 516094 913283 280000 730046 905198 2220000 735294 660000 764723 1000010 1010000 2210000 723333 750000 1073064 830010 760000
445312 457031 375000 386718 2 2226564 2226564 1728523 345581 0 0 0 778609 778609 2350000 726667 820000 835109 820010 810000 2350000 726667 820000 835109 820010 810000
445312 451171 386718 392577 2 2214846 2214846 1710852 335358 0 0 0 791766 791766 2360000 726667 830000 870220 820010 820000 2360000 726667 830000 870220 820010 820000
445312 451171 392577 398437 3 2203126 2342137 1708409 334879 552423 890433 280000 684799 911353 2310000 669118 730000 759955 1180010 1170000 2260000 726667 750000 1067036 820010 760000 2097658 2310112 1570625 255538 552423 890433 280000 736000 899621 2260000 735294 670000 773518 1000010 980000 2070000 716667 760000 1070944 850010 760000
451171 457031 386718 398437 2 2203126 2203126 1723541 344585 0 0 0 794472 794472 2360000 726667 800000 876309 820010 820000 2360000 726667 800000 876309 820010 820000
457031 468750 375000 398437 2 2203126 2203126 1755162 364867 0 0 0 784285 784285 2350000 726667 830000 847451 820010 810000 2350000 726667 830000 847451 820010 810000
445312 451171 398437 404296 3 2191408 2333776 1705947 334396 543341 890433 280000 690068 911353 2310000 676471 740000 766559 1160010 1160000 2190000 726667 760000 1068618 820010 760000 2097658 2305420 1582096 263011 543341 890433 280000 735668 901075 2250000 738971 670000 766229 990010 990000 2070000 716667 760000 1073126 850010 760000
445312 451171 404296 410156 3 2179688 2325465 1703466 333910 534258 890433 280000 695304 911353 2280000 691176 710000 768534 1120010 1120000 2080000 726667 770000 1070200 820010 760000 2097658 2300756 1593864 270677 534258 890433 280000 735285 902489 2250000 738971 670000 765771 990010 990000 2080000 716667 760000 1075246 850010 760000
451171 457031 398437 404296 3 2191408 2330697 1721022 344081 543341 867579 280000 688142 912490 2300000 672794 730000 765711 1170010 1160000 2190000 726667 760000 1070381 820010 760000 2085938 2299071 1579866 262640 543341 867579 280000 739531 901075 2260000 731618 670000 789191 1010010 1000000 2420000 716667 760000 1074444 850010 760000
451171 457031 404296 410156 3 2179688 2322248 1718482 343574 534258 867579 280000 693491 912490 2290000 687500 720000 768540 1130010 1120000 2090000 726667 770000 1071905 820010 760000 2085938 2294244 1591589 270290 534258 867579 280000 739263 902489 2260000 738971 670000 776240 990010 1000000 2410000 716667 760000 1076564 850010 760000
445312 451171 410156 416015 3 2167970 2317213 1700965 333420 525177 890433 280000 700504 911353 2260000 694853 710000 770380 1110010 1100000 2010000 726667 740000 1071782 820010 760000 2097658 2296125 1605937 278541 525177 890433 280000 734840 903862 2250000 738971 670000 764377 990010 990000 2090000 716667 760000 1077900 850010 760000
445312 451171 416015 421875 3 2156250 2309020 1698445 332926 516094 890433 280000 705666 911353 2250000 702206 720000 773910 1090010 1080000 2360000 726667 750000 1073364 820010 760000 2097658 2291528 1618330 286614 516094 890433 280000 734337 905198 2240000 738971 660000 762983 990010 990000 2090000 716667 750000 1081142 850010 760000
451171 457031 410156 416015 3 2167970 2313852 1715923 343062 525177 867579 280000 698806 912490 2260000 694853 710000 768038 1110010 1100000 2010000 726667 740000 1073487 820010 760000 2085938 2289449 1603614 278138 525177 867579 280000 738936 903862 2260000 738971 670000 776315 990010 1000000 2410000 716667 760000 1078986 850010 760000
451171 457031 416015 421875 3 2156250 2305511 1713343 342546 516094 867579 280000 704086 912490 2250000 698529 720000 775066 1100010 1090000 2360000 726667 740000 1075069 820010 760000 2085938 2284684 1615959 286194 516094 867579 280000 738554 905198 2260000 731618 670000 788412 1010010 1000000 2400000 716667 750000 1082223 850010 760000
457031 462890 398437 404296 2 2191408 2191408 1736537 354050 0 0 0 797105 797105 2350000 726667 800000 882683 820010 810000 2350000 726667 800000 882683 820010 810000
457031 462890 404296 410156 3 2179688 2319100 1733937 353520 534258 844729 280000 691570 913598 2290000 683824 730000 767592 1140010 1140000 2090000 726667 760000 1074138 820010 760000 2074220 2287873 1589294 269901 534258 844729 280000 743157 902489 2250000 742647 670000 774261 980010 980000 2410000 716667 760000 1077883 850010 760000
462890 468750 398437 410156 2 2179688 2179688 1749856 363764 0 0 0 799675 799675 2350000 726667 810000 888259 820010 800000 2350000 726667 810000 888259 820010 800000
457031 462890 410156 416015 3 2167970 2310560 1731317 352985 525177 844729 280000 697002 913598 2260000 694853 710000 765539 1110010 1100000 2010000 726667 740000 1075720 820010 760000 2074220 2282907 1601272 277732 525177 844729 280000 742950 903862 2240000 738971 660000 779281 990010 980000 2410000 716667 760000 1080088 850010 760000
457031 462890 416015 421875 3 2156250 2302070 1728676 352447 516094 844729 280000 702403 913598 2250000 694853 720000 775975 1110010 1100000 2350000 726667 750000 1077350 820010 760000 2074220 2277971 1613568 285771 516094 844729 280000 742690 905198 2240000 738971 660000 779113 990010 970000 2400000 716667 750000 1083496 850010 760000
462890 468750 410156 416015 3 2167970 2307339 1747172 363206 525177 821875 280000 695093 914678 2260000 691176 710000 768920 1120010 1100000 2010000 726667 770000 1077340 820010 760000 2062500 2276508 1598911 277322 525177 821875 280000 746876 903862 2230000 746324 660000 769950 970010 970000 2410000 716667 760000 1081261 850010 760000
462890 468750 416015 421875 3 2156250 2298698 1744468 362644 516094 821875 280000 700616 914678 2240000 694853 720000 771729 1110010 1100000 2340000 726667 750000 1079065 820010 760000 2062500 2271394 1611157 285344 516094 821875 280000 746742 905198 2220000 746324 660000 770041 970010 970000 2400000 716667 750000 1084539 850010 760000
421875 427734 421875 427734 3 2144532 2316112 1640544 296618 507012 981837 280000 715732 906496 2250000 705882 700000 789128 1080010 1070000 2390000 723333 750000 1069601 830010 760000 2144532 2316112 1640544 296618 507012 981837 280000 715732 906496 2250000 705882 700000 789128 1080010 1070000 2390000 723333 750000 1069601 830010 760000
427734 433593 421875 427734 3 2144532 2312229 1653817 305204 507012 958987 280000 714620 907760 2250000 705882 700000 784706 1080010 1080000 2380000 723333 750000 1071497 830010 760000 2132814 2308675 1638200 296194 507012 958987 280000 720333 906496 2230000 713235 680000 786082 1060010 1040000 2350000 723333 750000 1071888 830010 760000
427734 433593 427734 433593 3 2132814 2304641 1651422 304762 497931 958987 280000 719337 907760 2240000 713235 680000 784807 1060010 1050000 2350000 723333 750000 1073906 830010 760000 2132814 2304641 1651422 304762 497931 958987 280000 719337 907760 2240000 713235 680000 784807 1060010 1050000 2350000 723333 750000 1073906 830010 760000
433593 439452 421875 427734 3 2144532 2308396 1667458 314027 507012 936137 280000 713428 908989 2250000 702206 700000 788110 1090010 1080000 2380000 723333 740000 1073341 830010 760000 2121096 2301335 1635837 295767 507012 936137 280000 724876 906496 2220000 720588 680000 779384 1040010 1030000 2290000 723333 750000 1073518 830010 760000
433593 439452 427734 433593 3 2132814 2300654 1665010 313566 497931 936137 280000 718262 908989 2240000 713235 700000 783411 1060010 1060000 2340000 726667 740000 1073125 820010 760000 2121096 2297144 1649008 304317 497931 936137 280000 723997 907760 2220000 724265 680000 772779 1030010 1030000 2290000 723333 750000 1075413 830010 760000
439452 445312 421875 427734 3 2144532 2304617 1681483 323099 507012 913283 280000 712153 910187 2240000 705882 700000 780659 1080010 1080000 2370000 726667 740000 1073197 820010 760000 2109376 2294096 1633454 295336 507012 913283 280000 729356 906496 2220000 727941 680000 776803 1020010 1010000 2210000 723333 750000 1075012 830010 760000
439452 445312 427734 433593 3 2132814 2296719 1678980 322618 497931 913283 280000 717106 910187 2230000 713235 700000 780089 1060010 1060000 2340000 723333 740000 1077560 830010 760000 2109376 2289743 1646574 303867 497931 913283 280000 728597 907760 2220000 727941 680000 775649 1020010 1010000 2210000 723333 750000 1076908 830010 760000
433593 439452 433593 439452 3 2121096 2292999 1662542 313101 488849 936137 280000 723042 908989 2210000 724265 680000 770943 1030010 1020000 2290000 726667 740000 1074707 820010 760000 2121096 2292999 1662542 313101 488849 936137 280000 723042 908989 2210000 724265 680000 770943 1030010 1020000 2290000 726667 740000 1074707 820010 760000
439452 445312 433593 439452 3 2121096 2288903 1676457 322134 488849 913283 280000 722008 910187 2210000 724265 680000 768989 1030010 1020000 2290000 723333 740000 1079054 830010 760000 2109376 2285435 1660054 312633 488849 913283 280000 727764 908989 2220000 727941 680000 771612 1020010 1010000 2210000 723333 740000 1078752 830010 760000
439452 445312 439452 445312 3 2109376 2281174 1673913 321645 479766 913283 280000 726856 910187 2210000 727941 680000 769835 1020010 1010000 2210000 723333 740000 1080549 830010 760000 2109376 2281174 1673913 321645 479766 913283 280000 726856 910187 2210000 727941 680000 769835 1020010 1010000 2210000 723333 740000 1080549 830010 760000
445312 451171 421875 427734 3 2144532 2300895 1695904 332428 507012 890433 280000 710785 911353 2240000 705882 690000 778508 1080010 1080000 2370000 726667 740000 1074946 820010 760000 2097658 2286968 1631053 294902 507012 890433 280000 733767 906496 2230000 738971 660000 761476 990010 990000 2090000 723333 750000 1076506 830010 760000
445312 451171 427734 433593 3 2132814 2292840 1693344 331926 497931 890433 280000 715860 911353 2230000 709559 700000 781385 1070010 1060000 2340000 723333 740000 1080263 830010 760000 2097658 2282448 1644120 303414 497931 890433 280000 733131 907760 2230000 735294 660000 768306 1000010 980000 2100000 723333 750000 1078402 830010 760000
451171 457031 421875 427734 3 2144532 2297233 1710744 342026 507012 867579 280000 709327 912490 2240000 702206 690000 782583 1090010 1080000 2360000 726667 750000 1076651 820010 760000 2085938 2279955 1628630 294464 507012 867579 280000 738107 906496 2250000 731618 670000 786627 1010010 1000000 2390000 723333 750000 1078001 830010 760000
451171 457031 427734 433593 3 2132814 2289020 1708124 341503 497931 867579 280000 714526 912490 2220000 709559 700000 777996 1070010 1070000 2330000 730000 730000 1075737 810010 760000 2085938 2275264 1641645 302958 497931 867579 280000 737596 907760 2250000 731618 670000 784343 1010010 1000000 2390000 723333 750000 1079896 830010 760000
445312 451171 433593 439452 3 2121096 2284863 1690763 331420 488849 890433 280000 720887 911353 2220000 720588 680000 774253 1040010 1030000 2290000 723333 740000 1081573 830010 760000 2097658 2277971 1657546 312161 488849 890433 280000 732424 908989 2220000 735294 660000 767458 1000010 980000 2100000 723333 740000 1080246 830010 760000
445312 451171 439452 445312 3 2109376 2276966 1688161 330910 479766 890433 280000 725863 911353 2210000 727941 680000 768553 1020010 1010000 2220000 723333 740000 1082998 830010 760000 2097658 2273540 1671349 321152 479766 890433 280000 731644 910187 2230000 738971 670000 759703 990010 990000 2120000 723333 740000 1082043 830010 760000
451171 457031 433593 439452 3 2121096 2280879 1705483 340975 488849 867579 280000 719680 912490 2210000 720588 700000 772706 1040010 1030000 2290000 730000 740000 1077407 810010 760000 2085938 2270613 1655017 311684 488849 867579 280000 737018 908989 2240000 731618 670000 783686 1010010 1000000 2380000 723333 740000 1081741 830010 760000
451171 457031 439452 445312 3 2109376 2272812 1702821 340442 479766 867579 280000 724787 912490 2200000 727941 680000 767139 1020010 1010000 2220000 730000 730000 1079077 810010 760000 2085938 2266005 1668763 320655 479766 867579 280000 736370 910187 2240000 738971 670000 771567 990010 1000000 2380000 723333 740000 1083537 830010 760000
457031 462890 421875 427734 3 2144532 2293637 1726015 351904 507012 844729 280000 707767 913598 2250000 702206 700000 780717 1090010 1090000 2350000 726667 750000 1078742 820010 760000 2074220 2273068 1626189 294023 507012 844729 280000 742369 906496 2230000 746324 660000 766257 970010 970000 2390000 723333 750000 1079495 830010 760000
457031 462890 427734 433593 3 2132814 2285264 1723333 351358 497931 844729 280000 713093 913598 2220000 709559 700000 776050 1070010 1070000 2330000 730000 730000 1076803 810010 760000 2074220 2268199 1639151 302497 497931 844729 280000 741987 907760 2230000 746324 660000 765626 970010 970000 2390000 723333 750000 1081390 830010 760000
462890 468750 421875 427734 3 2144532 2290109 1741743 362078 507012 821875 280000 706106 914678 2240000 698529 720000 782653 1100010 1100000 2350000 726667 750000 1080647 820010 760000 2062500 2266312 1623726 293577 507012 821875 280000 746550 906496 2220000 746324 650000 769971 970010 970000 2390000 723333 750000 1080989 830010 760000
462890 468750 427734 433593 3 2132814 2281575 1738996 361507 497931 821875 280000 711561 914678 2220000 709559 700000 773948 1070010 1070000 2330000 730000 730000 1077305 810010 760000 2062500 2261261 1636635 302033 497931 821875 280000 746300 907760 2220000 746324 650000 769808 970010 970000 2390000 723333 750000 1082884 830010 760000
457031 462890 433593 439452 3 2121096 2276957 1720630 350807 488849 844729 280000 718377 913598 2210000 713235 710000 782945 1060010 1040000 2290000 730000 730000 1078666 810010 760000 2074220 2263369 1652468 311204 488849 844729 280000 741540 908989 2230000 738971 670000 778033 990010 970000 2380000 723333 750000 1083235 830010 760000
457031 462890 439452 445312 3 2109376 2268719 1717905 350251 479766 844729 280000 723617 913598 2200000 727941 680000 765585 1020010 1010000 2220000 730000 730000 1080489 810010 760000 2074220 2258580 1666157 320154 479766 844729 280000 741027 910187 2220000 738971 670000 777222 990010 980000 2380000 723333 740000 1085031 830010 760000
462890 468750 433593 439452 3 2121096 2273100 1736228 360931 488849 821875 280000 716978 914678 2200000 713235 710000 777709 1060010 1050000 2280000 730000 730000 1079172 810010 760000 2062500 2256246 1649897 310720 488849 821875 280000 745988 908989 2210000 750000 650000 761151 960010 970000 2380000 723333 740000 1084729 830010 760000
462890 468750 439452 445312 3 2109376 2264689 1733438 360351 479766 821875 280000 722355 914678 2210000 727941 680000 763885 1020010 1010000 2220000 730000 740000 1081041 810010 760000 2062500 2251269 1663529 319649 479766 821875 280000 745612 910187 2210000 750000 650000 760788 960010 970000 2380000 723333 740000 1086525 830010 760000
445312 451171 445312 451171 3 2097658 2269159 1685539 330396 470685 890433 280000 730782 911353 2220000 738971 690000 761033 990010 1000000 2120000 723333 740000 1084267 830010 760000 2097658 2269159 1685539 330396 470685 890433 280000 730782 911353 2220000 738971 690000 761033 990010 1000000 2120000 723333 740000 1084267 830010 760000
451171 457031 445312 451171 3 2097658 2264830 1700138 339906 470685 867579 280000 729840 912490 2220000 731618 690000 769478 1010010 1000000 2130000 730000 740000 1080747 810010 760000 2085938 2261445 1682894 329877 470685 867579 280000 735642 911353 2230000 738971 670000 769318 990010 990000 2370000 723333 740000 1085576 830010 760000
451171 457031 451171 457031 3 2085938 2256936 1697433 339365 461602 867579 280000 734838 912490 2220000 738971 670000 767080 990010 990000 2360000 723333 740000 1088606 830010 760000 2085938 2256936 1697433 339365 461602 867579 280000 734838 912490 2220000 738971 670000 767080 990010 990000 2360000 723333 740000 1088606 830010 760000
457031 462890 445312 451171 3 2097658 2260560 1715159 349691 470685 844729 280000 728807 913598 2220000 735294 690000 760558 1000010 1000000 2130000 730000 730000 1082394 810010 760000 2074220 2253835 1680229 329355 470685 844729 280000 740437 911353 2220000 738971 670000 775284 990010 980000 2370000 723333 740000 1086803 830010 760000
457031 462890 451171 457031 3 2085938 2252482 1712390 349127 461602 844729 280000 733946 913598 2230000 738971 670000 767984 990010 1000000 2360000 730000 730000 1084078 810010 760000 2074220 2249139 1694706 338820 461602 844729 280000 739774 912490 2210000 738971 670000 774484 990010 970000 2370000 723333 740000 1089956 830010 760000
462890 468750 445312 451171 3 2097658 2256350 1730626 359767 470685 821875 280000 727685 914678 2210000 735294 690000 759004 1000010 1000000 2140000 730000 730000 1082689 810010 760000 2062500 2246334 1677542 328828 470685 821875 280000 745163 911353 2210000 750000 650000 760318 960010 970000 2370000 723333 740000 1088275 830010 760000
462890 468750 451171 457031 3 2085938 2248086 1727791 359177 461602 821875 280000 732968 914678 2220000 731618 690000 778605 1010010 1000000 2350000 730000 730000 1084602 810010 760000 2062500 2241444 1691957 338270 461602 821875 280000 744645 912490 2200000 750000 680000 759734 960010 970000 2370000 723333 740000 1091176 830010 760000
457031 462890 457031 462890 3 2074220 2244495 1709600 348558 452520 844729 280000 739026 913598 2210000 746324 670000 761213 970010 970000 2360000 730000 730000 1085748 810010 760000 2074220 2244495 1709600 348558 452520 844729 280000 739026 913598 2210000 746324 670000 761213 970010 970000 2360000 730000 730000 1085748 810010 760000
462890 468750 457031 462890 3 2074220 2239906 1724934 358583 452520 821875 280000 738196 914678 2200000 742647 670000 764768 980010 970000 2350000 730000 730000 1086375 810010 760000 2062500 2236603 1706786 347984 452520 821875 280000 744046 913598 2190000 750000 680000 759614 960010 970000 2360000 730000 730000 1087418 810010 760000
462890 468750 462890 468750 3 2062500 2231815 1722054 357985 443437 821875 280000 743368 914678 2190000 750000 680000 758831 960010 970000 2360000 730000 730000 1088333 810010 760000 2062500 2231815 1722054 357985 443437 821875 280000 743368 914678 2190000 750000 680000 758831 960010 970000 2360000 730000 730000 1088333 810010 760000
468750 492187 375000 398437 2 2203126 2203126 1824436 409302 0 0 0 764678 764678 2320000 730000 820000 788095 810010 790000 2320000 730000 820000 788095 810010 790000
468750 492187 398437 410156 2 2179688 2179688 1818571 407986 0 0 0 789678 789678 2320000 730000 800000 827150 810010 790000 2320000 730000 800000 827150 810010 790000
468750 480468 410156 416015 2 2167970 2167970 1780337 384586 0 0 0 802178 802178 2330000 730000 810000 873984 810010 800000 2330000 730000 810000 873984 810010 800000
468750 474609 416015 421875 2 2156250 2156250 1760733 373147 0 0 0 814679 814679 2340000 726667 790000 913981 820010 800000 2340000 726667 790000 913981 820010 800000
474609 480468 416015 421875 2 2156250 2156250 1777497 383972 0 0 0 804622 804622 2340000 730000 790000 893802 810010 800000 2340000 730000 790000 893802 810010 800000
480468 492187 410156 421875 2 2156250 2156250 1812618 406651 0 0 0 794810 794810 2320000 730000 810000 865562 810010 790000 2320000 730000 810000 865562 810010 790000
492187 515625 375000 421875 2 2156250 2156250 1889971 456600 0 0 0 775885 775885 2290000 736667 810000 802316 790010 780000 2290000 736667 810000 802316 790010 780000
468750 474609 421875 427734 3 2144532 2286656 1757941 372555 507012 799025 280000 704333 915731 2240000 694853 720000 783232 1110010 1100000 2340000 726667 750000 1082227 820010 760000 2050782 2259698 1621244 293129 507012 799025 280000 750642 906496 2210000 757353 660000 754346 940010 970000 2380000 723333 750000 1082578 830010 760000
468750 474609 427734 433593 3 2132814 2277959 1755127 371959 497931 799025 280000 709920 915731 2220000 705882 700000 778251 1080010 1070000 2320000 730000 750000 1078306 810010 760000 2050782 2254461 1634099 301565 497931 799025 280000 750527 907760 2210000 757353 660000 755537 940010 970000 2370000 723333 750000 1084616 830010 760000
474609 480468 421875 427734 2 2144532 2144532 1774635 383354 0 0 0 816967 816967 2340000 730000 790000 913267 810010 800000 2340000 730000 790000 913267 810010 800000
474609 480468 427734 433593 3 2132814 2274420 1771751 382731 497931 776175 280000 708167 916759 2220000 705882 700000 775815 1080010 1080000 2320000 730000 760000 1079569 810010 760000 2039064 2247805 1631542 301093 497931 776175 280000 754663 907760 2190000 761029 640000 749892 930010 970000 2320000 723333 750000 1086801 830010 760000
468750 474609 433593 439452 3 2121096 2269315 1752292 371358 488849 799025 280000 715472 915731 2200000 713235 700000 774440 1060010 1050000 2280000 730000 730000 1079605 810010 760000 2050782 2249255 1647306 310232 488849 799025 280000 750353 908989 2200000 757353 660000 756266 940010 970000 2360000 723333 740000 1086607 830010 760000
474609 480468 433593 439452 3 2121096 2265606 1768845 382103 488849 776175 280000 713859 916759 2190000 713235 700000 772154 1060010 1050000 2280000 730000 730000 1080595 810010 760000 2039064 2242403 1644693 309740 488849 776175 280000 754630 908989 2190000 764706 640000 743362 920010 970000 2310000 723333 740000 1088646 830010 760000
468750 474609 439452 445312 3 2109376 2260729 1749433 370752 479766 799025 280000 720988 915731 2200000 724265 700000 769208 1030010 1020000 2230000 730000 740000 1081479 810010 760000 2050782 2244084 1660880 319140 479766 799025 280000 750118 910187 2190000 757353 660000 754351 940010 970000 2360000 723333 740000 1088554 830010 760000
474609 480468 439452 445312 3 2109376 2256842 1765916 381470 479766 776175 280000 719517 916759 2200000 724265 700000 765212 1030010 1020000 2230000 730000 740000 1082266 810010 760000 2039064 2237032 1658209 318627 479766 776175 280000 754541 910187 2180000 764706 650000 743584 920010 970000 2310000 723333 740000 1090442 830010 760000
480468 492187 421875 433593 2 2132814 2132814 1806574 405295 0 0 0 819199 819199 2330000 733333 790000 898189 800010 790000 2330000 733333 790000 898189 800010 790000
480468 486327 433593 439452 3 2121096 2261977 1785911 393181 488849 753325 280000 712129 917762 2190000 713235 700000 769781 1060010 1050000 2280000 733333 730000 1076626 800010 760000 2027346 2235700 1642058 309244 488849 753325 280000 758815 908989 2180000 764706 640000 751529 920010 970000 2240000 723333 740000 1090140 830010 760000
480468 486327 439452 445312 3 2109376 2253033 1782908 392520 479766 753325 280000 717933 917762 2190000 720588 700000 766377 1040010 1030000 2230000 730000 740000 1083770 810010 760000 2027346 2230123 1655516 318110 479766 753325 280000 758874 910187 2180000 764706 640000 749862 920010 970000 2240000 723333 750000 1091936 830010 760000
486327 492187 433593 439452 2 2121096 2121096 1803517 404609 0 0 0 821377 821377 2330000 733333 770000 917803 800010 790000 2330000 733333 770000 917803 800010 790000
486327 492187 439452 445312 3 2109376 2249309 1800437 403918 479766 730471 280000 716230 918741 2190000 720588 700000 764022 1040010 1030000 2230000 733333 730000 1078847 800010 760000 2015626 2223366 1652800 317588 479766 730471 280000 763112 910187 2160000 768382 650000 747106 910010 970000 2380000 723333 740000 1093430 830010 760000
468750 474609 445312 451171 3 2097658 2252208 1746553 370142 470685 799025 280000 726462 915731 2210000 735294 690000 757342 1000010 1000000 2150000 730000 730000 1082904 810010 760000 2050782 2238952 1674833 328297 470685 799025 280000 749815 911353 2190000 757353 660000 752578 940010 970000 2360000 723333 740000 1090459 830010 760000
474609 480468 445312 451171 3 2097658 2248136 1762964 380833 470685 776175 280000 725137 916759 2200000 735294 680000 755609 1000010 1000000 2150000 730000 720000 1083293 810010 760000 2039064 2231697 1672102 327762 470685 776175 280000 754386 911353 2180000 761029 660000 750078 930010 970000 2310000 723333 740000 1092192 830010 760000
468750 474609 451171 457031 3 2085938 2243755 1743649 369527 461602 799025 280000 731892 915731 2220000 731618 690000 774510 1010010 1000000 2350000 730000 730000 1084823 810010 760000 2050782 2233862 1689186 337716 461602 799025 280000 749445 912490 2180000 757353 660000 752215 940010 970000 2360000 723333 740000 1093242 830010 760000
474609 480468 451171 457031 3 2085938 2239492 1759989 380190 461602 776175 280000 730718 916759 2210000 735294 690000 767196 1000010 1000000 2340000 730000 720000 1084964 810010 760000 2039064 2226399 1686392 337158 461602 776175 280000 754169 912490 2180000 764706 660000 745918 920010 970000 2310000 723333 740000 1094536 830010 760000
480468 486327 445312 451171 3 2097658 2244141 1779882 391853 470685 753325 280000 723703 917762 2210000 735294 690000 754518 1000010 1000000 2160000 730000 740000 1085440 810010 760000 2027346 2224578 1669349 327222 470685 753325 280000 758871 911353 2170000 764706 640000 750055 920010 970000 2240000 723333 740000 1093686 830010 760000
480468 486327 451171 457031 3 2085938 2235303 1776832 391182 461602 753325 280000 729439 917762 2210000 735294 690000 764494 1000010 1000000 2340000 730000 720000 1086467 810010 760000 2027346 2219066 1683576 336595 461602 753325 280000 758811 912490 2160000 768382 640000 741226 910010 970000 2240000 723333 740000 1095799 830010 760000
486327 492187 445312 451171 3 2097658 2240228 1797333 403221 470685 730471 280000 722154 918741 2210000 727941 700000 765698 1020010 1010000 2170000 733333 740000 1080795 800010 760000 2015626 2217604 1666572 326678 470685 730471 280000 763265 911353 2160000 772059 650000 741241 900010 970000 2380000 723333 740000 1095180 830010 760000
486327 492187 451171 457031 3 2085938 2231193 1794205 402520 461602 730471 280000 728048 918741 2200000 735294 690000 761765 1000010 1000000 2320000 733333 720000 1081431 800010 760000 2015626 2211872 1680736 336027 461602 730471 280000 763366 912490 2150000 772059 650000 741482 900010 970000 2370000 723333 740000 1096969 830010 760000
468750 474609 457031 462890 3 2074220 2235379 1740723 368906 452520 799025 280000 737272 915731 2200000 742647 670000 763609 980010 970000 2350000 730000 730000 1086743 810010 760000 2050782 2228818 1703951 347406 452520 799025 280000 748998 913598 2180000 761029 660000 745165 930010 970000 2350000 730000 730000 1088445 810010 760000
474609 480468 457031 462890 3 2074220 2230918 1756990 379542 452520 776175 280000 736254 916759 2200000 746324 670000 757536 970010 970000 2340000 730000 720000 1086890 810010 760000 2039064 2221145 1701092 346823 452520 776175 280000 753879 913598 2170000 764706 660000 744488 920010 970000 2310000 730000 730000 1090115 810010 760000
468750 474609 462890 468750 3 2062500 2227085 1737773 368281 443437 799025 280000 742601 915731 2180000 750000 680000 757811 960010 970000 2350000 730000 730000 1088341 810010 760000 2050782 2223822 1719151 357381 443437 799025 280000 748477 914678 2180000 761029 660000 744164 930010 970000 2340000 730000 730000 1089709 810010 760000
474609 480468 462890 468750 3 2062500 2222418 1753968 378889 443437 776175 280000 741742 916759 2180000 750000 670000 756735 960010 970000 2340000 730000 720000 1088263 810010 760000 2039064 2215935 1716224 356773 443437 776175 280000 753519 914678 2160000 764706 660000 744085 920010 970000 2300000 730000 730000 1091613 810010 760000
480468 486327 457031 462890 3 2074220 2226528 1773758 390505 452520 753325 280000 735134 917762 2190000 738971 690000 768468 990010 970000 2340000 730000 730000 1088137 810010 760000 2027346 2213594 1698210 346236 452520 753325 280000 758682 913598 2160000 768382 640000 741229 910010 970000 2250000 730000 730000 1091785 810010 760000
480468 486327 462890 468750 3 2062500 2217818 1770660 389823 443437 753325 280000 740786 917762 2180000 750000 670000 755597 960010 970000 2330000 730000 720000 1089164 810010 760000 2027346 2208162 1713274 356159 443437 753325 280000 758487 914678 2150000 768382 670000 741774 910010 970000 2360000 730000 730000 1093405 810010 760000
486327 492187 457031 462890 3 2074220 2222213 1791053 401813 452520 730471 280000 733907 918741 2190000 742647 690000 759099 980010 980000 2320000 733333 720000 1083459 800010 760000 2015626 2206173 1695304 345643 452520 730471 280000 763402 913598 2150000 775735 650000 732802 890010 970000 2370000 730000 740000 1093455 810010 760000
486327 492187 462890 468750 3 2062500 2213291 1787875 401100 443437 730471 280000 739728 918741 2180000 757353 670000 743734 940010 970000 2330000 733333 730000 1085244 800010 760000 2015626 2200511 1710300 355541 443437 730471 280000 763378 914678 2150000 775735 650000 732977 890010 970000 2360000 730000 730000 1095075 810010 760000
492187 515625 421875 445312 2 2109376 2109376 1876419 453326 0 0 0 823504 823504 2290000 736667 790000 875664 790010 780000 2290000 736667 790000 875664 790010 780000
492187 498046 445312 451171 2 2097658 2097658 1815337 414950 0 0 0 835408 835408 2320000 733333 780000 940863 800010 790000 2320000 733333 780000 940863 800010 790000
492187 498046 451171 457031 3 2085938 2227170 1812127 414216 461602 707621 280000 726536 919697 2200000 735294 690000 759808 1000010 1000000 2320000 733333 720000 1082405 800010 760000 2003908 2204828 1677872 335454 461602 707621 280000 767825 912490 2130000 775735 650000 735600 890010 970000 2370000 723333 740000 1098379 830010 760000
498046 503906 445312 457031 2 2085938 2085938 1830631 426292 0 0 0 837346 837346 2310000 733333 770000 945664 800010 780000 2310000 733333 770000 945664 800010 780000
492187 498046 457031 462890 3 2074220 2217982 1808893 413477 452520 707621 280000 732561 919697 2180000 742647 690000 756423 980010 980000 2320000 733333 720000 1084126 800010 760000 2003908 2198896 1692375 345046 452520 707621 280000 768031 913598 2120000 783088 650000 724049 870010 970000 2370000 723333 740000 1101455 830010 760000
492187 498046 462890 468750 3 2062500 2208843 1805633 412732 443437 707621 280000 738556 919697 2170000 750000 670000 752746 960010 970000 2320000 733333 730000 1085884 800010 760000 2003908 2192996 1707301 354918 443437 707621 280000 768182 914678 2120000 779412 650000 733575 880010 970000 2360000 730000 730000 1096745 810010 760000
498046 503906 457031 462890 3 2074220 2213839 1827312 425519 452520 684767 280000 731097 920631 2180000 742647 690000 753994 980010 970000 2310000 733333 720000 1085526 800010 760000 1992188 2191771 1689420 344443 452520 684767 280000 772564 913598 2090000 786765 630000 716985 860010 970000 2370000 723333 740000 1102746 830010 760000
498046 503906 462890 468750 3 2062500 2204480 1823966 424740 443437 684767 280000 737269 920631 2170000 750000 690000 750988 960010 970000 2320000 733333 730000 1087284 800010 760000 1992188 2185623 1704278 354289 443437 684767 280000 772894 914678 2080000 786765 630000 717762 860010 970000 2360000 730000 730000 1098415 810010 760000
503906 515625 445312 457031 2 2085938 2085938 1869490 451652 0 0 0 827608 827608 2300000 736667 780000 911233 790010 780000 2300000 736667 780000 911233 790010 780000
503906 509765 457031 462890 2 2074220 2074220 1846331 437954 0 0 0 839235 839235 2300000 736667 760000 942051 790010 760000 2300000 736667 760000 942051 790010 760000
503906 509765 462890 468750 3 2062500 2200211 1842895 437139 443437 661916 280000 735853 921543 2160000 750000 690000 748584 960010 970000 2310000 736667 730000 1081827 790010 760000 1980470 2178409 1701230 353656 443437 661916 280000 777506 914678 2040000 794118 640000 708274 840010 970000 2360000 730000 730000 1100085 810010 760000
509765 515625 457031 468750 2 2062500 2062500 1862457 449953 0 0 0 841085 841085 2300000 736667 760000 946802 790010 760000 2300000 736667 760000 946802 790010 760000
515625 562500 375000 421875 2 2156250 2156250 1890000 526687 0 0 0 740617 740617 2290000 706667 830000 746571 880010 780000 2290000 706667 830000 746571 880010 780000
515625 539062 421875 468750 2 2062500 2062500 1890000 490792 0 0 0 831526 831526 2290000 736667 780000 894788 790010 760000 2290000 736667 780000 894788 790010 760000
539062 562500 421875 468750 2 2062500 2062500 1890000 526687 0 0 0 795374 795374 2290000 743333 780000 835563 770010 760000 2290000 743333 780000 835563 770010 760000
468750 474609 468750 474609 3 2050782 2218882 1734800 367651 434356 799025 280000 747870 915731 2170000 757353 680000 750418 940010 970000 2340000 730000 730000 1089948 810010 760000 2050782 2218882 1734800 367651 434356 799025 280000 747870 915731 2170000 757353 680000 750418 940010 970000 2340000 730000 730000 1089948 810010 760000
474609 480468 468750 474609 3 2050782 2214001 1750922 378231 434356 776175 280000 747177 916759 2170000 757353 680000 750716 940010 970000 2330000 730000 730000 1090108 810010 760000 2039064 2210777 1731803 367016 434356 776175 280000 753077 915731 2160000 764706 660000 743644 920010 970000 2300000 730000 730000 1091635 810010 760000
474609 480468 474609 480468 3 2039064 2205673 1747852 377568 425275 776175 280000 752553 916759 2150000 768382 660000 734930 910010 970000 2300000 730000 730000 1091571 810010 760000 2039064 2205673 1747852 377568 425275 776175 280000 752553 916759 2150000 768382 660000 734930 910010 970000 2300000 730000 730000 1091571 810010 760000
480468 486327 468750 474609 3 2050782 2209183 1767538 389136 434356 753325 280000 746390 917762 2160000 757353 680000 750238 940010 970000 2330000 730000 720000 1090834 810010 760000 2027346 2202778 1728782 366376 434356 753325 280000 758216 915731 2150000 768382 670000 744876 910010 970000 2350000 730000 730000 1093607 810010 760000
480468 486327 474609 480468 3 2039064 2200629 1764391 388443 425275 753325 280000 751941 917762 2150000 768382 660000 734288 910010 970000 2300000 730000 720000 1092504 810010 760000 2027346 2197443 1744757 376900 425275 753325 280000 757867 916759 2150000 772059 660000 736520 900010 970000 2340000 730000 730000 1093551 810010 760000
486327 492187 468750 474609 3 2050782 2204434 1784674 400381 434356 730471 280000 745505 918741 2160000 757353 680000 749185 940010 970000 2320000 733333 720000 1086092 800010 760000 2015626 2194892 1725736 365730 434356 730471 280000 763281 915731 2140000 783088 650000 720833 870010 970000 2350000 730000 730000 1095428 810010 760000
486327 492187 474609 480468 3 2039064 2195650 1781447 399658 425275 730471 280000 751236 918741 2150000 764706 680000 741625 920010 970000 2290000 733333 720000 1088127 800010 760000 2015626 2189317 1741637 376226 425275 730471 280000 763113 916759 2130000 783088 650000 720606 870010 970000 2350000 730000 730000 1095533 810010 760000
480468 486327 480468 486327 3 2027346 2192164 1761219 387745 416193 753325 280000 757435 917762 2140000 772059 660000 736152 900010 970000 2340000 730000 720000 1093531 810010 760000 2027346 2192164 1761219 387745 416193 753325 280000 757435 917762 2140000 772059 660000 736152 900010 970000 2340000 730000 720000 1093531 810010 760000
486327 492187 480468 486327 3 2027346 2186944 1778195 398928 416193 730471 280000 756916 918741 2130000 775735 660000 727585 890010 970000 2330000 733333 720000 1089046 800010 760000 2015626 2183793 1758022 387041 416193 730471 280000 762867 917762 2130000 779412 670000 726431 880010 970000 2340000 730000 720000 1095398 810010 760000
486327 492187 486327 492187 3 2015626 2178323 1774917 398193 407110 730471 280000 762540 918741 2130000 783088 670000 722837 870010 970000 2340000 733333 720000 1091132 800010 760000 2015626 2178323 1774917 398193 407110 730471 280000 762540 918741 2130000 783088 670000 722837 870010 970000 2340000 733333 720000 1091132 800010 760000
492187 498046 468750 474609 3 2050782 2199761 1802349 411981 434356 707621 280000 744512 919697 2150000 761029 680000 740519 930010 970000 2320000 733333 710000 1086213 800010 760000 2003908 2187132 1722666 365080 434356 707621 280000 768266 915731 2110000 786765 650000 718775 860010 970000 2360000 730000 730000 1097449 810010 760000
492187 498046 474609 480468 3 2039064 2190741 1799039 411224 425275 707621 280000 750428 919697 2140000 764706 680000 743189 920010 970000 2290000 733333 710000 1088053 800010 760000 2003908 2181309 1738492 375546 425275 707621 280000 768284 916759 2110000 786765 650000 716623 860010 970000 2350000 730000 730000 1097181 810010 760000
498046 503906 468750 474609 3 2050782 2195169 1820595 423955 434356 684767 280000 743409 920631 2150000 761029 680000 739334 930010 970000 2310000 733333 710000 1087613 800010 760000 1992188 2179507 1719571 364424 434356 684767 280000 773164 915731 2070000 786765 660000 719601 860010 970000 2360000 730000 730000 1099472 810010 760000
498046 503906 474609 480468 3 2039064 2185910 1817197 423164 425275 684767 280000 749515 920631 2140000 768382 680000 734702 910010 970000 2290000 733333 710000 1089371 800010 760000 1992188 2173425 1735321 374861 425275 684767 280000 773374 916759 2070000 786765 660000 723444 860010 970000 2350000 730000 730000 1099214 810010 760000
492187 498046 480468 486327 3 2027346 2181791 1795703 410462 416193 707621 280000 756298 919697 2130000 775735 660000 727129 890010 970000 2320000 733333 720000 1088729 800010 760000 2003908 2175530 1754799 386331 416193 707621 280000 768230 917762 2100000 786765 650000 716909 860010 970000 2340000 730000 720000 1096822 810010 760000
492187 498046 486327 492187 3 2015626 2172914 1792340 409693 407110 707621 280000 762120 919697 2120000 779412 670000 729322 880010 970000 2320000 733333 720000 1090824 800010 760000 2003908 2169799 1771613 397451 407110 707621 280000 768100 918741 2100000 786765 650000 717164 860010 970000 2340000 730000 720000 1097696 810010 760000
498046 503906 480468 486327 3 2027346 2176709 1813774 422367 416193 684767 280000 755582 920631 2130000 775735 660000 726322 890010 970000 2320000 733333 720000 1091129 800010 760000 1992188 2167381 1751550 385616 416193 684767 280000 773519 917762 2070000 790441 660000 718137 850010 970000 2340000 730000 720000 1098863 810010 760000
498046 503906 486327 492187 3 2015626 2167571 1810323 421563 407110 684767 280000 761608 920631 2110000 786765 670000 716023 860010 970000 2320000 733333 710000 1091458 800010 760000 1992188 2161379 1768282 396704 407110 684767 280000 773594 918741 2070000 794118 660000 709888 840010 970000 2340000 730000 720000 1099366 810010 760000
503906 509765 468750 474609 3 2050782 2190666 1839433 436318 434356 661916 280000 742182 921543 2150000 761029 680000 737845 930010 970000 2300000 736667 730000 1083595 790010 760000 1980470 2172030 1716450 363762 434356 661916 280000 777967 915731 2040000 794118 640000 709233 840010 970000 2360000 730000 730000 1101478 810010 760000
503906 509765 474609 480468 3 2039064 2181163 1835945 435490 425275 661916 280000 748484 921543 2130000 768382 680000 733614 910010 970000 2280000 736667 710000 1083651 790010 760000 1980470 2165679 1732125 374171 425275 661916 280000 778375 916759 2030000 794118 640000 710188 840010 970000 2350000 730000 730000 1101004 810010 760000
509765 515625 468750 474609 2 2050782 2050782 1858900 449093 0 0 0 852579 852579 2300000 736667 770000 965692 790010 780000 2300000 736667 770000 965692 790010 780000
509765 515625 474609 480468 3 2039064 2176506 1844671 445656 425275 639063 230000 747334 922434 2180000 754513 690000 762265 910010 930000 2280000 736667 710000 1084641 790010 760000 1968750 2158081 1728902 373475 425275 639063 230000 783281 916759 2060000 787004 650000 735911 820010 930000 2350000 730000 730000 1102645 810010 760000
503906 509765 480468 486327 3 2027346 2171706 1832339 434635 416193 661916 280000 754755 921543 2120000 772059 680000 733991 900010 970000 2310000 736667 720000 1085806 790010 760000 1980470 2159360 1748275 384895 416193 661916 280000 778724 917762 2030000 801471 640000 697121 820010 970000 2340000 730000 730000 1100908 810010 760000
503906 509765 486327 492187 3 2015626 2162302 1822134 432214 407110 661916 280000 760991 921543 2110000 786765 670000 715925 860010 970000 2320000 733333 710000 1092827 800010 760000 1980470 2153075 1764925 395951 407110 661916 280000 779011 918741 2020000 801471 660000 699189 820010 970000 2340000 730000 720000 1101036 810010 760000
509765 515625 480468 486327 3 2027346 2166789 1834189 443123 416193 639063 230000 753813 922434 2180000 758123 690000 765758 900010 930000 2310000 736667 720000 1086985 790010 760000 1968750 2151475 1744973 384168 416193 639063 230000 783841 917762 2050000 787004 650000 736935 820010 930000 2340000 730000 730000 1102312 810010 760000
509765 515625 486327 492187 3 2015626 2157112 1823749 440601 407110 639063 230000 760267 922434 2160000 765343 670000 759236 880010 930000 2320000 733333 710000 1094164 800010 760000 1968750 2144896 1761540 395192 407110 639063 230000 784347 918741 2050000 790614 650000 729481 810010 930000 2340000 730000 720000 1102063 810010 760000
492187 498046 492187 498046 3 2003908 2164124 1788951 408918 398029 707621 280000 767885 919697 2090000 786765 650000 717266 860010 970000 2330000 733333 720000 1092920 800010 760000 2003908 2164124 1788951 408918 398029 707621 280000 767885 919697 2090000 786765 650000 717266 860010 970000 2330000 733333 720000 1092920 800010 760000
498046 503906 492187 498046 3 2003908 2158508 1806846 420753 398029 684767 280000 767584 920631 2090000 786765 670000 720627 860010 970000 2320000 733333 710000 1093216 800010 760000 1992188 2155426 1785535 408138 398029 684767 280000 773590 919697 2060000 794118 660000 710320 840010 970000 2330000 733333 720000 1093798 800010 760000
498046 503906 498046 503906 3 1992188 2149525 1800758 419336 388946 684767 280000 773509 920631 2060000 794118 650000 710726 840010 970000 2320000 733333 710000 1093545 800010 760000 1992188 2149525 1800758 419336 388946 684767 280000 773509 920631 2060000 794118 650000 710726 840010 970000 2320000 733333 710000 1093545 800010 760000
503906 509765 492187 498046 3 2003908 2152960 1811996 429810 398029 661916 280000 767186 921543 2100000 786765 670000 723379 860010 970000 2320000 733333 710000 1094584 800010 760000 1980470 2146832 1782092 407351 398029 661916 280000 779227 919697 2020000 801471 660000 701479 820010 970000 2330000 733333 720000 1095949 800010 760000
503906 509765 498046 503906 3 1992188 2143684 1801929 427422 388946 661916 280000 773336 921543 2070000 794118 650000 710988 840010 970000 2320000 733333 710000 1095624 800010 760000 1980470 2140633 1799808 419114 388946 661916 280000 779372 920631 2020000 797794 660000 712657 830010 970000 2320000 733333 710000 1095325 800010 760000
509765 515625 492187 498046 3 2003908 2147483 1813362 438092 398029 639063 230000 766688 922434 2160000 772563 680000 754414 860010 930000 2320000 733333 710000 1095922 800010 760000 1968750 2138349 1778621 406557 398029 639063 230000 784790 919697 2050000 790614 650000 729705 810010 930000 2330000 733333 720000 1096675 800010 760000
509765 515625 498046 503906 3 1992188 2137908 1803032 435596 388946 639063 230000 773073 922434 2150000 776173 680000 753859 850010 930000 2320000 733333 710000 1097680 800010 760000 1968750 2131839 1796247 418285 388946 639063 230000 785171 920631 2050000 790614 650000 731541 810010 930000 2320000 733333 720000 1097436 800010 760000
503906 509765 503906 509765 3 1980470 2134486 1791948 425054 379864 661916 280000 779436 921543 2040000 801471 660000 708396 820010 970000 2320000 733333 720000 1097592 800010 760000 1980470 2134486 1791948 425054 379864 661916 280000 779436 921543 2040000 801471 660000 708396 820010 970000 2320000 733333 720000 1097592 800010 760000
509765 515625 503906 509765 3 1980470 2128395 1792770 433117 379864 639063 230000 779417 922434 2120000 783394 660000 746565 830010 930000 2320000 733333 720000 1098835 800010 760000 1968750 2125372 1800162 427003 379864 639063 230000 785479 921543 2050000 790614 670000 736007 810010 930000 2320000 733333 710000 1098429 800010 760000
509765 515625 509765 515625 3 1968750 2118951 1782582 430656 370781 639063 230000 785715 922434 2080000 787004 670000 749313 820010 930000 2330000 733333 720000 1101509 800010 760000 1968750 2118951 1782582 430656 370781 639063 230000 785715 922434 2080000 787004 670000 749313 820010 930000 2330000 733333 720000 1101509 800010 760000
515625 527343 468750 480468 2 2039064 2039064 1890000 473493 0 0 0 854252 854252 2290000 743333 750000 945747 770010 780000 2290000 743333 750000 945747 770010 780000
515625 521484 480468 486327 3 2027346 2161967 1835988 451711 416193 616212 230000 752745 923306 2180000 754513 690000 772016 910010 930000 2310000 736667 720000 1088138 790010 760000 1957032 2143743 1741645 383435 416193 616212 230000 788859 917762 2170000 787004 650000 742767 820010 930000 2350000 730000 730000 1104362 810010 760000
521484 527343 480468 486327 2 2027346 2027346 1890000 473493 0 0 0 855890 855890 2290000 743333 750000 960910 770010 780000 2290000 743333 750000 960910 770010 780000
515625 521484 486327 492187 3 2015626 2152010 1825311 449084 407110 616212 230000 759423 923306 2170000 761733 670000 766177 890010 930000 2320000 733333 720000 1096900 800010 760000 1957032 2136856 1758129 394426 407110 616212 230000 789592 918741 2160000 790614 650000 738362 810010 930000 2340000 730000 720000 1103947 810010 760000
521484 527343 486327 492187 3 2015626 2147005 1826827 457666 407110 593362 230000 758453 924158 2180000 758123 690000 775058 900010 930000 2310000 736667 720000 1092047 790010 760000 1945314 2128968 1754690 393655 407110 593362 230000 794738 918741 2160000 790614 640000 740662 810010 930000 2340000 730000 720000 1105443 810010 760000
527343 539062 468750 492187 2 2015626 2015626 1890000 490792 0 0 0 857493 857493 2290000 743333 750000 951412 770010 760000 2290000 743333 750000 951412 770010 760000
515625 521484 492187 498046 3 2003908 2142089 1814672 446466 398029 616212 230000 766077 923306 2160000 768953 680000 761952 870010 930000 2320000 733333 710000 1097229 800010 760000 1957032 2129994 1775123 405758 398029 616212 230000 790270 919697 2150000 790614 650000 740096 810010 930000 2340000 733333 720000 1098833 800010 760000
521484 527343 492187 498046 3 2003908 2136783 1815931 454936 398029 593362 230000 765349 924158 2170000 765343 680000 769289 880010 930000 2320000 733333 710000 1098507 800010 760000 1945314 2121776 1771597 404952 398029 593362 230000 795660 919697 2160000 790614 650000 743550 810010 930000 2340000 733333 720000 1100993 800010 760000
515625 521484 498046 503906 3 1992188 2132205 1804073 443858 388946 616212 230000 772706 923306 2150000 772563 680000 765542 860010 930000 2320000 733333 710000 1098987 800010 760000 1957032 2123157 1792659 417450 388946 616212 230000 790896 920631 2140000 790614 650000 741353 810010 930000 2320000 733333 720000 1098229 800010 760000
521484 527343 498046 503906 3 1992188 2126583 1805058 452212 388946 593362 230000 772231 924158 2160000 772563 680000 765395 860010 930000 2320000 733333 710000 1100265 800010 760000 1945314 2114599 1789041 416607 388946 593362 230000 796540 920631 2150000 790614 660000 748622 810010 930000 2320000 733333 720000 1100400 800010 760000
527343 533202 492187 498046 2 2003908 2003908 1890000 482089 0 0 0 868603 868603 2290000 743333 740000 982151 770010 760000 2290000 743333 740000 982151 770010 760000
527343 533202 498046 503906 3 1992188 2121050 1805996 460662 388946 570512 230000 771637 924991 2160000 768953 680000 772852 870010 930000 2320000 733333 710000 1101515 800010 760000 1933596 2106176 1785395 415758 388946 570512 230000 802095 920631 2150000 790614 640000 753899 810010 930000 2330000 733333 720000 1101355 800010 760000
533202 539062 492187 503906 2 1992188 1992188 1890000 490792 0 0 0 870049 870049 2290000 743333 740000 984720 770010 760000 2290000 743333 740000 984720 770010 760000
515625 521484 503906 509765 3 1980470 2122369 1793525 441263 379864 616212 230000 779303 923306 2140000 783394 660000 749436 830010 930000 2320000 733333 720000 1100056 800010 760000 1957032 2116354 1808478 428975 379864 616212 230000 791459 921543 2140000 790614 650000 742620 810010 930000 2320000 733333 710000 1098759 800010 760000
521484 527343 503906 509765 3 1980470 2116414 1794219 449497 379864 593362 230000 779091 924158 2150000 779783 660000 757153 840010 930000 2320000 733333 720000 1102601 800010 760000 1945314 2107444 1807042 428635 379864 593362 230000 797368 921543 2140000 790614 660000 753424 810010 930000 2320000 733333 710000 1100516 800010 760000
515625 521484 509765 515625 3 1968750 2112584 1783033 438682 370781 616212 230000 785865 923306 2090000 787004 670000 751544 820010 930000 2330000 733333 720000 1102771 800010 760000 1957032 2109587 1790475 432563 370781 616212 230000 791959 922434 2140000 790614 650000 743901 810010 930000 2320000 733333 720000 1101185 800010 760000
521484 527343 509765 515625 3 1968750 2106279 1783415 446790 370781 593362 230000 785928 924158 2110000 783394 670000 759230 830010 930000 2330000 733333 720000 1104011 800010 760000 1945314 2100312 1798465 434493 370781 593362 230000 798144 922434 2140000 790614 660000 755172 810010 930000 2320000 733333 710000 1102029 800010 760000
527343 533202 503906 509765 3 1980470 2110538 1794859 457821 379864 570512 230000 778771 924991 2150000 772563 690000 775090 860010 930000 2320000 733333 710000 1103787 800010 760000 1933596 2098652 1803300 427747 379864 570512 230000 803198 921543 2140000 790614 640000 755996 810010 930000 2320000 733333 710000 1100845 800010 760000
527343 533202 509765 515625 3 1968750 2100042 1783737 454984 370781 570512 230000 785895 924991 2130000 783394 670000 760063 830010 930000 2330000 733333 720000 1105229 800010 760000 1933596 2091138 1806562 436449 370781 570512 230000 804262 922434 2140000 790614 660000 760510 810010 930000 2320000 733333 710000 1103612 800010 760000
533202 539062 503906 509765 3 1980470 2104750 1795453 466240 379864 547658 230000 778336 925807 2160000 772563 690000 777254 860010 930000 2320000 733333 710000 1104951 800010 760000 1921876 2089990 1799528 426852 379864 547658 230000 808941 921543 2140000 790614 650000 766606 810010 930000 2320000 733333 710000 1102664 800010 760000
533202 539062 509765 515625 3 1968750 2093880 1784006 463267 370781 547658 230000 785758 925807 2140000 776173 670000 776782 850010 930000 2330000 733333 720000 1106425 800010 760000 1921876 2082075 1814783 438435 370781 547658 230000 810305 922434 2140000 797834 650000 753214 790010 930000 2320000 733333 710000 1103941 800010 760000
539062 562500 468750 492187 2 2015626 2015626 1890000 526687 0 0 0 838851 838851 2290000 743333 770000 902315 770010 760000 2290000 743333 770000 902315 770010 760000
539062 550781 492187 503906 2 1992188 1992188 1890000 508518 0 0 0 860591 860591 2290000 743333 750000 960563 770010 760000 2290000 743333 750000 960563 770010 760000
539062 544921 503906 515625 2 1968750 1968750 1890000 499599 0 0 0 882330 882330 2290000 743333 740000 1006666 770010 760000 2290000 743333 740000 1006666 770010 760000
544921 550781 503906 515625 2 1968750 1968750 1890000 508518 0 0 0 872844 872844 2290000 743333 740000 992748 770010 760000 2290000 743333 740000 992748 770010 760000
550781 562500 492187 515625 2 1968750 1968750 1890000 526687 0 0 0 863557 863557 2290000 743333 740000 965786 770010 760000 2290000 743333 740000 965786 770010 760000
515625 521484 515625 521484 3 1957032 2102863 1772608 436117 361700 616212 230000 792385 923306 2150000 790614 660000 747322 810010 930000 2330000 733333 720000 1105571 800010 760000 1957032 2102863 1772608 436117 361700 616212 230000 792385 923306 2150000 790614 660000 747322 810010 930000 2330000 733333 720000 1105571 800010 760000
521484 527343 515625 521484 3 1957032 2096188 1772660 444096 361700 593362 230000 792736 924158 2150000 787004 680000 760579 820010 930000 2330000 733333 720000 1106844 800010 760000 1945314 2093212 1780147 437972 361700 593362 230000 798858 923306 2150000 790614 660000 756834 810010 930000 2330000 733333 720000 1105430 800010 760000
521484 527343 521484 527343 3 1945314 2086148 1761957 441415 352618 593362 230000 799509 924158 2160000 790614 660000 758294 810010 930000 2340000 730000 720000 1113529 810010 760000 1945314 2086148 1761957 441415 352618 593362 230000 799509 924158 2160000 790614 660000 758294 810010 930000 2340000 730000 720000 1113529 810010 760000
527343 533202 515625 521484 3 1957032 2089569 1772641 452154 361700 570512 230000 793002 924991 2150000 787004 670000 763942 820010 930000 2330000 733333 720000 1108096 800010 760000 1933596 2083642 1787771 439848 361700 570512 230000 805277 923306 2150000 790614 660000 766374 810010 930000 2330000 733333 720000 1106316 800010 760000
527343 533202 521484 527343 3 1945314 2079125 1761576 449331 352618 570512 230000 800090 924991 2160000 790614 660000 759848 810010 930000 2340000 730000 720000 1115098 810010 760000 1933596 2076166 1769098 443204 352618 570512 230000 806243 924158 2160000 790614 660000 770593 810010 930000 2340000 733333 720000 1109729 800010 760000
533202 539062 515625 521484 3 1957032 2083012 1772561 460295 361700 547658 230000 793179 925807 2150000 787004 670000 765613 820010 930000 2330000 733333 720000 1109327 800010 760000 1921876 2074161 1795495 441748 361700 547658 230000 811635 923306 2150000 790614 650000 771625 810010 930000 2320000 733333 710000 1105827 800010 760000
533202 539062 521484 527343 3 1945314 2072148 1761121 457325 352618 547658 230000 800596 925807 2160000 790614 680000 764801 810010 930000 2340000 730000 720000 1116645 810010 760000 1921876 2066252 1776313 445011 352618 547658 230000 812932 924158 2150000 790614 650000 774597 810010 930000 2340000 733333 720000 1110436 800010 760000
527343 533202 527343 533202 3 1933596 2068716 1750548 446519 343537 570512 230000 807154 924991 2160000 790614 660000 773709 810010 930000 2340000 730000 730000 1117529 810010 760000 1933596 2068716 1750548 446519 343537 570512 230000 807154 924991 2160000 790614 660000 773709 810010 930000 2340000 730000 730000 1117529 810010 760000
533202 539062 527343 533202 3 1933596 2061296 1749692 454357 343537 547658 230000 808007 925807 2160000 790614 660000 775448 810010 930000 2340000 730000 730000 1118850 810010 760000 1921876 2058349 1757240 448225 343537 547658 230000 814190 924991 2160000 790614 670000 781227 810010 930000 2340000 730000 720000 1118434 810010 760000
533202 539062 533202 539062 3 1921876 2050457 1738278 451393 334454 547658 230000 815407 925807 2170000 787004 670000 796170 820010 930000 2350000 730000 730000 1121825 810010 760000 1921876 2050457 1738278 451393 334454 547658 230000 815407 925807 2170000 787004 670000 796170 820010 930000 2350000 730000 730000 1121825 810010 760000
539062 544921 515625 521484 3 1957032 2076527 1772425 468520 361700 524808 230000 793252 926605 2150000 783394 670000 773547 830010 930000 2330000 733333 720000 1110537 800010 760000 1910158 2064786 1803329 443675 361700 524808 230000 817923 923306 2140000 797834 650000 768407 790010 930000 2320000 733333 710000 1107006 800010 760000
539062 544921 521484 527343 3 1945314 2065229 1760600 465394 352618 524808 230000 801015 926605 2160000 790614 680000 770552 810010 930000 2340000 730000 720000 1117842 810010 760000 1910158 2056418 1783611 446840 352618 524808 230000 819566 924158 2150000 790614 650000 786097 810010 930000 2330000 733333 720000 1110391 800010 760000
544921 550781 515625 521484 2 1957032 1957032 1890000 508518 0 0 0 883596 883596 2290000 743333 730000 1007411 770010 760000 2290000 743333 730000 1007411 770010 760000
544921 550781 521484 527343 3 1945314 2058373 1760020 473546 352618 501954 230000 801343 927385 2160000 787004 680000 779919 820010 930000 2340000 730000 720000 1119013 810010 760000 1898438 2046673 1791007 448692 352618 501954 230000 826140 924158 2150000 790614 660000 794119 810010 930000 2320000 733333 720000 1111198 800010 760000
539062 544921 527343 533202 3 1933596 2053914 1748756 462263 343537 524808 230000 808789 926605 2160000 790614 660000 777089 810010 930000 2340000 730000 730000 1120154 810010 760000 1910158 2048036 1763986 449946 343537 524808 230000 821189 924991 2160000 790614 650000 789040 810010 930000 2340000 730000 720000 1119146 810010 760000
539062 544921 533202 539062 3 1921876 2042583 1736896 459128 334454 524808 230000 816574 926605 2170000 787004 670000 798739 820010 930000 2350000 730000 730000 1123179 810010 760000 1910158 2039643 1744456 452997 334454 524808 230000 822791 925807 2170000 790614 650000 793834 810010 930000 2350000 730000 730000 1122368 810010 760000
544921 550781 527343 533202 3 1933596 2046575 1747747 470244 343537 501954 230000 809500 927385 2160000 787004 660000 787854 820010 930000 2340000 730000 730000 1121908 810010 760000 1898438 2037783 1770800 451684 343537 501954 230000 828147 924991 2160000 790614 660000 801502 810010 930000 2330000 733333 720000 1115046 800010 760000
544921 550781 533202 539062 3 1921876 2034729 1735425 466928 334454 501954 230000 817691 927385 2170000 787004 670000 800709 820010 930000 2350000 730000 730000 1124519 810010 760000 1898438 2028857 1750666 454610 334454 501954 230000 830156 925807 2160000 790614 660000 806426 810010 930000 2340000 730000 720000 1123239 810010 760000
550781 562500 515625 527343 2 1945314 1945314 1890000 526687 0 0 0 884832 884832 2290000 743333 730000 997732 770010 760000 2290000 743333 730000 997732 770010 760000
550781 556640 527343 533202 2 1933596 1933596 1890000 517545 0 0 0 895470 895470 2290000 743333 740000 1029182 770010 760000 2290000 743333 740000 1029182 770010 760000
550781 556640 533202 539062 3 1921876 2026905 1733869 474791 334454 479104 230000 818745 928150 2170000 787004 670000 802581 820010 930000 2350000 730000 730000 1125843 810010 760000 1886720 2018112 1756917 456233 334454 479104 230000 837493 925807 2160000 790614 660000 812803 810010 930000 2340000 730000 720000 1124105 810010 760000
556640 562500 527343 539062 2 1921876 1921876 1890000 526687 0 0 0 896572 896572 2290000 743333 720000 1030197 770010 760000 2290000 743333 720000 1030197 770010 760000
539062 544921 539062 544921 3 1910158 2031244 1725029 455992 325372 524808 230000 824364 926605 2180000 787004 660000 806570 820010 930000 2360000 730000 730000 1126205 810010 760000 1910158 2031244 1725029 455992 325372 524808 230000 824364 926605 2180000 787004 660000 806570 820010 930000 2360000 730000 730000 1126205 810010 760000
544921 550781 539062 544921 3 1910158 2022840 1723057 463601 325372 501954 230000 825911 927385 2180000 787004 670000 813095 820010 930000 2360000 730000 730000 1127602 810010 760000 1898438 2019898 1730616 457468 325372 501954 230000 832159 926605 2170000 790614 660000 812450 810010 930000 2350000 730000 730000 1127014 810010 760000
544921 550781 544921 550781 3 1898438 2010905 1710642 460260 316289 501954 230000 834162 927385 2180000 787004 660000 822736 820010 930000 2360000 730000 730000 1130193 810010 760000 1898438 2010905 1710642 460260 316289 501954 230000 834162 927385 2180000 787004 660000 822736 820010 930000 2360000 730000 730000 1130193 810010 760000
550781 556640 539062 544921 3 1910158 2014438 1720980 471262 325372 479104 230000 827421 928150 2180000 787004 670000 818128 820010 930000 2360000 730000 730000 1128986 810010 760000 1886720 2008555 1736202 458945 325372 479104 230000 839952 926605 2170000 787004 660000 830160 820010 930000 2350000 730000 730000 1127965 810010 760000
550781 556640 544921 550781 3 1898438 2001882 1708000 467708 316289 479104 230000 836158 928150 2180000 787004 660000 826974 820010 930000 2360000 730000 730000 1131339 810010 760000 1886720 1998931 1715537 461577 316289 479104 230000 842442 927385 2180000 787004 660000 837056 820010 930000 2360000 730000 730000 1131794 810010 760000
556640 562500 539062 544921 3 1910158 2006039 1718801 478979 325372 456250 230000 828897 928898 2180000 787004 670000 820727 820010 930000 2360000 730000 730000 1130358 810010 760000 1875000 1997216 1741796 460424 325372 456250 230000 847742 926605 2170000 787004 650000 837628 820010 930000 2350000 730000 730000 1128273 810010 760000
556640 562500 544921 550781 3 1898438 1992827 1705227 475196 316289 456250 230000 838151 928898 2180000 787004 680000 834547 820010 930000 2360000 730000 730000 1132462 810010 760000 1875000 1986914 1720392 462884 316289 456250 230000 850750 927385 2180000 787004 650000 843395 820010 930000 2360000 730000 730000 1132274 810010 760000
550781 556640 550781 556640 3 1886720 1989239 1694929 464128 307208 479104 230000 844956 928150 2180000 783394 660000 850068 830010 930000 2370000 730000 740000 1133009 810010 760000 1886720 1989239 1694929 464128 307208 479104 230000 844956 928150 2180000 783394 660000 850068 830010 930000 2370000 730000 740000 1133009 810010 760000
556640 562500 550781 556640 3 1886720 1979476 1691510 471374 307208 456250 230000 847503 928898 2180000 783394 660000 854029 830010 930000 2370000 730000 740000 1134132 810010 760000 1875000 1976502 1699009 465246 307208 456250 230000 853819 928150 2180000 783394 670000 862008 830010 930000 2360000 730000 730000 1134036 810010 760000
556640 562500 556640 562500 3 1875000 1965971 1677635 467507 298125 456250 230000 856963 928898 2190000 783394 670000 871240 830010 930000 2370000 723333 740000 1141284 830010 760000 1875000 1965971 1677635 467507 298125 456250 230000 856963 928898 2190000 783394 670000 871240 830010 930000 2370000 723333 740000 1141284 830010 760000
562500 656250 375000 468750 2 2062500 2062500 1890000 690208 0 0 0 762233 762233 2290000 690000 850000 739731 930010 760000 2290000 690000 850000 739731 930010 760000
562500 609375 468750 515625 2 1968750 1968750 1890000 604144 0 0 0 845566 845566 2290000 743333 750000 874143 770010 760000 2290000 743333 750000 874143 770010 760000
562500 585937 515625 539062 2 1921876 1921876 1890000 564422 0 0 0 887232 887232 2290000 743333 730000 979784 770010 760000 2290000 743333 730000 979784 770010 760000
562500 574218 539062 544921 2 1910158 1910158 1890000 545315 0 0 0 897648 897648 2290000 743333 720000 1019416 770010 760000 2290000 743333 720000 1019416 770010 760000
562500 568359 544921 550781 2 1898438 1898438 1890000 535942 0 0 0 908065 908065 2290000 743333 730000 1050459 770010 760000 2290000 743333 730000 1050459 770010 760000
568359 574218 544921 550781 2 1898438 1898438 1890000 545315 0 0 0 898704 898704 2290000 743333 730000 1036717 770010 760000 2290000 743333 730000 1036717 770010 760000
574218 585937 539062 550781 2 1898438 1898438 1890000 564422 0 0 0 889535 889535 2290000 743333 720000 1010055 770010 760000 2290000 743333 720000 1010055 770010 760000
562500 568359 550781 556640 3 1886720 1969640 1687927 478641 307208 433400 230000 850079 929631 2190000 783394 660000 858013 830010 930000 2370000 723333 740000 1140980 830010 760000 1863282 1963671 1702989 466336 307208 433400 230000 862748 928150 2180000 787004 650000 865600 820010 930000 2360000 730000 730000 1135706 810010 760000
568359 574218 550781 556640 2 1886720 1886720 1890000 545315 0 0 0 909013 909013 2290000 743333 730000 1054014 770010 760000 2290000 743333 730000 1054014 770010 760000
562500 568359 556640 562500 3 1875000 1955316 1673303 474494 298125 433400 230000 860180 929631 2190000 783394 670000 876714 830010 930000 2370000 723333 740000 1142384 830010 760000 1863282 1952308 1680735 468371 298125 433400 230000 866533 928898 2190000 783394 650000 879055 830010 930000 2370000 723333 740000 1142873 830010 760000
568359 574218 556640 562500 3 1875000 1944527 1668757 481481 298125 410550 230000 863485 930349 2190000 783394 670000 882340 830010 930000 2380000 723333 740000 1143461 830010 760000 1851564 1938472 1683658 469186 298125 410550 230000 876225 928898 2190000 783394 660000 896283 830010 930000 2370000 723333 740000 1144743 830010 760000
574218 585937 550781 562500 2 1875000 1875000 1878201 560898 0 0 0 909943 909943 2290000 743333 730000 1044339 770010 760000 2290000 743333 730000 1044339 770010 760000
585937 609375 515625 562500 2 1875000 1875000 1830041 584978 0 0 0 891744 891744 2310000 736667 720000 1007493 790010 760000 2310000 736667 720000 1007493 790010 760000
609375 656250 468750 562500 2 1875000 1875000 1733722 633137 0 0 0 857445 857445 2350000 730000 750000 935149 810010 760000 2350000 730000 750000 935149 810010 760000
656250 750000 375000 562500 2 1875000 1875000 1541085 729454 0 0 0 796199 796199 2140000 710000 830000 801730 870010 760000 2140000 710000 830000 801730 870010 760000
562500 568359 562500 568359 3 1863282 1940760 1658441 470280 289044 433400 230000 870445 929631 2200000 783394 680000 891394 830010 930000 2380000 723333 750000 1143878 830010 760000 1863282 1940760 1658441 470280 289044 433400 230000 870445 929631 2200000 783394 680000 891394 830010 930000 2380000 723333 750000 1143878 830010 760000
568359 574218 562500 568359 3 1863282 1929009 1653013 476938 289044 410550 230000 874502 930349 2200000 783394 680000 902419 830010 930000 2380000 723333 750000 1144955 830010 760000 1851564 1925948 1660349 470821 289044 410550 230000 880890 929631 2200000 783394 660000 905878 830010 930000 2380000 723333 740000 1145372 830010 760000
568359 574218 568359 574218 3 1851564 1913140 1636913 472293 279962 410550 230000 885770 930349 2210000 776173 660000 930652 850010 930000 2390000 723333 750000 1146449 830010 760000 1851564 1913140 1636913 472293 279962 410550 230000 885770 930349 2210000 776173 660000 930652 850010 930000 2390000 723333 750000 1146449 830010 760000
574218 580077 562500 568359 2 1863282 1863282 1878429 551410 0 0 0 920147 920147 2290000 743333 710000 1072922 770010 760000 2290000 743333 710000 1072922 770010 760000
574218 580077 568359 574218 3 1851564 1900018 1630141 478526 279962 387700 230000 890889 931053 2210000 776173 680000 939798 850010 930000 2390000 723333 750000 1147504 830010 760000 1839846 1896882 1637341 472416 279962 387700 230000 897313 930349 2210000 776173 670000 950457 850010 930000 2390000 723333 750000 1147943 830010 760000
580077 585937 562500 574218 2 1851564 1851564 1854725 553887 0 0 0 920953 920953 2300000 736667 720000 1089278 790010 760000 2300000 736667 720000 1089278 790010 760000
574218 580077 574218 580077 3 1839846 1882484 1612464 473337 270881 387700 230000 903425 931053 2220000 779783 670000 953341 840010 930000 2400000 723333 750000 1148998 830010 760000 1839846 1882484 1612464 473337 270881 387700 230000 903425 931053 2220000 779783 670000 953341 840010 930000 2400000 723333 750000 1148998 830010 760000
580077 585937 574218 580077 3 1839846 1867606 1592920 475703 270881 380000 230000 909918 931742 2220000 772563 670000 979318 860010 930000 2410000 716667 760000 1155630 850010 760000 1828126 1864365 1599864 469638 270881 380000 230000 916380 931053 2220000 772563 680000 990125 860010 930000 2410000 716667 760000 1155914 850010 760000
580077 585937 580077 585937 3 1828126 1847912 1573191 469812 261798 380000 230000 924100 931742 2230000 772563 680000 1002956 860010 930000 2420000 716667 760000 1156949 850010 760000 1828126 1847912 1573191 469812 261798 380000 230000 924100 931742 2230000 772563 680000 1002956 860010 930000 2420000 716667 760000 1156949 850010 760000
585937 597656 562500 574218 2 1851564 1851564 1830946 565777 0 0 0 911743 911743 2310000 736667 710000 1063496 790010 760000 2310000 736667 710000 1063496 790010 760000
585937 591796 574218 585937 2 1828126 1828126 1819509 552745 0 0 0 931743 931743 2320000 736667 710000 1109553 790010 760000 2320000 736667 710000 1109553 790010 760000
591796 597656 574218 585937 2 1828126 1828126 1807769 558615 0 0 0 922519 922519 2320000 733333 710000 1103133 800010 760000 2320000 733333 710000 1103133 800010 760000
597656 609375 562500 585937 2 1828126 1828126 1784291 570354 0 0 0 913473 913473 2330000 733333 720000 1080006 800010 760000 2330000 733333 720000 1080006 800010 760000
585937 591796 585937 591796 3 1816408 1831408 1546681 469863 252716 380000 230000 928942 932418 2250000 772563 680000 1012766 860010 930000 2430000 713333 770000 1161904 860010 760000 1816408 1831408 1546681 469863 252716 380000 230000 928942 932418 2250000 772563 680000 1012766 860010 930000 2430000 713333 770000 1161904 860010 760000
591796 597656 585937 597656 2 1804688 1804688 1784592 551453 0 0 0 942321 942321 2330000 733333 720000 1136834 800010 760000 2330000 733333 720000 1136834 800010 760000
597656 609375 585937 597656 2 1804688 1804688 1761414 563041 0 0 0 933082 933082 2340000 730000 720000 1118751 810010 760000 2340000 730000 720000 1118751 810010 760000
597656 603515 597656 603515 2 1792970 1792970 1761492 553629 0 0 0 942885 942885 2340000 733333 720000 1142316 800010 760000 2340000 733333 720000 1142316 800010 760000
603515 609375 597656 609375 2 1781250 1781250 1738538 555729 0 0 0 943441 943441 2350000 730000 730000 1153055 810010 760000 2350000 730000 730000 1153055 810010 760000
609375 632812 562500 609375 2 1781250 1781250 1692788 578604 0 0 0 934369 934369 2370000 730000 740000 1104173 810010 760000 2370000 730000 740000 1104173 810010 760000
632812 656250 562500 609375 2 1781250 1781250 1647036 601480 0 0 0 899763 899763 2380000 723333 750000 1062260 830010 760000 2380000 723333 750000 1062260 830010 760000
609375 621093 609375 621093 2 1757814 1757814 1693091 559704 0 0 0 953598 953598 2370000 730000 740000 1161278 810010 760000 2370000 730000 740000 1161278 810010 760000
621093 632812 609375 632812 2 1734376 1734376 1648242 563378 0 0 0 954475 954475 2380000 733333 750000 1162185 800010 760000 2380000 733333 750000 1162185 800010 760000
632812 656250 609375 632812 2 1734376 1734376 1603693 585652 0 0 0 936799 936799 2410000 733333 760000 1112154 800010 760000 2410000 733333 760000 1112154 800010 760000
632812 644531 632812 644531 2 1710938 1710938 1603994 566751 0 0 0 955318 955318 2410000 716667 760000 1184955 850010 760000 2410000 716667 760000 1184955 850010 760000
644531 656250 632812 656250 2 1687500 1687500 1560349 569823 0 0 0 956131 956131 2420000 716667 760000 1188740 850010 760000 2420000 716667 760000 1188740 850010 760000
656250 703125 562500 656250 2 1687500 1687500 1473662 613166 0 0 0 939057 939057 2470000 710000 780000 1101290 870010 760000 2470000 710000 780000 1101290 870010 760000
703125 750000 562500 656250 2 1687500 1687500 1386976 656509 0 0 0 876453 876453 2010000 703333 800000 1025578 890010 760000 2010000 703333 800000 1025578 890010 760000
656250 679687 656250 679687 2 1640626 1640626 1474868 575064 0 0 0 974770 974770 2470000 783333 780000 1126429 650010 760000 2470000 783333 780000 1126429 650010 760000
679687 703125 656250 703125 2 1593750 1593750 1391792 579101 0 0 0 975641 975641 2170000 796667 800000 1112078 610010 760000 2170000 796667 800000 1112078 610010 760000
703125 726562 656250 703125 2 1593750 1593750 1350857 599568 0 0 0 943119 943119 2010000 806667 810000 1054529 580010 760000 2010000 806667 810000 1054529 580010 760000
726562 750000 656250 703125 2 1593750 1593750 1309921 620036 0 0 0 912697 912697 2010000 816667 820000 1000522 550010 760000 2010000 816667 820000 1000522 550010 760000
703125 726562 703125 726562 2 1546876 1546876 1311127 581934 0 0 0 976452 976452 2010000 816667 820000 1092291 550010 760000 2010000 816667 820000 1092291 550010 760000
726562 750000 703125 726562 2 1546876 1546876 1271394 601799 0 0 0 944954 944954 2010000 826667 830000 1035831 520010 760000 2010000 826667 830000 1035831 520010 760000
726562 738281 726562 738281 2 1523438 1523438 1271695 582899 0 0 0 961084 961084 2010000 826667 830000 1081161 520010 760000 2010000 826667 830000 1081161 520010 760000
738281 750000 726562 750000 2 1500000 1500000 1232866 583563 0 0 0 961701 961701 2010000 833333 840000 1073705 500010 760000 2010000 833333 840000 1073705 500010 760000"""
def check_barrier(a,b,c,d):
    # First load: (a,b)=(7u,7v). Second load: (c,d)=(12u,12(u+v)).
    require(a+b==7,'first total')
    require(a+7>=2*7-1,'first clean')
    require(3*(7+2*a)>=49,'first price')
    require(3*(4*a+3*b)-49==42-10,'first singleton shortfall')
    require(2*c==d,'second total')
    require(3*d+6*c==84,'second price')
    require(4*c==28,'second increment')
    # L=1/7. Solve (1+1/6)(10/21+r)<=3r.
    require((7*10)*33==(18-7)*21*10,'barrier intercept')
    require(2*(7*(24-c-d)-12)==18,'barrier bonus')
    require(3*33<10*14,'barrier extension')
    return [10,33,3,14]


def obstruction(delta):
    # Uniform obstruction on [11/15, 3/4] under the most generous allowed global loss.
    s=Fraction(7,3)
    p=Fraction(1,3)
    require(3-4*Fraction(11,15)==delta,'loss threshold')
    lower=Fraction(2*p-delta,2*s)
    e=p+lower
    require(lower==Fraction(9,70) and e==Fraction(97,210),'first breakpoint')
    require(1-lower>=2*p and 2+s-4*(1-lower)-3*lower==e>3*delta,
            'direct obstruction')
    r=Fraction(e-3*delta,3*(1-lower)-1)
    require(r==Fraction(55,339),'mean shift')
    require(Fraction(3-delta,2)==Fraction(22,15) and 3*Fraction(3,2)>4-lower,
            'slope denominator')
    derivative=Fraction(3*(3-delta),2)-(4-lower)*Fraction(5,6)
    require(derivative==Fraction(493,420)>0,'slope monotonicity')
    bound=Fraction(2*s,3*s-4+lower)
    require(bound==Fraction(980,657) and e<Fraction(5,9),'slope envelope')
    test=Fraction(s+r+bound*e,4+bound)
    ceiling=Fraction(5+3*delta,9)
    require(Fraction(5+6*delta,9)<2*p and ceiling==Fraction(26,45),'load truncation')
    gap=test-ceiling
    require(gap==Fraction(9709,4586670)>0,'mean contradiction')
    return [gap.numerator,gap.denominator]


def verify_inputs(recs):
    require(len(recs)==2,'record count')
    # Exact q-scaled pairing and 2-limited slacks, as numerator/denominator pairs.
    slacks=(((2354428859,200000000000),(155753864143,2500000000000)),
            ((12386558939,10**12),(31325243841,500000000000)))
    for ordinal,row in enumerate(recs):
        require(len(row)==7,'outside width')
        require(all(type(i) is int for i in row),'outside integers')
        require(all(0<=x<=OUTSIDE_SCALE for x in row),'outside range')
        b,p,e,j,t,l,r=row
        require(p<=316840000,'center slots')
        require(p+2*b>=316840000,'center cover')
        require(r<=1780000000,'outside packing')
        require(l>=r,'limited order')
        require(t<=1780000000,'partition excess')
        require(j<=e+316840000,'shell projection')
        require(1780000000-316840000-e+j-p>=0,'projection mass')
        require(witness(row)>0,'outside sign')
        require(witness(row)==(698186768620000000,545788729200000000)[ordinal],
                'outside gaps')
        qg,qu,qL,qR=outside_terms(row)
        pairing=qR-2*qg+qu
        limited=2*qL-3*qg+qu
        (pn,pd),(ln,ld)=slacks[ordinal]
        require(pairing>0 and pairing*pd==pn*OUTSIDE_SCALE**2,'outside pairing slack')
        require(limited>0 and limited*ld==ln*OUTSIDE_SCALE**2,'outside limited slack')
    return list(map(witness,recs))


def verify_histogram(hist):
    kinds,deep,counts=hist
    require(kinds==[1,196,786],'leaf census')
    require(deep==17,'height census')
    require(counts[0]==42528,'polygon census')
    require(counts[1]==173648,'vertex census')
    require(counts[2]==1,'midpoint census')


def alter(seq,i,x):
    return seq[:i]+(x,)+seq[i+1:]


def controls(body,record):
    names=[]
    labels=[]
    def nc(name,label,call,*args):
        try:
            call(*args)
        except RuntimeError as err:
            if type(err) is not RuntimeError or err.args!=(label,):
                raise RuntimeError('unexpected rejection '+name) from err
        else:
            raise RuntimeError('corruption survived '+name)
        names.append(name)
        labels.append(label)

    lines=body.splitlines()
    direct,_,p=unpack(lines[1])
    box,_,q=next(unpack(line) for line in lines if line.split()[4]=='3')
    s=q[0]
    a,b,c,d=box
    nc('missing_terminal','missing record',replay,'')
    nc('empty_row','record width',unpack,'4 3 2 1')
    nc('shift_origin','coverage',replay,'1 2 3 4 1')
    nc('invalid_box','box range',leaf,(a,b,c,b+1),3,q)
    nc('invalid_operation','leaf kind',leaf,box,5,q)
    nc('missing_reverse','direction count',leaf,box,3,p)
    nc('mistaken_prune','small bound',leaf,box,1,())
    nc('switched_axes','opposite intercept',check_transfer,b,d,alter(s,0,0))
    nc('zero_clean_loss','clean intercept',check_transfer,b,d,alter(s,3,0))
    nc('overpriced_packing','clean packing',check_transfer,b,d,alter(alter(s,2,2*S),3,S))
    nc('overdraw_initial','initial incidences',check_transfer,b,d,alter(s,5,6*S))
    nc('direct_shift','direct intercept',leaf,direct,2,(alter(p[0],1,T),))
    nc('direct_lift','direct weights',leaf,direct,2,(alter(p[0],4,1),))
    nc('zero_retention','direct deficit',leaf,direct,2,(alter(p[0],7,0),))
    nc('asymmetric_cap','shared charge',leaf,box,3,(alter(s,4,1),q[1]))
    nc('unpaid_gap','two deficits',leaf,box,3,(alter(s,8,0),q[1]))
    for name,label,i,v in (
        ('negative_slope','slope',2,-S),
        ('unit_cap','price cap',4,S),
        ('reserve_overflow','reserve cap',6,S),
        ('truncated_step','step precision',6,1),
        ('forgotten_charge','unpriced mode',6,0),
        ('invalid_fraction','retention',8,S+1),
        ('intercept_reversal','cover intercept',1,0),
        ('one_sampler','sampling modes',9,s[9][:1])):
        nc(name,label,check_local,*alter(s,i,v))
    for name,label,i,v in (
        ('bad_triple','triple draw',0,S),
        ('bad_edge_coin','mixed share',1,-1),
        ('bad_isolate_coin','large draw',2,S+1),
        ('zero_cross_penalty','mixed debit',4,0),
        ('zero_large_penalty','large debit',5,0),
        ('unbounded_penalty','tail slope',4,T)):
        nc(name,label,check_sampler,alter(s[9][0],i,v),s[6])
    cfg=s[4:6]+s[7:]
    for label,mode in (('inactive vertex',0),('priced vertex',1),('high vertex',2)):
        nc('negative_score_'+str(mode),label,stats_at,(1,0,1),(-T,0,0),0,0,mode,cfg)
    nc('absent_witness','record count',verify_inputs,WITNESSES[:1])
    for name,label,i,v in (
        ('wrong_type','outside integers',0,'5'),
        ('negative_column','outside range',0,-1),
        ('overfull_center','center slots',1,316840001),
        ('empty_center','center cover',0,0),
        ('too_many_outside','outside packing',6,1780000001),
        ('no_pairs','limited order',5,1),
        ('excess_overrun','partition excess',4,1780000001),
        ('negative_shell','shell projection',3,1000000000),
        ('negative_outside','projection mass',2,1700000000),
        ('lost_separation','outside sign',5,6000000000),
        ('one_unit','outside gaps',2,WITNESSES[0][2]+1)):
        nc(name,label,verify_inputs,(alter(WITNESSES[0],i,v),WITNESSES[1]))
    nc('short_projection','outside width',verify_inputs,(WITNESSES[0][:6],WITNESSES[1]))
    nc('bad_neighborhood','mask range',valid_graph,(3,))
    nc('open_instead','closed masks',valid_graph,(0,))
    nc('oriented_edge','mask symmetry',valid_graph,(3,2))
    nc('noncritical_cycle','critical edge',critical,cycle(5),2)
    nc('negative_point','board range',board,(1,),(1,),-1,1,1)
    nc('no_center','board domination',board,(1,),(1,),0,1,1)
    nc('fake_factor','product test',board,(1,),(1,),1,2,1)
    nc('zero_rows','missed target',audit_direction,(1,),(1,),(0,),1,1)
    nc('no_load','first total',check_barrier,5,1,7,14)
    nc('failed_clean','first clean',check_barrier,5,2,7,14)
    nc('unbalanced_pair','second total',check_barrier,6,1,7,13)
    nc('cheap_load','second price',check_barrier,6,1,6,12)
    nc('move_threshold','loss threshold',obstruction,Fraction(1,14))
    nc('remove_leaf','leaf census',verify_histogram,([1,196,785],record[1],record[2]))
    nc('shallow_tree','height census',verify_histogram,(record[0],16,record[2]))
    for j,label in enumerate(('polygon census','vertex census','midpoint census')):
        nc('census_minus_one_'+str(j),label,verify_histogram,
           (record[0],record[1],alter(tuple(record[2]),j,record[2][j]-1)))
    require(len(names)>=50 and len(names)==len(set(names))==len(set(labels)),
            'control uniqueness')
    return len(names),digest('\n'.join(x+' '+y for x,y in zip(names,labels)))


def run():
    require(digest(CERTIFICATE)=='c3687dda43fb80eea90a76eb0aa8ca5b4fc467f248cd31a29a91e4762f87abed',
            'certificate digest')
    hist=replay(CERTIFICATE)
    verify_histogram(hist)
    sample=tiny()
    require(sample==[11,66,19578,8136,632,206,9556,9556,896,16932],'tiny census')
    neg = controls(CERTIFICATE, hist)
    require(neg == (64, '9809e87ef9bd3612782da2551ee06ac0348479bff6ddc46b554c4d90b667aa37'),
            'control digest')
    report=dict(status='PASS',certificate=hist,threshold=[73,100],
                obstruction=obstruction(Fraction(1,15)),
                structural=structural(),
                outside=verify_inputs(WITNESSES),loads=check_barrier(6,1,7,14),
                tiny=sample,boards=named(),negative=neg)
    print(json.dumps(report,separators=(',',':'),sort_keys=True))


if __name__=='__main__':
    run()
