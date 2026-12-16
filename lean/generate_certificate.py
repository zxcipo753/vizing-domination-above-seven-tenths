#!/usr/bin/env python3
"""Generate or independently compare the Lean certificate sources and profile the exact replay."""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import re
import sys
from pathlib import Path
sys.dont_write_bytecode = True
from _refs import verify_vizing_73_100 as ref

BASE = Path(__file__).resolve().parent / 'Vizing73'
SHARDS = 20
DIGEST = 'c3687dda43fb80eea90a76eb0aa8ca5b4fc467f248cd31a29a91e4762f87abed'
ROOTBOX = (0, 750000, 0, 750000)


def require(b, why):
    if not b:
        raise ValueError(why)


def angle(args):
    return '⟨' + ','.join(map(str, args)) + '⟩'


def direction(group):
    return angle((*group[:9], *map(angle, group[9])))


def shard_range(i, n):
    # Round to the closest row so the text and elaboration load stay balanced.
    return range((i*n + SHARDS//2)//SHARDS, ((i+1)*n + SHARDS//2)//SHARDS)


def sources():
    records = [ref.unpack(s) for s in ref.CERTIFICATE.splitlines()]
    names = []
    for part in range(SHARDS):
        names.append(f'Vizing73.CertShards.Shard{part+1:02d}')
        out = ['module', '', 'public import Vizing73.BoxTree', '', '@[expose] public section',
               '', 'namespace Vizing73.Cert', '', 'set_option maxHeartbeats 0',
               'set_option maxRecDepth 65536', '']
        for i in shard_range(part, len(records)):
            box, k, groups = records[i]
            test = ['.small','.direct','.paired'][k-1]
            if groups:
                test = '(' + ' '.join([test, *map(direction, groups)]) + ')'
            row = f'row{i+1:04d}'
            out += [f'def {row} : Tree := .tip {angle(box)} {test}',
                    f'theorem {row}_ok : replay {angle(box)} {row} = true := by decide +kernel', '']
        out += ['end Vizing73.Cert', '']
        yield f'CertShards/Shard{part+1:02d}.lean', '\n'.join(out)

    out = ['module', ''] + ['public import ' + s for s in names] + [
        '', '@[expose] public section', '', 'namespace Vizing73.Cert', '']
    i = 0
    def walk(box, depth):
        nonlocal i
        require(i < len(records) and depth <= 17, 'tree exhaustion')
        if records[i][0] == box:
            i += 1
            return f'row{i:04d}'
        l, x, j, y = box
        require(l < x and j < y and j < x, 'unexpected empty subbox')
        if x-l >= y-j:
            c = (l+x)//2
            a, b = (l,c,j,min(c,y)), (c,x,j,y)
        else:
            c = (j+y)//2
            a, b = (l,x,j,c), (l,x,c,y)
        left, right = walk(a, depth+1), walk(b, depth+1)
        name = 'certificate' if depth == 0 else f'node{depth:02d}_{i:04d}'
        out.extend([f'def {name} : Tree := .fork {left} {right}',
                    f'theorem {name}_ok : replay {angle(box)} {name} = true :=',
                    f'  replay_fork (b := {angle(box)}) {left}_ok {right}_ok', ''])
        return name
    walk(ROOTBOX, 0)
    require(i == len(records), 'unused record')
    out.extend(['theorem certificate_coverage_valid (p q : ℚ) (hq : 0 ≤ q) (ho : q ≤ p)',
                '    (hp : p ≤ 3/4) :',
                '    ∃ b t, (b,t) ∈ entries certificate ∧ Contains b (1000000*p) (1000000*q) ∧',
                '      leaf b t = true := by',
                '  apply replay_sound certificate rootBox certificate_ok _ _ (by linarith)',
                '  dsimp only [rootBox, Contains]',
                '  push_cast',
                '  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith', '',
                'end Vizing73.Cert', ''])
    yield 'CertReplay.lean', '\n'.join(out)


def readback():
    rows = []
    for path in sorted((BASE/'CertShards').glob('Shard*.lean')):
        for line in path.read_text().splitlines():
            if not line.startswith('def row'):
                continue
            prefix, raw = line.split('.tip ')
            require(prefix.startswith(f'def row{len(rows)+1:04d} :'), 'out-of-order data')
            fields = re.findall(r'-?\d+', raw)
            tokens = re.findall(r'\.(small|direct|paired)\b',raw)
            require(len(tokens)==1, 'bad row constructor')
            fields.insert(4, str(['small','direct','paired'].index(tokens[0])+1))
            rows.append(' '.join(fields))
    body = '\n'.join(rows)
    require(hashlib.sha256(body.encode('ascii')).hexdigest() == DIGEST, 'bad row digest')
    require(body == ref.CERTIFICATE, 'roundtrip differs')
    return body


def check_extra(r, cells):
    """Mirror the auxiliary plane, band, tail, and vertical-ray checks over reduced points."""
    S=ref.S
    s,h,a,b,z,cap,m,t0,t1,choices=r
    for _,_,_,bar,e,l in choices:
        require(-S<=bar<=2*S and 0<=e<=1300000 and 0<=l<=1300000, 'tail constants')

    def event(p,q):
        x,y,d=p
        i,j,n=q
        dx,dy=i*d-x*n,j*d-y*n
        if (not dx or x>=10*d or (y==dy==0) or
            (x+y==d and dy==-dx) or ((3*x+y)*S==s*d and dy==-3*dx)):
            return None
        return (p,dx,dy)

    starts=[((0,10,1),1,0)]
    ends=[]
    # Mirror the unreduced integer-pair fold used for areaOK.
    numerator,denominator=0,1
    for ps,f,tax,lim,mode in cells:
        require(len(ps)>=3, 'empty or short boundary')
        local_num,local_den=0,1
        u,v,w=f[0]-4*S,f[1]-3*S,f[2]+h
        require((u,v,w)==(-2*a,-a,2*a-b) or (u,v,w)==(-z,-z,z) or
                (u==-3*z and v==-z and w*S<=z*s),'affine plane')
        def step(x,d,t):
            return (m if S*x<480000*d+t else 3*m//5 if S*x<565000*d+t
                    else m//5 if S*x<630000*d+t else 0)
        for k,(x,y,d) in enumerate(ps):
            px,py,pd=ps[k-1]
            local_num,local_den=(local_num*(d*pd)+local_den*(px*y-py*x), local_den*d*pd)
            require(step(x,d,0)<=tax and lim<=step(y,d,1),'step band')
            require((mode!=1 or x<=d) and (mode!=2 or d<=x),'mode boundaries')
            start,end=event(ps[k-1],ps[k]),event(ps[k],ps[k-1])
            if start: starts.append(start)
            if end: ends.append(end)
        require(local_num>=0 and local_den>0, 'signed area')
        numerator,denominator=(numerator*local_den+local_num*denominator,denominator*local_den)
    require(2*S*S*numerator==(397*S*S+2*s*S-s*s)*denominator, 'aggregate area')
    count=len(starts)
    for p,dx,dy in ends:
        for k,(q,ex,ey) in enumerate(starts):
            if p==q and dx and ex and dy*ex==ey*dx:
                starts.pop(k)
                break
        else:
            raise ValueError('unmatched incoming ray event')
    require(not starts,'unmatched outgoing ray event')
    return count,denominator.bit_length()


def profile(body, raw=False):
    old_reduce, old_cell = ref.reduce_point, ref.check_cell
    old_local,old_polygons=ref.check_local,ref.polygons
    events=[]
    area_bits=[]
    def local(*r):
        if raw:
            return old_local(*r)
        s,h,a,b,z,cap,m,*_=r
        cells=list(old_polygons(s,h,a,b,z,m))
        pairs,bits=check_extra(r,cells)
        events.append(pairs)
        area_bits.append(bits)
        ref.polygons=lambda *_: iter(cells)
        try:
            return old_local(*r)
        finally:
            ref.polygons=old_polygons
    counts, phases, lengths, steps = Counter(), Counter(), Counter(), Counter()
    def reduce(x,y,d):
        lengths[d.bit_length()] += 1
        if raw:
            return (x,y,d) if d>0 else (-x,-y,-d)
        a,b = abs(x),abs(y)
        i=j=0
        while b:
            a,b=b,a%b
            i+=1
        a=a or 1
        b=abs(d)
        while b:
            a,b=b,a%b
            j+=1
        steps[i,j]+=1
        require(max(i,j)<64 and a>0, 'unexpected fuel or divisor')
        g=a if d>0 else -a
        p=(x//g,y//g,d//g)
        require(p==old_reduce(x,y,d), 'reduction differs')
        return p
    def cell(c,f,u,v,mode,cfg):
        nv,nm=old_cell(c,f,u,v,mode,cfg)
        counts[mode]+=1
        phases[mode]+=nv
        return nv,nm
    try:
        ref.check_local=local
        ref.reduce_point=reduce
        ref.check_cell=cell
        hist=ref.replay(body)
        ref.verify_histogram(hist)
    finally:
        ref.check_local=old_local
        ref.reduce_point, ref.check_cell = old_reduce, old_cell
    types,depth,(cells,vertices,midpoints)=hist
    require([counts[i] for i in range(3)]==[13856,20812,7860],'cell modes')
    require([phases[i] for i in range(3)]==[58162,84046,31440],'vertex modes')
    print(f'raw={raw} boxes={sum(types)} types={types} depth={depth} '
          f'directions={types[1]+2*types[2]} polygons={cells} vertices={vertices} '
          f'midpoints={midpoints} max_input_d_bits={max(lengths)}')
    if not raw:
        require(len(events)==1768 and sum(events)==88466 and max(events)==68,'event census')
        print(f'paired ray events={sum(events)} max per direction={max(events)} '
              f'max area denominator bits={max(area_bits)}')
        maxima=(max(i for i,j in steps),max(j for i,j in steps),max(i+j for i,j in steps))
        require(maxima==(37,23,39) and sum(steps.values())==173257,'profile mismatch')
        print(f'reductions={sum(steps.values())} first/second/combined max steps={maxima}')


def run(write=False, full=False):
    for name,contents in sources():
        path = BASE/name
        if write:
            path.parent.mkdir(exist_ok=True,parents=True)
            path.write_text(contents,encoding='utf-8')
        require(path.read_text(encoding='utf-8')==contents, 'source mismatch '+name)
    body=readback()
    sizes=[p.stat().st_size for p in (BASE/'CertShards').glob('Shard*.lean')]
    require(len(sizes)==SHARDS, 'unexpected number of shard files')
    print(f'{SHARDS} shards, {len(body)} certificate bytes, sha256={DIGEST}')
    print(f'shard source bytes={sum(sizes)} min={min(sizes)} max={max(sizes)} '
          f'replay source bytes={(BASE / "CertReplay.lean").stat().st_size}')
    profile(body)
    if full:
        profile(body,raw=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--also-unreduced',action='store_true')
    args=parser.parse_args()
    run(args.write,args.also_unreduced)
