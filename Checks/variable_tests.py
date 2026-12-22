"""Independent finite checks. Run with Python 3, no external packages.
This program checks the construction, not the Lean implementation.
"""
from itertools import product, permutations

def require(ok, case):
    if not ok:
        raise AssertionError(case)

def data(n, arcs):
    adj = [[] for _ in range(n)]
    for x,y,c in arcs:
        adj[x].append((y,c))
    return adj

def expand(n, arcs, lengths):
    edges, sinks = [], set()
    for x,y,c in arcs:
        k = lengths[x,y]
        d,f = (c+1)%3, (c+2)%3
        if k == 2 or k < 1:
            raise ValueError('no proper word')
        seq = [c] if k%2 else [c,d,f,c]
        seq += [d,c]*((k-len(seq))//2)
        for a in seq[:-1]:
            edges += [(x,n,a),(n,n+1,a)]
            sinks.add(n+1)
            x,n = n,n+2
        edges.append((x,y,seq[-1]))
    return data(n,edges),sinks

def paths(g):
    reach = [0]*len(g)
    for root in range(len(g)):
        stack = [(root,None,1<<root)]
        while stack:
            x,prev,used = stack.pop()
            for y,c in g[x]:
                if c == prev or (used >> y) & 1:
                    continue
                reach[root] |= 1<<y
                stack.append((y,c,used | (1<<y)))
    return reach

def kernels(g,reach):
    # A sink must belong to every kernel. Any vertex reaching one is excluded.
    # Enumerate all remaining subsets and test both conditions on the full graph.
    must = sum(1<<x for x,xs in enumerate(g) if not xs)
    optional = [x for x,xs in enumerate(g) if xs and not (reach[x]&must)]
    for k in range(1 << len(optional)):
        S = must | sum(1<<x for i,x in enumerate(optional) if (k>>i)&1)
        if all(bool(S & (1<<x)) != bool(S & r) for x,r in enumerate(reach)):
            yield S

def cycles(g):
    # Record each simple directed cycle once, rooted at its smallest vertex.
    for start in range(len(g)):
        todo = [(start,[start],[])]
        while todo:
            x,vs,cs = todo.pop()
            for y,c in g[x]:
                if y == start:
                    col = cs+[c]
                    yield vs,all(t!=col[i-1] for i,t in enumerate(col))
                elif y>start and y not in vs:
                    todo.append((y,vs+[y],cs+[c]))

def bipartite(g):
    und = [[] for _ in g]
    for x,edges in enumerate(g):
        for y,_ in edges:
            und[x].append(y)
            und[y].append(x)
    b={}
    for x in range(len(g)):
        if x in b: continue
        b[x]=0
        todo=[x]
        while todo:
            u=todo.pop()
            for v in und[u]:
                if v not in b:
                    b[v]=1-b[u]
                    todo.append(v)
                elif b[v]==b[u]: return False
    return True

def check(n, arcs, lengths, tag=None):
    g=data(n,arcs)
    h,sinks=expand(n,arcs,lengths)
    a,b=paths(g),paths(h)
    case=(arcs,lengths)
    require(a==[r&((1<<n)-1) for r in b[:n]],case)
    forced=sum(1<<x for x in sinks)
    require(all((r&forced)==0 for r in b[:n]),case)
    ka,kb=set(kernels(g,a)),set(kernels(h,b))
    require({s|forced for s in ka}==kb,case)
    expected=sorted((sum(lengths[u,v] for u,v in zip(vs,vs[1:]+vs[:1])),ok)
                    for vs,ok in cycles(g))
    actual=sorted((len(vs),ok) for vs,ok in cycles(h))
    require(expected==actual,case)
    compatible=any(all((side[x]^side[y])==lengths[x,y]%2 for x,y,_ in arcs)
                   for side in product(range(2),repeat=n))
    require(compatible==bipartite(h),case)
    S=sum(lengths.values())
    require(len(h)==n+2*(S-len(arcs)) and sum(map(len,h))==2*S-len(arcs),case)
    if tag:
        print(tag,'| kernels before and after',len(ka),len(kb),'| bipartite',compatible,
              '| cycles (length, proper)',actual,'| vertices and arcs',len(h),sum(map(len,h)))
    return len(ka),compatible,actual

if __name__=='__main__':
    # Five choices per ordered pair, including absence. Two starting colours.
    count=0
    for vals in product(range(5),repeat=6):
        entries=[(u,v,(t-1)//2,3+(t-1)%2) for (u,v),t in zip(permutations(range(3),2),vals) if t]
        check(3,[(u,v,c) for u,v,c,_ in entries],{(u,v):k for u,v,_,k in entries})
        count+=1
    print('Passed',count,'labelled three-vertex assignments. Absent or either of two arc colours at length 3 or 4.')
    require(check(2,[(0,1,0),(1,0,1)],{(0,1):3,(1,0):4},'Opposite arcs')[:2]==(2,False),'opposites')
    require(check(3,[(0,1,0),(1,2,1),(0,2,2)],{(0,1):3,(1,2):3,(0,2):3},'Acyclic triangle')[1:]==(False,[]),'DAG')
    for cols,k in [((0,1,2),3),((0,0,0),0)]:
        res=check(3,[(i,(i+1)%3,c) for i,c in enumerate(cols)],{(0,1):3,(1,2):3,(2,0):4},str(cols))
        require(res[0]==k,cols)
    seed=[(int(x),int(y),c) for c,row in enumerate(['05 18 32 73 86 90','04 07 31 53 76','25 30 49 83 96 56']) for x,y in row.split()]
    for targets in [[12,14,16,18,20],[11,11,12,15,17]]:
        lengths={(u,v):4 for u,v,_ in seed}
        for arc,t in zip([(0,4),(0,7),(1,8),(0,5),(2,5)],targets):
            lengths[arc]=t-8
        result=check(10,seed,lengths,'Ten-vertex seed')
        require(result==(0,all(t%2==0 for t in targets),[(t,True) for t in targets]),targets)
