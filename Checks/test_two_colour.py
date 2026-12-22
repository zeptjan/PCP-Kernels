"""Independent simple-path DFS, boundary cases and exhaustive small graph checks."""
from two_colour import solve
from itertools import permutations, product
from random import Random

def brute(n,arcs):
    edges=[[] for _ in range(n)]
    for x,y,c in arcs:
        edges[x].append((y,c))
    out=[set() for _ in range(n)]
    def visit(start,x,seen,prev):
        for y,c in edges[x]:
            if y not in seen and c!=prev:
                out[start].add(y)
                visit(start,y,seen|{y},c)
    for x in range(n):
        visit(x,x,{x},None)
    return out

def kernel(K,pc):
    return all((x in K)==row.isdisjoint(K) for x,row in enumerate(pc))

def check(n,arcs):
    K,pc=solve(n,arcs)
    direct=brute(n,arcs)
    if pc!=direct or not kernel(K,direct):
        raise AssertionError((arcs,K,pc,direct))
    return K

def cycle(n):
    return [(x,(x+1)%n,x%2) for x in range(n)]

def require(b):
    if not b: raise AssertionError('Failed example')
require(check(1,[])=={0} and check(4,[])==set(range(4)))
for n in (2,4,6):
    require(len(check(n,cycle(n)))==1)
require(not kernel({0,2},brute(4,cycle(4))))
require(kernel({0,2},brute(4,[(0,1,0),(1,2,0),(2,3,1),(3,0,1)])))
check(4,[(0,1,0),(1,2,0),(2,3,1),(3,0,1)])
dag=[(0,1,0),(1,2,0),(0,2,1)]
check(3,dag)
check(6,cycle(2)+[(2,3,1),(3,2,0),(0,2,0),(1,3,1),(2,5,1),(3,4,0)])
ex=cycle(4)+[(1,4,0),(3,4,0)]
pc=brute(5,ex)
require({x for x in range(4) if 4 not in pc[x]}=={0,2})
require(not kernel({0,2,4},pc))
require(check(5,ex) in ({0,4},{2,4}))
print('Alternating square: opposite vertices fail independence.')
print('Five vertices: induced-subgraph output [0, 2, 4] fails. Corrected output',sorted(check(5,ex)))
# The walk/path distinction outside the hypothesis. Three colours allow
# 0->1->2->1->3, but neither of the two red arrows can follow the other.
require(3 not in brute(4,[(0,1,0),(1,2,1),(2,1,2),(1,3,0)])[0])
for n in range(5):
    arcs=list(permutations(range(n),2))
    idx={e:i for i,e in enumerate(arcs)}
    # On <= 4 loopless vertices the only possible odd simple cycle is a triangle.
    triangles=[(idx[x,y],idx[y,z],idx[z,x]) for x,y,z in permutations(range(n),3) if min(x,y,z)==x]
    count=0
    for colours in product(range(3),repeat=len(arcs)):
        if any(colours[i] and colours[j] and colours[k] for i,j,k in triangles):
            continue
        check(n,[(u,v,c-1) for (u,v),c in zip(arcs,colours) if c])
        count+=1
    print('n =',n,':',count,'eligible labelled graphs checked out of',3**len(arcs))
rng=Random(807)
for _ in range(500):
    n=rng.randrange(5,13)
    comp=[rng.randrange(3) for x in range(n)]
    side=[rng.randrange(2) for x in range(n)]
    check(n,[(x,y,rng.randrange(2)) for x,y in permutations(range(n),2)
             if (comp[x]<comp[y] or (comp[x]==comp[y] and side[x]!=side[y])) and rng.random()<0.4])
print('500 seeded tests on 5 to 12 vertices passed. All reachability rows matched simple-path DFS.')
