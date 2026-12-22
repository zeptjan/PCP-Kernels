"""Check every seed subset, three expansions, and the linked examples."""
from collections import Counter
from itertools import product
from witnesses import ten, prepare, kernels as by_subsets, proper
from variable_tests import expand, paths, cycles, kernels, bipartite

def recolour(c):
    return {**ten, (5,6):c}

def arcs(e):
    return [(x,y,c) for (x,y),c in e.items()]

def triangle(R):
    for a,b in ((1,2),(2,4),(4,1)):
        assert R[a] & (1<<b) and not R[b] & (1<<a)

def linked(graphs):
    out, forced = [], []
    for g in graphs:
        n = len(out)
        forced.append(n+6)
        out.extend([[(y+n,c) for y,c in row] for row in g])
    for u,v in zip(forced,forced[1:]):
        out.append([(u,0),(v,0)])
    return out

if __name__ == '__main__':
    V,C,P = prepare(ten)
    answer = [[{0,6},{4,6}],[{4,6}],[]]
    for c in range(3):
        e = recolour(c)
        r,k = by_subsets(e,V,P)
        assert k == answer[c] and len(C) == 5
        assert all(proper(e,p,True) and 6 not in p for p in C)
        triangle([sum(1<<y for y in row) for row in r])
        print('5 -> 6 colour',c,'subsets',2**10,'kernels',k)
    D = Counter()
    for t in product(range(3),repeat=4):
        e={**ten, **{(x,6):c for x,c in zip((5,7,8,9),t)}}
        r,k=by_subsets(e,V,P)
        triangle([sum(1<<y for y in row) for row in r])
        D[len(k)] += 1
    print('All 81 colourings of the four sink arcs. Multiplicities by kernel count',D)
    assert D == {0:1,1:79,2:1}
    for L in (4,6,10):
        lengths={(x,y):1 if y==6 else L for x,y in ten}
        models=[]
        for c in range(3):
            g,S=expand(10,arcs(recolour(c)),lengths)
            assert len(g)==10+26*(L-1)
            assert sum(map(len,g))==17+26*(L-1)
            assert bipartite(g)
            R=paths(g)
            triangle(R)
            assert [(len(p),ok) for p,ok in cycles(g)]==[(3*L,True)]*5
            assert set(kernels(g,R))=={sum(1<<x for x in K|S) for K in answer[c]}
            models.append(g)
        for g in models[1:]:
            assert [i for i in range(len(g)) if g[i]!=models[0][i]]==[5]
        for r in (1,2,4):
            counts=[]
            for g in models:
                h=linked([g]+[models[0]]*(r-1))
                assert bipartite(h)
                counts.append(len(list(kernels(h,paths(h)))))
            print('Length',L,'copies',r,'counts in colour order 0,1,2',counts)
            assert counts==[2**r,2**(r-1),0]
