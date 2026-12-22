"""Run with Python 3.10+ and no packages. Directed paths cannot repeat vertices."""
from itertools import product

original = {(0,3):0, (0,4):0, (0,5):3, (1,3):2, (2,5):2, (3,0):2,
            (3,1):1, (3,2):0, (4,0):3, (5,3):1, (5,6):2}

# The combined example. Keys are ordered pairs. Values are colours.
ten = {(0,7):1, (7,3):0, (7,6):1, (0,4):1, (0,5):0, (1,8):0,
       (8,3):2, (8,6):0, (2,5):2, (3,0):2, (3,1):1, (3,2):0,
       (4,9):2, (9,0):0, (9,6):2, (5,3):1, (5,6):2}

# The intermediate three-colour example with fewer vertices.
eight = {**original, (4,0):1, (0,7):1, (7,5):0, (7,6):1}
del eight[0,5]

def prepare(E):
    n = 1 + max(max(a) for a in E)
    V = range(n)
    adj = [[v for v in V if (u,v) in E] for u in V]
    assert len(E)==sum(map(len,adj)) and all(u!=v for u,v in E)
    cycles, paths = [], []
    def walk(p):
        for v in adj[p[-1]]:
            if v==p[0] and v==min(p):
                cycles.append(p)
            if v not in p:
                paths.append(p+[v])
                walk(p+[v])
    for v in V:
        walk([v])
    return V,cycles,paths

def proper(E,p,closed=False):
    q = p + p[:1] if closed else p
    cols = [E[a,b] for a,b in zip(q,q[1:])]
    if closed:
        cols.append(cols[0])
    return all(a!=b for a,b in zip(cols,cols[1:]))

def kernels(E,V,paths):
    R = [set() for i in V]
    for p in paths:
        if proper(E,p):
            R[p[0]].add(p[-1])
    found = []
    for mask in range(1<<len(V)):
        S = {i for i in V if (mask>>i)&1}
        if all(not (R[i]&S) for i in S) and all(R[i]&S for i in set(V)-S):
            found.append(S)
    return R,found

if __name__=='__main__':
    for E in (original,eight,ten):
        V,cycles,paths = prepare(E)
        assert all(proper(E,p,True) for p in cycles)
        R,found = kernels(E,V,paths)
        print(len(V),'vertices;',len(set(E.values())),'colours. Cycles:',cycles)
        for i in V:
            print(i, 'reaches', sorted(R[i]))
        print(1<<len(V),'subsets checked;',len(found),'kernels')
        assert not found
    assert all(len(p)>2 for p in cycles)
    V,cycles,paths = prepare(original)
    for k in (2,3):
        valid = bad = 0
        for assignment in product(range(k), repeat=len(original)):
            E = dict(zip(original,assignment))
            if all(proper(E,p,True) for p in cycles):
                valid += 1
                if not kernels(E,V,paths)[1]:
                    bad += 1
        print(k,'colours:',k**len(E),'assignments,',valid,'cycle-valid,',bad,'counterexamples')
        assert bad==0
