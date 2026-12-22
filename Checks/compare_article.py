"""Exhaust the actual positive-length properly coloured simple paths, not just arcs.
See Benítez-Bobadilla and Galeana-Sánchez (2026), pp. 2, 3, 7 and 8.
Distinct-endpoint tests relax any additional requirements on equal endpoints.
Zero matches under the relaxation rule out the stricter interpretation too.
"""
from itertools import product, permutations
def analyse(n, edges, target, kind):
    V=range(n)
    paths=[]
    cycles=set()
    def visit(p, cs):
        for (x,y),c in edges.items():
            if x!=p[-1]:
                continue
            if y==p[0] and y==min(p):
                cycles.add((p,cs+(c,)))
            if y not in p:
                visit(p+(y,),cs+(c,))
    def proper(p,prev):
        for (x,y),c in edges.items():
            if x==p[-1] and y not in p and prev!=c:
                paths.append(p+(y,))
                proper(p+(y,),c)
    for x in V:
        visit((x,),())
        proper((x,),None)
    R={(p[0],p[-1]) for p in paths}
    assert all((x in target)==(not any((x,y) in R for y in target)) for x in V)
    print('Example',kind,'cycles',sorted(cycles))
    print('Proper paths',paths,'kernel',sorted(target))
    if kind in ('A','B'):
        assert len(set(edges.values()))<=2 and all(len(p)%2==0 for p,c in cycles)
        if kind=='A':
            assert all(all(c[i]!=c[i-1] for i in range(len(c))) for _,c in cycles)
    triples=list(permutations(V,3))
    def compose(s,t):
        return {(x,z) for x,y in s for v,z in t if v==y and x!=z}
    def trans(s): return compose(s,s)<=s
    def quasi(s): return compose(s,s)<=s|{(y,x) for x,y in s}
    tri=all(sum(e in R for e in ((x,z),(y,x),(z,y)))>=2
            for x,y,z in triples if {(x,y),(y,z),(z,x)}<=R)
    def labels(k):
        for a in product(range(k),repeat=len(paths)):
            if len(set(a))!=k: continue
            parts=[set() for _ in range(k)]
            for p,i in zip(paths,a):
                parts[i].add((p[0],p[-1]))
            yield parts
    cnt21=cnt23=cnt24=0
    # k >= n-1 adds no new directed distances.
    E=set(edges)
    within=E.copy()
    bounded=[]
    for k in range(2,max(2,n-1)+1):
        within |= compose(within,E)
        bounded.append(within-R)
    for s,t in labels(2):
        cnt21+=int(tri and quasi(s) and quasi(t))
        cnt24+=int(trans(s) and trans(t) and compose(s,t)-R in bounded)
    for s,t,u in labels(3):
        cnt23+=int(trans(s) and trans(t) and compose(s,t)==u)
    print('Label assignments including empty parts:',2**len(paths),'binary and',3**len(paths),'ternary')
    print('Passing nonempty partitions for Thm 2.1, Cor 2.3 and Cor 2.4 (all PCPs, any k):',cnt21,cnt23,cnt24)
    if kind in ('A','B'): assert (cnt21,cnt23,cnt24)==(0,0,0)

if __name__=='__main__':
    analyse(5,{(0,1):0,(1,2):0,(2,3):1,(3,0):1,(2,4):0,(4,2):1},{0,2},'B')
    analyse(7,{(0,1):0,(1,2):0,(2,3):0,(3,4):0,(1,5):0,(5,6):0,(6,3):0,(1,0):1},{0,2,4,6},'A')
