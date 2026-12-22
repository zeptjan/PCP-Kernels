"""Independent concrete checks for Entry 006. Python 3 standard library."""
from variable_tests import require, check, expand, bipartite

rows = ['05 18 32 73 86 90','04 07 31 53 76','25 30 49 83 96 56']
seed = [(int(x),int(y),c) for c,row in enumerate(rows) for x,y in row.split()]
arcs = {(x,y) for x,y,c in seed}
chosen = [(0,4),(0,7),(1,8),(0,5),(2,5)]
triangles = [(0,4,9),(0,7,3),(1,8,3),(0,5,3),(2,5,3)]
zero = {3,6,9}

def test(targets, default, private=False):
    L = {e:default for e in arcs}
    L[9,6] = 4
    for e,t in zip(chosen,targets):
        L[e] = t if private else t-2*default
    totals = [L[x,y]+L[y,z]+L[z,x] for x,y,z in triangles]
    expected = [t+8 for t in targets] if private else targets
    require(totals==expected and len(L)==17 and all(k==1 or k>=3 for k in L.values()),L)
    even = all(t%2==0 for t in expected)
    if even:
        bits = [0 if private or v in zero else 1 for v in range(10)]
        require(all(bits[x]^bits[y]==L[x,y]%2 for x,y in arcs),bits)
    result = check(10,seed,L,'Submitted' if private else 'Corrected')
    require(result==(0,even,sorted((t,True) for t in expected)),result)
    if even and not private:
        L[9,6]=default
        require(not bipartite(expand(10,seed,L)[0]),'check odd undirected obstruction')
    return totals

for targets in [[6,7,8,9,10],[6,8,10,12,14]]:
    test(targets,4,private=True)
    test(targets,1)
test([3,5,6,7,8],1)
test([6,6,6,6,6],1)
test([9,9,9,9,9],3)
test([10,10,10,10,10],3)
print('Checked 8 assignments, including 2 submitted, the requested examples and boundary cases.')
