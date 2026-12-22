"""Rebuild both Test 5 submissions, two sharp witnesses and a parity counterexample."""
from variable_tests import check, require, bipartite, expand
rows = ['05 18 32 73 86 90','04 07 31 53 76','25 30 49 83 96 56']
seed = [(int(u), int(v), c) for c,row in enumerate(rows) for u,v in row.split()]
arcs = sorted((x,y) for x,y,c in seed)
triangles = ['049','073','183','053','253']
mixed = [6,7,8,9,10]
even = [6,8,10,12,14]
def edges(t):
    return [(int(x),int(y)) for x,y in zip(t,t[1:]+t[0])]
outer = [e for i in (0,1,2,4) for e in edges(triangles[i])]
rest = sorted(set(arcs)-set(outer))
require(len(set(outer))==12 and rest==[(0,5),(5,6),(7,6),(8,6),(9,6)],rest)

def test(name,targets,values,counts,side=None,optimal=False):
    require(len(values)==len(arcs)==17,values)
    L = dict(zip(arcs,values))
    require(all(t>0 and t!=2 for t in values),values)
    sums = [sum(L[e] for e in edges(t)) for t in triangles]
    require(sums==targets,sums)
    if side:
        require(len(side)==10 and set(side)==set('01'),side)
        eqs = [((side[x]!=side[y])==bool(L[x,y]%2)) for x,y in arcs]
        require(all(eqs),eqs)
        print(name,'| bits in order 0..9',side,'| parity checks',sum(eqs),'/ 17')
    result=check(10, seed, L, name)
    require(result==(0,side is not None,[(t,True) for t in targets]),result)
    extra=sum(values)-17
    require((10+2*extra,17+2*extra)==counts,counts)
    slack=sum(L[e]-1 for e in rest)
    require(sum(values)==sum(targets)-targets[3]+5+slack,slack)
    require((slack==0)==optimal,name)
    print('Total length',sum(values),'| excess above lower bound',slack)
    return L

print('Order', ' '.join(str(u)+str(v) for u,v in arcs))
test('Qwen A',mixed,[1,3,1,1,3,3,4,4,1,3,1,3,1,3,1,4,1],(52,59))
test('Qwen B',even,[1,4,1,1,4,4,8,6,1,4,4,3,1,1,1,4,4],(80,87),'0000100110')
test('Sharp A',mixed,[1,1,1,1,1,3,4,4,1,5,1,3,1,3,1,4,1],(48,55),optimal=True)
B=test('Sharp B',even,[1,1,1,3,3,3,3,3,4,8,1,4,1,4,1,1,1],(62,69),'0001110111',True)
B[9,6]=4
require([sum(B[e] for e in edges(t)) for t in triangles]==even,B)
require(not bipartite(expand(10,seed,B)[0]),B)
print('Changing 96 alone to 4 leaves even directed totals but destroys bipartiteness.')
