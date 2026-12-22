"""PCP-kernel for a finite loopless digraph with globally at most two colours
and no odd directed cycle. Vertices are 0..n-1, arcs are (tail,head,colour).
This reference implementation is separate from the Lean existence proof.
"""
def closure(adj):
    out = []
    for s in range(len(adj)):
        seen, todo = {s}, [s]
        while todo:
            for v in adj[todo.pop()]:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        out.append(seen)
    return out

def select(S, red, blue):
    """Fixed transitive relations. Break ties within red classes by vertex id."""
    S = set(S)
    while S:
        sinks = sorted(x for x in S if not any(
            y in red[x] and (x not in red[y] or x < y) for y in S))
        if not sinks:
            raise ValueError('First relation must be transitive')
        remove = next((x for x in sinks for y in sinks if x != y and y in blue[x]), None)
        if remove is None:
            return set(sinks)
        S.remove(remove)
    return set()

def solve(n, arcs):
    """Return a kernel and the matrix of positive simple PCP reachability as sets."""
    if n < 0:
        raise ValueError('Negative vertex count')
    arcs = list(arcs)
    labels = {}
    adj = [[] for _ in range(n)]
    edges = [[] for _ in range(n)]
    for u,v,c in arcs:
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError('Expected a loopless graph on 0..n-1')
        adj[u].append(v)
        edges[u].append((v, labels.setdefault(c,len(labels))))
    if len(labels) > 2:
        raise ValueError('This implementation uses at most two global colours')
    reach = closure(adj)
    idx, side, comps = [-1]*n, [-1]*n, []
    for r in range(n):
        if idx[r] != -1:
            continue
        C = {x for x in reach[r] if r in reach[x]}
        for v in C:
            idx[v] = len(comps)
        comps.append(C)
        side[r], todo = 0, [r]
        while todo:
            u = todo.pop()
            for v in adj[u]:
                if v not in C:
                    continue
                if side[v] < 0:
                    side[v] = 1 - side[u]
                    todo.append(v)
                elif side[v] == side[u]:
                    raise ValueError('Odd directed cycle')
    # Each state records the colour wanted on the next arc.
    product = [[] for _ in range(2*n)]
    part = [[[] for _ in range(n)] for _ in range(2)]
    for u in range(n):
        for v,c in edges[u]:
            product[2*u+c].append(2*v+1-c)
            if idx[u] == idx[v]:
                part[c ^ side[u]][u].append(v)
    states = closure(product)
    # A repeated vertex cuts out an even closed walk. With two colours
    # deleting that segment preserves the next required colour.
    pc = [{q//2 for q in states[2*u] | states[2*u+1]} - {u} for u in range(n)]
    red, blue = map(closure,part)
    K = set()
    # Along every cross-component arrow the reachable set strictly shrinks.
    for C in sorted(comps,key=lambda group: len(reach[min(group)])):
        eligible = {x for x in C if pc[x].isdisjoint(K)}
        K.update(select(eligible,red,blue))
    return K,pc

if __name__ == '__main__':
    cycle = [(0,1,0),(1,2,1),(2,3,0),(3,0,1)]
    print('Kernel for the five-vertex example:', sorted(solve(5,cycle+[(1,4,0),(3,4,0)])[0]))
