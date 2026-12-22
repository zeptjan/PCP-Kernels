"""Independent check of the note using subsets of visited vertices.
No imports from the other graph checks. The arc list is from page 1.
"""
from itertools import product, permutations
from collections import Counter

vertices = range(10)
core = {tuple(map(int, edge)): colour
        for colour, row in enumerate(("05 18 32 73 90", "04 07 31 53", "25 30 49 83"))
        for edge in row.split()}
exits = (5, 7, 8, 9)
triangle = {(1, 2), (2, 4), (4, 1)}

def all_reaches(edges):
    # Processing subsets by increasing bitmask works because each extension
    # adds a previously unused vertex. Retain every possible last colour.
    states = [set() for _ in range(1 << 10)]
    reached = {v: set() for v in vertices}
    for v in vertices:
        states[1 << v].add((v, v, None))
    for mask, row in enumerate(states):
        for start, end, last in row:
            for w in vertices:
                if (mask >> w) & 1 or (end, w) not in edges:
                    continue
                colour = edges[end, w]
                if colour != last:
                    states[mask | (1 << w)].add((start, w, colour))
                    reached[start].add(w)
    return reached

def check_cycles():
    # No cycle can contain 6. Start each cycle at its smallest vertex.
    cycles = set()
    for v in vertices:
        available = [x for x in vertices if x > v and x != 6]
        for k in range(1, len(available)+1):
            for rest in permutations(available, k):
                p = (v,)+rest
                arcs = list(zip(p, p[1:]+p[:1]))
                if all(e in core for e in arcs):
                    c = [core[e] for e in arcs]
                    assert all(c[i] != c[i-1] for i in range(len(c)))
                    cycles.add(''.join(map(str,p)))
    assert cycles == {'049','073','183','053','253'}
    print("Five directed cycles, all properly coloured including the closing turn.")

def check_exits():
    counts = Counter()
    for a,b,d,e in product(range(3), repeat=4):
        R = all_reaches({**core, **{(i,6): c for i,c in zip(exits,(a,b,d,e))}})
        assert {(i,j) for i in (1,2,4) for j in (1,2,4) if j in R[i]} == triangle
        predicted = {0:(a,b,d,e)==(0,1,0,2), 1:(a,d)==(2,0),
                     2:(a,b,e)==(2,1,2), 4:(b,d,e)==(1,0,2)}
        assert {i for i in vertices if i != 6 and 6 not in R[i]} == {i for i in predicted if predicted[i]}
        # Direct test of independence and absorption, without sink reduction.
        found = []
        for mask in range(1 << 10):
            K = {i for i in vertices if (mask >> i) & 1}
            if all((i in K) == R[i].isdisjoint(K) for i in vertices):
                found.append(K)
        if (b,d,e)==(1,0,2):
            assert found == [[{0,6},{4,6}], [{4,6}], []][a]
        else:
            assert len(found)==1
        counts[len(found)] += 1
    assert counts == {0:1,1:79,2:1}
    print("81 assignments x 1024 subsets. Counts for zero, one and two kernels: 1, 79, 1.")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_cycles()
    check_exits()
