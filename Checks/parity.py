"""Check bipartiteness after private subdivisions without building the chains.
Vertices are 0,...,n-1. Use a separate triple for each chain, even if two
chains have the same endpoints. The optional sink leaves impose no constraints.
"""
from collections import deque


def old_colours(n, chains):
    """Return one valid colouring on old vertices, or None for a conflict."""
    if n < 0:
        raise ValueError('negative vertex count')
    adj = [[] for _ in range(n)]
    for u, v, length in chains:
        if not (0 <= u < n and 0 <= v < n and u != v and length > 0):
            raise ValueError('expected distinct in-range endpoints and positive length')
        parity = length & 1
        adj[u].append((v, parity))
        adj[v].append((u, parity))
    side = [None] * n
    for root in range(n):
        if side[root] is not None:
            continue
        side[root] = 0
        todo = deque([root])
        while todo:
            u = todo.popleft()
            for v, parity in adj[u]:
                expected = side[u] ^ parity
                if side[v] is None:
                    side[v] = expected
                    todo.append(v)
                elif side[v] != expected:
                    return None
    return side


if __name__ == '__main__':
    from itertools import combinations, product

    def explicit(n, chains):
        # Independently construct each chain, then try a two-colouring.
        g = [[] for _ in range(n)]
        for u, v, length in chains:
            for _ in range(length - 1):
                w = len(g)
                g.append([u])
                g[u].append(w)
                u = w
            g[u].append(v)
            g[v].append(u)
        seen = {}
        for root in range(len(g)):
            if root in seen:
                continue
            seen[root] = True
            stack = [root]
            while stack:
                x = stack.pop()
                for y in g[x]:
                    if y in seen:
                        if seen[x] == seen[y]:
                            return False
                    else:
                        seen[y] = not seen[x]
                        stack.append(y)
        return True

    count = 0
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for lengths in product(range(5), repeat=len(pairs)):
            chains = [(u, v, k) for (u, v), k in zip(pairs, lengths) if k]
            ans = old_colours(n, chains)
            if (ans is not None) != explicit(n, chains):
                raise AssertionError((n, chains))
            if ans is not None and any((ans[u] ^ ans[v]) != k % 2 for u, v, k in chains):
                raise AssertionError((n, chains, ans))
            count += 1
    print(count, 'simple graph assignments agree with explicit subdivision (n=0..4, absent or lengths 1..4).')
    for lengths in product(range(1, 7), repeat=2):
        a, b = lengths
        chains = [(0, 1, a), (1, 0, b)]
        if (old_colours(2, chains) is not None) != explicit(2, chains):
            raise AssertionError(chains)
    print('36 opposite-arc pairs agree (lengths 1..6).')
    print('Triangle 3,4,5 colours',old_colours(3, [(0,1,3),(1,2,4),(2,0,5)]))
    print('These tests concern bipartiteness only. They do not verify kernel preservation.')
