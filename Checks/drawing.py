"""Extract the ten-vertex graph from Lean. Check its planar drawing exactly.
Run with Python 3. No dependencies. Compare with the figure used in the paper.
"""
from itertools import combinations
from pathlib import Path
import re


root = Path(__file__).resolve().parents[1]
source = (root / "Lean" / "Family.lean").read_text().split("def ten :", 1)[1].split("| _,_", 1)[0]
P = [(0,0),(36,10),(32,4),(48,0),(12,10),(24,12),(24,26),(24,40),(36,15),(12,15)]
E = []
for line in source.splitlines():
    if "=> some " in line:
        left, right = line.split("=> some ")
        for a,b in re.findall(r"(\d+),(\d+)",left):
            E.append((int(a), int(b), int(right)))

def check(ok, reason):
    if not ok:
        raise ValueError(reason)

def det(a,b,c):
    x,y = P[a]
    u,v = P[b]
    s,t = P[c]
    return (u-x)*(t-y)-(v-y)*(s-x)

def separated(a,b,c,d):
    return det(a,b,c)*det(a,b,d) > 0

def between(a,b,c):
    # Called only for collinear points.
    return all(min(x,y) <= z <= max(x,y) for x,y,z in zip(P[a],P[b],P[c]))

check(len(set(P)) == 10 and len(E) == 17, "input mismatch")
check(len({frozenset((a,b)) for a,b,_ in E}) == len(E), "duplicate edge")
for a,b,_ in E:
    check(0 <= a < 10 and 0 <= b < 10 and a != b, "bad endpoints")
    for c in range(10):
        if c not in (a,b):
            check(det(a,b,c) or not between(a,b,c), ("vertex on edge",a,b,c))
# Edges sharing one endpoint can overlap only if another endpoint is on one.
for (a,b,_),(c,d,_) in combinations(E,2):
    if len({a,b,c,d}) == 4:
        check(separated(a,b,c,d) or separated(c,d,a,b), ("crossing",a,b,c,d))
degree = [sum(v in (a,b) for a,b,_ in E) for v in range(10)]
print("Planar drawing verified with integer arithmetic.", len(E), "edges. Degrees",degree)
def check_figure():
    lines = [r"\node[pt] (v%d) at (%d,%d) {%d};"%(i,x,y,i) for i,(x,y) in enumerate(P)]
    lines += [r"\draw[arr,clr%s] (v%d) -- (v%d);" % ("ABC"[c],a,b) for a,b,c in E]
    actual = (root / "Paper" / "drawing.tex").read_text(encoding="utf-8")
    check(actual.splitlines() == lines, "drawing differs from checked graph")

check_figure()
