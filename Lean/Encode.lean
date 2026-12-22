import CorePCP
import Std.Sat.CNF
open Std.Sat
namespace PCP
variable {n : Nat}

-- Local equalities are enough. A global assignment of colours obeys
-- the rectangle law at each vertex, even for absent arcs.
inductive Atom (n : Nat)
  | edge (i j : V n)
  | eqc (i j k : V n)
  | path (p : List (V n))
  | r (i j : V n)
  | miss (i : V n) (S : List (V n))
  | agree (a b i j : V n)
  deriving DecidableEq, Hashable
open Atom
abbrev F (n : Nat) := CNF (Atom n)
abbrev L (n : Nat) := CNF.Clause (Atom n)
def pos (x : Atom n) := (x,true)
def neg (x : Atom n) := (x,false)
def pairs (n : Nat) := (verts n).flatMap fun i =>
  ((verts n).filter (· != i)).map fun j => (i,j)
def seqAll (n : Nat) := seqs (n := n) (fun _ _ => true) n

def rect (n : Nat) : F n := (verts n).flatMap fun j =>
  (pairs n).flatMap fun (a,b) => (pairs n).map fun (c,d) =>
    [neg (eqc a j c), neg (eqc b j c), neg (eqc b j d), pos (eqc a j d)]

def steps : List (V n) → L n
  | a::b::xs => pos (edge a b) :: steps (b::xs)
  | _ => []
def bends : List (V n) → L n
  | a::b::c::xs => neg (eqc a b c) :: bends (b::c::xs)
  | _ => []
def flip (t : Atom n × Bool) := (t.1,!t.2)
def defineAnd (out : Atom n) (body : L n) : F n :=
  (pos out :: body.map flip) :: body.map (fun t => [neg out,t])
def defineOr (out : Atom n) (body : L n) : F n :=
  (neg out :: body) :: body.map (fun t => [pos out, flip t])

def cycleRule : List (V n) → F n
  | a::b::t => [[neg (eqc a b (t.headD a)), neg (edge (t.getLast?.getD b) a)]
                ++ (steps (a::b::t)).map flip]
  | _ => []

def pathRules (p : List (V n)) : F n :=
  defineAnd (path p) (steps p ++ bends p)

def reachRules (ps : List (List (V n))) (i j : V n) : F n :=
  defineOr (r i j) ((ps.filter (startsEnds i j)).map fun p => pos (path p))

def badRules (S : List (V n)) : F n :=
  ((verts n).flatMap fun i => defineAnd (miss i S) (S.map fun j => neg (r i j))) ++
  [(verts n).map fun i => (miss i S, !inSet S i)]

def sw (a b i : V n) := if i = a then b else if i = b then a else i
def lexRules (a b : V n) (prev : L n) : List (V n × V n) → F n
  | [] => []
  | (i,j)::xs =>
    let u := edge i j
    let v := edge (sw a b i) (sw a b j)
    let e := agree a b i j
    if u = v then lexRules a b prev xs else
    ([pos u,neg v] ++ prev) ::
      [neg u,neg v,pos e] :: [pos u,pos v,pos e] ::
      lexRules a b (neg e :: prev) xs

def formula (n : Nat) : F n :=
  let ps := seqAll n
  rect n ++ ps.flatMap cycleRule ++ ps.flatMap pathRules ++
  ((verts n).flatMap fun i => (verts n).flatMap fun j => reachRules ps i j) ++
  (candidates n).flatMap badRules ++
  (pairs n).flatMap (fun (a,b) => if a < b then lexRules a b [] (pairs n) else [])

-- Dense DIMACS names. A runtime check of the inverse on every literal
-- justifies the relabelling in the proof, without assumptions on hashing.
def table (f : F n) : Std.HashMap (Atom n) Nat × Array (Atom n) := Id.run do
  let mut m : Std.HashMap (Atom n) Nat := {}
  let mut a := #[]
  for c in f do
    for (x,_) in c do
      if !m.contains x then
        m := m.insert x a.size
        a := a.push x
  return (m,a)
def idx (f : F n) := let t := (table f).1; fun x => t.getD x 0
def numbered (n : Nat) := let f := formula n; let t := (table f).1; CNF.relabel (fun x => t.getD x 0) f
def idsOK (n : Nat) :=
  let f := formula n
  let (t,a) := table f
  f.all fun c => c.all fun l => a[t.getD l.1 0]? == some l.1

end PCP
