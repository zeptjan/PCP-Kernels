import TwoColour
import Short

/-! Comparison with Benítez-Bobadilla and Galeana-Sánchez (2026), Cor. 2.3.
A partition of positive-length properly coloured simple paths as in that
corollary induces three subrelations of reachability. We only demand coverage
and the three rules below on distinct endpoints. We even allow arbitrary
overlap and empty relations. Failure of this weaker necessary condition
precludes the original partition. -/
namespace Stretch.Comparison
open Boundary
variable {V : Type}
abbrev Rel (V : Type) := V → V → Prop

def Closed (R : Rel V) := ∀ x y z, x ≠ z → R x y → R y z → R x z

def Condition (R : Rel V) :=
  ∃ P Q T : Rel V, (∀ x z, R x z ↔ P x z ∨ Q x z ∨ T x z) ∧
    Closed P ∧ Closed Q ∧
    (∀ x z, x ≠ z → (T x z ↔ ∃ y, P x y ∧ Q y z))

def Direct (R : Rel V) (x z : V) :=
  x ≠ z ∧ R x z ∧ ∀ y, R x y → ¬ R y z

theorem obstruction {R : Rel V} {u v w z : V}
    (ab : Direct R u v) (bc : Direct R v w) (cd : Direct R w z)
    (ac : u ≠ w) (bd : v ≠ z) (nac : ¬ R u w) (nbd : ¬ R v z) :
    ¬ Condition R := by
  rintro ⟨P,Q,T,h,p,q,t⟩
  have cls (x y) (d : Direct R x y) : P x y ∨ Q x y := by
    rcases (h x y).mp d.2.1 with a|a|a
    · exact .inl a
    · exact .inr a
    obtain ⟨i,g,k⟩ := (t x y d.1).mp a
    exact False.elim (d.2.2 i ((h _ _).mpr (.inl g)) ((h _ _).mpr (.inr (.inl k))))
  have force (x y a) (e : Direct R x y) (f : Direct R y a) (ne : x ≠ a)
      (n : ¬ R x a) : Q x y ∧ ¬ Q y a := by
    have s : Q x y := by
      rcases cls x y e with b|b
      · apply False.elim
        apply n
        apply (h _ _).mpr
        rcases cls y a f with c|c
        · exact .inl (p x y a ne b c)
        · exact .inr (.inr ((t x a ne).mpr ⟨_,b,c⟩))
      exact b
    exact ⟨s,fun c => n ((h _ _).mpr (.inr (.inl (q x y a ne s c))))⟩
  exact (force _ _ _ ab bc ac nac).2 (force _ _ _ bc cd bd nbd).1

def five : PCP.Graph 5 := fun x y => match x.val,y.val with
  | 0,1 | 1,2 | 2,4 => some 0
  | 2,3 | 3,0 | 4,2 => some 1
  | _,_ => none

def fork : PCP.Graph 7 := fun x y => match x.val,y.val with
  | 0,1 | 1,2 | 2,3 | 3,4 | 1,5 | 5,6 | 6,3 => some 0
  | 1,0 => some 1
  | _,_ => none

variable {n : Nat}
def pc (g : PCP.Graph n) (x y : Fin n) := PCP.reach g x y = true
theorem transport (g : PCP.Graph n) (h : ¬ Condition (pc g)) :
    ¬ Condition (Reach (base g) PC) := by
  have eq : Reach (base g) PC = pc g := by
    funext x y
    exact propext (base_reach g x y)
  rw [eq]; exact h

theorem two (g : PCP.Graph n) (h : ∀ x y, (g x y).all (· < 2) = true) :
    TwoColours (base g) := by
  refine ⟨0,1,?_⟩
  intro x y c a
  change g x y = some c at a
  have b : c < 2 := by simpa [a] using h x y
  omega

set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

theorem exampleB :
    TwoColours (base five) ∧ EvenCycles (base five) ∧
    (∃ K, Kernel (base five) PC K) ∧ ¬ Condition (Reach (base five) PC) := by
  have pal := two five (by decide +kernel)
  let bit (x : Fin 5) := decide (x.val ∈ [1,3,4])
  have ok : ∀ x y, (five x y).isSome = true → bit x ≠ bit y := by decide +kernel
  have bi : Bipartite (base five) := by
    refine ⟨bit,fun x y c e => ok x y ?_⟩
    change five x y = some c at e
    simp [e]
  have ev : EvenCycles (base five) := fun _ _ h => Variable.cycle_even bi h
  refine ⟨pal,ev,theoremB ⟨List.finRange 5, fun _ => List.mem_finRange _⟩ pal ev,
    transport five ?_⟩
  apply obstruction (u:=0) (v:=1) (w:=2) (z:=4) <;> (try simp only [Direct,pc]) <;> decide +kernel

theorem exampleA :
    TwoColours (base fork) ∧ Good (base fork) PC ∧
    (∃ K, Kernel (base fork) PC K) ∧ ¬ Condition (Reach (base fork) PC) := by
  have pal := two fork (by decide +kernel)
  have good : Good (base fork) PC := by
    have check : (PCP.directed fork).all (testRoot fork) = true := by decide +kernel
    intro x y c xs q a hr hd
    change fork x y = some c at a
    have h := run_data (.step (p:=none) a (by trivial) hr :
      Run (base fork) AnyTurn none x (x::xs) x q) (by simp)
    have hy : xs.headD x = y := by cases hr <;> rfl
    have hh := List.all_eq_true.mp check _ ((PCP.directed_iff _ _).mpr ⟨hd,h.2.1⟩)
    simp only [testRoot,h.2.2.1,h.2.2.2,hy,a] at hh
    cases q <;> simp_all [OK,PC]
  refine ⟨pal,good,theoremA ⟨List.finRange 7, fun _ => List.mem_finRange _⟩ pal good,
    transport fork ?_⟩
  apply obstruction (u:=0) (v:=1) (w:=2) (z:=3) <;> (try simp only [Direct,pc]) <;> decide +kernel

#print axioms obstruction
#print axioms exampleA
#print axioms exampleB
end Stretch.Comparison
