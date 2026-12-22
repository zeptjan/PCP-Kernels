import Meaning
import Symmetry
import Certificates
namespace PCP
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

-- The original seven-vertex graph, transcribed from Definition 4 of
-- Hughes, https://hexagonmath.org/2612.05645v1 .
def seven : Graph 7 := fun i j => match i.val, j.val with
  | 0,3 | 0,4 | 3,2 => some 0
  | 3,1 | 5,3 => some 1
  | 1,3 | 2,5 | 3,0 | 5,6 => some 2
  | 0,5 | 4,0 => some 3
  | _,_ => none

-- One shared example for Q2 and Q3.
def ten : Graph 10 := fun i j => match i.val, j.val with
  | 0,5 | 1,8 | 3,2 | 7,3 | 8,6 | 9,0 => some 0
  | 0,4 | 0,7 | 3,1 | 5,3 | 7,6 => some 1
  | 2,5 | 3,0 | 4,9 | 8,3 | 9,6 | 5,6 => some 2
  | _,_ => none

def eight : Graph 8 := fun i j => match i.val, j.val with
  | 0,3 | 0,4 | 3,2 | 7,5 => some 0
  | 0,7 | 7,6 | 3,1 | 5,3 | 4,0 => some 1
  | 1,3 | 2,5 | 3,0 | 5,6 => some 2
  | _,_ => none

def Palette {n : Nat} (g : Graph n) (k : Nat) : Prop :=
  ∀ i j, (g i j).all (· < k) = true
def NoDigons {n : Nat} (g : Graph n) : Prop :=
  ∀ i j, ¬ (arc g i j = true ∧ arc g j i = true)

theorem lower {n : Nat} (g : Graph n) (h : Counterexample g) : 7 ≤ n := by
  by_cases lt : n < 7
  · have e : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (h.2 ⟨fun _ => false, fun i => Fin.elim0 i⟩)
    · exact False.elim (unsat_excludes no1 g h)
    · exact False.elim (unsat_excludes no2 g h)
    · exact False.elim (unsat_excludes no3 g h)
    · exact False.elim (unsat_excludes no4 g h)
    · exact False.elim (unsat_excludes no5 g h)
    · exact False.elim (unsat_excludes no6 g h)
  · omega

theorem minimum_seven :
    Counterexample seven ∧ ∀ n, ∀ g : Graph n, Counterexample g → 7 ≤ n :=
  ⟨check_sound seven (by decide +kernel), fun _ g h => lower g h⟩

theorem three_without_digons :
    Counterexample ten ∧ Palette ten 3 ∧ NoDigons ten := by
  refine ⟨check_sound ten (by decide +kernel),?_,?_⟩
  · unfold Palette; decide +kernel
  · unfold NoDigons; decide +kernel

theorem three_on_eight : Counterexample eight ∧ Palette eight 3 := by
  refine ⟨check_sound eight (by decide +kernel),?_⟩
  unfold Palette; decide +kernel

theorem small_has_kernel {n : Nat} (hn : n ≤ 6) (g : Graph n)
    (hc : cycles g = true) : ∃ s, IsKernel g s := by
  apply Classical.byContradiction
  intro bad
  have := lower g ⟨hc,bad⟩
  omega

#print axioms small_has_kernel
#print axioms minimum_seven
#print axioms three_without_digons
#print axioms three_on_eight
end PCP
