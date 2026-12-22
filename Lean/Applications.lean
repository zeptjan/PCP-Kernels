import TwoColour
import Short

namespace Stretch.Applications
open Boundary
variable {V : Type}

def SameArcs (G H : Graph V) := ∀ x y, (∃ c, G x y c) ↔ ∃ d, H x y d

def SafeTwo (G : Graph V) :=
  ∀ H, SameArcs G H → TwoColours H → ∃ K, Kernel H PC K

theorem safe_of_bip {G : Graph V} (fin : Covered V) (bi : Bipartite G) : SafeTwo G := by
  intro H eq two
  have hb : Bipartite H := by
    obtain ⟨f, hf⟩ := bi
    refine ⟨f, ?_⟩
    intro x y c h
    obtain ⟨d, hd⟩ := (eq x y).mpr ⟨c,h⟩
    exact hf x y d hd
  exact theoremB fin two (fun _ _ h => Variable.cycle_even hb h)

theorem separates (bound : Nat) :
    ∃ (W : Type) (G : Graph W) (n : Nat), Covered W ∧ UniqueColour G ∧
      AllThree G ∧ Bipartite G ∧ Good G PC ∧ (¬ ∃ K, Kernel G PC K) ∧
      ExactGirth G n ∧ bound < n ∧ (∀ x k, Circuit G x k → k = n) ∧ SafeTwo G := by
  obtain ⟨W,G,n,hv,hu,hp,hb,hg,hk,hl,hlt,ho⟩ := arbitrarily_large bound
  exact ⟨W,G,n,hv,hu,hp,hb,hg,hk,hl,hlt,ho,safe_of_bip hv hb⟩

open Selection
/-- For monochromatic reachability in a tournament the last piece can
    be required to use a prescribed colour. Both pieces may have length zero. -/
theorem two_pieces {A B C : Rel V} (fin : Covered V) (v : V)
    (at' : Tr A) (bt : Tr B) (ct : Tr C) (ar : ∀ x, A x x) (cr : ∀ x, C x x)
    (total : ∀ x y, x ≠ y → (A x y ∨ B x y) ∨ (A y x ∨ B y x) ∨ C x y ∨ C y x) :
    ∃ z, ∀ x, ∃ y, (A x y ∨ B x y) ∧ C y z := by
  classical
  obtain ⟨l,hl⟩ := fin
  obtain ⟨K,_,ind,absorb⟩ := Selection.two at' bt l
  have takeK (x) : ∃ y, K y ∧ (A x y ∨ B x y) := by
    by_cases hx : K x
    · exact ⟨x,hx,Or.inl (ar x)⟩
    · exact absorb x (hl x) hx
  let s := l.filter (fun x => decide (K x))
  have mem (x) : x ∈ s ↔ K x := by simp [s,hl x]
  obtain ⟨w,hw,_⟩ := takeK v
  obtain ⟨z,⟨hz,topz⟩,_⟩ := Selection.top (strict_tr ct) (fun _ h => h.2 h.1) ((mem w).mpr hw)
  refine ⟨z,?_⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := takeK x
  refine ⟨y,hxy,?_⟩
  by_cases eq : y = z
  · subst y; exact cr z
  have kz := (mem z).mp hz
  rcases total y z eq with h|h|h|h
  · exact (ind y z hy kz eq h).elim
  · exact (ind z y kz hy (Ne.symm eq) h).elim
  · exact h
  · exact Classical.byContradiction (fun hn => topz y ((mem y).mpr hy) ⟨h,hn⟩)

#print axioms separates
#print axioms two_pieces
end Stretch.Applications

namespace Stretch
open Node
variable {V : Type} {G : Graph V} {R : Rule}
theorem good_iff {m : Nat} (s : Scheme R m) :
    Good (Expand G s) R ↔ Good G R := by
  refine ⟨?_,good_transfer s⟩
  intro hg x y c xs q a hr hd
  obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
  obtain ⟨ys,hy,hnd,hp,hm⟩ := lift_run s hr (by intros; trivial) hd
  let e : Arc G := ⟨x,y,c,a⟩
  refine hg _ _ _ (block (m:=m) e m (Nat.le_refl _) ++ ys) q (.start e)
    ((full e _ _ _).mpr ⟨ys,rfl,by intros; trivial,hy⟩) ?_
  apply List.nodup_cons.mpr
  constructor
  · rw [← mem_proj,proj_block,hp]; exact hn
  · apply List.nodup_append.mpr
    refine ⟨block_simple _ _ _,hnd,?_⟩
    rintro t ha b hb rfl
    obtain ⟨i,rfl,_⟩ := block_mem ha
    exact hn (hm _ _ hb)
#print axioms good_iff
end Stretch

namespace Stretch.Variable
open Node
variable {V : Type} {G : Graph V} {R : Rule}
theorem good_iff {m : V → V → Nat} (s : Plan G R m) :
    Good (Expand G s) R ↔ Good G R := by
  refine ⟨?_,good_transfer s⟩
  intro hg x y c xs q a hr hd
  obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
  obtain ⟨ys,hy,hnd,hp,hm⟩ := lift_run s hr (by intros; trivial) hd
  let e : Arc G := ⟨x,y,c,a⟩
  refine hg _ _ _ (block (m:=m) e (size m e) (Nat.le_refl _) ++ ys) q (.start e)
    ((full e _ _ _).mpr ⟨ys,rfl,by intros; trivial,hy⟩) ?_
  apply List.nodup_cons.mpr
  constructor
  · rw [← mem_proj,proj_block,hp]; exact hn
  · apply List.nodup_append.mpr
    refine ⟨block_simple _ _ _,hnd,?_⟩
    rintro t ha b hb rfl
    obtain ⟨i,rfl,_⟩ := block_mem ha
    exact hn (hm _ _ hb)
#print axioms good_iff
end Stretch.Variable

namespace Stretch.Applications
/-- Blue = 0, green = 1, red = 2. -/
def F1 : Rule := fun a b => ¬ (a = 0 ∧ b = 1)

variable {V : Type} {G : Graph V}
/-- A detour from incoming blue to outgoing green must use red.
    The source of a red arc occurs in the detour's list of step sources. -/
theorem red_required (pal : Palette G 3) {x xs y q}
    (h : Run G F1 (some 0) x xs y q) (finish : OK F1 q 1) :
    ∃ i ∈ xs, ∃ j, G i j 2 := by
  induction xs generalizing x with
  | nil =>
    cases h
    exact (finish ⟨rfl,rfl⟩).elim
  | cons u xs ih =>
    cases h with
    | @step x w c _ _ _ _ a ok rest =>
      have hc := pal _ _ _ a
      have bad : c ≠ 1 := fun e => ok ⟨rfl,e⟩
      have casesC : c = 0 ∨ c = 2 := by omega
      rcases casesC with rfl|rfl
      · obtain ⟨i,hi,hj⟩ := ih rest
        exact ⟨i,List.mem_cons_of_mem _ hi,hj⟩
      · exact ⟨_,List.mem_cons_self,_,a⟩
#print axioms red_required
end Stretch.Applications

namespace Stretch.Applications
/-- With two colours encoded as bits and m + 1 arcs, both end colours
    can equal the prescribed bit exactly when m is even. -/
theorem binary_word (m c : Nat) (hc : c < 2) :
    (∃ f : Nat → Nat, f 0 = c ∧ f m = c ∧ (∀ i, i ≤ m → f i < 2) ∧
      ∀ i, i < m → f i ≠ f (i+1)) ↔ m % 2 = 0 := by
  constructor
  · rintro ⟨f,h0,hm,hb,hd⟩
    have step (i : Nat) (hi : i ≤ m) : f i = (c + i) % 2 := by
      induction i with
      | zero => omega
      | succ i ih =>
        have u := ih (by omega)
        have w := hb (i+1) hi
        have a := hd i hi
        omega
    have := step m (Nat.le_refl _)
    omega
  · intro hm
    refine ⟨fun i => (c + i) % 2, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [Nat.add_zero] <;> omega
#print axioms binary_word
end Stretch.Applications
