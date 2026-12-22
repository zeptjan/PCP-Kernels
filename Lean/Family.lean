import Cycles
import Meaning
namespace Stretch
open Node
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
variable {n : Nat}
def base (g : PCP.Graph n) : Graph (Fin n) := fun x y c => g x y = some c

def First (g : PCP.Graph n) (p : Option Nat) : List (Fin n) → Prop
  | a::b::_ => p ≠ g a b
  | _ => True

theorem run_list (g : PCP.Graph n) (p) (x : Fin n) (xs) (y) :
    (∃ q, Run (base g) PC p x xs y q) ↔
    (xs ++ [y]).head? = some x ∧ PCP.linked (PCP.arc g) (xs ++ [y]) = true ∧
    PCP.turns g (xs ++ [y]) = true ∧ First g p (xs ++ [y]) := by
  induction xs generalizing x p with
  | nil =>
    simp only [List.nil_append,List.head?_cons,Option.some.injEq,PCP.linked,PCP.turns,First,
      and_true]
    constructor
    · rintro ⟨_,h⟩; cases h; rfl
    · rintro rfl; exact ⟨_,.nil⟩
  | cons a xs ih =>
    have step : (∃ q, Run (base g) PC p x (a::xs) y q) ↔
        a = x ∧ ∃ b, (xs ++ [y]).head? = some b ∧ ∃ c, g a b = some c ∧ OK PC p c ∧
          (∃ q, Run (base g) PC (some c) b xs y q) := by
      constructor
      · rintro ⟨_,h⟩; cases h with
        | step he ho hr => exact ⟨rfl,_,((ih _ _).mp ⟨_,hr⟩).1,_,he,ho,_,hr⟩
      · rintro ⟨rfl,_,_,_,he,ho,_,hr⟩; exact ⟨_,.step he ho hr⟩
    have ok (c : Nat) : OK PC p c ↔ p ≠ some c := by cases p <;> simp [OK,PC]
    rw [step]
    simp only [ih,ok,List.cons_append,List.head?_cons,Option.some.injEq]
    cases xs with
    | nil =>
      simp [PCP.linked,PCP.arc,First,PCP.turns]
      cases g a y <;> simp
    | cons b xs =>
      cases xs <;> simp [PCP.linked,PCP.arc,First,PCP.turns] <;> cases g a b <;> simp <;> grind

theorem base_reach (g : PCP.Graph n) (x y) :
    Reach (base g) PC x y ↔ PCP.reach g x y = true := by
  rw [PCP.reach_iff]
  constructor
  · rintro ⟨xs,q,h,hn,hd⟩
    obtain ⟨ha,hb,hc,_⟩ := (run_list g _ _ _ _).mp ⟨q,h⟩
    refine ⟨_,hd,hb,?_,ha,by simp,hc⟩
    rintro rfl
    cases xs with
    | nil => contradiction
    | cons a xs =>
      simp at ha
      subst a
      simp at hd
  · rintro ⟨p,hd,hl,hne,ha,hb,hc⟩
    rcases List.eq_nil_or_concat p with rfl|⟨xs,z,rfl⟩
    · simp at ha
    simp only [List.concat_eq_append] at *
    simp at hb
    subst z
    have hf : First g none (xs ++ [y]) := by
      cases xs with
      | nil => trivial
      | cons a xs =>
        cases xs with
        | nil =>
          simp [PCP.linked,PCP.arc] at hl
          simp [First]; cases e : g a y <;> simp_all
        | cons b xs =>
          simp [PCP.linked,PCP.arc] at hl
          simp [First]; cases e : g a b <;> simp_all
    obtain ⟨q,hr⟩ := (run_list g _ _ _ _).mpr ⟨ha,hl,hc,hf⟩
    refine ⟨_,_,hr,?_,hd⟩
    rintro rfl
    simp at ha
    exact hne ha.symm

theorem base_no_kernel (g : PCP.Graph n) (h : PCP.Counterexample g) :
    ¬ ∃ K, Kernel (base g) PC K := by
  classical
  rintro ⟨K,hK⟩
  apply h.2
  refine ⟨fun x => decide (K x),(PCP.kernel_iff _ _).mpr ?_⟩
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · intro x y hx hy
    have hn := hK.independent _ _ hx hy
    rw [base_reach] at hn
    simpa using hn
  · intro x hx
    obtain ⟨y,hy,hr⟩ := hK.absorbs x hx
    exact ⟨_,hy,(base_reach _ _ _).mp hr⟩
def ten : PCP.Graph 10 := fun i j => match i.val, j.val with
  | 0,5 | 1,8 | 3,2 | 7,3 | 8,6 | 9,0 => some 0
  | 0,4 | 0,7 | 3,1 | 5,3 | 7,6 => some 1
  | 2,5 | 3,0 | 4,9 | 8,3 | 9,6 | 5,6 => some 2
  | _,_ => none

theorem checkedTen : PCP.Counterexample ten := PCP.check_sound ten (by decide +kernel)

theorem run_data {g : PCP.Graph n} {p x xs y q}
    (h : Run (base g) AnyTurn p x xs y q) (hn : xs ≠ []) :
    xs.head? = some x ∧ PCP.linked (PCP.arc g) xs = true ∧
      g (xs.getLast?.getD x) y = q ∧ q.isSome = true := by
  induction h with
  | nil => contradiction
  | @step x b c p xs z q a _ hr ih =>
    change g x b = some c at a
    cases xs with
    | nil => cases hr; simp [PCP.linked,a]
    | cons d ds =>
      obtain ⟨hh,hl,hq,hs⟩ := ih (by simp)
      simp at hh
      subst d
      have aux : ((b::ds).getLast?).getD x = ((b::ds).getLast?).getD b := by
        simp [List.getLast?_eq_some_getLast]
      simp only [List.head?_cons,PCP.linked,PCP.arc,a,Option.isSome_some,
        Bool.true_and,List.getLast?_cons_cons,aux]
      exact ⟨trivial,hl,hq,hs⟩

def testRoot (g : PCP.Graph n) : List (Fin n) → Bool
  | [] => true
  | a::t =>
    let back := g ((a::t).getLast?.getD a) a
    !back.isSome || (back != g a (t.headD a))

theorem testTen : (PCP.directed ten).all (testRoot ten) = true := by decide +kernel

theorem ten_good : Good (base ten) PC := by
  intro x y c xs q a hr hd
  change ten x y = some c at a
  have h := run_data (.step (p:=none) a (by trivial) hr :
    Run (base ten) AnyTurn none x (x::xs) x q) (by simp)
  have hy : xs.headD x = y := by
    cases hr with
    | nil => rfl
    | step => rfl
  have hh := List.all_eq_true.mp testTen _ ((PCP.directed_iff _ _).mpr ⟨hd,h.2.1⟩)
  simp only [testRoot,h.2.2.1,h.2.2.2,hy,a] at hh
  cases q <;> simp_all [OK,PC]

theorem ten_palette : Palette (base ten) 3 := by
  have t : ∀ x y, (ten x y).all (· < 3) = true := by decide +kernel
  intro x y c h
  change ten x y = some c at h
  simpa [h] using t x y

def testLength : List (Fin 10) → Bool
  | [] => true
  | a::t => !(ten ((a::t).getLast?.getD a) a).isSome || (a::t).length == 3

theorem testLengths : (PCP.directed ten).all testLength = true := by decide +kernel

theorem ten_only (x n) (h : Circuit (base ten) x n) : n = 3 := by
  obtain ⟨xs,q,hr,hd,rfl,hn⟩ := h
  obtain ⟨hh,hl,hq,hs⟩ := run_data hr (by intro he; simp [he] at hn)
  have ht := List.all_eq_true.mp testLengths _ ((PCP.directed_iff _ _).mpr ⟨hd,hl⟩)
  cases xs with
  | nil => simp at hn
  | cons a t =>
    simp at hh
    subst a
    simpa only [testLength,hq,hs,Bool.not_true,Bool.false_or,beq_iff_eq] using ht

theorem ten_girth : GirthAtLeast (base ten) 3 := by
  intro x n h
  exact Nat.le_of_eq (ten_only x n h).symm

theorem ten_triangle : Circuit (base ten) 0 3 :=
  ⟨[0,4,9],some 0,.step (y:=4) (c:=1) rfl trivial
    (.step (y:=9) (c:=2) rfl trivial (.step (y:=0) (c:=0) rfl trivial .nil)),
    by decide, rfl, by decide⟩

-- Finiteness is witnessed by a list containing every vertex.
def Covered (V : Type) := ∃ xs : List V, ∀ v, v ∈ xs

theorem arcs_covered (g : PCP.Graph n) : Covered (Arc (base g)) := by
  let edges (x y : Fin n) : List (Arc (base g)) :=
    match h : g x y with
    | none => []
    | some c => [⟨x,y,c,h⟩]
  refine ⟨(List.finRange n).flatMap (fun x => (List.finRange n).flatMap (edges x)),?_⟩
  rintro ⟨x,y,c,h⟩
  refine List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨y,List.mem_finRange _,?_⟩⟩
  change g x y = some c at h
  unfold edges
  split <;> simp_all <;> grind

theorem nodes_covered (g : PCP.Graph n) (m : Nat) : Covered (Node (base g) m) := by
  obtain ⟨es,he⟩ := arcs_covered g
  refine ⟨(List.finRange n).map old ++ es.flatMap
    (fun e => (List.finRange m).flatMap (fun i => [mid e i, sink e i])),?_⟩
  intro v
  cases v <;> simp [he]

def ExactGirth {V} (G : Graph V) (n : Nat) :=
  GirthAtLeast G n ∧ ∃ x, Circuit G x n

def AllThree {V} (G : Graph V) := Palette G 3 ∧ ∀ c, c < 3 → ∃ x y, G x y c

theorem uses_three (m) (hm : 2 ≤ m) :
    AllThree (Expand (base ten) (properScheme m hm)) := by
  refine ⟨palette_transfer hm (by decide) ten_palette,?_⟩
  intro c hc
  have h : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases h with rfl|rfl|rfl
  · exact ⟨_,_,.start ⟨0,5,0,rfl⟩⟩
  · exact ⟨_,_,.start ⟨0,4,1,rfl⟩⟩
  · exact ⟨_,_,.start ⟨2,5,2,rfl⟩⟩

theorem family (L : Nat) (hL : 3 ≤ L) :
    ∃ (V : Type) (G : Graph V), Covered V ∧ UniqueColour G ∧ AllThree G ∧
      Good G PC ∧ (¬ ∃ K, Kernel G PC K) ∧ ExactGirth G (3*L) ∧
      (L%2 = 0 → Bipartite G) ∧ (∀ x n, Circuit G x n → n = 3*L) := by
  let m := L - 1
  have hm : 2 ≤ m := by omega
  let s := properScheme m hm
  have eq : 3*L = (m+1)*3 := by omega
  refine ⟨_,Expand (base ten) s,nodes_covered ten m,unique_colour _ s (by omega),
    uses_three m hm,good_transfer s ten_good,?_,?_,?_,?_⟩
  · rw [existence]
    exact base_no_kernel ten checkedTen
  · rw [eq]
    exact ⟨girth_transfer s ten_girth,old 0,(old_circuits _ s _ _).mpr ⟨3,ten_triangle,rfl⟩⟩
  · intro he
    exact bipartite _ _ (by omega)
  · intro x n h
    obtain ⟨y,k,hk,rfl⟩ := (cycle_lengths _ s n).mp ⟨x,h⟩
    rw [ten_only y k hk,eq]

theorem arbitrarily_large (bound : Nat) :
    ∃ (V : Type) (G : Graph V) (n : Nat), Covered V ∧ UniqueColour G ∧
      AllThree G ∧ Bipartite G ∧ Good G PC ∧ (¬ ∃ K, Kernel G PC K) ∧
      ExactGirth G n ∧ bound < n ∧ (∀ x k, Circuit G x k → k = n) := by
  obtain ⟨V,G,hv,hu,hp,hg,hk,hl,hb,ho⟩ := family (2*bound+4) (by omega)
  exact ⟨V,G,_,hv,hu,hp,hb (by omega),hg,hk,hl,by omega,ho⟩

#print axioms reach_transfer
#print axioms forced
#print axioms kernel_transfer
#print axioms cycle_lengths
#print axioms good_transfer
#print axioms family
#print axioms arbitrarily_large
end Stretch
