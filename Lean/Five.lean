import Variable
import Family

/- Five designated directed triangles of the ten-vertex seed.
   The entire set of cycle lengths, rather than multiplicities, is specified. -/
namespace Stretch.Variable
open Node
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
variable {V : Type} {G : Graph V} {R : Rule} {m : V → V → Nat}

theorem unique_colour (G : Graph V) (s : Plan G R m)
    (hm : ∀ e : Arc G, 0 < size m e) : UniqueColour (Expand G s) := by
  have dne (e f : Arc G) (k) (hk : k ≤ size m e) (i : Fin (size m f)) :
      entry (m:=m) e k hk ≠ sink f i := by cases k <;> simp [entry]
  have inj (e f : Arc G) (k l) (hk : k ≤ size m e) (hl : l ≤ size m f)
      (pk : 0 < k) (pl : 0 < l)
      (h : entry (m:=m) e k hk = entry (m:=m) f l hl) : e = f := by
    cases k with
    | zero => omega
    | succ k =>
      cases l with
      | zero => omega
      | succ l => simp [entry] at h; exact h.1
  intro x y a b ha hb
  cases ha with
  | start e =>
    generalize hx : old e.src = x at hb
    generalize hy : entry (m:=m) e (size m e) (Nat.le_refl _) = y at hb
    cases hb with
    | start f => rw [inj e f _ _ _ _ (hm e) (hm f) hy]
    | forward | leave => contradiction
  | forward e i =>
    generalize hy : entry (m:=m) e i.val (Nat.le_of_lt i.isLt) = y at hb
    cases hb with
    | forward => rfl
    | leave => exact False.elim (dne _ _ _ _ _ hy)
  | leave e i =>
    generalize hy : sink e i = y at hb
    cases hb with
    | leave => rfl
    | forward => exact False.elim (dne _ _ _ _ _ hy.symm)

theorem nodes_covered {n} (g : PCP.Graph n) (m : Fin n → Fin n → Nat) :
    Covered (Node (base g) m) := by
  obtain ⟨es,he⟩ := arcs_covered g
  refine ⟨(List.finRange n).map old ++ es.flatMap
    (fun e => (List.finRange (size m e)).flatMap (fun i => [mid e i, sink e i])),?_⟩
  intro v
  cases v with
  | old => simp
  | mid e i => exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨e,he e,List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp⟩⟩)
  | sink e i => exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨e,he e,List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp⟩⟩)

-- Distances use m = L - 1. Each selected arc is unique to one triangle.
def five (a b c d f : Nat) (x y : Fin 10) : Nat :=
  match x.val, y.val with
  | 0,4 => a-9
  | 0,7 => b-9
  | 1,8 => c-9
  | 0,5 => d-9
  | 2,5 => f-9
  | _,_ => 3

def rotations : List (List (Fin 10)) :=
  [[0,4,9],[4,9,0],[9,0,4],[0,7,3],[7,3,0],[3,0,7],
   [1,8,3],[8,3,1],[3,1,8],[0,5,3],[5,3,0],[3,0,5],
   [2,5,3],[5,3,2],[3,2,5]]

def inList : List (Fin 10) → Bool
  | [] => true
  | x::xs => !(ten ((x::xs).getLast?.getD x) x).isSome || decide (x::xs ∈ rotations)

theorem all_listed : (PCP.directed ten).all inList = true := by decide +kernel

variable {a b c d f : Nat}

theorem weights (ha : 11 ≤ a) (hb : 11 ≤ b) (hc : 11 ≤ c)
    (hd : 11 ≤ d) (hf : 11 ≤ f) (n : Nat) :
    (∃ x, WeightedCircuit (base ten) (five a b c d f) x n) ↔ n ∈ [a,b,c,d,f] := by
  constructor
  · rintro ⟨x,xs,q,hr,hnd,hne,rfl⟩
    obtain ⟨hh,hl,hq,hs⟩ := run_data hr hne
    have ht := List.all_eq_true.mp all_listed _ ((PCP.directed_iff _ _).mpr ⟨hnd,hl⟩)
    have hx : xs ∈ rotations := by
      cases xs with
      | nil => contradiction
      | cons y ys =>
        simp at hh
        subst y
        simpa only [inList,hq,hs,Bool.not_true,Bool.false_or,decide_eq_true_eq] using ht
    simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [List.head?_cons,Option.some.injEq] at hh <;> subst x <;>
      simp [weight,five,List.headD] <;> omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl)
    · refine ⟨0,[0,4,9],some 0,.step (y:=4) (c:=1) rfl trivial
        (.step (y:=9) (c:=2) rfl trivial (.step (y:=0) (c:=0) rfl trivial .nil)),
        by decide,by decide,?_⟩
      simp [weight,five,List.headD]; omega
    · refine ⟨0,[0,7,3],some 2,.step (y:=7) (c:=1) rfl trivial
        (.step (y:=3) (c:=0) rfl trivial (.step (y:=0) (c:=2) rfl trivial .nil)),
        by decide,by decide,?_⟩
      simp [weight,five,List.headD]; omega
    · refine ⟨1,[1,8,3],some 1,.step (y:=8) (c:=0) rfl trivial
        (.step (y:=3) (c:=2) rfl trivial (.step (y:=1) (c:=1) rfl trivial .nil)),
        by decide,by decide,?_⟩
      simp [weight,five,List.headD]; omega
    · refine ⟨0,[0,5,3],some 2,.step (y:=5) (c:=0) rfl trivial
        (.step (y:=3) (c:=1) rfl trivial (.step (y:=0) (c:=2) rfl trivial .nil)),
        by decide,by decide,?_⟩
      simp [weight,five,List.headD]; omega
    · refine ⟨2,[2,5,3],some 0,.step (y:=5) (c:=2) rfl trivial
        (.step (y:=3) (c:=1) rfl trivial (.step (y:=2) (c:=0) rfl trivial .nil)),
        by decide,by decide,?_⟩
      simp [weight,five,List.headD]; omega

/-- Every five integers at least 11 are attainable as the complete set of
directed cycle lengths (allowing repeated targets). Bipartiteness holds
exactly when all five lengths are even. -/
theorem prescribed_five (a b c d f : Nat)
    (ha : 11 ≤ a) (hb : 11 ≤ b) (hc : 11 ≤ c) (hd : 11 ≤ d) (hf : 11 ≤ f) :
    ∃ (V : Type) (G : Graph V), Covered V ∧ UniqueColour G ∧ AllThree G ∧
      Good G PC ∧ (¬ ∃ K, Kernel G PC K) ∧
      (∀ n, (∃ x, Circuit G x n) ↔ n ∈ [a,b,c,d,f]) ∧
      (Bipartite G ↔ ∀ n ∈ [a,b,c,d,f], n%2 = 0) := by
  let M := five a b c d f
  have hm : ∀ e : Arc (base ten), 2 ≤ size M e := by
    intro e
    unfold size M five
    split <;> omega
  let s := properPlan (base ten) M hm
  have lengths (n) : (∃ x, Circuit (Expand (base ten) s) x n) ↔ n ∈ [a,b,c,d,f] :=
    (cycle_lengths _ s n).trans (weights ha hb hc hd hf n)
  refine ⟨_,Expand (base ten) s,nodes_covered ten M,
    unique_colour _ s (fun e => Nat.lt_of_lt_of_le (by decide : 0 < 2) (hm e)),
    ⟨palette_transfer hm (by decide) ten_palette,?_⟩,good_transfer s ten_good,?_,lengths,?_⟩
  · intro col hcol
    have h : col = 0 ∨ col = 1 ∨ col = 2 := by omega
    rcases h with rfl|rfl|rfl
    · exact ⟨_,_,.start ⟨0,5,0,rfl⟩⟩
    · exact ⟨_,_,.start ⟨0,4,1,rfl⟩⟩
    · exact ⟨_,_,.start ⟨2,5,2,rfl⟩⟩
  · rw [existence]
    exact base_no_kernel ten checkedTen
  · constructor
    · rintro ⟨g,hg⟩ n hn
      obtain ⟨x,xs,q,hr,_,rfl,_⟩ := (lengths n).mpr hn
      have aux {p u ys v t} (r : Run (Expand (base ten) s) AnyTurn p u ys v t) :
          g u = phase (g v) ys.length := by
        induction r with
        | nil => simp [phase]
        | step h _ _ ih =>
          rw [List.length_cons,phase_succ,← ih]
          exact different (hg _ _ _ h)
      have eq := aux hr
      apply Classical.byContradiction
      intro odd
      cases he : g x <;> simp [phase,odd,he] at eq
    · intro he
      simp at he
      apply (bipartite_iff _ s).mpr
      refine ⟨fun _ => false,?_⟩
      intro e
      have hv : (size M e + 1)%2 = 0 := by
        unfold size M five
        split <;> omega
      simp [phase,hv]

#print axioms weights
#print axioms prescribed_five
end Stretch.Variable
