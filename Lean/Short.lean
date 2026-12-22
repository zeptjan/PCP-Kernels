import Five

/- Stage 4. Two choices of the default length, 1 and 3.
   "m" stores length minus 1, as in Variable.lean.
   All lower bounds below apply only to this seed and expansion scheme. -/
namespace Stretch.Variable
open Node
set_option maxHeartbeats 400000
set_option maxRecDepth 50000
variable {V : Type} {G : Graph V} {R : Rule} {m : V → V → Nat}

theorem unique_mixed (G : Graph V) (s : Plan G R m)
    (hg : UniqueColour G) : UniqueColour (Expand G s) := by
  have dne (e f : Arc G) (k) (hk : k ≤ size m e) (i : Fin (size m f)) :
      entry (m:=m) e k hk ≠ sink f i := by cases k <;> simp [entry]
  have same (e f : Arc G) (k l) (hk : k ≤ size m e) (hl : l ≤ size m f)
      (hx : e.src = f.src)
      (h : entry (m:=m) e k hk = entry (m:=m) f l hl) : e.col = f.col := by
    have dst : e.dst = f.dst := by
      cases k <;> cases l <;> simp [entry] at h
      · exact h
      · exact congrArg Arc.dst h.1
    have a := e.valid
    rw [hx,dst] at a
    exact hg _ _ _ _ a f.valid
  intro x y a b ha hb
  cases ha with
  | start e =>
    generalize hx : old e.src = x at hb
    generalize hy : entry (m:=m) e (size m e) (Nat.le_refl _) = y at hb
    cases hb with
    | start f => exact same e f _ _ _ _ (Node.old.inj hx) hy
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

def flexible : (n : Nat) → n ≠ 1 → Scheme PC n
  | 0, _ => unchanged
  | 1, h => False.elim (h rfl)
  | k+2, _ => properScheme (k+2) (by omega)

def flexiblePlan (G : Graph V) (m : V → V → Nat)
    (h : ∀ e : Arc G, size m e ≠ 1) : Plan G PC m where
  atArc e := flexible _ (h e)

theorem mixed_palette (h : ∀ e : Arc G, size m e ≠ 1) (hg : Palette G 3) :
    Palette (Expand G (flexiblePlan G m h)) 3 := by
  have hp (e : Arc G) (n) (hn : n ≠ 1) (i) : (flexible n hn).ink e.col i < 3 := by
    have := hg _ _ _ e.valid
    match n with
    | 0 => exact this
    | 1 => contradiction
    | k+2 =>
      change paint (k+2) e.col i < 3
      unfold paint alt third
      (repeat' split) <;> omega
  intro x y c a
  cases a with
  | start e => exact hg _ _ _ e.valid
  | forward e i => exact hp e _ (h e) i.val
  | leave e i => exact hp e _ (h e) (i.val+1)

-- The chosen non-cycle arc 9→6 ensures compatible bits when targets are even.
def short (k a b c d f : Nat) (x y : Fin 10) : Nat :=
  match x.val, y.val with
  | 0,4 => a-(2*k+3)
  | 0,7 => b-(2*k+3)
  | 1,8 => c-(2*k+3)
  | 0,5 => d-(2*k+3)
  | 2,5 => f-(2*k+3)
  | 9,6 => 3
  | _,_ => k

variable {k a b c d f : Nat}

-- For any assignment the complete list of possible directed cycle lengths
-- is obtained by summing around the five triangles (up to rotation).
def tri (M : Fin 10 → Fin 10 → Nat) (x y z : Fin 10) :=
  M x y + M y z + M z x + 3

def totals (M : Fin 10 → Fin 10 → Nat) :=
  [tri M 0 4 9,tri M 0 7 3,tri M 1 8 3,tri M 0 5 3,tri M 2 5 3]

theorem all_totals (M : Fin 10 → Fin 10 → Nat) (n : Nat) :
    (∃ x, WeightedCircuit (base ten) M x n) ↔ n ∈ totals M := by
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
      simp [totals,tri,weight,List.headD] <;> omega
  · simp only [totals,List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl)
    · refine ⟨0,[0,4,9],some 0,.step (y:=4) (c:=1) rfl trivial
        (.step (y:=9) (c:=2) rfl trivial (.step (y:=0) (c:=0) rfl trivial .nil)),
        by decide,by decide,?_⟩
      simp [tri,weight,List.headD]; omega
    · refine ⟨0,[0,7,3],some 2,.step (y:=7) (c:=1) rfl trivial
        (.step (y:=3) (c:=0) rfl trivial (.step (y:=0) (c:=2) rfl trivial .nil)),
        by decide,by decide,?_⟩
      simp [tri,weight,List.headD]; omega
    · refine ⟨1,[1,8,3],some 1,.step (y:=8) (c:=0) rfl trivial
        (.step (y:=3) (c:=2) rfl trivial (.step (y:=1) (c:=1) rfl trivial .nil)),
        by decide,by decide,?_⟩
      simp [tri,weight,List.headD]; omega
    · refine ⟨0,[0,5,3],some 2,.step (y:=5) (c:=0) rfl trivial
        (.step (y:=3) (c:=1) rfl trivial (.step (y:=0) (c:=2) rfl trivial .nil)),
        by decide,by decide,?_⟩
      simp [tri,weight,List.headD]; omega
    · refine ⟨2,[2,5,3],some 0,.step (y:=5) (c:=2) rfl trivial
        (.step (y:=3) (c:=1) rfl trivial (.step (y:=2) (c:=0) rfl trivial .nil)),
        by decide,by decide,?_⟩
      simp [tri,weight,List.headD]; omega

-- A side assignment on the ten original vertices. In particular 9 and 6
-- lie on the same side, which is why the length of 96 is set to four.
def seedSide (x : Fin 10) := decide (x ≠ 3 ∧ x ≠ 6 ∧ x ≠ 9)

theorem checkedSide : ∀ x y : Fin 10, (ten x y).isSome = true →
    seedSide x = phase (seedSide y) (short 0 4 4 4 4 4 x y + 1) := by decide +kernel

def Target (k t : Nat) := 3*k+3 ≤ t ∧ t ≠ 4

theorem compatible_short (hk : k = 0 ∨ k = 2)
    (h : ∀ t ∈ [a,b,c,d,f], Target k t)
    (ev : ∀ t ∈ [a,b,c,d,f], t%2 = 0) :
    Compatible (base ten) (short k a b c d f) seedSide := by
  have step (t) (ht : t ∈ [a,b,c,d,f]) :
      (t-(2*k+3)+1)%2 = (4-(2*0+3)+1)%2 := by
    have := (h t ht).1
    have := ev t ht
    omega
  have parity (x y : Fin 10) :
      (short k a b c d f x y + 1)%2 = (short 0 4 4 4 4 4 x y + 1)%2 := by
    unfold short
    split <;> first | apply step; simp | omega
  intro e
  have a' : ten e.src e.dst = some e.col := e.valid
  have b' := checkedSide e.src e.dst (by simp [a'])
  unfold phase size
  rw [parity]
  exact b'

theorem cycle_even {H : Graph V} (h : Bipartite H) {n x}
    (hc : Circuit H x n) : n%2 = 0 := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨xs,q,hr,_,rfl,_⟩ := hc
  have aux {p u ys v t} (r : Run H AnyTurn p u ys v t) :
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

-- Necessity applies to ANY valid plan on this seed, even those not built by short.
theorem seed_bound (M : Fin 10 → Fin 10 → Nat) (s : Plan (base ten) PC M)
    (low : ∀ e : Arc (base ten), k ≤ size M e)
    {n x} (hc : Circuit (Expand (base ten) s) x n) : Target k n := by
  obtain ⟨y,xs,q,hr,hd,hn,rfl⟩ := (cycle_lengths _ s n).mp ⟨x,hc⟩
  have hx : xs.length = 3 :=
    ten_only y xs.length ⟨_,_,hr,hd,rfl,by cases xs <;> simp_all⟩
  have each {u v i} (a : base ten u v i) : k ≤ M u v ∧ M u v ≠ 1 :=
    ⟨low ⟨u,v,i,a⟩, (plan_iff _ _).mp ⟨s⟩ ⟨u,v,i,a⟩⟩
  cases hr with
  | nil => contradiction
  | step a _ r1 =>
    have h1 := each a
    cases r1 with
    | nil => simp at hx
    | step b _ r2 =>
      have h2 := each b
      cases r2 with
      | nil => simp at hx
      | step c _ r3 =>
        have h3 := each c
        cases r3 with
        | step => simp at hx
        | nil =>
          simp [Target,weight,List.headD]
          omega

def Realised (k : Nat) (targets : List Nat) :=
  ∃ (M : Fin 10 → Fin 10 → Nat) (s : Plan (base ten) PC M),
    (∀ e : Arc (base ten), k ≤ size M e) ∧ totals M = targets ∧
    Covered (Node (base ten) M) ∧ UniqueColour (Expand (base ten) s) ∧
    AllThree (Expand (base ten) s) ∧ Good (Expand (base ten) s) PC ∧
    (¬ ∃ K, Kernel (Expand (base ten) s) PC K) ∧
    (∀ n, (∃ x, Circuit (Expand (base ten) s) x n) ↔ n ∈ targets) ∧
    (Bipartite (Expand (base ten) s) ↔ ∀ n ∈ targets, n%2 = 0)

-- k = 0 permits unchanged arcs. k = 2 requires every length to be at least 3.
theorem exact_targets (hk : k = 0 ∨ k = 2) (a b c d f : Nat) :
    Realised k [a,b,c,d,f] ↔ ∀ t ∈ [a,b,c,d,f], Target k t := by
  constructor
  · rintro ⟨M,s,lo,_,_,_,_,_,_,spec,_⟩ n hn
    obtain ⟨x,hx⟩ := (spec n).mpr hn
    exact seed_bound M s lo hx
  intro h
  let M := short k a b c d f
  have valid : ∀ e : Arc (base ten), k ≤ size M e ∧ size M e ≠ 1 := by
    intro e
    have step (t) (ht : t ∈ [a,b,c,d,f]) :
        k ≤ t-(2*k+3) ∧ t-(2*k+3) ≠ 1 := by
      obtain ⟨hl,hn⟩ := h t ht
      omega
    unfold size M short
    split <;> first | apply step; simp | omega
  let s := flexiblePlan (base ten) M (fun e => (valid e).2)
  have sums : totals M = [a,b,c,d,f] := by
    have lower : ∀ t ∈ [a,b,c,d,f], 3*k+3 ≤ t := fun t ht => (h t ht).1
    simp at lower
    simp [totals,tri,M,short]
    omega
  have unique : UniqueColour (base ten) := by
    intro u v i j hi hj
    exact Option.some.inj (Eq.trans (Eq.symm (show ten u v = some i from hi)) hj)
  have lengths (n) : (∃ x, Circuit (Expand (base ten) s) x n) ↔ n ∈ [a,b,c,d,f] := by
    rw [cycle_lengths,all_totals,sums]
  refine ⟨M,s,fun e => (valid e).1,sums,nodes_covered ten M,unique_mixed _ s unique,
    ⟨mixed_palette _ ten_palette,?_⟩,good_transfer s ten_good,?_,lengths,?_⟩
  · intro col hcol
    have ht : col = 0 ∨ col = 1 ∨ col = 2 := by omega
    rcases ht with rfl|rfl|rfl
    · exact ⟨_,_,.start ⟨0,5,0,rfl⟩⟩
    · exact ⟨_,_,.start ⟨0,4,1,rfl⟩⟩
    · exact ⟨_,_,.start ⟨2,5,2,rfl⟩⟩
  · rw [existence]
    exact base_no_kernel ten checkedTen
  · constructor
    · intro hb n hn
      obtain ⟨x,hx⟩ := (lengths n).mpr hn
      exact cycle_even hb hx
    · intro ev
      exact (bipartite_iff _ s).mpr ⟨seedSide,compatible_short hk h ev⟩

theorem flexible_targets (a b c d f : Nat) :
    Realised 0 [a,b,c,d,f] ↔ ∀ t ∈ [a,b,c,d,f], t = 3 ∨ 5 ≤ t := by
  rw [exact_targets (Or.inl rfl)]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  unfold Target
  omega

theorem strict_targets (a b c d f : Nat) :
    Realised 2 [a,b,c,d,f] ↔ ∀ t ∈ [a,b,c,d,f], 9 ≤ t := by
  rw [exact_targets (Or.inr rfl)]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  unfold Target
  omega

theorem requested : Realised 0 [6,7,8,9,10] ∧ Realised 0 [6,8,10,12,14] := by
  rw [flexible_targets,flexible_targets]
  simp

#print axioms seed_bound
#print axioms exact_targets
#print axioms flexible_targets
#print axioms strict_targets
#print axioms requested
end Stretch.Variable
