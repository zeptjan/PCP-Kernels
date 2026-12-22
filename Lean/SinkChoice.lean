import Short
import TwoColour

/- Sink removal in the reachability relation, the triangle obstruction to
   transitive path classes, and three colourings of the same ten-vertex graph. -/
namespace Stretch.SinkChoice
variable {V : Type} {G : Graph V}
abbrev Rel (V : Type) := V → V → Prop

-- F is any subset of sinks. Paths between surviving vertices are computed in G.
def LeftOver (G : Graph V) (F : V → Prop) (x : V) :=
  ¬ F x ∧ ¬ ∃ z, F z ∧ Reach G PC x z

structure On (G : Graph V) (U J : V → Prop) : Prop where
  sub : ∀ x, J x → U x
  ind : ∀ x y, J x → J y → ¬ Reach G PC x y
  ab : ∀ x, U x → ¬ J x → ∃ y, J y ∧ Reach G PC x y

theorem peel {F : V → Prop} (sink : ∀ x, F x → ∀ y, ¬ Reach G PC x y)
    (K : V → Prop) :
    Kernel G PC K ↔ ∃ J, On G (LeftOver G F) J ∧ K = (fun x => F x ∨ J x) := by
  classical
  constructor
  · intro h
    have forced (x) (hx : F x) : K x := by
      apply Classical.byContradiction
      intro nk
      obtain ⟨y,_,p⟩ := h.absorbs x nk
      exact sink x hx y p
    refine ⟨fun x => K x ∧ ¬ F x, ⟨?_,?_,?_⟩,?_⟩
    · rintro x ⟨k,u⟩
      refine ⟨u,?_⟩
      rintro ⟨z,f,p⟩
      exact h.independent x z k (forced z f) p
    · exact fun x y a b => h.independent x y a.1 b.1
    · intro x u n
      obtain ⟨y,k,p⟩ := h.absorbs x (fun a => n ⟨a,u.1⟩)
      exact ⟨y,⟨k,fun f => u.2 ⟨y,f,p⟩⟩,p⟩
    · funext x
      exact propext ⟨fun a => (Classical.em (F x)).imp_right (fun n => ⟨a,n⟩),
        fun k => k.elim (forced x) And.left⟩
  · rintro ⟨J,h,rfl⟩
    constructor
    · rintro x y (fx|jx) hy p
      · exact sink x fx y p
      · rcases hy with f|j
        · exact (h.sub x jx).2 ⟨y,f,p⟩
        · exact h.ind x y jx j p
    · intro x n
      by_cases hit : ∃ z, F z ∧ Reach G PC x z
      · obtain ⟨z,f,p⟩ := hit
        exact ⟨z,.inl f,p⟩
      obtain ⟨y,j,p⟩ := h.ab x ⟨fun f => n (.inl f), hit⟩ (fun k => n (.inr k))
      exact ⟨y,.inr j,p⟩

def Triangle (R : Rel V) (a b c : V) :=
  R a b ∧ R b c ∧ R c a ∧ ¬ R b a ∧ ¬ R c b ∧ ¬ R a c

-- Necessary conditions for Theorem 3 of Galeana-Sánchez and
-- Montellano-Ballesteros (2017), even permitting overlap of classes and
-- deletion of reaches so long as every unordered conflict is kept.
def ClassTest (R : Rel V) (I : Type) :=
  ∃ P : I → Rel V,
    (∀ i x y, P i x y → R x y) ∧
    (∀ x y, R x y → ∃ i, P i x y ∨ P i y x) ∧
    (∀ i x y z, x ≠ z → P i x y → P i y z → P i x z) ∧
    (let edge := fun i j => ∃ x y z, P i x y ∧ P j y z
     ∀ i j k, i ≠ j → j ≠ k → k ≠ i → edge i j → edge j k → ¬ edge k i)

theorem obstruction {R : Rel V} {a b c} (t : Triangle R a b c) (I : Type) :
    ¬ ClassTest R I := by
  rintro ⟨P,sound,cover,tr,no⟩
  obtain ⟨ab,bc,ca,ba,cb,ac⟩ := t
  obtain ⟨i,hi⟩ := cover a b ab
  obtain ⟨j,hj⟩ := cover b c bc
  obtain ⟨k,hk⟩ := cover c a ca
  have u := hi.resolve_right (fun e => ba (sound _ _ _ e))
  have v := hj.resolve_right (fun e => cb (sound _ _ _ e))
  have w := hk.resolve_right (fun e => ac (sound _ _ _ e))
  apply no i j k _ _ _ ⟨a,b,c,u,v⟩ ⟨b,c,a,v,w⟩ ⟨c,a,b,w,u⟩
  · rintro rfl
    exact ac (sound _ _ _ (tr _ _ _ _ (by rintro rfl; exact cb ab) u v))
  · rintro rfl
    exact ba (sound _ _ _ (tr _ _ _ _ (by rintro rfl; exact ac bc) v w))
  · rintro rfl
    exact cb (sound _ _ _ (tr _ _ _ _ (by rintro rfl; exact ba ca) w u))

set_option maxHeartbeats 12000000
set_option maxRecDepth 50000
abbrev X := Fin 10
def seed (c : Fin 3) : PCP.Graph 10 := fun x y =>
  if x = 5 ∧ y = 6 then some c.val else ten x y
abbrev D (c : Fin 3) := base (seed c)

def rems (c : Fin 3) (x : X) : Prop :=
  x = 4 ∨ (c = 0 ∧ x = 0) ∨ (c = 2 ∧ (x = 1 ∨ x = 2))
instance (c : Fin 3) (x : X) : Decidable (rems c x) := by unfold rems; infer_instance

theorem residual (c : Fin 3) (x : X) :
    LeftOver (D c) (fun v => v = 6) x ↔ rems c x := by
  have check : ∀ i : Fin 3, ∀ j : X,
      (j ≠ 6 ∧ PCP.reach (seed i) j 6 ≠ true) ↔ rems i j := by decide +kernel
  simp only [LeftOver,exists_eq_left, D, base_reach]
  exact check c x

theorem six (c : Fin 3) : ∀ x : X, x = 6 → ∀ y, ¬ Reach (D c) PC x y := by
  rintro x rfl y
  rw [D,base_reach]
  exact (by decide +kernel : ∀ i : Fin 3, ∀ j : X, PCP.reach (seed i) 6 j ≠ true) c y

theorem triangle (c : Fin 3) : Triangle (Reach (D c) PC) 1 2 4 := by
  have t : ∀ i : Fin 3, PCP.reach (seed i) 1 2 = true ∧ PCP.reach (seed i) 2 4 = true ∧
     PCP.reach (seed i) 4 1 = true ∧ PCP.reach (seed i) 2 1 ≠ true ∧
     PCP.reach (seed i) 4 2 ≠ true ∧ PCP.reach (seed i) 1 4 ≠ true := by decide +kernel
  simp only [Triangle,D,base_reach]
  exact t c

theorem bothWays : Reach (D 0) PC 0 4 ∧ Reach (D 0) PC 4 0 := by
  simp only [D,base_reach]
  decide +kernel

theorem zeroCase : ¬ ∃ K, Kernel (D 2) PC K := by
  have h : seed 2 = ten := by
    funext x y
    exact (by decide +kernel : ∀ i j : X, seed 2 i j = ten i j) x y
  rw [D,h]
  exact base_no_kernel _ checkedTen

theorem tiny (c : Fin 3) (hc : c ≠ 2) (x : X) :
    LeftOver (D c) (fun v => v = 6) x ↔ x = 4 ∨ (c = 0 ∧ x = 0) := by
  rw [residual]; simp [rems,hc]

theorem connected (c : Fin 3) (hc : c ≠ 2) {x y : X}
    (a : LeftOver (D c) (fun v => v = 6) x)
    (b : LeftOver (D c) (fun v => v = 6) y)
    (ne : x ≠ y) : Reach (D c) PC x y := by
  rw [tiny c hc] at a b
  rcases a with rfl|⟨rfl,rfl⟩ <;> rcases b with rfl|⟨h,rfl⟩
  · contradiction
  · subst c; exact bothWays.2
  · exact bothWays.1
  · contradiction

def pair (x : X) := fun y : X => y = 6 ∨ y = x
def Candidate (c : Fin 3) (x : X) := c ≠ 2 ∧ (x = 4 ∨ (c = 0 ∧ x = 0))

theorem classify (c : Fin 3) (K : X → Prop) :
    Kernel (D c) PC K ↔ ∃ x, Candidate c x ∧ K = pair x := by
  classical
  by_cases hc : c = 2
  · subst c
    exact ⟨fun h => (zeroCase ⟨_,h⟩).elim, by rintro ⟨_,⟨bad,_⟩,_⟩; exact (bad rfl).elim⟩
  rw [peel (six c)]
  constructor
  · rintro ⟨J,h,rfl⟩
    have ex : ∃ x, J x := by
      by_cases hj : J 4
      · exact ⟨4,hj⟩
      obtain ⟨y,k,_⟩ := h.ab 4 ((tiny c hc _).mpr (.inl rfl)) hj
      exact ⟨y,k⟩
    obtain ⟨x,k⟩ := ex
    refine ⟨x,⟨hc,(tiny c hc x).mp (h.sub x k)⟩,?_⟩
    funext y
    have iffJ : J y ↔ y = x := by
      refine ⟨fun j => Classical.byContradiction (fun ne => ?_),by rintro rfl; exact k⟩
      exact h.ind _ _ j k (connected c hc (h.sub y j) (h.sub x k) ne)
    simp only [pair,iffJ]
  · rintro ⟨x,⟨_,w⟩,rfl⟩
    have u := (tiny c hc x).mpr w
    refine ⟨fun y => y = x,⟨?_,?_,?_⟩,rfl⟩
    · rintro _ rfl; exact u
    · rintro _ _ rfl rfl h; exact Boundary.distinct h rfl
    · intro y v ne
      exact ⟨x,rfl,connected c hc v u ne⟩

theorem good_seed (c : Fin 3) : Good (D c) PC := by
  have chk : (PCP.directed (seed c)).all (testRoot (seed c)) = true :=
    (by decide +kernel : ∀ i : Fin 3, (PCP.directed (seed i)).all (testRoot (seed i)) = true) c
  intro x y k xs q a hr hd
  change seed c x y = some k at a
  have h := run_data (.step (p:=none) a (by trivial) hr :
    Run (base (seed c)) AnyTurn none x (x::xs) x q) (by simp)
  have hy : xs.headD x = y := by
    cases hr with
    | nil => rfl
    | step => rfl
  have hh := List.all_eq_true.mp chk _ ((PCP.directed_iff _ _).mpr ⟨hd,h.2.1⟩)
  simp only [testRoot,h.2.2.1,h.2.2.2,hy,a] at hh
  cases q <;> simp_all [OK,PC]

open Variable.Node
variable {m : X → X → Nat}

theorem expanded (c : Fin 3) (s : Variable.Plan (D c) PC m) :
    Good (Variable.Expand (D c) s) PC ∧
    (∀ J, Kernel (Variable.Expand (D c) s) PC J ↔
      ∃ x, Candidate c x ∧ J = Variable.extend (pair x)) ∧
    (∀ I : Type, ¬ ClassTest (Reach (Variable.Expand (D c) s) PC) I) := by
  refine ⟨Variable.good_transfer s (good_seed c),?_,?_⟩
  · intro J
    constructor
    · intro h
      obtain ⟨K,k,hk,_⟩ := (Variable.kernel_bijection _ s J).mp h
      obtain ⟨x,hx,rfl⟩ := (classify c K).mp k
      exact ⟨x,hx,hk⟩
    · rintro ⟨x,hx,rfl⟩
      exact (Variable.kernel_transfer _ s _).mpr ((classify c _).mpr ⟨x,hx,rfl⟩)
  · intro I
    apply obstruction (a:=Variable.Node.old 1) (b:=Variable.Node.old 2) (c:=Variable.Node.old 4)
    simp only [Triangle,Variable.reach_transfer]
    exact triangle c

theorem different (c : Fin 3) (m : X → X → Nat) :
    Variable.extend (G:=D c) (m:=m) (pair 0) ≠ Variable.extend (pair 4) := by
  intro h
  have := congrFun h (Variable.Node.old 0)
  simp [Variable.extend,pair] at this

-- Transport a walk while allowing its colours to change.
theorem transport {H : Graph V} (h : ∀ x y a, G x y a → ∃ b, H x y b)
    {p x xs z q} (w : Run G AnyTurn p x xs z q) :
    ∀ p', ∃ q', Run H AnyTurn p' x xs z q' := by
  induction w with
  | nil => exact fun _ => ⟨_,.nil⟩
  | step a _ _ ih =>
    obtain ⟨b,hb⟩ := h _ _ _ a
    obtain ⟨t,ht⟩ := ih (some b)
    intro p'
    exact ⟨t,.step hb (by cases p' <;> trivial) ht⟩

theorem weighted {H : Graph V} {M : V → V → Nat} {n}
    (h : ∀ x y a, G x y a → ∃ b, H x y b)
    (w : ∃ x, Variable.WeightedCircuit G M x n) :
    ∃ x, Variable.WeightedCircuit H M x n := by
  obtain ⟨x,xs,q,r,nd,ne,e⟩ := w
  obtain ⟨t,ht⟩ := transport h r none
  exact ⟨x,xs,t,ht,nd,ne,e⟩

theorem lengths (c : Fin 3) (s : Variable.Plan (D c) PC m) (n : Nat) :
    (∃ x, Circuit (Variable.Expand (D c) s) x n) ↔ n ∈ Variable.totals m := by
  have eq : ∀ i : Fin 3, ∀ x y : X, (seed i x y).isSome = (ten x y).isSome := by decide +kernel
  rw [Variable.cycle_lengths, ← Variable.all_totals]
  constructor
  · apply weighted
    intro x y a h
    change seed c x y = some a at h
    exact Option.isSome_iff_exists.mp (by rw [← eq c x y,h]; rfl)
  · apply weighted
    intro x y a h
    change ten x y = some a at h
    exact Option.isSome_iff_exists.mp (by rw [eq c x y,h]; rfl)

def width (k : Nat) (_ y : X) := if y = 6 then 0 else 2*k+3

theorem width_ok (c : Fin 3) (k : Nat) (e : Arc (D c)) : Variable.size (width k) e ≠ 1 := by
  unfold Variable.size width
  split <;> omega

def plan (c : Fin 3) (k : Nat) := Variable.flexiblePlan (D c) (width k) (width_ok c k)
abbrev big (c : Fin 3) (k : Nat) := Variable.Expand (D c) (plan c k)

theorem family (c : Fin 3) (k : Nat) :
    Bipartite (big c k) ∧ Palette (big c k) 3 ∧ Good (big c k) PC ∧
    (∀ n, (∃ x, Circuit (big c k) x n) ↔ n = 3 * (2*k+4)) ∧
    (∀ J, Kernel (big c k) PC J ↔ ∃ x, Candidate c x ∧ J = Variable.extend (pair x)) ∧
    (∀ I : Type, ¬ ClassTest (Reach (big c k) PC) I) := by
  obtain ⟨good,cl,obs⟩ := expanded c (plan c k)
  refine ⟨?_,?_,good,?_,cl,obs⟩
  · apply (Variable.bipartite_iff _ (plan c k)).mpr
    refine ⟨fun x => decide (x = 6),?_⟩
    intro e
    have not6 : e.src ≠ 6 := by
      have v := e.valid
      change seed c e.src e.dst = some e.col at v
      intro h
      rw [h] at v
      have no : ∀ i : Fin 3, ∀ x : X, seed i 6 x = none := by decide +kernel
      rw [no] at v
      contradiction
    have h : (2*k+3+1)%2=0 := by omega
    by_cases dst : e.dst = 6 <;> simp [Variable.phase,Variable.size,width,not6,dst,h]
  · apply Variable.mixed_palette
    have b : ∀ i : Fin 3, ∀ x y : X, (seed i x y).all (· < 3) = true := by decide +kernel
    intro x y d a
    change seed c x y = some d at a
    simpa [a] using b c x y
  · intro n
    rw [lengths c (plan c k) n]
    simp [Variable.totals,Variable.tri,width]
    <;> omega

#print axioms peel
#print axioms obstruction
#print axioms classify
#print axioms expanded
#print axioms different
#print axioms lengths
#print axioms family
end Stretch.SinkChoice
