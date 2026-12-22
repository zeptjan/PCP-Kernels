import Parity
import Selection

/-! Every finite digraph without odd directed cycles has a PCP-kernel if the
arcs within each strongly connected component use at most two colours.
The palette may change between components. Crossing arcs are unrestricted. -/
namespace Stretch.Boundary
open Selection
variable {V : Type} {G : Graph V} {r x y z : V} {p q : Option Nat} {xs : List V}

def LocalTwo (G : Graph V) := ∀ r, ∃ a d, ∀ x y c,
    Same G r x → Same G r y → G x y c → c = a ∨ c = d

def tag (a : Nat) (b : V → Bool) (x : V) (c : Nat) := (decide (c = a)) ^^ b x
def Part (G : Graph V) (a : Nat) (b : V → Bool) (i : Bool) : Graph V :=
  fun x y c => G x y c ∧ tag a b x c = i

structure Frame (G : Graph V) (r : V) where
  a : Nat
  d : Nat
  bit : V → Bool
  pair : ∀ x y c, Same G r x → Same G r y → G x y c → c = a ∨ c = d
  side : ∀ x y c, Same G r x → Same G r y → G x y c → bit x ≠ bit y

def Ready (F : Frame G r) (x : V) (p : Option Nat) (i : Bool) :=
  ∀ j, p = some j → (j = F.a ∨ j = F.d) ∧ tag F.a F.bit x j ≠ i

theorem after (F : Frame G r) {c i} (hx : Same G r x) (hy : Same G r y)
    (h : Part G F.a F.bit i x y c) : Ready F y (some c) i := by
  intro j e
  cases e
  refine ⟨F.pair x y c hx hy h.1,?_⟩
  rw [← h.2]
  have ne := F.side _ _ _ hx hy h.1
  unfold tag
  cases decide (c = F.a) <;> simp [Ne.symm ne]

theorem legal (F : Frame G r) {c i} (hx : Same G r x) (hy : Same G r y)
    (a : G x y c) (ready : Ready F x p i) (turn : OK PC p c) (somep : p ≠ none) :
    tag F.a F.bit x c = i := by
  cases p with
  | none => contradiction
  | some j =>
    obtain ⟨hj,ne⟩ := ready j rfl
    have hc := F.pair x y c hx hy a
    change j ≠ c at turn
    have op : decide (c = F.a) ≠ decide (j = F.a) := by
      intro h
      have eq : (c = F.a) ↔ (j = F.a) := by simpa using Bool.eq_iff_iff.mp h
      grind
    unfold tag at *
    have xor_arg : ∀ u v w i : Bool, u ≠ v → (v ^^ w) ≠ i → (u ^^ w) = i := by decide
    exact xor_arg _ _ _ _ op ne

theorem to_part (F : Frame G r) (h : Run G PC p x xs z q) (hx : Path0 G r x)
    (hz : Path0 G z r) {i} (ready : Ready F x p i) (sp : p ≠ none) :
    Walk (Part G F.a F.bit i) x xs z := by
  induction h with
  | nil => exact empty _ _
  | @step x y c p xs z q e ok rest ih =>
    have yr : Path0 G y r := Path0.trans ⟨_,forget rest none⟩ hz
    have ry := hx.trans (Path0.edge e)
    have sx : Same G r x := ⟨hx,(Path0.edge e).trans yr⟩
    have sy : Same G r y := ⟨ry,yr⟩
    have a : Part G F.a F.bit i x y c := ⟨e,legal F sx sy e ready ok sp⟩
    exact Walk.cons a (ih ry hz (after F sx sy a) (by simp))

theorem of_part (F : Frame G r) {i} (h : Walk (Part G F.a F.bit i) x xs z)
    (hx : Path0 G r x) (hz : Path0 G z r) (ready : Ready F x p i) :
    ∃ q, Run G PC p x xs z q := by
  induction xs generalizing x p with
  | nil =>
    obtain ⟨_,run⟩ := h
    cases run
    exact ⟨_,.nil⟩
  | cons x xs ih =>
    obtain ⟨_,run⟩ := h
    cases run with
    | @step _ y c _ _ _ _ a _ tail =>
      have w : Walk (Part G F.a F.bit i) y xs z := forget tail none
      have yr : Path0 G y r := Path0.trans ⟨_,w.weaken (fun _ _ _ e => e.1)⟩ hz
      have ry := hx.trans (Path0.edge a.1)
      have sx : Same G r x := ⟨hx,(Path0.edge a.1).trans yr⟩
      obtain ⟨q,t⟩ := ih w ry (after F sx ⟨ry,yr⟩ a)
      refine ⟨q,.step a.1 ?_ t⟩
      cases p with
      | none => trivial
      | some j =>
        change j ≠ c
        rintro rfl
        exact (ready _ rfl).2 a.2

theorem sub_even (ev : EvenCycles G) (a : Nat) (b : V → Bool) (i) :
    EvenCycles (Part G a b i) := by
  rintro x n ⟨xs,q,run,d,rfl,pos⟩
  have w : Walk (Part G a b i) x xs x := ⟨q,run⟩
  exact closed_even ev (w.weaken (fun _ _ _ e => e.1))

theorem distinct (h : Reach G PC x y) : x ≠ y := by
  rintro rfl
  obtain ⟨_,_,run,ne,d⟩ := h
  cases run with
  | nil => contradiction
  | step => simp at d

theorem mono_iff (F : Frame G r) (ev : EvenCycles G) (hx : Same G r x)
    (hz : Same G r z) (ne : x ≠ z) :
    Reach G PC x z ↔ ∃ i, Path0 (Part G F.a F.bit i) x z := by
  constructor
  · rintro ⟨_,_,run,hn,_⟩
    cases run with
    | nil => contradiction
    | @step x y c _ _ _ _ e _ tail =>
      let i := tag F.a F.bit x c
      have a : Part G F.a F.bit i x y c := ⟨e,rfl⟩
      have sy : Same G r y := ⟨hx.1.trans (Path0.edge e),
        Path0.trans ⟨_,forget tail none⟩ hz.2⟩
      exact ⟨i,_,Walk.cons a (to_part F tail sy.1 hz.2 (after F hx sy a) (by simp))⟩
  · rintro ⟨i,l,w⟩
    obtain ⟨ys,s,d,_⟩ := shorten (sub_even ev _ _ i) w
    obtain ⟨_,run⟩ := of_part F s hx.1 hz.2 (p:=none) (by intro j h; cases h)
    refine ⟨_,_,run,?_,d⟩
    rintro rfl
    cases run
    contradiction

-- Reachability is always in G, even when only some endpoints are eligible.
structure OnList (G : Graph V) (l : List V) (K : V → Prop) : Prop where
  sub : ∀ x, K x → x ∈ l
  ind : ∀ x y, K x → K y → ¬ Reach G PC x y
  abs : ∀ x ∈ l, ¬ K x → ∃ y, K y ∧ Reach G PC x y

theorem component (ev : EvenCycles G) (pal : LocalTwo G)
    (r : V) (l : List V) (all : ∀ x ∈ l, Same G r x) : ∃ K, OnList G l K := by
  obtain ⟨a,d,hp⟩ := pal r
  obtain ⟨b,hb⟩ := sides ev r
  let F : Frame G r := ⟨a,d,b,hp,hb⟩
  let M (i) := Path0 (Part G F.a F.bit i)
  have trans (i) : Tr (M i) := fun _ _ _ h k => Path0.trans h k
  obtain ⟨K,sub,ind,ab⟩ := two (trans false) (trans true) l
  refine ⟨K,sub,?_,?_⟩
  · intro x y k j h
    have ne := distinct h
    obtain ⟨i,w⟩ := (mono_iff F ev (all x (sub x k)) (all y (sub y j)) ne).mp h
    apply ind x y k j ne
    cases i
    · exact .inl w
    · exact .inr w
  · intro x hx nk
    obtain ⟨y,ky,w⟩ := ab x hx nk
    have ne : x ≠ y := by rintro rfl; contradiction
    refine ⟨y,ky,(mono_iff F ev (all x hx) (all y (sub y ky)) ne).mpr ?_⟩
    exact w.elim (fun v => ⟨false,v⟩) (fun v => ⟨true,v⟩)

theorem underlying (h : Reach G PC x y) : Path0 G x y := by
  obtain ⟨_,_,run,_⟩ := h
  exact ⟨_,forget run none⟩

-- Stronger statement for arbitrary eligible endpoint lists.
theorem restricted (ev : EvenCycles G) (pal : LocalTwo G)
    (l : List V) : ∃ K, OnList G l K := by
  classical
  by_cases ex : ∃ t, t ∈ l
  · obtain ⟨t,ht⟩ := ex
    have tr : Tr (Path0 G) := fun _ _ _ h k => h.trans k
    obtain ⟨r,sink,_⟩ := top (strict_tr tr) (fun _ h => h.2 h.1) ht
    let c := l.filter fun x => decide (Same G r x)
    have mc (x) : x ∈ c ↔ x ∈ l ∧ Same G r x := by simp [c]
    have root : r ∈ c := (mc r).mpr ⟨sink.1,Path0.refl _ _,Path0.refl _ _⟩
    obtain ⟨K,k⟩ := component ev pal r c (fun x hx => ((mc x).mp hx).2)
    let s := l.filter fun x => decide (x ∉ c ∧ ¬ ∃ y, K y ∧ Reach G PC x y)
    have ms (x) : x ∈ s ↔ x ∈ l ∧ x ∉ c ∧ ¬ ∃ y, K y ∧ Reach G PC x y := by
      simp only [s,List.mem_filter,decide_eq_true_eq]
    have lt : s.length < l.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨r,sink.1,by simp [root]⟩
    obtain ⟨J,j⟩ := restricted ev pal s
    refine ⟨fun x => K x ∨ J x,?_,?_,?_⟩
    · intro x hx
      exact hx.elim (fun h => ((mc x).mp (k.sub x h)).1)
        (fun h => ((ms x).mp (j.sub x h)).1)
    · intro x y hx hy path
      rcases hx with a|a <;> rcases hy with b|b
      · exact k.ind x y a b path
      · have ry := ((mc x).mp (k.sub x a)).2.1.trans (underlying path)
        obtain ⟨yl,nc,_⟩ := (ms y).mp (j.sub y b)
        have yr : Path0 G y r := Classical.byContradiction (fun n => sink.2 y yl ⟨ry,n⟩)
        exact nc ((mc y).mpr ⟨yl,ry,yr⟩)
      · exact ((ms x).mp (j.sub x a)).2.2 ⟨y,b,path⟩
      · exact j.ind x y a b path
    · intro x hx hn
      by_cases hit : ∃ y, K y ∧ Reach G PC x y
      · obtain ⟨y,b,p⟩ := hit
        exact ⟨_,.inl b,p⟩
      by_cases here : x ∈ c
      · exact False.elim (hit (k.abs _ here (fun h => hn (.inl h))))
      obtain ⟨y,b,p⟩ := j.abs x ((ms x).mpr ⟨hx,here,hit⟩) (fun h => hn (.inr h))
      exact ⟨_,.inr b,p⟩
  · exact ⟨fun _ => False, fun _ h => h.elim, fun _ _ h => h.elim,
        fun x hx => False.elim (ex ⟨x,hx⟩)⟩
termination_by l.length
decreasing_by exact lt

theorem local_boundary (fin : Covered V) (pal : LocalTwo G) (ev : EvenCycles G) :
    ∃ K, Kernel G PC K := by
  obtain ⟨l,cover⟩ := fin
  obtain ⟨K,k⟩ := restricted ev pal l
  exact ⟨K,k.ind,fun x => k.abs x (cover x)⟩

theorem theoremB (fin : Covered V) (two : TwoColours G) (ev : EvenCycles G) :
    ∃ K, Kernel G PC K := by
  obtain ⟨a,d,h⟩ := two
  exact local_boundary fin (fun _ => ⟨a,d,fun x y c _ _ => h x y c⟩) ev

theorem theoremA (fin : Covered V) (two : TwoColours G) (good : Good G PC) :
    ∃ K, Kernel G PC K := theoremB fin two (parity two good)

theorem sharp :
    (∃ G : Graph (Fin 10), Palette G 3 ∧ Good G PC ∧ ¬ ∃ K, Kernel G PC K) ∧
    (∀ (W : Type) (H : Graph W), Covered W → TwoColours H → Good H PC →
      ∃ K, Kernel H PC K) :=
  ⟨⟨base ten,ten_palette,ten_good,base_no_kernel ten checkedTen⟩,
   fun _ _ fin two good => theoremA fin two good⟩

#print axioms Selection.two
#print axioms parity
#print axioms sides
#print axioms mono_iff
#print axioms restricted
#print axioms local_boundary
#print axioms theoremB
#print axioms theoremA
#print axioms sharp
end Stretch.Boundary
