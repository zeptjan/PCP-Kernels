import Std

/-! Two transitive relations have a common absorbing antichain for their union.
No antisymmetry or irreflexivity is required. All relations are kept fixed when
the list of eligible endpoints shrinks. -/
namespace Selection
variable {V : Type}
abbrev Rel (V : Type) := V → V → Prop
def Tr (R : Rel V) := ∀ ⦃x y z⦄, R x y → R y z → R x z
def Sink (R : Rel V) (l : List V) (x : V) := x ∈ l ∧ ∀ y, y ∈ l → ¬ R x y
def Strict (R : Rel V) (x y : V) := R x y ∧ ¬ R y x

theorem strict_tr {R : Rel V} (h : Tr R) : Tr (Strict R) :=
  fun _ _ _ a b => ⟨h a.1 b.1,fun c => b.2 (h c a.1)⟩

theorem top {R : Rel V} (ht : Tr R) (hi : ∀ x, ¬ R x x) {l : List V}
    {x} (hx : x ∈ l) : ∃ y, Sink R l y ∧ (x = y ∨ R x y) := by
  induction l generalizing x with
  | nil => simp at hx
  | cons a l ih =>
    have extend (y) (hy : Sink R l y) (hn : ¬ R y a) : Sink R (a::l) y := by
      refine ⟨List.mem_cons_of_mem _ hy.1, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hn
      · exact hy.2 z hz
    have chooseA : ∃ y, Sink R (a::l) y ∧ (a = y ∨ R a y) := by
      by_cases he : ∃ z, z ∈ l ∧ R a z
      · obtain ⟨z,hz,ha⟩ := he
        obtain ⟨y,hy,hr⟩ := ih hz
        have h : R a y := hr.elim (by rintro rfl; exact ha) (ht ha)
        exact ⟨y,extend y hy (fun e => hi a (ht h e)),.inr h⟩
      · refine ⟨a,⟨by simp,fun z hz h => ?_⟩,.inl rfl⟩
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hi _ h
        · exact he ⟨_,hz,h⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · exact chooseA
    obtain ⟨y,hy,hr⟩ := ih hx
    by_cases hya : R y a
    · have hxa : R x a := hr.elim (by rintro rfl; exact hya) (fun e => ht e hya)
      obtain ⟨z,hz,h⟩ := chooseA
      exact ⟨z,hz,.inr (h.elim (by rintro rfl; exact hxa) (ht hxa))⟩
    exact ⟨y,extend y hy hya,hr⟩

theorem numbering (l : List V) : ∃ f : V → Nat, ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  classical
  induction l with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons a l ih =>
    obtain ⟨f,h⟩ := ih
    refine ⟨fun x => if x = a then 0 else f x + 1, ?_⟩
    simp only [List.mem_cons]
    intro x hx y hy e
    split at e <;> split at e <;> first | omega | grind

-- When two red sinks conflict via blue, remove the source of that blue arrow.
-- Every former red sink must still be selected or blue-absorbed at termination.
theorem prune {R B : Rel V} (rt : Tr R) (ri : ∀ x, ¬ R x x) (bt : Tr B)
    (l : List V) :
    ∃ K : V → Prop, (∀ x, K x → x ∈ l) ∧
      (∀ x y, K x → K y → x ≠ y → ¬ R x y ∧ ¬ B x y) ∧
      (∀ x ∈ l, ¬ K x → ∃ y, K y ∧ (R x y ∨ B x y)) ∧
      (∀ x, Sink R l x → ¬ K x → ∃ y, K y ∧ B x y) := by
  classical
  by_cases hc : ∃ x y, Sink R l x ∧ Sink R l y ∧ x ≠ y ∧ B x y
  · obtain ⟨x,y,hx,hy,ne,b⟩ := hc
    let s := l.filter (fun z => decide (z ≠ x))
    have mem (z) : z ∈ s ↔ z ∈ l ∧ z ≠ x := by simp [s]
    have lt : s.length < l.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨x,hx.1,by simp⟩
    obtain ⟨K,sub,ind,ab,sink⟩ := prune rt ri bt s
    have keep (z) (hz : Sink R l z) (hn : z ≠ x) : Sink R s z :=
      ⟨(mem _).mpr ⟨hz.1,hn⟩,fun w hw => hz.2 w ((mem _).mp hw).1⟩
    have exitX : ∃ z, K z ∧ B x z := by
      by_cases ky : K y
      · exact ⟨_,ky,b⟩
      obtain ⟨w,kw,bw⟩ := sink y (keep y hy ne.symm) ky
      exact ⟨_,kw,bt b bw⟩
    refine ⟨K,fun z k => ((mem _).mp (sub z k)).1,ind,?_,?_⟩
    · intro z hz nk
      by_cases e : z = x
      · subst z
        obtain ⟨w,kw,bw⟩ := exitX
        exact ⟨_,kw,.inr bw⟩
      exact ab z ((mem _).mpr ⟨hz,e⟩) nk
    · intro z hz nk
      by_cases e : z = x
      · subst z; exact exitX
      exact sink z (keep z hz e) nk
  · refine ⟨Sink R l,fun _ h => h.1,?_,?_,fun _ h hn => False.elim (hn h)⟩
    · exact fun x y hx hy ne => ⟨hx.2 y hy.1,fun b => hc ⟨x,y,hx,hy,ne,b⟩⟩
    · intro x hx hn
      obtain ⟨y,hy,e⟩ := top rt ri hx
      rcases e with rfl|e
      · contradiction
      exact ⟨_,hy,.inl e⟩
termination_by l.length
decreasing_by exact lt

theorem two {A B : Rel V} (at' : Tr A) (bt : Tr B) (l : List V) :
    ∃ K : V → Prop, (∀ x, K x → x ∈ l) ∧
      (∀ x y, K x → K y → x ≠ y → ¬ (A x y ∨ B x y)) ∧
      (∀ x ∈ l, ¬ K x → ∃ y, K y ∧ (A x y ∨ B x y)) := by
  obtain ⟨f,hf⟩ := numbering l
  let R : Rel V := fun x y => A x y ∧ (¬ A y x ∨ f x < f y)
  have rt : Tr R := by
    intro x y z h k
    refine ⟨at' h.1 k.1,?_⟩
    by_cases g : A z x
    · exact .inr (Nat.lt_trans (h.2.resolve_left (fun e => e (at' k.1 g)))
        (k.2.resolve_left (fun e => e (at' g h.1))))
    exact .inl g
  have ri (x) : ¬ R x x := fun h => (Nat.lt_irrefl _) (h.2.resolve_left (fun e => e h.1))
  obtain ⟨K,sub,ind,ab,_⟩ := prune rt ri bt l
  refine ⟨K,sub,?_,?_⟩
  · intro x y k j ne h
    obtain ⟨h1,h2⟩ := ind x y k j ne
    have h3 := (ind y x j k ne.symm).1
    have neq := mt (hf x (sub _ k) y (sub _ j)) ne
    rcases h with a|b
    · by_cases ay : A y x
      · rcases Nat.lt_or_gt_of_ne neq with e|e
        · exact h1 ⟨a,.inr e⟩
        · exact h3 ⟨ay,.inr e⟩
      exact h1 ⟨a,.inl ay⟩
    exact h2 b
  · intro x hx nk
    obtain ⟨y,ky,e⟩ := ab x hx nk
    exact ⟨y,ky,e.imp_left (fun r => r.1)⟩
end Selection
