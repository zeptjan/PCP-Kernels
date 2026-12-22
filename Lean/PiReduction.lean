import TwoColour

/-!
Stage 5 and the two-class criterion cited as Theorem 2 on p. 985
of Galeana-Sánchez and Montellano-Ballesteros (2017).
We work with endpoint relations. The interpretation as a subfamily
of actual paths and the alternative global Theorem 3 argument are in the paper.
-/
namespace Stretch.PiReduction
open Selection Boundary
variable {V : Type} {G : Graph V}

-- Break mutual reachability ties without losing any unordered conflict.
def orient (A : Rel V) (f : V → Nat) (x y : V) :=
  A x y ∧ (¬ A y x ∨ f x < f y)

theorem orient_tr {A : Rel V} (tr : Tr A) (f : V → Nat) : Tr (orient A f) := by
  intro x y z h k
  refine ⟨tr h.1 k.1,?_⟩
  by_cases hz : A z x
  · exact .inr (Nat.lt_trans (h.2.resolve_left (fun e => e (tr k.1 hz)))
        (k.2.resolve_left (fun e => e (tr hz h.1))))
  · exact .inl hz

theorem orient_irrefl (A : Rel V) (f : V → Nat) (x : V) : ¬ orient A f x x :=
  fun h => (Nat.lt_irrefl _) (h.2.resolve_left (fun e => e h.1))

structure Reduction (G : Graph V) (l : List V) (T : Bool → Rel V) : Prop where
  transitive : ∀ i, Tr (T i)
  strict : ∀ i x, ¬ T i x x
  sound : ∀ i x y, T i x y → x ∈ l ∧ y ∈ l ∧ Reach G PC x y
  conflicts : ∀ x ∈ l, ∀ y ∈ l, Reach G PC x y → ∃ i, T i x y ∨ T i y x

theorem local_reduction (ev : EvenCycles G) (pal : LocalTwo G)
    (r : V) (l : List V) (inside : ∀ x ∈ l, Same G r x) :
    ∃ T, Reduction G l T := by
  classical
  obtain ⟨a,d,hp⟩ := pal r
  obtain ⟨b,hb⟩ := sides ev r
  let F : Frame G r := ⟨a,d,b,hp,hb⟩
  obtain ⟨f,hf⟩ := numbering l
  let M (i : Bool) : Rel V := Path0 (Part G F.a F.bit i)
  have mt (i) : Tr (M i) := fun _ _ _ h k => Path0.trans h k
  let T (i : Bool) (x y : V) := x ∈ l ∧ y ∈ l ∧ orient (M i) f x y
  refine ⟨T,?_,?_,?_,?_⟩
  · intro i x y z h k
    exact ⟨h.1,k.2.1,orient_tr (mt i) f h.2.2 k.2.2⟩
  · exact fun i x h => orient_irrefl _ _ _ h.2.2
  · rintro i x y ⟨hx,hy,h⟩
    have ne : x ≠ y := by
      rintro rfl
      exact orient_irrefl _ _ _ h
    exact ⟨hx,hy,(mono_iff F ev (inside x hx) (inside y hy) ne).mpr ⟨i,h.1⟩⟩
  · intro x hx y hy path
    have ne := distinct path
    obtain ⟨i,w⟩ := (mono_iff F ev (inside x hx) (inside y hy) ne).mp path
    refine ⟨i,?_⟩
    by_cases back : M i y x
    · have neq : f x ≠ f y := fun e => ne (hf x hx y hy e)
      rcases Nat.lt_or_gt_of_ne neq with h|h
      · exact .inl ⟨hx,hy,w,.inr h⟩
      · exact .inr ⟨hy,hx,back,.inr h⟩
    · exact .inl ⟨hx,hy,w,.inl back⟩

-- Any kernel of the reduced relations works for all proper paths on these endpoints.
theorem lift_kernel {l : List V} {T : Bool → Rel V} (h : Reduction G l T)
    {K : V → Prop} (sub : ∀ x, K x → x ∈ l)
    (ind : ∀ x y, K x → K y → x ≠ y → ¬ (T false x y ∨ T true x y))
    (ab : ∀ x ∈ l, ¬ K x → ∃ y, K y ∧ (T false x y ∨ T true x y)) :
    OnList G l K := by
  refine ⟨sub,?_,?_⟩
  · intro x y k j path
    have ne := distinct path
    obtain ⟨i,w⟩ := h.conflicts x (sub x k) y (sub y j) path
    have a := ind x y k j ne
    have b := ind y x j k ne.symm
    cases i <;> grind
  · intro x hx nk
    obtain ⟨y,ky,w⟩ := ab x hx nk
    exact ⟨y,ky,w.elim (fun a => (h.sound _ _ _ a).2.2) (fun b => (h.sound _ _ _ b).2.2)⟩

theorem via_two (ev : EvenCycles G) (pal : LocalTwo G)
    (r : V) (l : List V) (inside : ∀ x ∈ l, Same G r x) :
    ∃ K, OnList G l K := by
  obtain ⟨T,h⟩ := local_reduction ev pal r l inside
  obtain ⟨K,sub,ind,ab⟩ := Selection.two (h.transitive false) (h.transitive true) l
  exact ⟨K,lift_kernel h sub ind ab⟩

#print axioms local_reduction
#print axioms lift_kernel
#print axioms via_two
end Stretch.PiReduction
