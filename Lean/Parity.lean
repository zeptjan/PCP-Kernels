import Family
namespace Stretch.Boundary
variable {V : Type} {G H : Graph V}

def EvenCycles (G : Graph V) := ∀ x n, Circuit G x n → n % 2 = 0
def TwoColours (G : Graph V) := ∃ a b, ∀ x y c, G x y c → c = a ∨ c = b

def Walk (G : Graph V) (x : V) (xs : List V) (y : V) :=
  ∃ q, Run G AnyTurn none x xs y q
def Path0 (G : Graph V) (x y : V) := ∃ xs, Walk G x xs y
def Same (G : Graph V) (x y : V) := Path0 G x y ∧ Path0 G y x

variable {x y z u : V} {c : Nat} {xs ys : List V} {p q : Option Nat}
theorem forget {R : Rule} (h : Run G R p x xs y q) (p' : Option Nat) :
    ∃ q', Run G AnyTurn p' x xs y q' := by
  induction h generalizing p' with
  | nil => exact ⟨_,.nil⟩
  | @step _ _ c _ _ _ _ a _ _ ih =>
    obtain ⟨_,r⟩ := ih (some c)
    exact ⟨_,.step a (by cases p' <;> trivial) r⟩

theorem empty (G : Graph V) (x : V) : Walk G x [] x := ⟨_,.nil⟩
theorem Walk.cons (a : G x y c) (h : Walk G y xs z) : Walk G x (x::xs) z := by
  obtain ⟨_,hr⟩ := h
  obtain ⟨_,r⟩ := forget hr (some c)
  exact ⟨_,.step a trivial r⟩
theorem Walk.cat (h : Walk G x xs y) (k : Walk G y ys z) : Walk G x (xs ++ ys) z := by
  obtain ⟨_,r⟩ := h
  suffices ∀ {p q x xs}, Run G AnyTurn p x xs y q → Walk G x (xs ++ ys) z from this r
  clear r
  intro p q x xs run
  induction run with
  | nil => exact k
  | step a _ _ ih => exact Walk.cons a (ih k)
theorem Walk.weaken (h : Walk G x xs y) (sub : ∀ a b c, G a b c → H a b c) :
    Walk H x xs y := by
  obtain ⟨_,r⟩ := h
  suffices ∀ {p q x xs y}, Run G AnyTurn p x xs y q → Walk H x xs y from this r
  intro p q x xs y run
  induction run with
  | nil => exact empty _ _
  | step a _ _ ih => exact Walk.cons (sub _ _ _ a) ih

theorem Path0.refl (G : Graph V) (x : V) : Path0 G x x := ⟨[], empty _ _⟩
theorem Path0.edge (h : G x y c) : Path0 G x y := ⟨_,Walk.cons h (empty _ _)⟩
theorem Path0.trans (h : Path0 G x y) (k : Path0 G y z) : Path0 G x z := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := k
  exact ⟨_,a.cat b⟩

-- Drop the prefix through a specified vertex. The vertex list includes the endpoint.
theorem cut (h : Walk G y xs z) (d : (xs ++ [z]).Nodup) (m : x ∈ xs ++ [z]) :
    ∃ l r, Walk G y l x ∧ Walk G x r z ∧ (l ++ [x]).Nodup ∧
      (r ++ [z]).Nodup ∧ xs = l ++ r := by
  induction xs generalizing y with
  | nil =>
    obtain ⟨_,run⟩ := h
    cases run
    simp at m
    subst x
    exact ⟨[],[],empty _ _,empty _ _,by simp,by simp,rfl⟩
  | cons a xs ih =>
    obtain ⟨_,run⟩ := h
    cases run with
    | @step _ t c _ _ _ _ e _ tail =>
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp d
      rcases List.mem_cons.mp m with eq|mem
      · subst x
        exact ⟨[],_,empty _ _,Walk.cons e (forget tail none),by simp,d,rfl⟩
      · obtain ⟨l,r,hl,hr,dl,dr,eq⟩ := ih (y:=t) (forget tail none) hd mem
        subst xs
        refine ⟨_::l,r,Walk.cons e hl,hr,List.nodup_cons.mpr ⟨?_,dl⟩,dr,rfl⟩
        intro ha
        apply hn
        rcases List.mem_append.mp ha with j|j
        · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl j)))
        · exact (List.mem_singleton.mp j).symm ▸ mem

-- Shorten an ordinary walk without changing its length parity.
theorem shorten (ev : EvenCycles G) (h : Walk G x xs z) :
    ∃ ys, Walk G x ys z ∧ (ys ++ [z]).Nodup ∧ ys.length % 2 = xs.length % 2 := by
  induction xs generalizing x with
  | nil =>
    obtain ⟨_,run⟩ := h
    cases run
    exact ⟨[],empty _ _,by simp,rfl⟩
  | cons a xs ih =>
    obtain ⟨_,run⟩ := h
    cases run with
    | @step a t c _ _ _ _ e _ tail =>
      obtain ⟨ys,walk,hd,par⟩ := ih (x:=t) (forget tail none)
      by_cases m : a ∈ ys ++ [z]
      · obtain ⟨l,r,hl,hr,dl,dr,eq⟩ := cut walk hd m
        obtain ⟨q,cy⟩ := Walk.cons e hl
        have nod : (a::l).Nodup := List.perm_append_comm.nodup_iff.mp dl
        have even := ev a (a::l).length ⟨_,q,cy,nod,rfl,by simp⟩
        subst ys
        refine ⟨r,hr,dr,?_⟩
        simp only [List.length_append,List.length_cons] at *
        omega
      · refine ⟨_,Walk.cons e walk,List.nodup_cons.mpr ⟨m,hd⟩,?_⟩
        simp only [List.length_cons]; omega

theorem closed_even (ev : EvenCycles G) (h : Walk G a xs a) : xs.length % 2 = 0 := by
  obtain ⟨l,⟨_,run⟩,d,p⟩ := shorten ev h
  cases run with
  | nil => exact p.symm
  | step => simp at d

theorem sides (ev : EvenCycles G) (r : V) :
    ∃ b : V → Bool, ∀ x y c, Same G r x → Same G r y → G x y c → b x ≠ b y := by
  classical
  let bit (x : V) := ∃ l, Walk G r l x ∧ l.length % 2 = 0
  refine ⟨fun x => decide (bit x),?_⟩
  intro x y c hx hy e
  obtain ⟨l,hl⟩ := hx.1
  obtain ⟨t,ht⟩ := hy.2
  have base := closed_even ev (hl.cat (Walk.cons e ht))
  simp only [List.length_append,List.length_cons] at base
  have diff : ¬ (bit x ↔ bit y) := by
    intro iffxy
    by_cases he : l.length % 2 = 0
    · obtain ⟨s,hs,pe⟩ := iffxy.mp ⟨l,hl,he⟩
      have other := closed_even ev (hs.cat ht)
      simp only [List.length_append] at other
      omega
    · obtain ⟨s,hs,pe⟩ := iffxy.mpr ⟨_,hl.cat (Walk.cons e (empty G y)),by
        simp only [List.length_append,List.length_cons,List.length_nil]; omega⟩
      have other := closed_even ev (hs.cat (Walk.cons e ht))
      simp only [List.length_append,List.length_cons] at other
      omega
  intro eq
  exact diff (by simpa using Bool.eq_iff_iff.mp eq)

-- Move one edge around a simple cycle to inspect each consecutive pair.
theorem alternates (two : TwoColours G) (good : Good G PC)
    (a : G u x c) (tail : Run G AnyTurn (some c) x xs z q)
    (back : Walk G z ys u) (d : ((u::xs) ++ ys).Nodup) :
    ∃ k, q = some k ∧ (k = c ↔ xs.length % 2 = 0) ∧ ∃ i j, G i j k := by
  induction xs generalizing u x c ys with
  | nil =>
    cases tail
    exact ⟨_,rfl,by simp,_,_,a⟩
  | cons t xs ih =>
    cases tail with
    | @step t y f _ _ _ _ e _ rest =>
      have w : Walk G y xs z := forget rest none
      obtain ⟨_,wr⟩ := w.cat back
      have hd : ((t::xs) ++ ys ++ [u]).Nodup :=
        (List.perm_append_comm (l₁:=[u]) (l₂:=(t::xs)++ys)).nodup_iff.mp d
      have ne : c ≠ f := good t y f _ _ e (rotate_run wr a (some f)) hd
      have back' := back.cat (Walk.cons a (empty G t))
      rw [List.append_assoc] at hd
      obtain ⟨k,eq,par,i,j,last⟩ := ih e rest back' hd
      obtain ⟨p,r,b⟩ := two
      have h1 := b _ _ _ a
      have h2 := b _ _ _ e
      have h3 := b _ _ _ last
      refine ⟨k,eq,?_,i,j,last⟩
      have swap : k = c ↔ k ≠ f := by grind
      rw [swap, ne_eq,par,List.length_cons]
      omega

theorem parity (two : TwoColours G) (good : Good G PC) : EvenCycles G := by
  intro x n h
  obtain ⟨xs,q,r,d,rfl,pos⟩ := h
  cases r with
  | nil => simp at pos
  | @step x y c _ xs _ _ a _ tail =>
    obtain ⟨k,rfl,par,_⟩ := alternates two good a tail (empty G x) (by simpa using d)
    have ne : k ≠ c := good x y c _ _ a tail d
    have odd := mt par.mpr ne
    rw [List.length_cons]; omega
end Stretch.Boundary
