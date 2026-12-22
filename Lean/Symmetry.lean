import Sound
namespace PCP
open Std.Sat Atom
variable {n : Nat}

def rename (g : Graph n) (f : V n → V n) : Graph n := fun i j => g (f i) (f j)

theorem linked_map (g : Graph n) (f : V n → V n) (p : List (V n)) :
    linked (arc g) (p.map f) = linked (arc (rename g f)) p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [List.map_cons,List.map_cons, linked, linked, ← List.map_cons,ih]; rfl

theorem turns_map (g : Graph n) (f : V n → V n) (p : List (V n)) :
    turns g (p.map f) = turns (rename g f) p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    match xs with
    | [] | [_] => rfl
    | y::z::t =>
      rw [List.map_cons,List.map_cons,List.map_cons,turns,turns,← List.map_cons,← List.map_cons,ih]
      rfl

theorem directed_map (g : Graph n) (f : V n → V n) (hf : ∀ x, f (f x) = x)
    (p : List (V n)) (h : p ∈ directed (rename g f)) : p.map f ∈ directed g := by
  rw [directed,mem_seqs] at *
  have e : ∀ x y, f x ≠ f y ↔ x ≠ y := by grind
  simp only [List.length_map, List.Nodup, List.pairwise_map, ne_eq,linked_map] at *
  simp only [← ne_eq, e]
  exact h

theorem cyc_map (g : Graph n) (f : V n → V n) (p : List (V n)) :
    cycleTest g (p.map f) = cycleTest (rename g f) p := by
  match p with
  | [] | [_] | [_,_] => rfl
  | a::b::c::t =>
    simp only [List.map_cons,cycleTest,arc,rename]
    have aux : ((c::t).map f).getLast?.getD (f b) = f ((c::t).getLast?.getD b) := by
      rw [List.getLast?_map]; cases (c::t).getLast? <;> rfl
    rw [List.map_cons] at aux
    rw [aux]
    rfl

theorem reach_imp (g : Graph n) (f : V n → V n) (hf : ∀ x, f (f x) = x)
    (u v : V n) (h : reach (rename g f) u v = true) : reach g (f u) (f v) = true := by
  obtain ⟨p,hp,hx⟩ := List.any_eq_true.mp h
  apply List.any_eq_true.mpr
  refine ⟨p.map f,directed_map g f hf p hp,?_⟩
  simp [startsEnds] at hx
  simp [startsEnds,List.head?_map,List.getLast?_map,hx,turns_map]
  grind

theorem counter_rename (g : Graph n) (f : V n → V n) (hf : ∀ x, f (f x) = x)
    (h : Counterexample g) : Counterexample (rename g f) := by
  have inv : rename (rename g f) f = g := by funext x y; simp [rename,hf]
  constructor
  · apply List.all_eq_true.mpr; intro p hp
    rw [← cyc_map]
    exact List.all_eq_true.mp h.1 _ (directed_map _ _ hf _ hp)
  · rintro ⟨s,hs⟩
    apply h.2
    refine ⟨fun i => s (f i),fun i => ?_⟩
    dsimp only
    rw [hs (f i)]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,verts,List.mem_finRange,true_and,Bool.and_eq_true]
    constructor
    · rintro ⟨j,hj,hr⟩
      refine ⟨f j,by simpa [hf],?_⟩
      simpa [hf] using reach_imp g f hf _ _ hr
    · rintro ⟨j,hj,hr⟩
      exact ⟨f j,hj,reach_imp (rename g f) f hf i j (by rw [inv]; exact hr)⟩

-- A present arc contributes bit zero. The first differing bit dominates.
def cost (g : Graph n) : List (V n × V n) → Nat
  | [] => 0
  | (i,j)::xs => (if arc g i j then 0 else 2^xs.length) + cost g xs

theorem cost_lt (g : Graph n) (xs : List (V n × V n)) : cost g xs < 2^xs.length := by
  induction xs with
  | nil => simp [cost]
  | cons e xs ih =>
    rcases e with ⟨i,j⟩
    rw [cost,List.length_cons,Nat.pow_succ]
    split <;> omega

theorem lex_ok (g : Graph n) (a b : V n) (xs : List (V n × V n)) (prev : L n)
    (h : CNF.Clause.eval (val g) prev = true ∨
      cost g xs ≤ cost (rename g (sw a b)) xs) :
    (lexRules a b prev xs).eval (val g) = true := by
  induction xs generalizing prev with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨i,j⟩
    let g' := rename g (sw a b)
    have he : arc g' i j = arc g (sw a b i) (sw a b j) := rfl
    have hn : CNF.Clause.eval (val g) prev = true ∨
        arc g i j ≠ arc g' i j ∨ cost g xs ≤ cost g' xs := by
      rcases h with h|h
      · exact Or.inl h
      right
      by_cases hh : arc g i j = arc g' i j
      · right
        change cost g ((i,j)::xs) ≤ cost g' ((i,j)::xs) at h
        rw [cost,cost,hh] at h
        exact Nat.le_of_add_le_add_left h
      · exact Or.inl hh
    rw [lexRules]
    split
    next ht =>
      apply ih
      simp only [Atom.edge.injEq] at ht
      have heq : arc g i j = arc g' i j := by rw [he]; exact congr (congrArg (arc g) ht.1) ht.2
      exact hn.imp_right (fun z => z.resolve_left (fun ne => ne heq))
    next =>
      simp only [CNF.eval_cons,Bool.and_eq_true]
      refine ⟨?_,?_,?_,ih _ ?_⟩
      · simp only [List.cons_append,List.nil_append,CNF.Clause.eval_cons,neg,pos,val, ← he]
        rcases h with h|h
        · simp [h]
        change cost g ((i,j)::xs) ≤ cost g' ((i,j)::xs) at h
        have bound := cost_lt g' xs
        rw [cost,cost] at h
        cases hx : arc g i j <;> cases hy : arc g' i j <;> simp [hx,hy] at h ⊢ <;> omega
      · simp [neg,pos,val]; grind
      · simp [pos,val]; grind
      · simp [neg,val,← he]
        grind

theorem exists_min (g : Graph n) (h : Counterexample g) :
    ∃ g' : Graph n, Counterexample g' ∧
      ∀ g'' : Graph n, Counterexample g'' → cost g' (pairs n) ≤ cost g'' (pairs n) := by
  generalize hd : cost g (pairs n) = d
  induction d using Nat.strongRecOn generalizing g with
  | ind d ih =>
    by_cases hm : ∀ y : Graph n, Counterexample y → d ≤ cost y (pairs n)
    · exact ⟨g,h,by rw [hd]; exact hm⟩
    · simp only [Classical.not_forall,Nat.not_le] at hm
      obtain ⟨y,hy,lt⟩ := hm
      exact ih _ lt y hy rfl

theorem unsat_excludes (hn : (formula n).Unsat) (g : Graph n) : ¬ Counterexample g := by
  intro bad
  obtain ⟨f,h,minimal⟩ := exists_min g bad
  have sat : (formula n).eval (val f) = true := by
    simp only [formula,CNF.eval_append,Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨rect_ok f,satMany _ _ (cyc_ok f h.1)⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · apply satMany; intro p _
      apply and_ok
      rw [List.all_append,steps_ok,bends_ok]
      rfl
    · apply satMany; intro i _
      apply satMany; intro j _
      exact reach_ok f i j
    · apply satMany; intro S _
      exact bad_ok f h.2 S
    · apply satMany; rintro ⟨a,b⟩ _
      dsimp only
      split
      · apply lex_ok; right
        exact minimal _ (counter_rename f (sw a b) (by intro x; unfold sw; split <;> grind) h)
      · rfl
  exact Bool.noConfusion ((hn (val f)).symm.trans sat)
end PCP
