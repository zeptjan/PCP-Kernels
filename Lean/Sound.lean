import Encode
namespace PCP
open Std.Sat Atom
variable {n : Nat}

def val (g : Graph n) : Atom n → Bool
  | .edge i j => arc g i j
  | .eqc i j k => g i j == g j k
  | .path p => linked (arc g) p && turns g p
  | .r i j => reach g i j
  | .miss i S => !(S.any fun j => reach g i j)
  | .agree a b i j => arc g i j == arc g (sw a b i) (sw a b j)

def test (a : Atom n → Bool) (x : Atom n × Bool) := a x.1 == x.2

theorem satMany {α} {v : Atom n → Bool} (l : List α) (f : α → F n)
    (h : ∀ x, x ∈ l → (f x).eval v = true) : CNF.eval v (l.flatMap f) = true := by
  simp only [CNF.eval,List.all_eq_true,List.mem_flatMap]
  rintro c ⟨x,hx,hc⟩
  exact List.all_eq_true.mp (h x hx) c hc

theorem flip_or (a : Atom n → Bool) (l : L n) :
    CNF.Clause.eval a (l.map flip) = !(l.all (test a)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases x with
    | mk u b => cases b <;> simp [flip,test,ih]

theorem and_ok (a : Atom n → Bool) (o : Atom n) (l : L n)
    (h : a o = l.all (test a)) : (defineAnd o l).eval a = true := by
  simp only [defineAnd,CNF.eval_cons,CNF.Clause.eval_cons,flip_or,pos,neg]
  apply Bool.and_eq_true _ _ |>.mpr
  constructor
  · rw [h]; cases l.all (test a) <;> rfl
  · apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    by_cases ho : a o = true
    · have u := List.all_eq_true.mp (h.symm.trans ho) _ ht
      simp [ho,test] at u ⊢
      exact u
    · simp [Bool.eq_false_iff.mpr ho]

theorem or_ok (a : Atom n → Bool) (o : Atom n) (l : L n)
    (h : a o = l.any (test a)) : (defineOr o l).eval a = true := by
  simp only [defineOr,CNF.eval_cons,CNF.Clause.eval_cons,pos,neg]
  apply Bool.and_eq_true _ _ |>.mpr
  constructor
  · change ((a o == false) || l.any (test a)) = true
    rw [← h]; cases a o <;> rfl
  · apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨⟨x,b⟩,ht,rfl⟩ := List.mem_map.mp hc
    cases ho : a o with
    | true => simp [ho]
    | false =>
      have u := List.any_eq_false.mp (h.symm.trans ho) _ ht
      cases b <;> simp [test,flip,ho] at u ⊢ <;> exact u

theorem steps_ok (g : Graph n) (p : List (V n)) :
    (steps p).all (test (val g)) = linked (arc g) p := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t => rw [steps, List.all_cons, ih, linked]; simp [test,pos,val]

theorem bends_ok (g : Graph n) (p : List (V n)) :
    (bends p).all (test (val g)) = turns g p := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    match t with
    | [] | [_] => rfl
    | y::z::t =>
      rw [bends, List.all_cons, ih, turns]
      simp [test,neg,val,bne]

theorem in_all (p : List (V n)) : p ∈ seqAll n ↔ p.length ≤ n ∧ p.Nodup := by
  have h : linked (n:=n) (fun _ _ => true) p = true := by
    induction p with
    | nil => rfl
    | cons a t ih => cases t <;> simp_all [linked]
  simp [seqAll,mem_seqs,h]

theorem cyc_ok (g : Graph n) (hc : cycles g = true) (p : List (V n))
    (hp : p ∈ seqAll n) : (cycleRule p).eval (val g) = true := by
  match p with
  | [] | [_] => rfl
  | a::b::t =>
    rw [cycleRule, CNF.eval_cons, CNF.eval_nil,List.cons_append,List.cons_append,List.nil_append, CNF.Clause.eval_cons,CNF.Clause.eval_cons]
    rw [flip_or, steps_ok]
    cases he : linked (arc g) (a::b::t) with
    | false => simp
    | true =>
      obtain ⟨hl,hd⟩ := (in_all _).mp hp
      have ht := List.all_eq_true.mp hc _ ((mem_seqs _ _ _).mpr ⟨hl,hd,he⟩)
      simp [cycleTest,neg,val] at ht ⊢
      grind

theorem rect_ok (g : Graph n) : (rect n).eval (val g) = true := by
  apply satMany; intro j _
  apply satMany; rintro ⟨a,b⟩ _
  apply List.all_eq_true.mpr; intro c hc
  obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp hc
  simp [pos,neg,val]
  grind

theorem reach_ok (g : Graph n) (i j : V n) :
    (reachRules (seqAll n) i j).eval (val g) = true := by
  apply or_ok
  apply Bool.eq_iff_iff.mpr
  simp [test,pos,val,reach,List.any_eq_true, directed,mem_seqs,in_all]
  grind

theorem bad_ok (g : Graph n) (h : ¬ ∃ s, IsKernel g s) (S : List (V n)) :
    (badRules S).eval (val g) = true := by
  rw [badRules,CNF.eval_append,Bool.and_eq_true]
  constructor
  · apply satMany; intro i _
    apply and_ok
    simp [val,test,neg,List.all_map,Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp
  · rw [CNF.eval_cons, CNF.eval_nil,Bool.and_true]
    apply Classical.byContradiction; intro hn
    apply h
    refine ⟨inSet S,fun i => ?_⟩
    have hi : val g (miss i S) ≠ (!inSet S i) := by
      intro eq
      apply hn
      apply List.any_eq_true.mpr
      refine ⟨(miss i S,!inSet S i), List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,?_⟩
      exact beq_iff_eq.mpr eq
    have hh : ((verts n).any fun j => inSet S j && reach g i j) =
        S.any (fun j => reach g i j) := by
      apply Bool.eq_iff_iff.mpr
      simp [List.any_eq_true,verts,inSet]
    rw [hh]
    simp only [val] at hi
    grind
end PCP
