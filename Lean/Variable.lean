import Cycles

/- Variable-length extension of Stretch.lean. m u v counts the interior
   vertices, so L(u,v) = m u v + 1. Value on an absent arc is irrelevant.
   The original graph has at most one colour per ordered pair in the
   application. The transfer results allow multiple colours of the same length. -/
namespace Stretch.Variable
variable {V : Type} {G : Graph V} {R : Rule} {m : V → V → Nat}

def size (m : V → V → Nat) (e : Arc G) := m e.src e.dst

structure Plan (G : Graph V) (R : Rule) (m : V → V → Nat) where
  atArc : ∀ e : Arc G, Scheme R (size m e)

-- The last target z is omitted from the list of step sources.
def weight (m : V → V → Nat) : List V → V → Nat
  | [], _ => 0
  | x::xs, z => (m x (xs.headD z) + 1) + weight m xs z

theorem run_head {x xs z p q} (h : Run G R p x xs z q) :
    xs.headD z = x := by cases h <;> rfl

inductive Node (G : Graph V) (m : V → V → Nat)
  | old (v : V)
  | mid (e : Arc G) (i : Fin (size m e))
  | sink (e : Arc G) (i : Fin (size m e))
open Node

def entry (e : Arc G) : (k : Nat) → k ≤ size m e → Node G m
  | 0, _ => old e.dst
  | k+1, h => mid e ⟨k,h⟩

inductive Expand (G : Graph V) (s : Plan G R m) : Graph (Node G m)
  | start (e : Arc G) : Expand G s (old e.src) (entry (m:=m) e (size m e) (Nat.le_refl _)) e.col
  | forward (e : Arc G) (i : Fin (size m e)) :
      Expand G s (mid e i) (entry e i.val (Nat.le_of_lt i.isLt)) ((s.atArc e).ink e.col i.val)
  | leave (e : Arc G) (i : Fin (size m e)) :
      Expand G s (mid e i) (sink e i) ((s.atArc e).ink e.col (i.val+1))

def block (e : Arc G) : (k : Nat) → k ≤ size m e → List (Node G m)
  | 0, _ => []
  | k+1, h => mid e ⟨k,h⟩ :: block e k (by omega)

def proj : List (Node G m) → List V
  | [] => []
  | old x :: xs => x :: proj xs
  | mid _ _ :: xs | sink _ _ :: xs => proj xs

theorem mem_proj (x : V) (xs : List (Node G m)) : x ∈ proj xs ↔ old x ∈ xs := by
  induction xs with
  | nil => simp [proj]
  | cons a xs ih => cases a <;> simp [proj,ih]

theorem proj_nodup {xs : List (Node G m)} (h : xs.Nodup) : (proj xs).Nodup := by
  induction xs with
  | nil => simp [proj]
  | cons a xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    cases a <;> simp [proj,mem_proj,ih ht,hn]

@[simp] theorem length_block (e : Arc G) (k : Nat) (h : k ≤ size m e) :
    (block e k h).length = k := by
  induction k <;> simp_all [block]

@[simp] theorem proj_block (e : Arc G) (k : Nat) (h : k ≤ size m e) (xs) :
    proj (block e k h ++ xs) = proj xs := by
  induction k <;> simp_all [block,proj]

theorem block_mem {e : Arc G} {k} {h : k ≤ size m e} {a} (ha : a ∈ block e k h) :
    ∃ i : Fin (size m e), a = mid e i ∧ i.val < k := by
  induction k with
  | zero => simp [block] at ha
  | succ k ih =>
    simp only [block,List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact ⟨_,rfl,by simp⟩
    · obtain ⟨i,rfl,hi⟩ := ih ha
      exact ⟨i,rfl,by omega⟩

theorem block_simple (e : Arc G) (k) (h : k ≤ size m e) : (block e k h).Nodup := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    apply List.nodup_cons.mpr
    refine ⟨fun ha => ?_,ih _⟩
    obtain ⟨i,eq,hi⟩ := block_mem ha
    cases eq
    simp at hi

variable {s : Plan G R m} {T : Rule}

theorem sink_stop {e : Arc G} {i p xs z q}
    (h : Run (Expand G s) T p (sink e i) xs z q) : z = sink e i ∧ xs = [] := by
  cases h with
  | nil => exact ⟨rfl,rfl⟩
  | step a _ _ => cases a

-- Any run ending at an old vertex must finish every chain it enters.
theorem drain (e : Arc G) (k) (h : k ≤ size m e) (ys) (z : V) (q) :
    Run (Expand G s) T (some ((s.atArc e).ink e.col k)) (entry e k h) ys (old z) q ↔
    ∃ tail, ys = block e k h ++ tail ∧
      (∀ i, i < k → T ((s.atArc e).ink e.col (i+1)) ((s.atArc e).ink e.col i)) ∧
      Run (Expand G s) T (some e.col) (old e.dst) tail (old z) q := by
  induction k generalizing ys with
  | zero => simp [entry,block,(s.atArc e).zero]
  | succ k ih =>
    simp only [entry,block,List.cons_append]
    constructor
    · intro H
      cases H with
      | step a ok rest =>
        cases a with
        | leave => cases (sink_stop rest).1
        | forward =>
          obtain ⟨tail,rfl,ht,hr⟩ := (ih (by omega) _).mp rest
          refine ⟨tail,rfl,?_,hr⟩
          intro i hi
          by_cases he : i=k
          · subst i; exact ok
          · exact ht i (by omega)
    · rintro ⟨tail,rfl,ht,hr⟩
      exact .step (.forward e ⟨k,h⟩) (ht k (by omega))
        ((ih (by omega) _).mpr ⟨tail,rfl,fun i hi => ht i (by omega),hr⟩)

theorem full (e : Arc G) (ys) (z : V) (q) :
    Run (Expand G s) T (some e.col) (entry (m:=m) e (size m e) (Nat.le_refl _)) ys (old z) q ↔
    ∃ tail, ys = block (m:=m) e (size m e) (Nat.le_refl _) ++ tail ∧
      (∀ i, i < size m e → T ((s.atArc e).ink e.col (i+1)) ((s.atArc e).ink e.col i)) ∧
      Run (Expand G s) T (some e.col) (old e.dst) tail (old z) q := by
  simpa only [(s.atArc e).top] using drain (s:=s) (T:=T) e (size m e) (Nat.le_refl _) ys z q

theorem contract {p x ys z q}
    (h : Run (Expand G s) T p (old x) ys (old z) q) :
    Run G T p x (proj ys) z q ∧ ys.length = weight m (proj ys) z := by
  cases h with
  | nil => exact ⟨.nil,by simp [proj,weight]⟩
  | step a ok rest =>
    cases a with
    | start e =>
      obtain ⟨tail,rfl,_,hr⟩ := (full e _ _ _).mp rest
      obtain ⟨hc,hl⟩ := contract hr
      have head := run_head hc
      simp only [proj,proj_block,List.length_cons,List.length_append,length_block,weight,head,size]
      exact ⟨.step e.valid ok hc,by omega⟩
termination_by ys.length
decreasing_by simp_all only [List.length_cons,List.length_append,length_block]; omega

theorem lift_run (s : Plan G R m) {p x xs z q} (h : Run G T p x xs z q)
    (ht : ∀ e i, i < size m e → T ((s.atArc e).ink e.col (i+1)) ((s.atArc e).ink e.col i)) (hd : xs.Nodup) :
    ∃ ys, Run (Expand G s) T p (old x) ys (old z) q ∧ ys.Nodup ∧ proj ys = xs ∧
      ∀ e i, mid e i ∈ ys → e.src ∈ xs := by
  induction h with
  | nil => exact ⟨[],.nil,by simp,rfl,by simp⟩
  | @step x y c p xs z q a ok rest ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    obtain ⟨ys,hr,hy,hp,hm⟩ := ih hd
    let e : Arc G := ⟨x,y,c,a⟩
    refine ⟨old x :: (block (m:=m) e (size m e) (Nat.le_refl _) ++ ys),
      .step (.start e) ok ((full e _ _ _).mpr ⟨ys,rfl,ht e,hr⟩),?_,by simp [proj,hp],?_⟩
    · apply List.nodup_cons.mpr
      constructor
      · rw [← mem_proj,proj_block,hp]; exact hn
      · apply List.nodup_append.mpr
        refine ⟨block_simple _ _ _,hy,?_⟩
        rintro a ha b hb rfl
        obtain ⟨i,rfl,_⟩ := block_mem ha
        exact hn (hm _ _ hb)
    · intro f i hi
      simp only [List.mem_cons,List.mem_append,reduceCtorEq,false_or] at hi
      rcases hi with hb|hy
      · obtain ⟨j,he,_⟩ := block_mem hb
        cases he
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hm _ _ hy)

theorem simple_end {α : Type} {xs : List α} {y} :
    (xs ++ [y]).Nodup ↔ xs.Nodup ∧ y ∉ xs := by
  simp [List.nodup_append]
  grind

theorem reach_transfer (G : Graph V) (s : Plan G R m) (x y : V) :
    Reach (Expand G s) R (old x) (old y) ↔ Reach G R x y := by
  constructor
  · rintro ⟨ys,q,h,hn,hd⟩
    obtain ⟨hc,hl⟩ := contract h
    obtain ⟨hd,hy⟩ := simple_end.mp hd
    refine ⟨_,_,hc,?_,simple_end.mpr ⟨proj_nodup hd,by rwa [mem_proj]⟩⟩
    intro he
    simp [he,weight,hn] at hl
  · rintro ⟨xs,q,h,hn,hd⟩
    obtain ⟨hd,hy⟩ := simple_end.mp hd
    obtain ⟨ys,hr,hd,hp,_⟩ := lift_run s h (fun e => (s.atArc e).allowed e.col) hd
    refine ⟨_,_,hr,?_,simple_end.mpr ⟨hd,by rwa [← mem_proj,hp]⟩⟩
    rintro rfl
    exact hn hp.symm

def Safe (s : Plan G R m) (p : Option Nat) : Node G m → Prop
  | old _ => True
  | mid e i => p = some ((s.atArc e).ink e.col (i.val+1))
  | sink _ _ => False

theorem entry_safe (s : Plan G R m) (e : Arc G) (k) (h : k ≤ size m e) :
    Safe s (some ((s.atArc e).ink e.col k)) (entry e k h) := by
  cases k <;> simp [entry,Safe]

theorem safe_run {p x xs z q} (h : Run (Expand G s) R p x xs z q) :
    Safe s p x → Safe s q z := by
  induction h with
  | nil => exact id
  | step a ok _ ih =>
    intro hs
    apply ih
    cases a with
    | start e => simpa only [(s.atArc e).top] using entry_safe s e (size m e) (Nat.le_refl _)
    | forward e i => exact entry_safe s e i.val _
    | leave e i =>
      simp only [Safe] at hs
      rw [hs] at ok
      exact False.elim ((s.atArc e).blocked e.col i.val i.isLt ok)

def extend (K : V → Prop) : Node G m → Prop
  | old v => K v
  | mid _ _ => False
  | sink _ _ => True

theorem forced {K : Node G m → Prop} (h : Kernel (Expand G s) R K) :
    K = extend (G:=G) (m:=m) (fun v => K (old v)) := by
  funext a
  apply propext
  have must : ∀ e i, K (sink e i) := by
    intro e i
    apply Classical.byContradiction
    intro hn
    obtain ⟨z,_,_,_,hr,hne,_⟩ := h.absorbs _ hn
    exact hne (sink_stop hr).2
  cases a with
  | old => exact Iff.rfl
  | sink e i => exact iff_true_intro (must e i)
  | mid e i =>
    apply iff_false_intro
    intro hk
    exact h.independent _ _ hk (must e i)
      ⟨_,_,.step (.leave e i) trivial .nil,by simp,by simp⟩

theorem kernel_transfer (G : Graph V) (s : Plan G R m) (K : V → Prop) :
    Kernel (Expand G s) R (extend K) ↔ Kernel G R K := by
  constructor
  · intro h
    constructor
    · intro x y hx hy hr
      exact h.independent (old x) (old y) hx hy ((reach_transfer _ _ _ _).mpr hr)
    · intro x hx
      obtain ⟨y,hy,hr⟩ := h.absorbs (old x) hx
      cases y with
      | old y => exact ⟨y,hy,(reach_transfer _ _ _ _).mp hr⟩
      | mid => contradiction
      | sink =>
        obtain ⟨_,_,hr,_⟩ := hr
        exact False.elim (safe_run hr trivial)
  · intro h
    constructor
    · intro x y hx hy hr
      cases x with
      | mid => contradiction
      | sink =>
        obtain ⟨_,_,hr,hn,_⟩ := hr
        exact hn (sink_stop hr).2
      | old x =>
        cases y with
        | old y => exact h.independent x y hx hy ((reach_transfer _ _ _ _).mp hr)
        | mid => contradiction
        | sink =>
          obtain ⟨_,_,hr,_⟩ := hr
          exact safe_run hr trivial
    · intro x hx
      cases x with
      | sink => exact False.elim (hx trivial)
      | old x =>
        obtain ⟨y,hy,hr⟩ := h.absorbs x hx
        exact ⟨old y,hy,(reach_transfer _ _ _ _).mpr hr⟩
      | mid e i =>
        exact ⟨sink e i,trivial,_,_,.step (.leave e i) trivial .nil,by simp,by simp⟩

theorem existence (G : Graph V) (s : Plan G R m) :
    (∃ K, Kernel (Expand G s) R K) ↔ ∃ K, Kernel G R K := by
  constructor
  · rintro ⟨K,h⟩
    exact ⟨_,(kernel_transfer G s _).mp ((forced h) ▸ h : Kernel (Expand G s) R
      (extend (fun v => K (old v))))⟩
  · rintro ⟨K,h⟩
    exact ⟨_,(kernel_transfer G s _).mpr h⟩

def Mark (s : Plan G R m) (p : Option Nat) : Node G m → Prop
  | mid e i => p = some ((s.atArc e).ink e.col (i.val+1))
  | _ => True

theorem marked_step {x y c} (h : Expand G s x y c) : Mark s (some c) y := by
  have hm (e : Arc G) (k) (hk : k ≤ size m e) :
      Mark s (some ((s.atArc e).ink e.col k)) (entry e k hk) := by
    cases k <;> simp [entry,Mark]
  cases h with
  | start e => simpa only [(s.atArc e).top] using hm e (size m e) (Nat.le_refl _)
  | forward e i => exact hm e i.val _
  | leave => trivial

theorem marked {p x xs y q} (h : Run (Expand G s) AnyTurn p x xs y q) :
    Mark s p x → Mark s q y := by
  induction h with
  | nil => exact id
  | step a _ _ ih => exact fun _ => ih (marked_step a)

theorem good_transfer (s : Plan G R m) (hg : Good G R) : Good (Expand G s) R := by
  intro x y c xs q a hr hd
  have hm := marked hr (marked_step a)
  cases a with
  | leave => cases (sink_stop hr).1
  | forward e i =>
    simp only [Mark] at hm
    rw [hm]
    exact (s.atArc e).allowed e.col i.val i.isLt
  | start e =>
    obtain ⟨tail,rfl,_,ht⟩ := (full e _ _ _).mp hr
    have hp := proj_nodup hd
    simp only [proj,proj_block] at hp
    exact hg _ _ _ _ _ e.valid (contract ht).1 hp

-- WeightedCircuit uses exactly the simple-cycle convention of Circuit.
def WeightedCircuit (G : Graph V) (m : V → V → Nat) (x : V) (n : Nat) :=
  ∃ xs q, Run G AnyTurn none x xs x q ∧ xs.Nodup ∧ xs ≠ [] ∧ weight m xs x = n

theorem old_circuits (G : Graph V) (s : Plan G R m) (x : V) (n : Nat) :
    Circuit (Expand G s) (old x) n ↔ WeightedCircuit G m x n := by
  constructor
  · rintro ⟨ys,q,hr,hd,rfl,hn⟩
    obtain ⟨hc,hl⟩ := contract hr
    refine ⟨_,_,hc,proj_nodup hd,?_,hl.symm⟩
    intro he
    simp only [he,weight] at hl
    omega
  · rintro ⟨xs,q,hr,hd,hne,rfl⟩
    obtain ⟨ys,ht,hy,hp,_⟩ := lift_run s hr (by intros; trivial) hd
    refine ⟨_,_,ht,hy,by rw [(contract ht).2,hp],?_⟩
    cases xs with
    | nil => contradiction
    | cons => simp only [weight]; omega

theorem no_sink_cycle {e : Arc G} {i n} : ¬ Circuit (Expand G s) (sink e i) n := by
  intro h
  obtain ⟨_,_,a,_⟩ := rotate h
  cases a

theorem follow_chain (e : Arc G) (k) (hk : k ≤ size m e) {n}
    (h : Circuit (Expand G s) (entry e k hk) n) :
    Circuit (Expand G s) (old e.dst) n := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [entry] at h
    obtain ⟨_,_,a,hc⟩ := rotate h
    cases a with
    | leave => exact False.elim (no_sink_cycle hc)
    | forward => exact ih _ hc

theorem cycle_lengths (G : Graph V) (s : Plan G R m) (n : Nat) :
    (∃ x, Circuit (Expand G s) x n) ↔ ∃ x, WeightedCircuit G m x n := by
  constructor
  · rintro ⟨a,ha⟩
    cases a with
    | sink => exact False.elim (no_sink_cycle ha)
    | old x => exact ⟨x,(old_circuits _ _ _ _).mp ha⟩
    | mid e i => exact ⟨e.dst,(old_circuits _ _ _ _).mp
        (follow_chain e (i.val+1) i.isLt ha)⟩
  · rintro ⟨x,h⟩
    exact ⟨_,(old_circuits _ _ _ _).mpr h⟩

-- An endpoint is in the same part at even distance and the other part at odd distance.
def phase (b : Bool) (k : Nat) := if k % 2 = 0 then b else !b

theorem phase_succ (b : Bool) (k : Nat) : phase b (k+1) = !(phase b k) := by
  unfold phase
  cases b <;> (repeat' split) <;> first | rfl | omega

theorem different {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

def Compatible (G : Graph V) (m : V → V → Nat) (b : V → Bool) :=
  ∀ e : Arc G, b e.src = phase (b e.dst) (size m e + 1)

def part (b : V → Bool) : Node G m → Bool
  | old v => b v
  | mid e i => phase (b e.dst) (i.val+1)
  | sink e i => phase (b e.dst) i.val

theorem entry_part (b : V → Bool) (e : Arc G) (k) (hk : k ≤ size m e) :
    part b (entry (m:=m) e k hk) = phase (b e.dst) k := by
  cases k <;> simp [part,entry,phase]

theorem entry_forced {f : Node G m → Bool}
    (hf : ∀ x y c, Expand G s x y c → f x ≠ f y)
    (e : Arc G) (k) (hk : k ≤ size m e) :
    f (entry e k hk) = phase (f (old e.dst)) k := by
  induction k with
  | zero => simp [entry,phase]
  | succ k ih =>
    have he := different (hf _ _ _ (.forward e ⟨k,hk⟩))
    rw [ih,← phase_succ] at he
    exact he

theorem bipartite_iff (G : Graph V) (s : Plan G R m) :
    Bipartite (Expand G s) ↔ ∃ b, Compatible G m b := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun v => f (old v),?_⟩
    intro e
    have h := different (hf _ _ _ (.start e))
    rw [entry_forced hf,← phase_succ] at h
    exact h
  · rintro ⟨b,hb⟩
    refine ⟨part b,?_⟩
    intro x y c h
    cases h with
    | start e =>
      rw [entry_part]
      simp only [part,hb e,phase_succ]
      cases phase (b e.dst) (size m e) <;> decide
    | forward e i =>
      rw [entry_part]
      simp only [part,phase_succ]
      cases phase (b e.dst) i.val <;> decide
    | leave e i =>
      simp only [part,phase_succ]
      cases phase (b e.dst) i.val <;> decide

-- An unchanged arc has L = 1 and therefore m = 0.
def unchanged : Scheme PC 0 where
  ink := fun c _ => c
  zero := by intro; rfl
  top := by intro; rfl
  allowed := by intro c i hi; omega
  blocked := by intro c i hi; omega

theorem impossible_two (t : Scheme PC 1) : False := by
  have h := t.allowed 0 0 (by decide)
  simp [PC,t.zero,t.top] at h

def validPlan (G : Graph V) (m : V → V → Nat)
    (h : ∀ e : Arc G, size m e ≠ 1) : Plan G PC m where
  atArc e := by
    have hn := h e
    cases he : size m e with
    | zero => exact unchanged
    | succ k => exact properScheme (k+1) (by omega)

theorem plan_iff (G : Graph V) (m : V → V → Nat) :
    Nonempty (Plan G PC m) ↔ ∀ e : Arc G, size m e ≠ 1 := by
  constructor
  · rintro ⟨s⟩ e he
    have t := s.atArc e
    rw [he] at t
    exact impossible_two t
  · exact fun h => ⟨validPlan G m h⟩

-- For lengths at least 3 we can use the existing three-colour words.
def properPlan (G : Graph V) (m : V → V → Nat)
    (h : ∀ e : Arc G, 2 ≤ size m e) : Plan G PC m where
  atArc e := properScheme (size m e) (h e)

theorem palette_transfer (h : ∀ e : Arc G, 2 ≤ size m e)
    {b} (hb : 3 ≤ b) (hg : Palette G b) : Palette (Expand G (properPlan G m h)) b := by
  have hp (e : Arc G) (i) : paint (size m e) e.col i < b := by
    have := hg _ _ _ e.valid
    unfold paint alt third
    (repeat' split) <;> omega
  intro x y c a
  cases a with
  | start e => exact hg _ _ _ e.valid
  | forward e i => exact hp e i.val
  | leave e i => exact hp e (i.val+1)

theorem kernel_bijection (G : Graph V) (s : Plan G R m) :
    ∀ J : Node G m → Prop, Kernel (Expand G s) R J ↔
      ∃ K, Kernel G R K ∧ J = extend K ∧
        ∀ K' : V → Prop, J = extend K' → K' = K := by
  intro J
  constructor
  · intro hj
    have he := forced hj
    refine ⟨fun v => J (old v), (kernel_transfer G s _).mp ?_, he, ?_⟩
    · rw [← he]; exact hj
    · intro K' hk
      funext v
      exact (congrFun hk (old v)).symm
  · rintro ⟨K,hk,rfl,_⟩
    exact (kernel_transfer G s K).mpr hk

#print axioms reach_transfer
#print axioms kernel_bijection
#print axioms kernel_transfer
#print axioms good_transfer
#print axioms cycle_lengths
#print axioms bipartite_iff
#print axioms plan_iff
#print axioms palette_transfer
end Stretch.Variable
