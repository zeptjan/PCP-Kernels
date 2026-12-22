import Short

/- Stage 4. Cost and sharp counts on the ten-vertex seed, for *ordered* targets.
   The variable m counts internal vertices (length minus one). -/
namespace Stretch.Variable.MinSize
open Stretch.Variable.Node
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
abbrev W := Fin 10 → Fin 10 → Nat
abbrev E := Arc (base ten)
def edges : List E :=
  [⟨0,4,1,rfl⟩,⟨0,5,0,rfl⟩,⟨0,7,1,rfl⟩,⟨1,8,0,rfl⟩,⟨2,5,2,rfl⟩,
   ⟨3,0,2,rfl⟩,⟨3,1,1,rfl⟩,⟨3,2,0,rfl⟩,⟨4,9,2,rfl⟩,⟨5,3,1,rfl⟩,
   ⟨5,6,2,rfl⟩,⟨7,3,0,rfl⟩,⟨7,6,1,rfl⟩,⟨8,3,2,rfl⟩,⟨8,6,0,rfl⟩,
   ⟨9,0,0,rfl⟩,⟨9,6,2,rfl⟩]

def key (e : E) := (e.src,e.dst)
theorem edge_unique : edges.Nodup := by
  have h : (edges.map key).Nodup := by decide +kernel
  exact (List.pairwise_map.mp h).imp (fun _ eq => by subst_vars; contradiction)

theorem edge_all (e : E) : e ∈ edges := by
  have h : ∀ x y : Fin 10, (ten x y).isSome = true → (x,y) ∈ edges.map key :=
    by decide +kernel
  rcases e with ⟨x,y,c,hc⟩
  change ten x y = some c at hc
  obtain ⟨⟨u,v,d,hd⟩,hm,he⟩ := List.mem_map.mp (h x y (by simp [hc]))
  change (u,v) = (x,y) at he
  cases he
  change ten x y = some d at hd
  cases Option.some.inj (hc.symm.trans hd)
  exact hm

def cost (m : W) := (edges.map (size m)).sum
def order (m : W) := 10 + 2 * cost m
def arcs (m : W) := 17 + 2 * cost m
def Count (X : Type) (k : Nat) := ∃ xs : List X, xs.Nodup ∧ (∀ x, x ∈ xs) ∧ xs.length = k

private theorem fin_nd (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij he
  have eq := congrArg Fin.val he
  simp at eq
  omega

abbrev Slot (m : W) := (e : E) × Fin (size m e)
def slots (m : W) : List (Slot m) :=
  edges.flatMap fun e => (List.finRange (size m e)).map (fun i => ⟨e,i⟩)

theorem slot_count (m : W) : Count (Slot m) (cost m) := by
  refine ⟨slots m, List.pairwise_flatMap.mpr ⟨?_,?_⟩,?_,?_⟩
  · intro e _
    apply List.pairwise_map.mpr
    exact (fin_nd _).imp (fun _ eq => by simp at eq; contradiction)
  · apply List.Pairwise.imp _ edge_unique
    intro a b h x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact fun he => h (congrArg Sigma.fst he)
  · rintro ⟨e,i⟩
    exact List.mem_flatMap.mpr ⟨e,edge_all e,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩
  · simp [slots,List.length_flatMap,cost]

private theorem census {A B X : Type} {a b : Nat} (ha : Count A a) (hb : Count B b)
    (f : A → X) (g h : B → X)
    (fi : ∀ i j, f i = f j → i = j) (gi : ∀ i j, g i = g j → i = j)
    (hi : ∀ i j, h i = h j → i = j)
    (fg : ∀ i j, f i ≠ g j) (fh : ∀ i j, f i ≠ h j) (gh : ∀ i j, g i ≠ h j)
    (cover : ∀ x, (∃ i, f i = x) ∨ (∃ j, g j = x) ∨ (∃ j, h j = x)) :
    Count X (a + 2*b) := by
  obtain ⟨xs,hx,ax,lx⟩ := ha
  obtain ⟨ys,hy,ay,ly⟩ := hb
  refine ⟨xs.map f ++ (ys.map g ++ ys.map h),?_,?_,by simp [lx,ly]; omega⟩
  · refine List.nodup_append.mpr ⟨List.pairwise_map.mpr (hx.imp (fun ne eq => ne (fi _ _ eq))),
      List.nodup_append.mpr ⟨List.pairwise_map.mpr (hy.imp (fun ne eq => ne (gi _ _ eq))),
        List.pairwise_map.mpr (hy.imp (fun ne eq => ne (hi _ _ eq))),?_⟩,?_⟩
    · intro x h1 y h2
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h1
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h2
      exact gh i j
    · intro x h1 y h2
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h1
      rcases List.mem_append.mp h2 with hj|hj
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj
        exact fg i j
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj
        exact fh i j
  · intro x
    simpa only [List.mem_append,List.mem_map,ax,ay,true_and] using cover x

theorem node_count (m : W) : Count (Node (base ten) m) (order m) := by
  refine census (A:=Fin 10) ⟨List.finRange 10,fin_nd _,List.mem_finRange,rfl⟩
    (slot_count m) old (fun p => mid p.1 p.2) (fun p => sink p.1 p.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ h => Node.old.inj h
  · rintro ⟨e,i⟩ ⟨f,j⟩ h; cases h; rfl
  · rintro ⟨e,i⟩ ⟨f,j⟩ h; cases h; rfl
  · intro i j h; cases h
  · intro i j h; cases h
  · intro i j h; cases h
  · intro x
    cases x with
    | old v => exact .inl ⟨v,rfl⟩
    | mid e i => exact .inr (.inl ⟨⟨e,i⟩,rfl⟩)
    | sink e i => exact .inr (.inr ⟨⟨e,i⟩,rfl⟩)

variable {m : W}
theorem arc_count (s : Plan (base ten) PC m) :
    Count (Arc (Expand (base ten) s)) (arcs m) := by
  refine census (A:=E) ⟨edges,edge_unique,edge_all,rfl⟩ (slot_count m)
    (fun e => ⟨_,_,_,.start e⟩) (fun p => ⟨_,_,_,.forward p.1 p.2⟩)
    (fun p => ⟨_,_,_,.leave p.1 p.2⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro e f he
    have a : e.src = f.src := Node.old.inj (congrArg Arc.src he)
    have b := congrArg Arc.col he
    change e.col = f.col at b
    have same (k l : Nat) (hk : k ≤ size m e) (hl : l ≤ size m f)
        (d : entry (m:=m) e k hk = entry f l hl) : e.dst = f.dst := by
      cases k <;> cases l <;> simp [entry] at d
      · exact d
      · exact congrArg Arc.dst d.1
    have c := same _ _ _ _ (congrArg Arc.dst he)
    cases e; cases f; simp_all only [Arc.mk.injEq]
  · rintro ⟨e,i⟩ ⟨f,j⟩ h
    have eq : mid (m:=m) e i = mid f j := congrArg Arc.src h
    cases eq; rfl
  · rintro ⟨e,i⟩ ⟨f,j⟩ h
    have eq : mid (m:=m) e i = mid f j := congrArg Arc.src h
    cases eq; rfl
  · intro e p h
    have : old _ = mid (m:=m) p.1 p.2 := congrArg Arc.src h
    contradiction
  · intro e p h
    have : old _ = mid (m:=m) p.1 p.2 := congrArg Arc.src h
    contradiction
  · intro p q h
    have ne (e f : E) (k) (hk : k ≤ size m e) (i : Fin (size m f)) :
        entry (m:=m) e k hk ≠ sink f i := by cases k <;> simp [entry]
    exact ne _ _ _ _ _ (congrArg Arc.dst h)
  · rintro ⟨x,y,c,h⟩
    cases h with
    | start e => exact .inl ⟨e,rfl⟩
    | forward e i => exact .inr (.inl ⟨⟨e,i⟩,rfl⟩)
    | leave e i => exact .inr (.inr ⟨⟨e,i⟩,rfl⟩)

/- Triangles 1, 2, 3, 5 are arc-disjoint. The other arcs are 05 and the
   four arrows into vertex 6. Their excess lengths measure all the slack. -/
def slack (M : W) := M 0 5 + M 5 6 + M 7 6 + M 8 6 + M 9 6
theorem size_identity {a b c d f : Nat} (t : totals m = [a,b,c,d,f]) :
    cost m + 12 = a+b+c+f + slack m := by
  simp only [totals,tri,List.cons.injEq] at t
  simp only [cost,edges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,size,slack]
  omega

theorem mixed_min (t : totals m = [6,7,8,9,10]) : 48 ≤ order m ∧ 55 ≤ arcs m := by
  have := size_identity t
  unfold order arcs
  omega
theorem even_min (t : totals m = [6,8,10,12,14]) : 62 ≤ order m ∧ 69 ≤ arcs m := by
  have := size_identity t
  unfold order arcs
  omega

-- All tables below store L - 1, with default zero (an unchanged arc).
def bestA (x y : Fin 10) : Nat :=
  match x.val,y.val with
  | 3,0 | 7,3 | 8,3 => 2
  | 3,1 | 3,2 | 9,0 => 3
  | 5,3 => 4
  | _,_ => 0
def bestB (x y : Fin 10) : Nat :=
  match x.val,y.val with
  | 1,8 | 2,5 | 3,0 | 3,1 | 3,2 => 2
  | 4,9 | 7,3 | 8,3 => 3
  | 5,3 => 7
  | _,_ => 0
def qwenA (x y : Fin 10) : Nat :=
  match x.val,y.val with
  | 0,5 | 2,5 | 3,0 | 5,3 | 7,3 | 8,3 => 2
  | 3,1 | 3,2 | 9,0 => 3
  | _,_ => 0
def qwenB (x y : Fin 10) : Nat :=
  match x.val,y.val with
  | 0,5 | 2,5 | 3,0 | 5,3 | 5,6 | 9,0 | 9,6 => 3
  | 3,1 => 7
  | 3,2 => 5
  | 7,3 => 2
  | _,_ => 0

def bestBits (v : Fin 10) : Bool := decide (v.val ∈ [3,4,5,7,8,9])
def qwenBits (v : Fin 10) : Bool := decide (v.val ∈ [4,7,8])

-- Both formula counts and exact duplicate-free enumerations are certified.
def Verified (M : W) (ts : List Nat) (v a : Nat) (bi : Bool) :=
  totals M = ts ∧ order M = v ∧ arcs M = a ∧
  ∃ s : Plan (base ten) PC M,
    Count (Node (base ten) M) v ∧ Count (Arc (Expand (base ten) s)) a ∧
    AllThree (Expand (base ten) s) ∧ Good (Expand (base ten) s) PC ∧
    UniqueColour (Expand (base ten) s) ∧
    (¬ ∃ K, Kernel (Expand (base ten) s) PC K) ∧
    (∀ n, (∃ x, Circuit (Expand (base ten) s) x n) ↔ n ∈ ts) ∧
    (Bipartite (Expand (base ten) s) ↔ bi = true)

theorem verify {ts v a bi} (t : totals m = ts) (hv : order m = v) (ha : arcs m = a)
    (ok : ∀ x y : Fin 10, m x y ≠ 1)
    (par : (bi = false ∧ 7 ∈ ts) ∨ (bi = true ∧ ∃ b : Fin 10 → Bool,
       ∀ x y, (ten x y).isSome = true → b x = phase (b y) (m x y + 1))) :
    Verified m ts v a bi := by
  subst v a
  have valid (e : E) : size m e ≠ 1 := ok _ _
  let s := flexiblePlan (base ten) m valid
  have lens (n) : (∃ x, Circuit (Expand (base ten) s) x n) ↔ n ∈ ts := by
    rw [cycle_lengths,all_totals,t]
  have unique : UniqueColour (base ten) := by
    intro u v i j hi hj
    exact Option.some.inj (Eq.trans (Eq.symm (show ten u v = some i from hi)) hj)
  refine ⟨t,rfl,rfl,s,node_count _,arc_count _,⟨mixed_palette valid ten_palette,?_⟩,
    good_transfer s ten_good,unique_mixed _ s unique,?_,lens,?_⟩
  · intro col hcol
    have hc : col = 0 ∨ col = 1 ∨ col = 2 := by omega
    rcases hc with rfl|rfl|rfl
    · exact ⟨_,_,.start ⟨0,5,0,rfl⟩⟩
    · exact ⟨_,_,.start ⟨0,4,1,rfl⟩⟩
    · exact ⟨_,_,.start ⟨2,5,2,rfl⟩⟩
  · rw [existence]
    exact base_no_kernel ten checkedTen
  · rcases par with ⟨rfl,odd⟩|⟨rfl,b,hb⟩
    · obtain ⟨x,hc⟩ := (lens 7).mpr odd
      exact ⟨fun h => by have := cycle_even h hc; omega, by simp⟩
    · refine ⟨fun _ => rfl, fun _ => (bipartite_iff _ s).mpr ⟨b,?_⟩⟩
      intro e
      have he : ten e.src e.dst = some e.col := e.valid
      exact hb _ _ (by simp [he])

theorem optimalA : Verified bestA [6,7,8,9,10] 48 55 false :=
  verify rfl rfl rfl (by decide +kernel) (.inl ⟨rfl,by decide⟩)
theorem optimalB : Verified bestB [6,8,10,12,14] 62 69 true :=
  verify rfl rfl rfl (by decide +kernel) (.inr ⟨rfl,bestBits,by decide +kernel⟩)
theorem submittedA : Verified qwenA [6,7,8,9,10] 52 59 false :=
  verify rfl rfl rfl (by decide +kernel) (.inl ⟨rfl,by decide⟩)
theorem submittedB : Verified qwenB [6,8,10,12,14] 80 87 true :=
  verify rfl rfl rfl (by decide +kernel) (.inr ⟨rfl,qwenBits,by decide +kernel⟩)

-- Every duplicate-free enumeration has the same length.
theorem enumerated_le {X : Type} {xs ys : List X} (hx : xs.Nodup)
    (inc : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x t ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hx
    have mem := inc x (by simp)
    have sub : ∀ a ∈ t, a ∈ ys.erase x := by
      intro a ha
      have ne : a ≠ x := by intro h; subst a; contradiction
      exact (List.mem_erase_of_ne ne).mpr (inc a (by simp [ha]))
    have := ih ht sub
    rw [List.length_erase_of_mem mem] at this
    have := List.length_pos_of_mem mem
    simp
    omega

theorem count_le {X : Type} {k l} (c : Count X k) (d : Count X l) : k ≤ l := by
  obtain ⟨xs,nd,_,rfl⟩ := c
  obtain ⟨ys,_,hy,rfl⟩ := d
  exact enumerated_le nd (fun a _ => hy a)

theorem both_bounds (s : Plan (base ten) PC m) {v a : Nat}
    (cv : Count (Node (base ten) m) v) (ca : Count (Arc (Expand (base ten) s)) a) :
    (totals m = [6,7,8,9,10] → 48 ≤ v ∧ 55 ≤ a) ∧
    (totals m = [6,8,10,12,14] → 62 ≤ v ∧ 69 ≤ a) := by
  have hv := count_le (node_count m) cv
  have ha := count_le (arc_count s) ca
  exact ⟨fun t => ⟨Nat.le_trans (mixed_min t).1 hv,Nat.le_trans (mixed_min t).2 ha⟩,
    fun t => ⟨Nat.le_trans (even_min t).1 hv,Nat.le_trans (even_min t).2 ha⟩⟩

#print axioms both_bounds
#print axioms size_identity
#print axioms mixed_min
#print axioms even_min
#print axioms optimalA
#print axioms optimalB
#print axioms submittedA
#print axioms submittedB
end Stretch.Variable.MinSize
