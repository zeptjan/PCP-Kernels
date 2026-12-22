import Encode
import Std.Tactic.BVDecide.LRAT
open Std.Sat Std.Tactic.BVDecide
namespace PCP

def proofData (s : String) := (LRAT.parseLRATProof s.toUTF8).toOption.getD #[]

theorem inv_ok {n} (f : F n) (r : Atom n → Nat) (a : Array (Atom n))
    (ok : (f.all fun c => c.all fun l => a[r l.1]? == some l.1) = true)
    (v : Atom n) (hv : CNF.Mem v f) : a[r v]? = some v := by
  obtain ⟨c,hc',hmem⟩ := hv
  have ht := List.all_eq_true.mp ok c hc'
  rcases hmem with h'|h'
  · exact eq_of_beq (List.all_eq_true.mp ht (v,false) h')
  · exact eq_of_beq (List.all_eq_true.mp ht (v,true) h')

theorem fromCert {n : Nat} (s : String)
    (ok : idsOK n = true) (hc : LRAT.check (proofData s) (numbered n) = true) :
    (formula n).Unsat := by
  have h : (CNF.relabel (idx (formula n)) (formula n)).Unsat :=
    LRAT.check_sound _ _ hc
  apply (CNF.unsat_relabel_iff _).mp h
  have inv : ∀ v, CNF.Mem v (formula n) →
      (table (formula n)).2[idx (formula n) v]? = some v := by
    exact inv_ok _ _ _ ok
  intro a b ha hb he
  have x := inv a ha
  rw [he,inv b hb] at x
  exact (Option.some.inj x).symm
theorem no1 : (formula 1).Unsat := fromCert (include_str "proofs/1.txt") (by native_decide) (by native_decide)
theorem no2 : (formula 2).Unsat := fromCert (include_str "proofs/2.txt") (by native_decide) (by native_decide)
theorem no3 : (formula 3).Unsat := fromCert (include_str "proofs/3.txt") (by native_decide) (by native_decide)
theorem no4 : (formula 4).Unsat := fromCert (include_str "proofs/4.txt") (by native_decide) (by native_decide)
theorem no5 : (formula 5).Unsat := fromCert (include_str "proofs/5.txt") (by native_decide) (by native_decide)
theorem no6 : (formula 6).Unsat := fromCert (include_str "proofs/6.txt") (by native_decide) (by native_decide)
end PCP
