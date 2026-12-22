import Std

/- Local calculation for Stage 3. The vertex at distance i from u has bit
   (b+i) mod 2. Both endpoints are included. No global graph theorem here. -/
namespace ChainParity

def bit (b i : Nat) := (b + i) % 2

theorem start (b : Nat) (hb : b < 2) : bit b 0 = b := by
  unfold bit
  omega

theorem alternating (b i : Nat) : bit b i ≠ bit b (i+1) := by
  unfold bit
  omega

theorem finish (b L : Nat) (hb : b < 2) :
    bit b L = if L % 2 = 0 then b else 1 - b := by
  unfold bit
  split <;> omega

theorem last_internal (b L : Nat) (hb : b < 2) (hL : 2 ≤ L) :
    bit b (L-1) = (if L % 2 = 0 then 1 - b else b) ∧
    bit b (L-1) ≠ bit b L := by
  unfold bit
  split <;> omega

theorem single_edge_no_interior (i : Nat) : ¬ (0 < i ∧ i < 1) := by omega

#print axioms start
#print axioms alternating
#print axioms finish
#print axioms last_internal
#print axioms single_edge_no_interior
end ChainParity
