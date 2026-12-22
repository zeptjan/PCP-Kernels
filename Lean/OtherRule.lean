import Stretch
namespace Stretch
-- Each triple of colours (3j, 3j+1, 3j+2) forms a directed triangle.
-- In particular the first three colours permit 0 → 1 → 2 → 0 only.
def Next : Rule := fun a b => b/3 = a/3 ∧ b%3 = (a+1)%3

-- Count from the last edge, as required by Scheme.
def rotateInk (c i : Nat) :=
  if i = 1 then 3*(c/3)+(c+2)%3
  else if i = 2 then 3*(c/3)+(c+1)%3
  else c

def rotating : Scheme Next 3 where
  ink := rotateInk
  zero := by intro c; rfl
  top := by intro c; rfl
  allowed := by
    intro c i hi
    unfold Next rotateInk
    (repeat' split) <;> omega
  blocked := by
    intro c i _
    unfold Next
    omega

theorem rotating_kernels {V : Type} (G : Graph V) (K : V → Prop) :
    Kernel (Expand G rotating) Next (extend K) ↔ Kernel G Next K :=
  kernel_transfer G rotating K

theorem rotating_existence {V : Type} (G : Graph V) :
    (∃ K, Kernel (Expand G rotating) Next K) ↔ ∃ K, Kernel G Next K :=
  existence G rotating

#print axioms rotating_kernels
#print axioms rotating_existence
end Stretch
