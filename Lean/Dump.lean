import Encode
import Std.Sat.CNF.Dimacs
def main : IO Unit := do
  for n in [:7] do
    IO.FS.writeFile s!"proofs/{n}.cnf" (PCP.numbered n).dimacs
