import AllStages
import Lean

-- Read the transitive axiom dependencies of the reported results.
-- Only the Stage 1 lower bound can rely on the native certificate checks.
open Lean in
run_cmd do
  let results : List Name := [
    `ChainParity.start,
    `ChainParity.alternating,
    `ChainParity.finish,
    `ChainParity.last_internal,
    `ChainParity.single_edge_no_interior,
    `Stretch.rotating_kernels,
    `Stretch.rotating_existence,
    `PCP.small_has_kernel,
    `PCP.minimum_seven,
    `PCP.three_without_digons,
    `PCP.three_on_eight,
    `Stretch.Variable.reach_transfer,
    `Stretch.Variable.kernel_bijection,
    `Stretch.Variable.kernel_transfer,
    `Stretch.Variable.good_transfer,
    `Stretch.Variable.cycle_lengths,
    `Stretch.Variable.bipartite_iff,
    `Stretch.Variable.plan_iff,
    `Stretch.Variable.palette_transfer,
    `Stretch.reach_transfer,
    `Stretch.forced,
    `Stretch.kernel_transfer,
    `Stretch.cycle_lengths,
    `Stretch.good_transfer,
    `Stretch.family,
    `Stretch.arbitrarily_large,
    `Stretch.Variable.weights,
    `Stretch.Variable.prescribed_five,
    `Selection.two,
    `Stretch.Boundary.parity,
    `Stretch.Boundary.sides,
    `Stretch.Boundary.mono_iff,
    `Stretch.Boundary.restricted,
    `Stretch.Boundary.local_boundary,
    `Stretch.Boundary.theoremB,
    `Stretch.Boundary.theoremA,
    `Stretch.Boundary.sharp,
    `Stretch.Variable.seed_bound,
    `Stretch.Variable.exact_targets,
    `Stretch.Variable.flexible_targets,
    `Stretch.Variable.strict_targets,
    `Stretch.Variable.requested,
    `Stretch.Applications.separates,
    `Stretch.Applications.two_pieces,
    `Stretch.good_iff,
    `Stretch.Variable.good_iff,
    `Stretch.Applications.red_required,
    `Stretch.Applications.binary_word,
    `Stretch.Variable.MinSize.both_bounds,
    `Stretch.Variable.MinSize.size_identity,
    `Stretch.Variable.MinSize.mixed_min,
    `Stretch.Variable.MinSize.even_min,
    `Stretch.Variable.MinSize.optimalA,
    `Stretch.Variable.MinSize.optimalB,
    `Stretch.Variable.MinSize.submittedA,
    `Stretch.Variable.MinSize.submittedB,
    `Stretch.Comparison.obstruction,
    `Stretch.Comparison.exampleA,
    `Stretch.Comparison.exampleB,
    `Stretch.PiReduction.local_reduction,
    `Stretch.PiReduction.lift_kernel,
    `Stretch.PiReduction.via_two,
    `Stretch.SinkChoice.peel,
    `Stretch.SinkChoice.obstruction,
    `Stretch.SinkChoice.classify,
    `Stretch.SinkChoice.expanded,
    `Stretch.SinkChoice.different,
    `Stretch.SinkChoice.lengths,
    `Stretch.SinkChoice.family]
  let standard : List Name := [`propext, `Classical.choice, `Quot.sound]
  let lower : List Name := [`PCP.minimum_seven, `PCP.small_has_kernel]
  for n in results do
    unless (← getEnv).contains n do
      throwError "Missing declaration {n}"
    let allowed := if lower.contains n then standard ++ [`Lean.trustCompiler, `Lean.ofReduceBool] else standard
    let deps ← collectAxioms n
    for dep in deps do
      unless allowed.contains dep do
        throwError "{n} depends on unexpected axiom {dep}"
    logInfo m!"Checked {n} with {deps.toList}"
  logInfo m!"PASS - Stages 1-5. Checked the axiom dependencies of {results.length} declarations."
