import CheckAll
import AdversarialChecks
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def auditModules : List Name := [`Affine, `AngularMoments, `AngularParseval, `BoundaryFrontier, `BoundarySeries, `CanonicalQuantile, `CanonicalSeparation, `CheckAll, `Circle, `CircleCoefficient, `CircleTransport, `CollinearHull, `ConvexSweep, `CycleEdges, `CycleFrontier, `CycleHull, `DiskParseval, `Endpoint, `EvalContinuity, `Existence, `ExplicitTargets, `ExtremeFinite, `Families, `FiniteCycle, `FiniteHull, `FullClassification, `Gaussian, `HullGeometry, `HullSeries, `HullSeriesFirst, `LimitConvergence, `LimitDisk, `OddCosine, `Optimal, `OrderStatistics, `PaperResults, `Planar, `ProfileSeries, `ProfileUniqueness, `QuantileBridge, `QuantileSymmetry, `QuantileVariance, `SmoothClassification, `SmoothCoupling, `SmoothFinal, `SmoothPaper, `SmoothReduction, `StrictCauchy, `SupportingNeighbor, `Targets, `TwoPoint, `UniversalCore, `UniversalEquivalence, `UniversalExistence, `UniversalScalar, `UniversalTargets, `AdversarialChecks]

run_cmd do
  let env ← getEnv
  let indices := auditModules.filterMap env.getModuleIdx?
  unless indices.length == auditModules.length do
    throwError "Missing local module"
  let mut names : Array Name := #[]
  let mut thms := 0
  let mut defs := 0
  for (n, c) in env.constants do
    if (env.getModuleIdxFor? n).any (fun i => indices.contains i) then
      names := names.push n
      match c with
      | .axiomInfo _ => throwError "Project axiom: {n}"
      | .thmInfo _ => thms := thms + 1
      | .defnInfo _ => defs := defs + 1
      | _ => pure ()
  let (_, state) := ((names.forM CollectAxioms.collect).run env).run {}
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for a in state.axioms do
    unless allowed.contains a do throwError "Unexpected transitive axiom {a}"
  logInfo m!"Project modules: {indices.length}, constants: {names.size}, theorem constants: {thms}, definition constants: {defs}"
  logInfo m!"Union of all transitive axiom dependencies: {state.axioms}"
