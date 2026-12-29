module

public import Lean.Environment
public import Lean.Util.FoldConsts
public import Lean.Data.Json
public import Lean.Util.Path

/-! # Follow the dependencies of the comparison targets

Traverse the graph of declarations from the proved theorems using Lean's
getUsedConstantsAsSet on each type and value. This includes proofs and opaque
values. There is no cutoff at project or library boundaries. Count the modules
reached, check the axiom set and identify the named intermediate estimates.
-/

open Lean

private def src (env : Environment) (n : Name) : Name := Id.run do
  let some i := env.getModuleIdxFor? n | return .anonymous
  return env.header.moduleNames[i.toNat]!

private def callers (parents : Std.HashMap Name (List Name)) (n : Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {n}
  let mut queue := #[n]
  let mut i := 0
  while i < queue.size do
    let x := queue[i]!
    i := i + 1
    for p in parents.getD x [] do
      if !seen.contains p then
        seen := seen.insert p
        queue := queue.push p
  return seen

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let cfg ← IO.ofExcept <| Json.parse (← IO.FS.readFile "comparator.json")
  let targets : Array String ← IO.ofExcept <| cfg.getObjValAs? (Array String) "theorem_names"
  let env ← importModules (loadExts := false) #[{ module := `CollisionsSolution }] {}
  let mut seen : Std.HashSet Name := {}
  let mut queue := targets.map String.toName
  let mut modules : NameSet := {}
  let mut families : Std.HashMap String Nat := {}
  let mut axioms : NameSet := {}
  let mut parents : Std.HashMap Name (List Name) := {}
  let mut pos := 0
  for root in queue do seen := seen.insert root
  while pos < queue.size do
    let n := queue[pos]!
    pos := pos + 1
    let some ci := env.checked.get.find? n
      | throw <| IO.userError s!"Missing constant {n}"
    if ci.isUnsafe then throw <| IO.userError s!"Unsafe declaration {n}"
    let m := src env n
    modules := modules.insert m
    let family := (m.toString.splitOn ".").head!
    families := families.insert family (families.getD family 0 + 1)
    if let .axiomInfo _ := ci then axioms := axioms.insert n
    for child in ci.getUsedConstantsAsSet do
      parents := parents.insert child (n :: parents.getD child [])
      if !seen.contains child then
        seen := seen.insert child
        queue := queue.push child
  let axs := (axioms.toArray.qsort Name.lt).map Name.toString
  unless axs.size == 3 && axs.all (fun n => #["propext", "Classical.choice", "Quot.sound"].contains n) do
    throw <| IO.userError s!"Unexpected axioms {axs}"
  if seen.contains `sorryAx || seen.contains `Lean.ofReduceBool then
    throw <| IO.userError "Unexpected dependency"
  let intermediate : Array Name := #[`Collisions.Labels.theorem_1_1,
    `Collisions.Labels.corollary_1_2,
    `Collisions.Transfer.theorem_1_3,
    `Collisions.Transfer.corollary_1_4,
    `Collisions.Recurrence.lemma_2_1,
    `Collisions.Fibre.lemma_2_2,
    `Collisions.Graph.lemma_2_3,
    `Collisions.Pairs.lemma_3_1,
    `Collisions.ModelBound.theorem_4_1,
    `Collisions.Cube.proposition_4_2,
    `Collisions.Mass.lemma_5_1,
    `Collisions.Arc.lemma_5_2,
    `Collisions.Mass.lemma_5_3,
    `Collisions.Projection.theorem_6_1,
    `Collisions.Projection.Siegel.projection_cost,
    `Collisions.Projection.Siegel.siegel_walfisz,
    `Collisions.Projection.Siegel.without_interval,
    `Collisions.Bilinear.proposition_6_2,
    `Collisions.Bezout.lemma_7_1,
    `Collisions.Second.lemma_7_2,
    `Collisions.Column.lemma_8_1,
    `Collisions.Column.lemma_9_1,
    `Collisions.Axes.lemma_10_1,
    `Collisions.Progressions.proposition_14_1,
    `Collisions.Transfer.primes_power,
    `Collisions.Transfer.divisor_eq_card,
    `Collisions.Labels.covers,
    `Collisions.Progressions.rectangular_uniform,
    `Collisions.Transfer.local_identity,
    `Collisions.Transfer.power_second,
    `Collisions.Sharp.sharpness,
    `Collisions.Packing.exponent_sharp,
    `Collisions.Packing.signed_endpoint,
    `Collisions.Transfer.fixed_prime,
    `Collisions.Transfer.signed_power,
    `Collisions.Transfer.almost_all,
    `Collisions.Bezout.hyperbola,
    `Collisions.Lengths.natural_lengths,
    `Collisions.Transfer.plain_products,
    `Collisions.Transfer.theta_saving,
    `Collisions.Transfer.pi_saving,
    `Collisions.Transfer.signals,
    `Collisions.Transfer.tuple_saving,
    `Collisions.Rise.above,
    `Collisions.Switch.Scales.switched,
    `Collisions.Determinant.determinant_saving,
    `EHWindow.sharp_twists,
    `PrimeVariance.Mixed.uniform_of_nonvanishing,
    `New.zeros_on_line,
    `New.grh,
    `Collisions.packet_bound,
    `Collisions.parseval,
    `Collisions.two_axes,
    `Collisions.eight,
    `Collisions.two_edges,
    `Collisions.quadratic_rows,
    `Collisions.parallel,
    `Collisions.third,
    `Collisions.restrict_line,
    `Collisions.graph_small,
    `Collisions.graph_large,
    `Collisions.graph_shift,
    `Collisions.reciprocal_difference,
    `Collisions.absorb_shift,
    `Collisions.model,
    `Collisions.estimates,
    `Collisions.costs,
    `Collisions.choice]
  for n in intermediate do
    unless (env.checked.get.find? n).isSome do throw <| IO.userError s!"Missing lemma {n}"
  let mut paths := #[]
  for n in [`New.grh, `Collisions.Transfer.signals, `Collisions.Projection.theorem_6_1,
      `Collisions.Projection.Siegel.projection_cost, `Collisions.Projection.Siegel.siegel_walfisz,
      `Collisions.Bilinear.proposition_6_2, `Collisions.Labels.theorem_1_1,
      `Collisions.Determinant.determinant_saving, `Collisions.Progressions.rectangular_uniform,
      `Collisions.Packing.Layout.obstruction, `Collisions.Packing.Layout.shared_grid,
      `Collisions.Transfer.local_identity, `Collisions.eight] do
    let uses := callers parents n
    paths := paths.push (n.toString,toJson (targets.filter fun t => uses.contains t.toName))
  IO.println (Json.mkObj [
    ("targets",toJson targets.size), ("declarations",toJson seen.size),
    ("module_count",toJson modules.toArray.size), ("axioms",toJson axs),
    ("declarations_by_source",Json.mkObj (families.toList.map fun (k,n) => (k,toJson n))),
    ("project_modules",toJson (modules.toArray.filter (`MixedCube).isPrefixOf).size),
    ("targets_using",Json.mkObj paths.toList),
    ("di_library_modules",toJson (modules.toArray.filter (`Conjectures).isPrefixOf).size),
    ("intermediate_in_proofs",toJson ((intermediate.filter (seen.contains ·)).map Name.toString)),
    ("checked_separately_only",toJson ((intermediate.filter (!seen.contains ·)).map Name.toString)),
    ("sorryAx",toJson (seen.contains `sorryAx))]).pretty
