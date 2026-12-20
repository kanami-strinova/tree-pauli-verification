import Direct
import CritKLMoments
import Lean.Replay
import Lean.Util.CollectAxioms

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List Name := [`Closure, `Collision, `Config, `Core, `CritBaseline, `CritBasis, `CritBridge, `CritCluster, `CritCoins, `CritCompress, `CritCompressCell, `CritCompressConfig, `CritCompressCore, `CritCompressCost, `CritCompressMoment, `CritCompressOverhead, `CritCompressPair, `CritCompressPeel, `CritCompressSimple, `CritCompressTables, `CritCompressWhp, `CritConc, `CritConcBlock, `CritConcMoment, `CritConclusion, `CritDraw, `CritForest, `CritForestCount, `CritForestCut, `CritForestGraph, `CritForestPair, `CritForestTest, `CritForestWhp, `CritGap, `CritGeometry, `CritHalo, `CritInner, `CritInnerEmbed, `CritInnerGrow, `CritInnerLeaf, `CritInnerShared, `CritInnerSquare, `CritKL, `CritKLCross, `CritKLFinite, `CritKLFirst, `CritKLFlat, `CritKLHits, `CritKLLikelihood, `CritKLMarked, `CritKLMatch, `CritKLMoments, `CritKLNear, `CritKLOcc, `CritKLOptimum, `CritKLRecords, `CritKLScale, `CritKLSecond, `CritKLSufficient, `CritKLTable, `CritLayers, `CritLimit, `CritModel, `CritPad, `CritPalette, `CritPatch, `CritRegions, `CritRepair, `CritRepairFew, `CritRepairFour, `CritRepairLocal, `CritRepairPalette, `CritRepairSwitch, `CritRepairTail, `CritRepairTransfer, `CritRepairWhp, `CritScale, `CritStars, `CritSupport, `CritTail, `CritThreshold, `CritUpper, `CritUpperFinal, `Critical, `Density, `Direct, `Dual, `Extension, `Extraction, `Factor, `Internal, `LocalWeight, `LogBound, `Main, `MassEstimate, `Matching, `PairClass, `Peel, `Ports, `Protocol, `QBorn, `QGraph, `QState, `Quantum, `Qubit, `Rank, `Restricted, `RowMass, `Sampling, `SideClass, `SimpleConfig, `Sizes, `TwoSide, `Uniform, `Weights]
  let env ← getEnv
  let mut found := 0
  let mut thms := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if mods.contains name then
      found := found + 1
      for entry in data.constants do
        match entry with
        | .thmInfo d => thms := thms.push d.name
        | .axiomInfo d =>
          unless entry.isUnsafe do throwError "unexpected axiom {d.name}"
        | _ => pure ()
  if found != mods.length || thms.isEmpty then throwError "incomplete import"
  let (_,s) := ((thms.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless [`propext, `Quot.sound, `Classical.choice].contains ax do
      throwError "unapproved dependency {ax}"
  IO.println s!"Checked {found} proof modules and {thms.size} theorem declarations including generated lemmas."
  IO.println s!"Axiom dependencies {s.axioms}"
  -- The elaborator's private _proof_N names can coincide after normalization.
  -- Split at such module boundaries. Each earlier dependency was replayed
  -- before it is imported for a later group.
  let mut done := 0
  let mut replayCount := 0
  let mut batches := 0
  let names := env.header.moduleNames
  let modules := env.header.moduleData
  for start in [:names.size] do
    if start < done || !mods.contains names[start]! then continue
    let mut batch : Std.HashMap Name ConstantInfo := {}
    let mut used : NameSet := {}
    let mut checks := #[]
    let mut imports : Array Import := #[]
    let mut active : NameSet := {}
    for i in [start:names.size] do
      let name := names[i]!
      if !mods.contains name then continue
      let data := modules[i]!
      if data.constants.any (fun ci => used.contains (privateToUserName ci.name)) then break
      for dep in data.imports do
        if !active.contains dep.module && !imports.any (fun d => d.module == dep.module) then
          imports := imports.push dep
      active := active.insert name
      for ci in data.constants do
        used := used.insert (privateToUserName ci.name)
        batch := batch.insert ci.name ci
        if let .thmInfo d := ci then checks := checks.push d.name
      done := i+1
    let fresh ← importModules imports {} 0
    let replayed ← fresh.replay batch
    for t in checks do
      if fresh.contains t || !replayed.contains t then
        throwError "theorem was not freshly replayed {t}"
    replayCount := replayCount + checks.size
    batches := batches+1
    IO.println s!"Fresh kernel replay group {batches}: {checks.size} theorem declarations"
  if replayCount != thms.size then throwError "incomplete replay"
  IO.println "Lean kernel replay succeeded in fresh environments."
