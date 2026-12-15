module

public import Lean
public import LiftedTreewidth

/-!
Fail-closed `.olean` isolation, dual-tier axiom/computability, extended compiler-override
and meta/IO/partial source guard, and specification-lock audit for `LiftedTreewidth`
(Lean 4.36.0 + Mathlib4 v4.36.0).

0. **Tier 0 — `LiftedTreewidth.Statement` `.olean` isolation check:**
   imports `LiftedTreewidth.Statement` independently via `Lean.importModules`
   (`trustLevel := 0, loadExts := false`) and asserts:
   (a) every direct import begins with `Init`, `Std`, or `Mathlib`, and the transitive
       `header.moduleNames` contains zero other `LiftedTreewidth.*` modules;
   (b) zero non-internal user `ConstantInfo.thmInfo` and zero `ConstantInfo.axiomInfo`
       among `LiftedTreewidth.Statement`'s own `modData.constNames` (filtering Lean 4
       compiler-auxiliary lemmas via `isCompilerAuxName`).
1. **Compile-time specification locks (`StatementLocks`):** confirm definitional equality
   between the proved master & headline specification theorems in `LiftedTreewidth/Master.lean`
   and every top-level `: Prop` specification in `LiftedTreewidth/Statement.lean`.
2. **Tier 1a — Computable graph, operational, and specification definitions (`!isNoncomputable && !isUnsafe`,
   standard `{propext, Classical.choice, Quot.sound}`):** covers exported computable definitions
   whose Mathlib `SimpleGraph`, `Finset`, `ℝ`, or specification proof terms touch `Classical.choice`.
3. **Tier 1b — Choice-free discrete computable definitions (`!isNoncomputable && !isUnsafe`,
   strictly `{propext, Quot.sound}` — zero `Classical.choice`):** covers pure discrete
   vertex-indexing, generator-relation, elimination-step, and trace-projection definitions.
4. **Tier 2 — Principal theorems (`!isUnsafe`, `{propext, Classical.choice, Quot.sound}`):**
   headline and principal theorems spanning all 14 proof modules.
5. **Tier 3 — Fail-closed compiler-override, `unsafe`, and extended meta/IO/partial source guard:**
   scans `LiftedTreewidth.lean`, all 15 `.lean` files in `LiftedTreewidth/`, and
   `scripts/specification_checks.lean` (17 files total) after stripping nested block/line
   comments, string literals, raw strings, and char literals (keeping `«...»` guillemets
   atomic), failing closed if any `unsafe`, `implemented_by`, `csimp`, attribute
   `implemented_by`/`extern`/`csimp`, or extended forbidden token (`partial`, `initialize`,
   `builtin_initialize`, `run_cmd`, `IO.`, `Lean.Elab`, `opaque`, `macro`, `macro_rules`,
   `syntax`) appears.
-/

section StatementLocks

example : LiftedTreewidth.MainTheorem1Spec :=
  LiftedTreewidth.mainTheorem1Spec

example : LiftedTreewidth.MainTheorem2Spec :=
  LiftedTreewidth.mainTheorem2Spec

example : LiftedTreewidth.MainTheorem3Spec :=
  LiftedTreewidth.mainTheorem3Spec

example : LiftedTreewidth.MainTheorem4Spec :=
  LiftedTreewidth.mainTheorem4Spec

example :
    LiftedTreewidth.MainTheorem1Spec ∧ LiftedTreewidth.MainTheorem2Spec ∧
      LiftedTreewidth.MainTheorem3Spec ∧ LiftedTreewidth.MainTheorem4Spec :=
  LiftedTreewidth.liftedTreewidthMaster

end StatementLocks

namespace AuditHelpers

meta section

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Compiler-auxiliary name classifier (recursive component & `.isInternalDetail` check). -/
def hasInternalComponent : Lean.Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | n@(.str p _) => n.isInternalDetail || hasInternalComponent p

def isCompilerAuxName (declName : Lean.Name) : Bool :=
  if Lean.isPrivateName declName then
    match Lean.privateToUserName? declName with
    | some u => hasInternalComponent u
    | none => true
  else
    hasInternalComponent declName

def isAllowedStmtImport (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "Init" || s.startsWith "Init." ||
  s == "Std" || s.startsWith "Std." ||
  s == "Mathlib" || s.startsWith "Mathlib."

def isOwnPkgModule (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "LiftedTreewidth" || s.startsWith "LiftedTreewidth."

/-- Strip Lean line comments (`--`), nested block comments (`/- ... -/`), raw strings
    (`r#*"..."#*`), string literals (`"..."`), and char literals, keeping guillemet
    identifiers (`«...»`) atomic and preserving token boundaries with spaces. -/
def stripLeanCommentsAndStrings (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  let mut inLine : Bool := false
  while i < n do
    let c := cs[i]!
    let next? : Option Char := if i + 1 < n then some cs[i + 1]! else none
    if inLine then
      if c == '\n' then
        inLine := false
        out := out.push '\n'
      else
        out := out.push ' '
      i := i + 1
    else if blockDepth > 0 then
      if c == '/' && next? == some '-' then
        blockDepth := blockDepth + 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else if c == '-' && next? == some '/' then
        blockDepth := blockDepth - 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else
        out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
    else if c == '-' && next? == some '-' then
      inLine := true
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '/' && next? == some '-' then
      blockDepth := 1
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '«' then
      out := out.push c
      i := i + 1
      while i < n && cs[i]! != '»' do
        out := out.push cs[i]!
        i := i + 1
      if i < n then
        out := out.push '»'
        i := i + 1
    else if c == 'r' && (i == 0 || !isIdentChar cs[i - 1]!) then
      let mut j := i + 1
      while j < n && cs[j]! == '#' do
        j := j + 1
      if j < n && cs[j]! == '"' then
        let hashes := j - (i + 1)
        let mut k := j + 1
        let mut done := false
        while k < n && !done do
          if cs[k]! == '"' && k + hashes < n then
            let mut ok := true
            for h in [1:hashes + 1] do
              if cs[k + h]! != '#' then ok := false
            if ok then
              k := k + hashes + 1
              done := true
            else
              k := k + 1
          else
            k := k + 1
        for p in [i:k] do
          out := out.push (if cs[p]! == '\n' then '\n' else ' ')
        i := k
      else
        out := out.push c
        i := i + 1
    else if c == '"' then
      out := out.push ' '
      i := i + 1
      let mut closed := false
      while i < n && !closed do
        let ch := cs[i]!
        if ch == '\\' && i + 1 < n then
          out := out.push ' '; out := out.push ' '
          i := i + 2
        else if ch == '"' then
          out := out.push ' '
          i := i + 1
          closed := true
        else
          out := out.push (if ch == '\n' then '\n' else ' ')
          i := i + 1
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 4
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 2 < n && cs[i + 1]! != '\'' && cs[i + 2]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 3
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

def extractIdentTokens (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut toks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    if cs[i]! == '«' then
      let mut j := i + 1
      let mut buf : Array Char := #[]
      while j < n && cs[j]! != '»' do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := if j < n then j + 1 else j
    else if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := j
    else
      i := i + 1
  return toks

def containsDottedPrefix (s : String) (lhs : String) (rhs? : Option String := none) : Bool := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut i : Nat := 0
  while i < n do
    if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      let tok := String.ofList buf.toList
      if tok == lhs && j < n && cs[j]! == '.' then
        match rhs? with
        | none => return true
        | some want =>
          let mut k := j + 1
          let mut buf2 : Array Char := #[]
          while k < n && isIdentChar cs[k]! do
            buf2 := buf2.push cs[k]!
            k := k + 1
          if String.ofList buf2.toList == want then
            return true
      i := j
    else
      i := i + 1
  return false

def extractAttrBlocks (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let kw := "attribute".toList.toArray
  let mut blocks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    let isAtBracket := cs[i]! == '@' && i + 1 < n && cs[i + 1]! == '['
    let prevNonIdent := i == 0 || !isIdentChar cs[i - 1]!
    let mut isAttrKw := false
    if prevNonIdent && i + kw.size < n then
      isAttrKw := true
      for k in [0:kw.size] do
        if cs[i + k]! != kw[k]! then
          isAttrKw := false
      if isAttrKw && isIdentChar cs[i + kw.size]! then
        isAttrKw := false
    if isAtBracket then
      let mut j := i + 2
      let mut depth : Nat := 1
      let mut buf : Array Char := #[]
      while j < n && depth > 0 do
        let ch := cs[j]!
        if ch == '[' then depth := depth + 1
        else if ch == ']' then depth := depth - 1
        if depth > 0 then buf := buf.push ch
        j := j + 1
      blocks := blocks.push (String.ofList buf.toList)
      i := j
    else if isAttrKw then
      let mut j := i + kw.size
      while j < n && cs[j]!.isWhitespace do
        j := j + 1
      if j < n && cs[j]! == '[' then
        j := j + 1
        let mut depth : Nat := 1
        let mut buf : Array Char := #[]
        while j < n && depth > 0 do
          let ch := cs[j]!
          if ch == '[' then depth := depth + 1
          else if ch == ']' then depth := depth - 1
          if depth > 0 then buf := buf.push ch
          j := j + 1
        blocks := blocks.push (String.ofList buf.toList)
        i := j
      else
        i := i + kw.size
    else
      i := i + 1
  return blocks

def resolveByUserName (env : Lean.Environment) (target : Lean.Name) :
    Except String (Lean.Name × Lean.ConstantInfo) :=
  match env.find? target with
  | some info => .ok (target, info)
  | none =>
    let hits := env.constants.fold (init := #[]) fun acc nm info =>
      if Lean.privateToUserName? nm == some target then acc.push (nm, info) else acc
    if hits.size == 1 then .ok hits[0]!
    else if hits.isEmpty then .error s!"missing declaration: {target}"
    else .error s!"ambiguous private declaration {target}: {hits.map (·.1)}"

end

end AuditHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut violations : Array String := #[]

  -- Tier 0: Statement.lean .olean isolation check (trustLevel := 0, loadExts := false)
  IO.println "=== Tier 0: LiftedTreewidth.Statement .olean Isolation Check ==="
  let stmtMod : Name := `LiftedTreewidth.Statement
  Lean.initSearchPath (← Lean.findSysroot)
  let stmtEnv ← Lean.importModules #[{ module := stmtMod }] {} (trustLevel := 0) (loadExts := false)
  let mut stmtDirectCount : Nat := 0
  let mut stmtTransCount : Nat := 0
  let mut stmtUserThmCount : Nat := 0
  let mut stmtIntThmCount : Nat := 0
  let mut stmtNonIntCount : Nat := 0
  let mut stmtTotalCount : Nat := 0
  match stmtEnv.getModuleIdx? stmtMod with
  | none => violations := violations.push s!"[Tier 0] module {stmtMod} missing after importModules"
  | some mIdx =>
    let modData := stmtEnv.header.moduleData[mIdx.toNat]!
    stmtDirectCount := modData.imports.size
    for imp in modData.imports do
      if !AuditHelpers.isAllowedStmtImport imp.module then
        violations := violations.push s!"[Tier 0] disallowed direct import in {stmtMod}: {imp.module}"
    for m in stmtEnv.header.moduleNames do
      if m != stmtMod then
        stmtTransCount := stmtTransCount + 1
        if AuditHelpers.isOwnPkgModule m then
          violations := violations.push s!"[Tier 0] transitive own-package import in {stmtMod}: {m}"
    let privStmtEnv := stmtEnv.setExporting false
    for cName in modData.constNames do
      let some cInfo := privStmtEnv.find? cName | continue
      stmtTotalCount := stmtTotalCount + 1
      let isAux := AuditHelpers.isCompilerAuxName cName
      if !isAux then stmtNonIntCount := stmtNonIntCount + 1
      match cInfo with
      | .thmInfo _ =>
        if isAux then stmtIntThmCount := stmtIntThmCount + 1
        else
          stmtUserThmCount := stmtUserThmCount + 1
          violations := violations.push s!"[Tier 0] non-internal theorem in {stmtMod}: {cName}"
      | .axiomInfo _ =>
        violations := violations.push s!"[Tier 0] custom axiom in {stmtMod}: {cName}"
      | _ => pure ()
    if stmtUserThmCount == 0 then
      IO.println s!"  [OK-T0] {stmtMod}: directImports={stmtDirectCount} (all Init/Std/Mathlib), transitiveOtherMods={stmtTransCount} (0 own-pkg), userThms=0, internalAuxThms={stmtIntThmCount}, nonIntDecls={stmtNonIntCount}, totalDecls={stmtTotalCount}"

  -- Tier 1a: Computable graph, operational, and specification defs (standard 3 axioms, !isNoncomputable && !isUnsafe)
  let allowedStd : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let tier1aTargets : List Name := [
    `LiftedTreewidth.TreeDecomposition.Valid,
    `LiftedTreewidth.HasTreewidthLe,
    `LiftedTreewidth.TreewidthEq,
    `LiftedTreewidth.MinorModel.Valid,
    `LiftedTreewidth.IsMinor,
    `LiftedTreewidth.PolyTerm.Valid,
    `LiftedTreewidth.CouplingInstance.Valid,
    `LiftedTreewidth.varInConstraint,
    `LiftedTreewidth.hubGraph,
    `LiftedTreewidth.SummationTree.Valid,
    `LiftedTreewidth.PartialSumLifting.Valid,
    `LiftedTreewidth.inNodeClique,
    `LiftedTreewidth.liftedGraph,
    `LiftedTreewidth.OptimalLiftedWidthEq,
    `LiftedTreewidth.triangleOverlayGraph,
    `LiftedTreewidth.PieceState.varBoundary,
    `LiftedTreewidth.ValidMergeStep,
    `LiftedTreewidth.MergeReduce,
    `LiftedTreewidth.BucketLeftFoldFrom,
    `LiftedTreewidth.BucketLeftFold,
    `LiftedTreewidth.IsGCLMerge,
    `LiftedTreewidth.EGLExecution,
    `LiftedTreewidth.Alg1Execution,
    `LiftedTreewidth.GCLExecution,
    `LiftedTreewidth.EEGLDecomposition.Valid,
    `LiftedTreewidth.EEGLDecomposition.MaxBoundaryLe,
    `LiftedTreewidth.IsTreeAncestor,
    `LiftedTreewidth.eeglFilledGraph,
    `LiftedTreewidth.AdheresToEEGL,
    `LiftedTreewidth.carryTraceGraph,
    `LiftedTreewidth.carryTraceEmitted,
    `LiftedTreewidth.CarryState.init,
    `LiftedTreewidth.IsAnchoredLoc,
    `LiftedTreewidth.CarryStep,
    `LiftedTreewidth.CarryRun,
    `LiftedTreewidth.ValidCarryTrace,
    `LiftedTreewidth.IsCausalCarryOrder,
    `LiftedTreewidth.IsOneChildLeafCarry,
    `LiftedTreewidth.NodeEqSatisfied,
    `LiftedTreewidth.OrigFeasible,
    `LiftedTreewidth.DependsOnlyOn,
    `LiftedTreewidth.IsBagSOS,
    `LiftedTreewidth.SparseLiftedSOSCert.Valid,
    `LiftedTreewidth.MainTheorem1Spec,
    `LiftedTreewidth.MainTheorem2Spec,
    `LiftedTreewidth.MainTheorem3Spec,
    `LiftedTreewidth.MainTheorem4Spec
  ]
  IO.println "=== Tier 1a: Computable Graph/Operational/Spec Defs (standard 3 axioms, computable=true, unsafe=false) ==="
  for userNm in tier1aTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1a] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1a] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1a] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1a] {userNm} disallowed axioms: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1a] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 1b: Choice-free discrete computable defs (strictly [propext, Quot.sound], zero Classical.choice)
  let allowedChoiceFree : List Name := [``propext, ``Quot.sound]
  let tier1bTargets : List Name := [
    `LiftedTreewidth.elimStep,
    `LiftedTreewidth.gkrA,
    `LiftedTreewidth.gkrB,
    `LiftedTreewidth.gkrC,
    `LiftedTreewidth.gkrQ,
    `LiftedTreewidth.gkrU,
    `LiftedTreewidth.gkrCoreRel,
    `LiftedTreewidth.gkrCoreGraph,
    `LiftedTreewidth.hkA,
    `LiftedTreewidth.hkB,
    `LiftedTreewidth.hkC,
    `LiftedTreewidth.hkU,
    `LiftedTreewidth.hkCoreRel,
    `LiftedTreewidth.starCenter,
    `LiftedTreewidth.starLeaf,
    `LiftedTreewidth.starCoreRel,
    `LiftedTreewidth.localBarrierRel,
    `LiftedTreewidth.localBarrierGraph
  ]
  IO.println "=== Tier 1b: Choice-Free Discrete Computable Defs (strictly [propext, Quot.sound], zero choice) ==="
  for userNm in tier1bTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1b] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedChoiceFree.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1b] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1b] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1b] {userNm} axioms outside [propext, Quot.sound]: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1b] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 2: Headline & principal theorems across all 14 proof modules
  let tier2Targets : List Name := [
    -- Master (6)
    `LiftedTreewidth.mainTheorem1Spec,
    `LiftedTreewidth.mainTheorem2Spec,
    `LiftedTreewidth.mainTheorem3Spec,
    `LiftedTreewidth.mainTheorem4Spec,
    `LiftedTreewidth.liftedTreewidthMaster,
    `LiftedTreewidth.liftedTreewidth_open_problems_resolved,
    -- Core (8)
    `LiftedTreewidth.TreeDecomposition.exists_bag_of_clique,
    `LiftedTreewidth.exists_tree_median,
    `LiftedTreewidth.TreeDecomposition.median_bag_triangle,
    `LiftedTreewidth.hasTreewidthLe_of_isMinor,
    `LiftedTreewidth.hasTreewidthLe_iff_exists_elimWidth_le,
    `LiftedTreewidth.minDegree_le_of_hasTreewidthLe,
    `LiftedTreewidth.hasTreewidthLe_hubGraph_of_liftedGraph,
    `LiftedTreewidth.isMinor_triangleOverlay_liftedGraph,
    -- Attainment (8)
    `LiftedTreewidth.treewidthEq_hubGraph_gkr,
    `LiftedTreewidth.not_hasTreewidthLe_gkr_delta,
    `LiftedTreewidth.optimalLiftedWidthEq_gkr,
    `LiftedTreewidth.treewidthEq_hubGraph_gkr_indep,
    `LiftedTreewidth.hasTreewidthLe_gkr_indep_delta,
    `LiftedTreewidth.treewidthEq_hubGraph_hk,
    `LiftedTreewidth.optimalLiftedWidthEq_hk,
    `LiftedTreewidth.mainTheorem1_proof,
    -- EGLCore (4)
    `LiftedTreewidth.elimDegree_le_of_separator,
    `LiftedTreewidth.HubCompInv.boundary_card_le,
    `LiftedTreewidth.mergeTwoRaw_summary,
    `LiftedTreewidth.evalMergeTree_summary,
    -- EGLProof (3)
    `LiftedTreewidth.varNodeStep_spec,
    `LiftedTreewidth.rawMacroStep_post_inl,
    `LiftedTreewidth.rawMacroStep_post_inr,
    -- EGLBounds (4)
    `LiftedTreewidth.runRawEGLState_inv,
    `LiftedTreewidth.buildEGL_execution,
    `LiftedTreewidth.buildEGL_alg1,
    `LiftedTreewidth.buildEGL_gcl,
    -- EGLWidth (3)
    `LiftedTreewidth.mergeTwoRaw_parent_clique_neighbors,
    `LiftedTreewidth.mergeTwoRaw_elimDegree_le,
    `LiftedTreewidth.card_aux_le_sum_fiber,
    -- EGLMain2a (4)
    `LiftedTreewidth.buildEGL_elimWidth_le,
    `LiftedTreewidth.foldLeftTree_cost_le,
    `LiftedTreewidth.mainTheorem2a_alg1,
    `LiftedTreewidth.mainTheorem2a_treewidth,
    -- GCL (5)
    `LiftedTreewidth.gclSupers_spec,
    `LiftedTreewidth.no_four_incomparable_of_card_le_three,
    `LiftedTreewidth.gclPolicy_step_cost_le,
    `LiftedTreewidth.mainTheorem2b_gcl,
    `LiftedTreewidth.gclPolicy_elimWidth_le_two_mul,
    -- Main2cd (7)
    `LiftedTreewidth.mainTheorem2c_ge2,
    `LiftedTreewidth.mainTheorem2c_one,
    `LiftedTreewidth.treewidthEq_localBarrierGraph,
    `LiftedTreewidth.elimWidth_critPi,
    `LiftedTreewidth.alg1_critPi_elimWidth_ge_eight,
    `LiftedTreewidth.mainTheorem2d_barrier,
    `LiftedTreewidth.mainTheorem2_proof,
    -- Star (6)
    `LiftedTreewidth.treewidthEq_hubGraph_star,
    `LiftedTreewidth.isMinor_complete_lifted_star,
    `LiftedTreewidth.optimalLiftedWidthEq_star,
    `LiftedTreewidth.mainTheorem3a,
    `LiftedTreewidth.gcl_star_hubsFirst_le,
    `LiftedTreewidth.gcl_star_leavesFirst_le,
    -- StarCarry (4)
    `LiftedTreewidth.star_alg1_lower_r0,
    `LiftedTreewidth.star_alg1_lower_rge2,
    `LiftedTreewidth.alg1_star_elimWidth_ge,
    `LiftedTreewidth.mainTheorem3b_alg1_gcl,
    -- Carry (6)
    `LiftedTreewidth.eegl_star_three_disjoint_leaf_pieces,
    `LiftedTreewidth.mainTheorem3b_eegl,
    `LiftedTreewidth.carryTraceGraph_eq_liftedGraph_of_valid,
    `LiftedTreewidth.mainTheorem3c_star,
    `LiftedTreewidth.mainTheorem3c_universal,
    `LiftedTreewidth.mainTheorem3_proof,
    -- AlgebraWitnesses (9)
    `LiftedTreewidth.mainTheorem4a_prop9,
    `LiftedTreewidth.mainTheorem4b_sparseSOS_sound,
    `LiftedTreewidth.mainTheorem4b_sdp_block_sep,
    `LiftedTreewidth.nv1_gkr_2_0,
    `LiftedTreewidth.nv2_gkr_3_0,
    `LiftedTreewidth.nv3_hk_sharp,
    `LiftedTreewidth.nv4_star_gap,
    `LiftedTreewidth.nv5_gkr_2_0_sos_witness,
    `LiftedTreewidth.mainTheorem4_proof
  ]
  IO.println "=== Tier 2: Principal Theorems Across All 14 Proof Modules (standard 3 axioms, safe) ==="
  for userNm in tier2Targets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 2] {msg}"
    | .ok (declName, info) =>
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isUns then violations := violations.push s!"[Tier 2] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 2] {userNm} disallowed axioms: {disallowed.toList}"
      if !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T2] {userNm} : {axioms.toList}"

  -- Tier 3: Fail-closed compiler-override, unsafe, and extended meta/IO/partial source guard
  IO.println "=== Tier 3: Exported .lean Compiler-Override, Unsafe & Extended Meta/IO/Partial Source Guard ==="
  let pkgDir : System.FilePath := "LiftedTreewidth"
  let entries ← pkgDir.readDir
  let mut leanFiles : Array System.FilePath := #["LiftedTreewidth.lean", "scripts/specification_checks.lean"]
  for entry in entries do
    if entry.fileName.endsWith ".lean" then
      leanFiles := leanFiles.push entry.path
  if leanFiles.size != 17 then
    violations := violations.push
      s!"[Tier 3] expected exactly 17 non-exempt .lean files (15 modules + barrel + specification_checks), found {leanFiles.size}"
  let forbiddenIdents : List String := [
    "unsafe", "implemented_by", "csimp",
    "partial", "initialize", "builtin_initialize", "run_cmd",
    "opaque", "macro", "macro_rules", "syntax"
  ]
  let forbiddenAttrTokens : List String := ["implemented_by", "extern", "csimp"]
  for fp in leanFiles do
    let vBefore := violations.size
    let raw ← IO.FS.readFile fp
    let stripped := AuditHelpers.stripLeanCommentsAndStrings raw
    let toks := AuditHelpers.extractIdentTokens stripped
    for bad in forbiddenIdents do
      if toks.contains bad then
        violations := violations.push s!"[Tier 3] {fp}: forbidden token `{bad}`"
    if AuditHelpers.containsDottedPrefix stripped "IO" none then
      violations := violations.push s!"[Tier 3] {fp}: forbidden token `IO.`"
    if AuditHelpers.containsDottedPrefix stripped "Lean" (some "Elab") then
      violations := violations.push s!"[Tier 3] {fp}: forbidden token `Lean.Elab`"
    for blk in AuditHelpers.extractAttrBlocks stripped do
      let btoks := AuditHelpers.extractIdentTokens blk
      for bad in forbiddenAttrTokens do
        if btoks.contains bad then
          violations := violations.push s!"[Tier 3] {fp}: forbidden compiler attribute `[...{bad}...]`"
    if violations.size == vBefore then
      IO.println s!"  [OK-SRC] {fp} (0 unsafe/implemented_by/extern/csimp/partial/initialize/run_cmd/IO./Lean.Elab/opaque/macro/syntax)"

  if !violations.isEmpty then
    throwError m!"FAIL-CLOSED AUDIT FAILED:\n{String.intercalate "\n" violations.toList}"
  IO.println s!"AXIOM_AUDIT_PASS: Tier 0 (Statement.olean isolated: {stmtDirectCount} Init/Std/Mathlib direct imports, 0 own-pkg transitive, 0 user thms, {stmtIntThmCount} compiler-aux thms, {stmtNonIntCount}/{stmtTotalCount} decls), Tier 1a ({tier1aTargets.length} computable graph/operational/spec defs, std axioms), Tier 1b ({tier1bTargets.length} choice-free discrete computable defs, [propext, Quot.sound]), Tier 2 ({tier2Targets.length} principal theorems across 14 proof modules), Tier 3 ({leanFiles.size} non-exempt .lean files clean)."
