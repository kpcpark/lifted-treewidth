module

public import LiftedTreewidth.Statement
public import LiftedTreewidth.Core
public import LiftedTreewidth.Attainment
public import LiftedTreewidth.EGLCore
public import LiftedTreewidth.EGLProof
public import LiftedTreewidth.EGLBounds
public import LiftedTreewidth.EGLWidth
public import LiftedTreewidth.EGLMain2a
public import LiftedTreewidth.GCL
public import LiftedTreewidth.Main2cd
public import LiftedTreewidth.Star
public import LiftedTreewidth.StarCarry
public import LiftedTreewidth.Carry
public import LiftedTreewidth.AlgebraWitnesses
/-!
# Exact Attainment Phase Transition, Star Suboptimality, and Non-Adjacent Carry
# Resolution for Partial-Sum Lifted Treewidth in Sparse Polynomial Optimization
## Module 14: Thin Master Assembly (`LiftedTreewidth/Master.lean`)

Thin master assembly importing all 14 preceding modules (`LiftedTreewidth.Statement`,
`LiftedTreewidth.Core`, `LiftedTreewidth.Attainment`, `LiftedTreewidth.EGLCore`,
`LiftedTreewidth.EGLProof`, `LiftedTreewidth.EGLBounds`, `LiftedTreewidth.EGLWidth`,
`LiftedTreewidth.EGLMain2a`, `LiftedTreewidth.GCL`, `LiftedTreewidth.Main2cd`,
`LiftedTreewidth.Star`, `LiftedTreewidth.StarCarry`, `LiftedTreewidth.Carry`, and
`LiftedTreewidth.AlgebraWitnesses`) and discharging every top-level `: Prop` specification in
`LiftedTreewidth/Statement.lean` verbatim with zero `sorry`, zero custom `axiom`, zero
`native_decide`, and zero `maxHeartbeats` overrides:

1. `mainTheorem1Spec : MainTheorem1Spec` — Simultaneous multi-constraint triangle minor (`1a`),
   universal attainment `G_{k, r}` (`1b`, resolving Balada Gaggioli `Open Problem 1` for all
   `k ≥ 1, r ≥ 0`), `Q = K̄_3` `r = 0` overlay upper bound `tw(G_Δ) ≤ 2k + 1` preserving exact
   `tw(G_hub) = k + 2` (weakening the minor-based lower bound while leaving `w⋆` on the modified
   instance undetermined, `1c`), and sharp lower-regime families `H_k`, `H_k^{+1}` (`1d`).
2. `mainTheorem2Spec : MainTheorem2Spec` — Global `min(w + |S|, 2w)` upper bound sharpening
   `Theorem 16` (`2a`), static-sort grouped subset-absorption close-last `GCL` bounds (`2b`),
   complete attainment phase-transition dichotomy `w ≥ k + 2` for `k ≥ 2` / `w ≥ 1` for `k = 1`
   (`2c`), exact `tw(localBarrierGraph) = 8`, and a width-`8` fresh-parent `Alg. 1`/`GCL` barrier
   along an exhibited width-`4` hub ordering on `critHubStepInstance` (`2d`).
3. `mainTheorem3Spec : MainTheorem3Spec` — Exact star optimal lifted width `w⋆ = k + 2` (`3a`,
   `k ≥ 1, m ≥ max(3, k + 1)`), fresh-parent `Alg. 1`/`GCL` execution-width bound `min(m + 1, 2k)`
   (attained by `GCL`; strict gap `> k + 2` for `k ≥ 3, m ≥ k + 2`, zero gap e.g. at `k = 2, m = 3`)
   + conditional inductive `EEGLDecomposition` `H_{k'+2}^{+1}`-minor and treewidth lower bound on
   `eeglFilledGraph` under `L.Valid` and `AdheresToEEGL` (`3b`), and star width-optimality `k + 2`
   in the standalone location-based `CarryTrace` model (addressing `Open Problem 2` under
   `ValidCarryTrace` + 1-child leaf-target `IsOneChildLeafCarry` without formalizing the source
   piece-relative non-adjacency move inside elimination-guided lifting; distinct non-adjacent
   leaf-to-leaf hops are a property of the concrete construction outside the compared predicate)
   plus causal-order realizability (`3c`).
4. `mainTheorem4Spec : MainTheorem4Spec` — Direct formalization of `Proposition 9` (`4a`),
   functional bag-tied `Eq. (16)` sparse lifted SOS soundness & binomial inequality
   `C(k + 3 + r + d, d) < C(2k + 3 + r + d, d)` comparing full degree-`d` monomial-basis dimensions
   for the two bag sizes on `G_{k, r}` (`4b`), and concrete kernel witnesses `NV1`–`NV5` (`4c`).
-/

namespace LiftedTreewidth

@[expose] public section

/-- **Main Theorem 1 (`Open Problem 1`):** Simultaneous multi-constraint triangle minor (`1a`),
universal attainment `G_{k, r}` (`1b`), `Q = K̄_3` (`r = 0`) preserving `tw(G_hub) = k + 2` with
overlay upper bound `tw(G_Δ) ≤ 2k + 1` (weakening the overlay-minor lower bound; `w⋆` undetermined,
`1c`), and sharp lower-regime families `H_k, H_k^{+1}` (`1d`). -/
theorem mainTheorem1Spec : MainTheorem1Spec :=
  mainTheorem1_proof

/-- **Main Theorem 2 (Sharpens `Theorem 16`):** Global `min(w + |S|, 2w)` bound (`2a`),
static-sort `GCL` bounds (`2b`), complete attainment phase-transition dichotomy (`2c`),
`tw(localBarrierGraph) = 8`, and fixed-ordering `∃ π` width-`8` fresh-parent barrier (`2d`). -/
theorem mainTheorem2Spec : MainTheorem2Spec :=
  mainTheorem2_proof

/-- **Main Theorem 3 (addressing `Open Problem 2` in standalone location-based `CarryTrace`):**
Exact star width `k + 2` (`3a`), fresh-parent `Alg. 1`/`GCL` execution-width bound `min(m + 1, 2k)`
+ conditional inductive `EEGLDecomposition` `H_{k'+2}^{+1}`-minor and treewidth lower bound on
`eeglFilledGraph` under `L.Valid` and `AdheresToEEGL` (`3b`), and star width-optimality `k + 2`
in the standalone location-based `CarryTrace` model (without proving the source piece-relative
non-adjacency move inside elimination-guided lifting) plus causal-order realizability (`3c`). -/
theorem mainTheorem3Spec : MainTheorem3Spec :=
  mainTheorem3_proof

/-- **Main Theorem 4:** Algebraic exactness (`Prop. 9`), functional bag-tied `Eq. (16)` sparse
lifted SOS soundness, binomial comparison of full degree-`d` monomial-basis dimensions for the two
bag sizes on `G_{k, r}`, and concrete witnesses `NV1`–`NV5`. -/
theorem mainTheorem4Spec : MainTheorem4Spec :=
  mainTheorem4_proof

/-- **Master Conjunction:** All four headline specifications verified jointly. -/
theorem liftedTreewidthMaster :
    MainTheorem1Spec ∧ MainTheorem2Spec ∧ MainTheorem3Spec ∧ MainTheorem4Spec :=
  ⟨mainTheorem1Spec, mainTheorem2Spec, mainTheorem3Spec, mainTheorem4Spec⟩

/-- Explicit universal `∀` summary (name preserved from `Statement.lean`/`Master.lean`) of the
`Open Problem 1` attainment dichotomy (`w ≥ k + 2`), the fresh-parent `Alg. 1` star execution-width
lower bound `min(m + 1, 2k)` (strict gap for `k ≥ 3, m ≥ k + 2`), star width-optimality `k + 2` in
the standalone location-based `CarryTrace` model (`ValidCarryTrace` + 1-child leaf-target
`IsOneChildLeafCarry`; distinct non-adjacent leaf-to-leaf hops belong to the concrete construction
outside the compared conclusion, and the source problem's piece-relative non-adjacency move inside
elimination-guided lifting is not formalized), and the binomial comparison
`C(k + 3 + r + d, d) < C(2k + 3 + r + d, d)` of full degree-`d` monomial-basis dimensions for the
two bag sizes (for `Eq. (16)` sparse lifted SOS certificate soundness, see `mainTheorem4Spec`). -/
theorem liftedTreewidth_open_problems_resolved :
    (∀ (k w : ℕ), 2 ≤ k →
      ((∃ (n : ℕ) (I : CouplingInstance (Fin n) (Fin k)),
        I.Valid ∧ TreewidthEq (hubGraph I) w ∧ OptimalLiftedWidthEq I (w + k)) ↔ k + 2 ≤ w)) ∧
    (∀ (k m : ℕ), 2 ≤ k → k + 1 ≤ m →
      (∀ (π : EliminationOrdering (StarVert m ⊕ Fin k))
         (L : PartialSumLifting (starInstance m k))
         (π' : EliminationOrdering (StarVert m ⊕ AuxVar L)),
        L.Valid → Alg1Execution (starInstance m k) π L π' →
        min (m + 1) (2 * k) ≤ elimWidth (liftedGraph (starInstance m k) L) π')) ∧
    (∀ (k m : ℕ), 1 ≤ k → max 3 (k + 1) ≤ m →
      ∃ (L : PartialSumLifting (starInstance m k))
        (π' : EliminationOrdering (StarVert m ⊕ AuxVar L))
        (actions : List (CarryAction (starInstance m k) L)),
        L.Valid ∧ ValidCarryTrace (starInstance m k) L π' actions ∧
        IsOneChildLeafCarry actions ∧
        carryTraceGraph (starInstance m k) L actions = liftedGraph (starInstance m k) L ∧
        elimWidth (liftedGraph (starInstance m k) L) π' = k + 2) ∧
    (∀ (k r d : ℕ), 1 ≤ k → 1 ≤ d →
      Nat.choose (k + 3 + r + d) d < Nat.choose (2 * k + 3 + r + d) d) :=
  ⟨mainTheorem2Spec.2.2.2.1,
   fun k m hk hm => (mainTheorem3Spec.2.1 k m hk hm).1,
   mainTheorem3Spec.2.2.2.1,
   mainTheorem4Spec.2.2.1⟩

end

end LiftedTreewidth
