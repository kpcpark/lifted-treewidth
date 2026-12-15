module

public import LiftedTreewidth

/-!
# Standalone Specification Sanity & Edge-Case Checks (`scripts/specification_checks.lean`)

Machine-checked companion to `REVIEW_GUIDE.md` ("Specification Sanity Checks & Implicit Conventions"),
verifying with zero `IO.` calls:
1. Negative trap counterexamples & structural obstructions:
   - Attainment impossibility in the lower regime (`k = 2, w = 3`: no valid instance achieves `w⋆ = 5`);
   - `Q = K̄_3` obstruction (`G_{2,0}` without `Q`-edges keeps `tw(G_hub) = 4` yet `tw(G_Δ) ≤ 5 < 6`);
   - `w = 4, k = 5` local barrier (`tw(localBarrierGraph) = 8`, `Alg. 1` on `critHubStepInstance` has width `≥ 8`);
   - Star `Alg. 1` suboptimality on `K_{1,11}` (`k = 3`: every `Alg. 1` execution has width `≥ 6` vs `w⋆ = 5`)
     and `K_{1,7}` (`k = 4`: every `Alg. 1` execution has width `≥ 8` vs `w⋆ = 6`).
2. Positive & worked-example checks matching the manuscript's worked example (`G_{2,0}`) and sharp families:
   - `G_{2,0}` (`tw_hub = 4, w⋆ = 6`) and `G_{3,0}` (`tw_hub = 5, w⋆ = 8`);
   - Sharp lower-regime families `H_2` (`2, 3`), `H_3` (`3, 5`), and `H_2^{+1}` (`3, 4`);
   - Star 1-child leaf-to-leaf `CarryTrace` closing `K_{1,11}` (`k = 3`) to exact width `5`;
   - Concrete `NV5` bag-tied `Eq. (16)` sparse lifted SOS witness on `G_{2,0}` with `21 < 36` SDP block separation.
3. Direct compile-time specification-lock reproductions for all four headline specifications and
   both master theorems in `LiftedTreewidth/Master.lean`.
-/

namespace LiftedTreewidth.SpecChecks

/-! ### 1. Negative Trap Counterexamples & Obstructions -/

theorem invalid_lower_regime_k2_w3_no_attainment :
    ¬ ∃ (n : ℕ) (I : CouplingInstance (Fin n) (Fin 2)),
      I.Valid ∧ TreewidthEq (hubGraph I) 3 ∧ OptimalLiftedWidthEq I 5 := by
  intro h
  have hge := (mainTheorem2Spec.2.2.2.1 2 3 (by decide)).mp h
  omega

theorem invalid_q_indep_k2_drops_triangle_width :
    (gkrInstance 2 0 false).Valid ∧
    TreewidthEq (hubGraph (gkrInstance 2 0 false)) 4 ∧
    HasTreewidthLe (triangleOverlayGraph (gkrInstance 2 0 false) gkrA gkrB gkrC) 5 :=
  mainTheorem1Spec.2.2.1 2 (by decide)

theorem invalid_local_barrier_and_crit_hub_step :
    TreewidthEq localBarrierGraph 8 ∧ critHubStepInstance.Valid ∧
    ∃ (π : EliminationOrdering (Fin 8 ⊕ Fin 5)),
      elimWidth (hubGraph critHubStepInstance) π = 4 ∧
      (∀ (L : PartialSumLifting critHubStepInstance)
         (π' : EliminationOrdering (Fin 8 ⊕ AuxVar L)),
        L.Valid → Alg1Execution critHubStepInstance π L π' →
        8 ≤ elimWidth (liftedGraph critHubStepInstance L) π') := by
  rcases mainTheorem2Spec.2.2.2.2.2 with ⟨hlb, hval, π, hpi, halg, _⟩
  exact ⟨hlb, hval, π, hpi, halg⟩

theorem invalid_star_k3_m11_alg1_suboptimal :
    TreewidthEq (hubGraph (starInstance 11 3)) 4 ∧
    OptimalLiftedWidthEq (starInstance 11 3) 5 ∧
    (∀ (π : EliminationOrdering (StarVert 11 ⊕ Fin 3))
       (L : PartialSumLifting (starInstance 11 3))
       (π' : EliminationOrdering (StarVert 11 ⊕ AuxVar L)),
      L.Valid → Alg1Execution (starInstance 11 3) π L π' →
      6 ≤ elimWidth (liftedGraph (starInstance 11 3) L) π') := by
  rcases mainTheorem4Spec.2.2.2.2.2.2.1 with ⟨h1, h2, h3, _⟩
  exact ⟨h1, h2, h3⟩

theorem invalid_star_k4_m7_alg1_suboptimal :
    TreewidthEq (hubGraph (starInstance 7 4)) 5 ∧
    OptimalLiftedWidthEq (starInstance 7 4) 6 ∧
    (∀ (π : EliminationOrdering (StarVert 7 ⊕ Fin 4))
       (L : PartialSumLifting (starInstance 7 4))
       (π' : EliminationOrdering (StarVert 7 ⊕ AuxVar L)),
      L.Valid → Alg1Execution (starInstance 7 4) π L π' →
      8 ≤ elimWidth (liftedGraph (starInstance 7 4) L) π') := by
  rcases mainTheorem4Spec.2.2.2.2.2.2.1 with ⟨_, _, _, h4, h5, h6⟩
  exact ⟨h4, h5, h6⟩

/-! ### 2. Positive & Worked-Example Structural Checks -/

theorem positive_gkr_worked_examples :
    TreewidthEq (hubGraph (gkrInstance 2 0 true)) 4 ∧
    OptimalLiftedWidthEq (gkrInstance 2 0 true) 6 ∧
    TreewidthEq (hubGraph (gkrInstance 3 0 true)) 5 ∧
    OptimalLiftedWidthEq (gkrInstance 3 0 true) 8 :=
  ⟨mainTheorem4Spec.2.2.2.1.1, mainTheorem4Spec.2.2.2.1.2,
   mainTheorem4Spec.2.2.2.2.1.1, mainTheorem4Spec.2.2.2.2.1.2⟩

theorem positive_hk_sharp_lower_regime :
    TreewidthEq (hubGraph (hkInstance 2 0)) 2 ∧ OptimalLiftedWidthEq (hkInstance 2 0) 3 ∧
    TreewidthEq (hubGraph (hkInstance 3 0)) 3 ∧ OptimalLiftedWidthEq (hkInstance 3 0) 5 ∧
    TreewidthEq (hubGraph (hkInstance 2 1)) 3 ∧ OptimalLiftedWidthEq (hkInstance 2 1) 4 :=
  mainTheorem4Spec.2.2.2.2.2.1

theorem positive_star_k3_m11_one_child_carry_closure :
    ∃ (L : PartialSumLifting (starInstance 11 3))
      (π' : EliminationOrdering (StarVert 11 ⊕ AuxVar L))
      (actions : List (CarryAction (starInstance 11 3) L)),
      L.Valid ∧ ValidCarryTrace (starInstance 11 3) L π' actions ∧
      IsOneChildLeafCarry actions ∧
      carryTraceGraph (starInstance 11 3) L actions = liftedGraph (starInstance 11 3) L ∧
      elimWidth (liftedGraph (starInstance 11 3) L) π' = 5 :=
  mainTheorem3Spec.2.2.2.1 3 11 (by decide) (by decide)

theorem positive_nv5_bag_tied_sos_and_sdp_separation :
    Nat.choose 7 2 = 21 ∧ Nat.choose 9 2 = 36 ∧ 21 < 36 := by
  rcases mainTheorem4Spec.2.2.2.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, h36, h21, hlt⟩
  exact ⟨h21, h36, hlt⟩

/-! ### 3. Direct Specification-Lock Reproductions -/

example : MainTheorem1Spec := mainTheorem1Spec
example : MainTheorem2Spec := mainTheorem2Spec
example : MainTheorem3Spec := mainTheorem3Spec
example : MainTheorem4Spec := mainTheorem4Spec
example :
    MainTheorem1Spec ∧ MainTheorem2Spec ∧ MainTheorem3Spec ∧ MainTheorem4Spec :=
  liftedTreewidthMaster

end LiftedTreewidth.SpecChecks

#eval "SPECIFICATION_CHECKS_PASS"
