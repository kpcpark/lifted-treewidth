module

public import LiftedTreewidth.Carry
/-!
# Module 13: Algebraic Exactness (`Prop. 9`), Bag-Tied Sparse SOS (`Eq. (16)`),
# SDP Block Separation & Concrete Witnesses `NV1`–`NV5` (`LiftedTreewidth/AlgebraWitnesses.lean`)

Proves:
- **Main Theorem 4a (`Prop. 9`, exact feasibility bijection):** for every valid coupling instance `I`,
  every valid lifting `L`, and every real assignment `x : V → ℝ`, there is a unique auxiliary vector
  `s : AuxVar L → ℝ` satisfying all node equations `NodeEqSatisfied I L x s` (explicitly given by
  subtree term sums), and for every solution `s`, `rootEval I L h x s = evalConstraint I h x`.
- **Main Theorem 4b (`Eq. (16)` bag-tied sparse lifted SOS soundness & SDP separation):**
  any valid bag-tied `SparseLiftedSOSCert` over any tree decomposition `td` of `liftedGraph I L`
  certifies `γ ≤ f x` on `OrigFeasible I g`; and for all `k ≥ 1, d ≥ 1, r ≥ 0`,
  `Nat.choose (k + 3 + r + d) d < Nat.choose (2 * k + 3 + r + d) d`.
- **Main Theorem 4c (concrete non-vacuity witnesses `NV1`–`NV5`)** and assembly of
  **`mainTheorem4_proof : MainTheorem4Spec`**.
-/

namespace LiftedTreewidth

@[expose] public section

open Finset SimpleGraph

/-! ### 1. Summation-Tree Subtree Sums & Proposition 9 (`Main Theorem 4a`) -/

private theorem nodeDepth_root {V K : Type*} {I : CouplingInstance V K} {h : K}
    (T : SummationTree I h) (hT : T.Valid) :
    nodeDepth T hT T.root = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_le (p := fun d => T.parent^[d] T.root = T.root) rfl)

private theorem nodeDepth_parent_add_one {V K : Type*} {I : CouplingInstance V K} {h : K}
    (T : SummationTree I h) (hT : T.Valid) {t : Fin T.numNodes} (ht : t ≠ T.root) :
    nodeDepth T hT (T.parent t) + 1 = nodeDepth T hT t := by
  classical
  have hlt : nodeDepth T hT (T.parent t) < nodeDepth T hT t := nodeDepth_parent_lt T hT ht
  have hspec : T.parent^[nodeDepth T hT (T.parent t)] (T.parent t) = T.root :=
    Nat.find_spec (hT.2.2.1 (T.parent t))
  have hle : nodeDepth T hT t ≤ nodeDepth T hT (T.parent t) + 1 := by
    apply Nat.find_le
    rw [Function.iterate_succ_apply]
    exact hspec
  omega

private theorem iterate_parent_root {V K : Type*} {I : CouplingInstance V K} {h : K}
    (T : SummationTree I h) (hT : T.Valid) :
    ∀ d : ℕ, T.parent^[d] T.root = T.root
  | 0 => rfl
  | d + 1 => by
    rw [Function.iterate_succ_apply, hT.2.1]
    exact iterate_parent_root T hT d

private theorem nodeDepth_iterate_of_ne_root {V K : Type*} {I : CouplingInstance V K} {h : K}
    (T : SummationTree I h) (hT : T.Valid) :
    ∀ (d : ℕ) (u : Fin T.numNodes),
      T.parent^[d] u ≠ T.root →
      nodeDepth T hT (T.parent^[d] u) + d = nodeDepth T hT u
  | 0, u, _ => by simp
  | d + 1, u, hne => by
    have hu_ne : u ≠ T.root := by
      intro hu
      apply hne
      rw [hu]
      exact iterate_parent_root T hT (d + 1)
    have hne' : T.parent^[d] (T.parent u) ≠ T.root := by
      rwa [← Function.iterate_succ_apply]
    have ih := nodeDepth_iterate_of_ne_root T hT d (T.parent u) hne'
    have hstep := nodeDepth_parent_add_one T hT hu_ne
    rw [Function.iterate_succ_apply]
    omega

private theorem isTreeAncestor_decompose_ne_root {V K : Type*} {I : CouplingInstance V K} {h : K}
    (T : SummationTree I h) (hT : T.Valid) {t : Fin T.numNodes} (ht : t ≠ T.root) :
    (∀ u : Fin T.numNodes,
      IsTreeAncestor T u t ↔
        u = t ∨ ∃ c : { v : Fin T.numNodes // v ≠ T.root },
          T.parent c.1 = t ∧ IsTreeAncestor T u c.1) ∧
    (∀ c : { v : Fin T.numNodes // v ≠ T.root },
      T.parent c.1 = t → ¬ IsTreeAncestor T t c.1) ∧
    (∀ (u : Fin T.numNodes) (c₁ c₂ : { v : Fin T.numNodes // v ≠ T.root }),
      T.parent c₁.1 = t → T.parent c₂.1 = t →
      IsTreeAncestor T u c₁.1 → IsTreeAncestor T u c₂.1 → c₁ = c₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    constructor
    · rintro ⟨d, hd⟩
      cases d with
      | zero => exact Or.inl hd
      | succ d' =>
        right
        let c0 : Fin T.numNodes := T.parent^[d'] u
        have hpar : T.parent c0 = t :=
          (Function.iterate_succ_apply' T.parent d' u).symm.trans hd
        have hc0_ne : c0 ≠ T.root := by
          intro hroot
          rw [hroot, hT.2.1] at hpar
          exact ht hpar.symm
        exact ⟨⟨c0, hc0_ne⟩, hpar, ⟨d', rfl⟩⟩
    · rintro (rfl | ⟨c, hpar, ⟨d, hd⟩⟩)
      · exact ⟨0, rfl⟩
      · refine ⟨d + 1, ?_⟩
        rw [Function.iterate_succ_apply', hd, hpar]
  · intro c hpar ⟨d, hd⟩
    have hdepth_c : nodeDepth T hT c.1 + d = nodeDepth T hT t := by
      have h := nodeDepth_iterate_of_ne_root T hT d t (hd.symm ▸ c.2)
      rwa [hd] at h
    have hstep := nodeDepth_parent_add_one T hT c.2
    rw [hpar] at hstep
    omega
  · intro u c₁ c₂ hp₁ hp₂ ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
    have h1 := nodeDepth_iterate_of_ne_root T hT d₁ u (hd₁.symm ▸ c₁.2)
    have h2 := nodeDepth_iterate_of_ne_root T hT d₂ u (hd₂.symm ▸ c₂.2)
    rw [hd₁] at h1
    rw [hd₂] at h2
    have hs1 := nodeDepth_parent_add_one T hT c₁.2
    have hs2 := nodeDepth_parent_add_one T hT c₂.2
    rw [hp₁] at hs1
    rw [hp₂] at hs2
    have hdeq : d₁ = d₂ := by omega
    subst hdeq
    exact Subtype.ext (hd₁.symm.trans hd₂)

open Classical in
/-- Explicit subtree term sum for node `t` of `L.tree h`: sum of `nodeTermSum` over all nodes `u`
having `t` as an ancestor in `L.tree h`. -/
noncomputable def subtreeTermSum {V K : Type*} (I : CouplingInstance V K)
    (L : PartialSumLifting I) (h : K) (t : Fin (L.tree h).numNodes) (x : V → ℝ) : ℝ :=
  ∑ u : Fin (L.tree h).numNodes,
    if IsTreeAncestor (L.tree h) u t then nodeTermSum I L h u x else 0

/-- The subtree-sum assignment `s ⟨h, t⟩ := subtreeTermSum I L h t.1 x` satisfies all node equations. -/
theorem subtreeTermSum_satisfies_nodeEq {V K : Type*} (I : CouplingInstance V K)
    (L : PartialSumLifting I) (hL : L.Valid) (x : V → ℝ) :
    NodeEqSatisfied I L x (fun a => subtreeTermSum I L a.1 a.2.1 x) := by
  classical
  intro h t
  have hT : (L.tree h).Valid := hL h
  obtain ⟨hdec, hno_self, huniq⟩ := isTreeAncestor_decompose_ne_root (L.tree h) hT t.2
  dsimp only [subtreeTermSum, childAuxSum]
  have hswap :
      (∑ c : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root },
        if (L.tree h).parent c.1 = t.1 then
          ∑ u : Fin (L.tree h).numNodes,
            (if IsTreeAncestor (L.tree h) u c.1 then nodeTermSum I L h u x else 0)
        else 0) =
      ∑ u : Fin (L.tree h).numNodes,
        ∑ c : { v : Fin (L.tree h).numNodes // v ≠ (L.tree h).root },
          if (L.tree h).parent c.1 = t.1 ∧ IsTreeAncestor (L.tree h) u c.1 then
            nodeTermSum I L h u x
          else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hp : (L.tree h).parent c.1 = t.1
    · simp only [hp, true_and, ↓reduceIte]
    · simp only [hp, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hsplit_t :
      (∑ u : Fin (L.tree h).numNodes,
        if IsTreeAncestor (L.tree h) u t.1 then nodeTermSum I L h u x else 0) =
      nodeTermSum I L h t.1 x +
        ∑ u : Fin (L.tree h).numNodes,
          if u ≠ t.1 ∧ IsTreeAncestor (L.tree h) u t.1 then nodeTermSum I L h u x else 0 := by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun u : Fin (L.tree h).numNodes =>
        if IsTreeAncestor (L.tree h) u t.1 then nodeTermSum I L h u x else 0)
      (Finset.mem_univ t.1)
    have hanc_self : IsTreeAncestor (L.tree h) t.1 t.1 := ⟨0, rfl⟩
    simp only [hanc_self, ↓reduceIte] at h1
    rw [← h1]
    congr 1
    have hflt : Finset.univ.erase t.1 = Finset.univ.filter (fun u : Fin (L.tree h).numNodes => u ≠ t.1) := by
      ext u; simp [Finset.mem_erase]
    rw [hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hne : u ≠ t.1 <;> by_cases ha : IsTreeAncestor (L.tree h) u t.1 <;> simp [hne, ha]
  have hinner : ∀ u : Fin (L.tree h).numNodes,
      (if u ≠ t.1 ∧ IsTreeAncestor (L.tree h) u t.1 then nodeTermSum I L h u x else 0) =
      ∑ c : { v : Fin (L.tree h).numNodes // v ≠ (L.tree h).root },
        if (L.tree h).parent c.1 = t.1 ∧ IsTreeAncestor (L.tree h) u c.1 then
          nodeTermSum I L h u x
        else 0 := by
    intro u
    by_cases hu : u ≠ t.1 ∧ IsTreeAncestor (L.tree h) u t.1
    · rcases (hdec u).mp hu.2 with rfl | ⟨c₀, hp₀, hanc₀⟩
      · exact absurd rfl hu.1
      · rw [Finset.sum_eq_single c₀]
        · simp [hu.1, hu.2, hp₀, hanc₀]
        · intro c _ hc_ne
          have hnot : ¬ ((L.tree h).parent c.1 = t.1 ∧ IsTreeAncestor (L.tree h) u c.1) := by
            rintro ⟨hpc, hancc⟩
            exact hc_ne (huniq u c c₀ hpc hp₀ hancc hanc₀)
          simp only [hnot, ↓reduceIte]
        · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
    · simp only [hu, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      have hnot : ¬ ((L.tree h).parent c.1 = t.1 ∧ IsTreeAncestor (L.tree h) u c.1) := by
        rintro ⟨hpc, hancc⟩
        apply hu
        refine ⟨?_, (hdec u).mpr (Or.inr ⟨c, hpc, hancc⟩)⟩
        rintro rfl
        exact hno_self c hpc hancc
      simp only [hnot, ↓reduceIte]
  rw [hsplit_t]
  congr 1
  rw [hswap]
  exact Finset.sum_congr rfl fun u _ => hinner u

/-- Uniqueness of the auxiliary partial-sum vector satisfying all node equations (`Prop. 9`). -/
theorem nodeEq_unique {V K : Type*} {I : CouplingInstance V K} {L : PartialSumLifting I}
    (hL : L.Valid) {x : V → ℝ} {s₁ s₂ : AuxVar L → ℝ}
    (hs₁ : NodeEqSatisfied I L x s₁) (hs₂ : NodeEqSatisfied I L x s₂) :
    s₁ = s₂ := by
  funext ⟨h, t⟩
  have hT : (L.tree h).Valid := hL h
  let M : ℕ := Finset.univ.sup (nodeDepth (L.tree h) hT)
  have hleM : ∀ u : Fin (L.tree h).numNodes, nodeDepth (L.tree h) hT u ≤ M := fun u =>
    Finset.le_sup (f := nodeDepth (L.tree h) hT) (Finset.mem_univ u)
  suffices hrec : ∀ (k : ℕ) (u : { v : Fin (L.tree h).numNodes // v ≠ (L.tree h).root }),
      M - nodeDepth (L.tree h) hT u.1 ≤ k → s₁ ⟨h, u⟩ = s₂ ⟨h, u⟩ from
    hrec (M - nodeDepth (L.tree h) hT t.1) t le_rfl
  intro k
  induction k with
  | zero =>
    intro u hu
    rw [hs₁ h u, hs₂ h u]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hp : (L.tree h).parent c.1 = u.1
    · exfalso
      have hstep := nodeDepth_parent_add_one (L.tree h) hT c.2
      rw [hp] at hstep
      have hcu := hleM c.1
      have huM := hleM u.1
      omega
    · simp only [hp, ↓reduceIte]
  | succ k ih =>
    intro u hu
    rw [hs₁ h u, hs₂ h u]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hp : (L.tree h).parent c.1 = u.1
    · simp only [hp, ↓reduceIte]
      have hstep := nodeDepth_parent_add_one (L.tree h) hT c.2
      rw [hp] at hstep
      have hcu := hleM c.1
      exact ih c (by omega)
    · simp only [hp, ↓reduceIte]

private theorem fin_sum_succ {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), g i = g 0 + ∑ i : Fin n, g i.succ := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : Fin (n + 1)))]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ => i.succ)
    (fun i _ => Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Fin.succ_injective _ h)
    (fun j hj => ⟨j.pred (Finset.mem_erase.mp hj).1, Finset.mem_univ _, Fin.succ_pred _ _⟩)
    (fun _ _ => rfl)

private theorem list_sum_map_eq_sum_fin {α : Type*} (l : List α) (f : α → ℝ) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have hstep := fin_sum_succ (fun i : Fin (tl.length + 1) => f ((a :: tl).get i))
    rw [List.map_cons, List.sum_cons, ← ih]
    exact hstep

/-- Exact algebraic telescoping identity for any `(x, s)` (no node equations assumed):
`R_h(x, s) + ∑_{t ≠ ρ} (-1) * (s_{h, t} - (h_t(x) + ∑_c s_{h, c})) = h(x)`.
Simultaneously yields the root-evaluation half of `Prop. 9` and exact `Eq. (16)` certificates. -/
theorem rootEval_add_nodeEq_telescoping {V K : Type*} (I : CouplingInstance V K)
    (L : PartialSumLifting I) (h : K) (x : V → ℝ) (s : AuxVar L → ℝ) :
    rootEval I L h x s +
      ∑ t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root },
        (-1 : ℝ) * (s ⟨h, t⟩ - (nodeTermSum I L h t.1 x + childAuxSum I L h t.1 s)) =
    evalConstraint I h x := by
  have hnode_tot : ∑ t : Fin (L.tree h).numNodes, nodeTermSum I L h t x = evalConstraint I h x := by
    dsimp only [nodeTermSum, evalConstraint]
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin (I.terms h).length,
        (∑ t : Fin (L.tree h).numNodes,
          if (L.tree h).assign i = t then ((I.terms h).get i).eval x else 0) =
        ((I.terms h).get i).eval x := fun i => by
      rw [Finset.sum_ite_eq Finset.univ ((L.tree h).assign i)]
      simp
    simp_rw [h1]
    exact list_sum_map_eq_sum_fin (I.terms h) (fun t => t.eval x)
  have hchild_tot :
      ∑ t : Fin (L.tree h).numNodes, childAuxSum I L h t s =
      ∑ c : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root }, s ⟨h, c⟩ := by
    dsimp only [childAuxSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_ite_eq Finset.univ ((L.tree h).parent c.1)]
    simp
  have hsplit : ∀ g : Fin (L.tree h).numNodes → ℝ,
      g (L.tree h).root +
        ∑ t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root }, g t.1 =
      ∑ t : Fin (L.tree h).numNodes, g t := fun g => by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ (L.tree h).root)]
    congr 1
    refine Finset.sum_bij (fun t _ => t.1)
      (fun t _ => Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ heq => Subtype.ext heq)
      (fun u hu => ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hterm :
      (∑ t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root },
        (-1 : ℝ) * (s ⟨h, t⟩ - (nodeTermSum I L h t.1 x + childAuxSum I L h t.1 s))) =
      (∑ t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root },
        (nodeTermSum I L h t.1 x + childAuxSum I L h t.1 s)) -
      (∑ t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root }, s ⟨h, t⟩) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [neg_one_mul, neg_sub]
  rw [hterm, ← add_sub_assoc]
  have hcombine :
      rootEval I L h x s +
        ∑ t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root },
          (nodeTermSum I L h t.1 x + childAuxSum I L h t.1 s) =
      evalConstraint I h x +
        ∑ c : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root }, s ⟨h, c⟩ := by
    change (nodeTermSum I L h (L.tree h).root x + childAuxSum I L h (L.tree h).root s) +
        ∑ t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root },
          (nodeTermSum I L h t.1 x + childAuxSum I L h t.1 s) = _
    rw [hsplit (fun t => nodeTermSum I L h t x + childAuxSum I L h t s),
      Finset.sum_add_distrib, hnode_tot, hchild_tot]
  rw [hcombine, add_sub_cancel_right]

/-- **Main Theorem 4a (`Proposition 9`):** exact feasibility bijection and root-constraint equality. -/
theorem mainTheorem4a_prop9 (V K : Type) (I : CouplingInstance V K)
    (L : PartialSumLifting I) (x : V → ℝ) (_ : I.Valid) (hL : L.Valid) :
    (∃! s : AuxVar L → ℝ, NodeEqSatisfied I L x s) ∧
    (∀ s : AuxVar L → ℝ, NodeEqSatisfied I L x s →
      ∀ h : K, rootEval I L h x s = evalConstraint I h x) := by
  refine ⟨⟨fun a => subtreeTermSum I L a.1 a.2.1 x,
    subtreeTermSum_satisfies_nodeEq I L hL x,
    fun s hs => nodeEq_unique hL hs (subtreeTermSum_satisfies_nodeEq I L hL x)⟩, ?_⟩
  intro s hs h
  have htel := rootEval_add_nodeEq_telescoping I L h x s
  have hzero :
      (∑ t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root },
        (-1 : ℝ) * (s ⟨h, t⟩ - (nodeTermSum I L h t.1 x + childAuxSum I L h t.1 s))) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [hs h t, sub_self, mul_zero]
  rw [hzero, add_zero] at htel
  exact htel

/-! ### 2. Bag-Tied Sparse Lifted SOS Soundness (`Eq. (16)`) & SDP PSD-Block Separation (`4b`) -/

private theorem isBagSOS_nonneg {W : Type*} {C : Finset W} {p : (W → ℝ) → ℝ}
    (hp : IsBagSOS C p) (z : W → ℝ) : 0 ≤ p z := by
  rcases hp with ⟨r, q, _, hq⟩
  rw [hq]
  exact Finset.sum_nonneg fun j _ => sq_nonneg (q j z)

/-- **Main Theorem 4b(i) (`Eq. (16)` soundness):** any valid bag-tied `SparseLiftedSOSCert`
over any valid tree decomposition `td` of `liftedGraph I L` certifies `γ ≤ f x` on `OrigFeasible I g`. -/
theorem mainTheorem4b_sparseSOS_sound (V K : Type) [Fintype V] [Fintype K] {nLoc m : ℕ}
    (I : CouplingInstance V K) (L : PartialSumLifting I)
    (td : TreeDecomposition (liftedGraph I L) (Fin m))
    (f : (V → ℝ) → ℝ) (g : Fin nLoc → (V → ℝ) → ℝ) (γ : ℝ)
    (cert : SparseLiftedSOSCert (m := m) (nLoc := nLoc) I L)
    (hI : I.Valid) (hL : L.Valid) (_ : td.Valid) (hcert : cert.Valid td f g γ)
    (x : V → ℝ) (hx : OrigFeasible I g x) : γ ≤ f x := by
  obtain ⟨⟨s, hs, _⟩, hroot⟩ := mainTheorem4a_prop9 V K I L x hI hL
  obtain ⟨hσ₀, hσg, _, hσR, _, hτ, _, _, _, hpoly⟩ := hcert
  have hid := hpoly x s
  dsimp only at hid
  set z : V ⊕ AuxVar L → ℝ := Sum.elim x s
  have h1 : 0 ≤ ∑ ℓ : Fin m, cert.σ₀ ℓ z :=
    Finset.sum_nonneg fun ℓ _ => isBagSOS_nonneg (hσ₀ ℓ) z
  have h2 : 0 ≤ ∑ j : Fin nLoc, ∑ ℓ : Fin m, cert.σ_g j ℓ z * g j x :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun ℓ _ =>
      mul_nonneg (isBagSOS_nonneg (hσg j ℓ) z) (hx.2.1 j)
  have h3 : 0 ≤ ∑ h : K, ∑ ℓ : Fin m, cert.σ_R h ℓ z * rootEval I L h x s :=
    Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun ℓ _ =>
      mul_nonneg (isBagSOS_nonneg (hσR h ℓ) z) (hroot s hs h ▸ hx.2.2 h)
  have h4 : 0 ≤ ∑ v : V, ∑ ℓ : Fin m, cert.τ v ℓ z * (1 - (x v) ^ 2) :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun ℓ _ =>
      mul_nonneg (isBagSOS_nonneg (hτ v ℓ) z) (hx.1 v)
  have h5 :
      (∑ h : K, ∑ t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root },
        cert.η h t z * (s ⟨h, t⟩ - (nodeTermSum I L h t.1 x + childAuxSum I L h t.1 s))) = 0 :=
    Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun t _ => by
      rw [hs h t, sub_self, mul_zero]
  have hsub : 0 ≤ f x - γ := by
    rw [hid, h5, add_zero]
    exact add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4
  exact sub_nonneg.mp hsub

/-- **Main Theorem 4b(ii) (Strict SDP PSD-block size separation on `G_{k, r}`):**
for all `k ≥ 1`, `r ≥ 0`, and relaxation order `d ≥ 1`, the minimum lifted PSD block row count
`C(2k + 3 + r + d, d)` strictly exceeds the hub lower-bound block count `C(k + 3 + r + d, d)`. -/
theorem mainTheorem4b_sdp_block_sep (k r d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    Nat.choose (k + 3 + r + d) d < Nat.choose (2 * k + 3 + r + d) d := by
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [hd', Nat.succ_eq_add_one]
  have hstep : ∀ n : ℕ, d' ≤ n → Nat.choose n (d' + 1) < Nat.choose (n + 1) (d' + 1) := by
    intro n hn
    have heq : Nat.choose (n + 1) (d' + 1) = Nat.choose n d' + Nat.choose n (d' + 1) :=
      Nat.choose_succ_succ n d'
    have hpos : 0 < Nat.choose n d' := Nat.choose_pos hn
    omega
  have hmono : ∀ a b : ℕ, a ≤ b → Nat.choose a (d' + 1) ≤ Nat.choose b (d' + 1) := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [Nat.succ_eq_add_one]
      have heq : Nat.choose (m + 1) (d' + 1) = Nat.choose m d' + Nat.choose m (d' + 1) :=
        Nat.choose_succ_succ m d'
      omega
  have h1 := hstep (k + 3 + r + (d' + 1)) (by omega)
  have h2 := hmono (k + 3 + r + (d' + 1) + 1) (2 * k + 3 + r + (d' + 1)) (by omega)
  omega

/-! ### 3. Concrete Non-Vacuous Kernel Witnesses (`NV1`–`NV5`) & Assembly of `MainTheorem4Spec` -/

/-- **Witness `NV1`:** `G_{2, 0}` achieves `tw(G_hub) = 4` and `w⋆ = 6 = 4 + 2`. -/
theorem nv1_gkr_2_0 :
    TreewidthEq (hubGraph (gkrInstance 2 0 true)) 4 ∧
    OptimalLiftedWidthEq (gkrInstance 2 0 true) 6 := by
  have h := mainTheorem1_proof.2.1 2 0 (by omega)
  exact ⟨h.2.1, h.2.2⟩

/-- **Witness `NV2`:** `G_{3, 0}` achieves `tw(G_hub) = 5` and `w⋆ = 8 = 5 + 3`. -/
theorem nv2_gkr_3_0 :
    TreewidthEq (hubGraph (gkrInstance 3 0 true)) 5 ∧
    OptimalLiftedWidthEq (gkrInstance 3 0 true) 8 := by
  have h := mainTheorem1_proof.2.1 3 0 (by omega)
  exact ⟨h.2.1, h.2.2⟩

/-- **Witness `NV3`:** Sharp lower-regime families `H_2` `(2, 3)`, `H_3` `(3, 5)`, `H_2^{+1}` `(3, 4)`. -/
theorem nv3_hk_sharp :
    TreewidthEq (hubGraph (hkInstance 2 0)) 2 ∧
    OptimalLiftedWidthEq (hkInstance 2 0) 3 ∧
    TreewidthEq (hubGraph (hkInstance 3 0)) 3 ∧
    OptimalLiftedWidthEq (hkInstance 3 0) 5 ∧
    TreewidthEq (hubGraph (hkInstance 2 1)) 3 ∧
    OptimalLiftedWidthEq (hkInstance 2 1) 4 := by
  have h0 := mainTheorem1_proof.2.2.2 0
  have h1 := mainTheorem1_proof.2.2.2 1
  exact ⟨h0.2.1, h0.2.2.1, h1.2.1, h1.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2⟩

/-- **Witness `NV4`:** Balada Gaggioli's star `K_{1, 11}` (`k = 3`: `tw_hub = 4`, `w⋆ = 5` vs `Alg. 1 ≥ 6`)
and `K_{1, 7}` (`k = 4`: `tw_hub = 5`, `w⋆ = 6` vs `Alg. 1 ≥ 8`). -/
theorem nv4_star_gap :
    TreewidthEq (hubGraph (starInstance 11 3)) 4 ∧
    OptimalLiftedWidthEq (starInstance 11 3) 5 ∧
    (∀ (π : EliminationOrdering (StarVert 11 ⊕ Fin 3))
       (L : PartialSumLifting (starInstance 11 3))
       (π' : EliminationOrdering (StarVert 11 ⊕ AuxVar L)),
      L.Valid → Alg1Execution (starInstance 11 3) π L π' →
      6 ≤ elimWidth (liftedGraph (starInstance 11 3) L) π') ∧
    TreewidthEq (hubGraph (starInstance 7 4)) 5 ∧
    OptimalLiftedWidthEq (starInstance 7 4) 6 ∧
    (∀ (π : EliminationOrdering (StarVert 7 ⊕ Fin 4))
       (L : PartialSumLifting (starInstance 7 4))
       (π' : EliminationOrdering (StarVert 7 ⊕ AuxVar L)),
      L.Valid → Alg1Execution (starInstance 7 4) π L π' →
      8 ≤ elimWidth (liftedGraph (starInstance 7 4) L) π') := by
  have h3a_11 := mainTheorem3_proof.1 3 11 (by omega) (by decide)
  have h3b_11 := (mainTheorem3_proof.2.1 3 11 (by omega) (by omega)).1
  have h3a_7 := mainTheorem3_proof.1 4 7 (by omega) (by decide)
  have h3b_7 := (mainTheorem3_proof.2.1 4 7 (by omega) (by omega)).1
  refine ⟨h3a_11.2.1, h3a_11.2.2, ?_, h3a_7.2.1, h3a_7.2.2, ?_⟩
  · intro π L π' hL halg
    have h := h3b_11 π L π' hL halg
    simpa using h
  · intro π L π' hL halg
    have h := h3b_7 π L π' hL halg
    simpa using h

/-- **Witness `NV5`:** Concrete `G_{2, 0}` optimal width-6 lifted tree decomposition (`≤ 7` vertices/bag),
explicit bag-tied `Eq. (16)` sparse lifted SOS certificate certifying `1 ≤ f x` on `OrigFeasible`,
and exact degree-2 SDP PSD-block separation `21 = C(7, 2) < C(9, 2) = 36`. -/
theorem nv5_gkr_2_0_sos_witness :
    ∃ (L : PartialSumLifting (gkrInstance 2 0 true)) (m : ℕ) (_ : 0 < m)
      (td : TreeDecomposition (liftedGraph (gkrInstance 2 0 true) L) (Fin m))
      (cert : SparseLiftedSOSCert (m := m) (nLoc := 0) (gkrInstance 2 0 true) L),
      L.Valid ∧ td.Valid ∧ (∀ t : Fin m, (td.bag t).card ≤ 7) ∧
      let f : (GkrVert 2 0 → ℝ) → ℝ := fun x =>
        evalConstraint (gkrInstance 2 0 true) 0 x +
        evalConstraint (gkrInstance 2 0 true) 1 x +
        (x (gkrQ 0)) ^ 2 + 1
      cert.Valid td f (fun j : Fin 0 => nomatch j) 1 ∧
      (∀ x, OrigFeasible (gkrInstance 2 0 true) (fun j : Fin 0 => nomatch j) x → 1 ≤ f x) ∧
      Nat.choose (2 * 2 + 3 + 0 + 2) 2 = 36 ∧
      Nat.choose (2 + 3 + 0 + 2) 2 = 21 ∧
      21 < 36 := by
  classical
  let I := gkrInstance 2 0 true
  have hI : I.Valid := gkrInstance_valid 2 0 true
  obtain ⟨L, hL, m, hm, td, htd, hcard⟩ := hasTreewidthLe_lifted_gkr 2 0 (by omega)
  obtain ⟨ℓq, hℓq⟩ := htd.2.1 (Sum.inl (gkrQ 0))
  have hbag_clique : ∀ (h : Fin 2) (t : Fin (L.tree h).numNodes),
      ∃ ℓ : Fin m, ∀ z : GkrVert 2 0 ⊕ AuxVar L, inNodeClique I L h t z → z ∈ td.bag ℓ := by
    intro h t
    let C : Finset (GkrVert 2 0 ⊕ AuxVar L) := Finset.univ.filter (inNodeClique I L h t)
    obtain ⟨ℓ, hℓ⟩ := TreeDecomposition.exists_bag_of_clique htd (C := C) fun u hu v hv hne =>
      liftedGraph_adj_of_inNodeClique hne
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    exact ⟨ℓ, fun z hz => hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)⟩
  let bagOf : (h : Fin 2) → Fin (L.tree h).numNodes → Fin m := fun h t => (hbag_clique h t).choose
  have hbagOf : ∀ (h : Fin 2) (t : Fin (L.tree h).numNodes) (z : GkrVert 2 0 ⊕ AuxVar L),
      inNodeClique I L h t z → z ∈ td.bag (bagOf h t) := fun h t => (hbag_clique h t).choose_spec
  let cert : SparseLiftedSOSCert (m := m) (nLoc := 0) I L := {
    σ₀ := fun ℓ z => if ℓ = ℓq then (z (Sum.inl (gkrQ 0))) ^ 2 else 0
    σ_g := fun j => nomatch j
    σ_R := fun h ℓ _ => if ℓ = bagOf h (L.tree h).root then 1 else 0
    τ := fun _ _ _ => 0
    η_bag := fun h t => bagOf h t.1
    η := fun _ _ _ => -1
  }
  let f : (GkrVert 2 0 → ℝ) → ℝ := fun x =>
    evalConstraint I 0 x + evalConstraint I 1 x + (x (gkrQ 0)) ^ 2 + 1
  have hcert : cert.Valid td f (fun j : Fin 0 => nomatch j) 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ℓ
      by_cases hℓ : ℓ = ℓq
      · subst hℓ
        exact ⟨1, fun _ z => z (Sum.inl (gkrQ 0)),
          fun _ z₁ z₂ hz => hz _ hℓq,
          fun z => by simp [cert]⟩
      · exact ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun z => by simp [cert, hℓ]⟩
    · intro j; exact nomatch j
    · intro j; exact nomatch j
    · intro h ℓ
      by_cases hℓ : ℓ = bagOf h (L.tree h).root
      · exact ⟨1, fun _ _ => 1, fun _ _ _ _ => rfl, fun z => by simp [cert, hℓ]⟩
      · exact ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun z => by simp [cert, hℓ]⟩
    · intro h ℓ
      by_cases hℓ : ℓ = bagOf h (L.tree h).root
      · exact Or.inl (hℓ ▸ hbagOf h (L.tree h).root)
      · exact Or.inr (fun _ => by simp [cert, hℓ])
    · intro _ _
      exact ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun _ => by simp [cert]⟩
    · intro _ _
      exact Or.inr (fun _ => rfl)
    · intro h t
      exact hbagOf h t.1
    · intro _ _ _ _ _
      rfl
    · intro x s
      dsimp only [f, cert]
      have hsum0 :
          (∑ ℓ : Fin m, if ℓ = ℓq then (Sum.elim x s (Sum.inl (gkrQ 0))) ^ 2 else 0) =
          (x (gkrQ 0)) ^ 2 := by
        rw [Finset.sum_ite_eq' Finset.univ ℓq]
        simp
      have hsumR :
          (∑ h : Fin 2, ∑ ℓ : Fin m,
            (if ℓ = bagOf h (L.tree h).root then (1 : ℝ) else 0) * rootEval I L h x s) =
          ∑ h : Fin 2, rootEval I L h x s := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Finset.sum_mul, Finset.sum_ite_eq' Finset.univ (bagOf h (L.tree h).root)]
        simp
      have htel_sum :
          (∑ h : Fin 2, rootEval I L h x s) +
            (∑ h : Fin 2, ∑ t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root },
              (-1 : ℝ) * (s ⟨h, t⟩ - (nodeTermSum I L h t.1 x + childAuxSum I L h t.1 s))) =
          evalConstraint I 0 x + evalConstraint I 1 x := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ h : Fin 2,
            rootEval I L h x s +
              (∑ t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root },
                (-1 : ℝ) * (s ⟨h, t⟩ - (nodeTermSum I L h t.1 x + childAuxSum I L h t.1 s))) =
            evalConstraint I h x := fun h => rootEval_add_nodeEq_telescoping I L h x s
        simp_rw [hpt]
        rw [fin_sum_succ, fin_sum_succ]
        simp
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, Finset.sum_const_zero,
        add_zero]
      rw [add_sub_cancel_right, hsum0, hsumR, add_assoc ((x (gkrQ 0)) ^ 2), htel_sum, add_comm]
  refine ⟨L, m, hm, td, cert, hL, htd, hcard, hcert, ?_, by decide, by decide, by decide⟩
  intro x hx
  exact mainTheorem4b_sparseSOS_sound (GkrVert 2 0) (Fin 2) I L td f (fun j : Fin 0 => nomatch j) 1
    cert hI hL htd hcert x hx

/-- Complete machine-checked proof of **`MainTheorem4Spec`** (`Prop. 9`, bag-tied `Eq. (16)` sparse
lifted SOS soundness, strict SDP PSD-block separation, and concrete witnesses `NV1`–`NV5`). -/
theorem mainTheorem4_proof : MainTheorem4Spec :=
  ⟨mainTheorem4a_prop9, mainTheorem4b_sparseSOS_sound, mainTheorem4b_sdp_block_sep,
   nv1_gkr_2_0, nv2_gkr_3_0, nv3_hk_sharp, nv4_star_gap, nv5_gkr_2_0_sos_witness⟩

end

end LiftedTreewidth
