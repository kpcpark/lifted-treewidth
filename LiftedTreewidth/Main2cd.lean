module

public import LiftedTreewidth.GCL
public import LiftedTreewidth.Attainment
/-!
# Module 3C: Main Theorems 2c–2d & `MainTheorem2Spec` (`LiftedTreewidth/Main2cd.lean`)

Builds on `LiftedTreewidth.GCL` and `LiftedTreewidth.Attainment` to prove:
1. **Main Theorem 2c (`mainTheorem2c_ge2`, `mainTheorem2c_one`):** complete attainment
   phase-transition dichotomy (`w ≥ k + 2` for `k ≥ 2`, `w ≥ 1` for `k = 1`);
2. **Main Theorem 2d (`mainTheorem2d_barrier`):** exact `TreewidthEq localBarrierGraph 8`,
   `critHubStepInstance.Valid`, explicit `π` with `elimWidth = 4`, universal `Alg1Execution`
   lower bound `≥ 8`, and `GCLExecution` upper bound `= 8`;
3. **`mainTheorem2_proof : MainTheorem2Spec`.**
-/

namespace LiftedTreewidth

@[expose] public section

open Finset SimpleGraph

/-! ### 1. Vertex-Equivalence Transport for `CouplingInstance` -/

/-- Transport a polynomial monomial term along a vertex equivalence `e : V ≃ W`. -/
def mapPolyTerm {V W : Type*} (e : V ≃ W) (t : PolyTerm V) : PolyTerm W where
  coeff := t.coeff
  supp := t.supp.map e.toEmbedding
  exp := fun w => t.exp (e.symm w)

/-- Transport a coupling instance along a vertex equivalence `e : V ≃ W`. -/
def mapCouplingInstance {V W K : Type*} (e : V ≃ W) (I : CouplingInstance V K) :
    CouplingInstance W K where
  coreGraph := I.coreGraph.comap e.symm
  terms := fun h => (I.terms h).map (mapPolyTerm e)

theorem mapPolyTerm_valid {V W : Type*} (e : V ≃ W) {t : PolyTerm V} (ht : t.Valid) :
    (mapPolyTerm e t).Valid := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
    simpa [mapPolyTerm] using ht.1 v hv
  · apply ht.2
    intro hv
    apply hw
    exact Finset.mem_map.mpr ⟨e.symm w, hv, e.apply_symm_apply w⟩

theorem mapCouplingInstance_valid {V W K : Type*} (e : V ≃ W) {I : CouplingInstance V K}
    (hI : I.Valid) : (mapCouplingInstance e I).Valid := by
  refine ⟨fun h => ?_, fun h t ht => ?_, fun h t ht u hu v hv huv => ?_⟩
  · simp [mapCouplingInstance, hI.1 h]
  · rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    exact mapPolyTerm_valid e (hI.2.1 h t₀ ht₀)
  · rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    rcases Finset.mem_map.mp hu with ⟨u₀, hu₀, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨v₀, hv₀, rfl⟩
    have hne : u₀ ≠ v₀ := fun hEq => huv (congrArg e hEq)
    simpa [mapCouplingInstance] using hI.2.2 h t₀ ht₀ u₀ hu₀ v₀ hv₀ hne

/-- `hubGraph` is invariant up to graph isomorphism under vertex-equivalence transport. -/
def hubGraphMapIso {V W K : Type*} (e : V ≃ W) (I : CouplingInstance V K) :
    hubGraph I ≃g hubGraph (mapCouplingInstance e I) where
  toEquiv := Equiv.sumCongr e (Equiv.refl K)
  map_rel_iff' := by
    intro x y
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        simp [hubGraph, mapCouplingInstance]
      | inr h =>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
          hubGraph, varInConstraint, mapCouplingInstance, List.mem_map]
        constructor
        · rintro ⟨t', ⟨t, ht, rfl⟩, hv⟩
          rcases Finset.mem_map.mp hv with ⟨u', hu', hEq⟩
          exact ⟨t, ht, e.injective hEq ▸ hu'⟩
        · rintro ⟨t, ht, hu⟩
          exact ⟨mapPolyTerm e t, ⟨t, ht, rfl⟩, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩
    | inr h =>
      cases y with
      | inl v =>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
          hubGraph, varInConstraint, mapCouplingInstance, List.mem_map]
        constructor
        · rintro ⟨t', ⟨t, ht, rfl⟩, hv⟩
          rcases Finset.mem_map.mp hv with ⟨v', hv', hEq⟩
          exact ⟨t, ht, e.injective hEq ▸ hv'⟩
        · rintro ⟨t, ht, hv⟩
          exact ⟨mapPolyTerm e t, ⟨t, ht, rfl⟩, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
      | inr h' =>
        simp [hubGraph]

/-- Generic lifting transport across vertex-equivalent coupling instances with aligned term lists. -/
theorem exists_liftedGraph_iso_of_equiv {V W K : Type*}
    (e : V ≃ W) (I₁ : CouplingInstance V K) (I₂ : CouplingInstance W K)
    (hcore : ∀ u v : V, I₂.coreGraph.Adj (e u) (e v) ↔ I₁.coreGraph.Adj u v)
    (hlen : ∀ h : K, (I₂.terms h).length = (I₁.terms h).length)
    (hsupp : ∀ (h : K) (i : Fin (I₁.terms h).length) (v : V),
      e v ∈ ((I₂.terms h).get (i.cast (hlen h).symm)).supp ↔ v ∈ ((I₁.terms h).get i).supp)
    (L₁ : PartialSumLifting I₁) (hL₁ : L₁.Valid) :
    ∃ L₂ : PartialSumLifting I₂, L₂.Valid ∧ Nonempty (liftedGraph I₁ L₁ ≃g liftedGraph I₂ L₂) := by
  let L₂ : PartialSumLifting I₂ :=
    ⟨fun h =>
      { numNodes := (L₁.tree h).numNodes
        root := (L₁.tree h).root
        parent := (L₁.tree h).parent
        assign := fun i => (L₁.tree h).assign (i.cast (hlen h)) }⟩
  have hL₂ : L₂.Valid := by
    intro h
    refine ⟨(hL₁ h).1, (hL₁ h).2.1, (hL₁ h).2.2.1, fun t hleaf => ?_⟩
    rcases (hL₁ h).2.2.2 t hleaf with ⟨i, hi⟩
    refine ⟨i.cast (hlen h).symm, ?_⟩
    simpa [L₂] using hi
  let eAux : AuxVar L₁ ≃ AuxVar L₂ := Equiv.refl _
  let eTot : V ⊕ AuxVar L₁ ≃ W ⊕ AuxVar L₂ := Equiv.sumCongr e eAux
  have hcl : ∀ (h : K) (t : Fin (L₁.tree h).numNodes) (x : V ⊕ AuxVar L₁),
      inNodeClique I₂ L₂ h t (eTot x) ↔ inNodeClique I₁ L₁ h t x := by
    intro h t x
    cases x with
    | inl v =>
      simp only [eTot, Equiv.sumCongr_apply, Sum.map_inl, inNodeClique]
      constructor
      · rintro ⟨i₂, hi₂, hv₂⟩
        refine ⟨i₂.cast (hlen h), hi₂, ?_⟩
        have hcast : (i₂.cast (hlen h)).cast (hlen h).symm = i₂ := Fin.ext rfl
        exact (hsupp h (i₂.cast (hlen h)) v).mp (hcast.symm ▸ hv₂)
      · rintro ⟨i₁, hi₁, hv₁⟩
        refine ⟨i₁.cast (hlen h).symm, ?_, (hsupp h i₁ v).mpr hv₁⟩
        have hcast : (i₁.cast (hlen h).symm).cast (hlen h) = i₁ := Fin.ext rfl
        simpa [L₂, hcast] using hi₁
    | inr a =>
      rcases a with ⟨h', ⟨t', ht'⟩⟩
      exact Iff.rfl
  refine ⟨L₂, hL₂, ⟨{ toEquiv := eTot, map_rel_iff' := ?_ }⟩⟩
  intro x y
  simp only [liftedGraph]
  have hne : eTot x ≠ eTot y ↔ x ≠ y := not_congr eTot.injective.eq_iff
  refine and_congr hne (or_congr ?_ ?_)
  · cases x <;> cases y <;> simp [eTot, hcore]
  · constructor
    · rintro ⟨h, t, hx, hy⟩
      exact ⟨h, t, (hcl h t x).mp hx, (hcl h t y).mp hy⟩
    · rintro ⟨h, t, hx, hy⟩
      exact ⟨h, t, (hcl h t x).mpr hx, (hcl h t y).mpr hy⟩

theorem optimalLiftedWidthEq_mapCouplingInstance {V W K : Type*}
    (e : V ≃ W) {I : CouplingInstance V K} {w : ℕ}
    (hopt : OptimalLiftedWidthEq I w) :
    OptimalLiftedWidthEq (mapCouplingInstance e I) w := by
  have hfwd : ∀ (L₁ : PartialSumLifting I), L₁.Valid →
      ∃ L₂ : PartialSumLifting (mapCouplingInstance e I),
        L₂.Valid ∧ Nonempty (liftedGraph I L₁ ≃g liftedGraph (mapCouplingInstance e I) L₂) := by
    refine exists_liftedGraph_iso_of_equiv e I (mapCouplingInstance e I)
      (fun u v => by simp [mapCouplingInstance])
      (fun h => List.length_map _) ?_
    intro h i v
    simp only [mapCouplingInstance, List.get_eq_getElem, List.getElem_map,
      mapPolyTerm, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨u, hu, hEq⟩ => e.injective hEq ▸ hu, fun hv => ⟨v, hv, rfl⟩⟩
  have hbwd : ∀ (L₂ : PartialSumLifting (mapCouplingInstance e I)), L₂.Valid →
      ∃ L₁ : PartialSumLifting I,
        L₁.Valid ∧ Nonempty (liftedGraph (mapCouplingInstance e I) L₂ ≃g liftedGraph I L₁) := by
    refine exists_liftedGraph_iso_of_equiv e.symm (mapCouplingInstance e I) I
      (fun u v => Iff.rfl)
      (fun h => (List.length_map _).symm) ?_
    intro h i v
    rcases i with ⟨idx, hidx⟩
    have hidx' : idx < (I.terms h).length := by simpa [mapCouplingInstance] using hidx
    change e.symm v ∈ ((I.terms h)[idx]'hidx').supp ↔
      v ∈ (((I.terms h).map (mapPolyTerm e))[idx]'(by simpa using hidx')).supp
    simp only [List.getElem_map, mapPolyTerm, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hv => ⟨e.symm v, hv, e.apply_symm_apply v⟩,
      fun ⟨u, hu, hEq⟩ => by rw [← hEq, e.symm_apply_apply]; exact hu⟩
  refine ⟨?_, ?_⟩
  · rcases hopt.1 with ⟨L₁, hL₁, htw₁⟩
    rcases hfwd L₁ hL₁ with ⟨L₂, hL₂, ⟨iso⟩⟩
    exact ⟨L₂, hL₂, hasTreewidthLe_of_iso iso htw₁⟩
  · intro w' hw' L₂ hL₂ htw₂
    rcases hbwd L₂ hL₂ with ⟨L₁, hL₁, ⟨iso⟩⟩
    exact hopt.2 w' hw' L₁ hL₁ (hasTreewidthLe_of_iso iso htw₂)

/-! ### 2. Main Theorem 2c: Complete Attainment Phase-Transition Dichotomy -/

/-- **Main Theorem 2c (`k ≥ 2`):** for every `k ≥ 2` and `w : ℕ`, the upper end `w + k`
of Balada Gaggioli's window is attained by some valid instance on `Fin n` iff `k + 2 ≤ w`. -/
theorem mainTheorem2c_ge2 (k w : ℕ) (hk : 2 ≤ k) :
    ((∃ (n : ℕ) (I : CouplingInstance (Fin n) (Fin k)),
      I.Valid ∧ TreewidthEq (hubGraph I) w ∧ OptimalLiftedWidthEq I (w + k)) ↔ k + 2 ≤ w) := by
  constructor
  · rintro ⟨n, I, hI, htw_eq, hopt⟩
    by_contra hlt
    have hlt' : w < k + 2 := by omega
    by_cases hwk : w < k
    · rcases mainTheorem2a_treewidth I w hI htw_eq.1 with ⟨L, hL, htwL⟩
      have hmin : min (w + Fintype.card (Fin k)) (2 * w) < w + k := by
        simp only [Fintype.card_fin]; omega
      exact hopt.2 _ hmin L hL htwL
    · obtain ⟨π, hπ⟩ := exists_elimWidth_le_of_hasTreewidthLe htw_eq.1
      rcases mainTheorem2b_gcl I w π hI hπ with ⟨L, π', hL, _, _, _, _, _, hreg⟩
      have hKcard : Fintype.card (Fin k) = (k - 2) + 2 := by simp only [Fintype.card_fin]; omega
      rcases hreg (k - 2) hKcard with ⟨hlow, hhigh⟩
      by_cases hweq : w = k
      · have hle : elimWidth (liftedGraph I L) π' ≤ 2 * (k - 2) + 3 := hlow (by omega)
        exact hopt.2 (2 * (k - 2) + 3) (by omega) L hL
          (hasTreewidthLe_of_elimWidth_le (liftedGraph I L) π' hle)
      · have hle : elimWidth (liftedGraph I L) π' ≤ 2 * (k - 2) + 4 := hhigh (by omega)
        exact hopt.2 (2 * (k - 2) + 4) (by omega) L hL
          (hasTreewidthLe_of_elimWidth_le (liftedGraph I L) π' hle)
  · intro hw
    let r := w - (k + 2)
    have hr1 : k + 2 + r = w := by omega
    have hr2 : 2 * k + 2 + r = w + k := by omega
    let e : GkrVert k r ≃ Fin (Fintype.card (GkrVert k r)) := Fintype.equivFin (GkrVert k r)
    refine ⟨Fintype.card (GkrVert k r), mapCouplingInstance e (gkrInstance k r true),
      mapCouplingInstance_valid e (gkrInstance_valid k r true), ?_, ?_⟩
    · rw [← treewidthEq_iff_of_iso (hubGraphMapIso e (gkrInstance k r true)), ← hr1]
      exact treewidthEq_hubGraph_gkr k r (by omega)
    · rw [← hr2]
      exact optimalLiftedWidthEq_mapCouplingInstance e (optimalLiftedWidthEq_gkr k r (by omega))

/-- Concrete `k = 1, w = 1` witness on `Fin 3`: 3 isolated variables + 1 linear sum (`tw_hub = 1, w⋆ = 2`). -/
noncomputable def k1W1Instance : CouplingInstance (Fin 3) (Fin 1) where
  coreGraph := ⊥
  terms := fun _ => [linearTerm 0, linearTerm 1, linearTerm 2]

theorem k1W1Instance_valid : k1W1Instance.Valid := by
  refine couplingInstance_valid_of_linear _ (fun _ => List.cons_ne_nil _ _) ?_
  intro _ t ht
  simp only [k1W1Instance, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨0, 1, rfl⟩
  · exact ⟨1, 1, rfl⟩
  · exact ⟨2, 1, rfl⟩

theorem treewidthEq_hubGraph_k1W1 : TreewidthEq (hubGraph k1W1Instance) 1 := by
  have hvar : ∀ (v : Fin 3), varInConstraint k1W1Instance 0 v := fun v => by
    fin_cases v
    · exact ⟨linearTerm 0, by simp [k1W1Instance], by simp [linearTerm]⟩
    · exact ⟨linearTerm 1, by simp [k1W1Instance], by simp [linearTerm]⟩
    · exact ⟨linearTerm 2, by simp [k1W1Instance], by simp [linearTerm]⟩
  refine ⟨?_, ?_⟩
  · let bag : Fin 3 → Finset (Fin 3 ⊕ Fin 1) := fun i => {Sum.inr 0, Sum.inl i}
    refine hasTreewidthLe_of_pathTD (by omega : 0 < 3) bag ?_ ?_ ?_ ?_
    · intro x
      rcases x with v | h
      · exact ⟨v, by simp [bag]⟩
      · fin_cases h; exact ⟨0, by simp [bag]⟩
    · intro x y hxy
      rcases x with u | h <;> rcases y with v | h'
      · exact False.elim hxy
      · fin_cases h'; exact ⟨u, by simp [bag], by simp [bag]⟩
      · fin_cases h; exact ⟨v, by simp [bag], by simp [bag]⟩
      · exact False.elim hxy
    · intro x i j k hij hjk hi hk
      rcases x with v | h
      · simp only [bag, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inl.injEq,
          false_or] at hi hk ⊢
        have h1 : i = v := hi.symm
        have h2 : k = v := hk.symm
        subst h1; exact le_antisymm (h2 ▸ hjk) hij |>.symm
      · fin_cases h; simp [bag]
    · intro i
      exact (Finset.card_insert_le _ _).trans (by simp)
  · intro w' hw' htw
    have hcl : ({Sum.inr 0, Sum.inl 0} : Finset (Fin 3 ⊕ Fin 1)).card ≤ w' + 1 :=
      clique_card_le_of_hasTreewidthLe (fun u hu v hv huv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact hvar 0
        · exact hvar 0
        · exact absurd rfl huv) htw
    have h2 : ({Sum.inr 0, Sum.inl 0} : Finset (Fin 3 ⊕ Fin 1)).card = 2 :=
      Finset.card_pair (by simp)
    omega

theorem optimalLiftedWidthEq_k1W1 : OptimalLiftedWidthEq k1W1Instance 2 := by
  refine ⟨?_, ?_⟩
  · rcases mainTheorem2a_treewidth k1W1Instance 1 k1W1Instance_valid treewidthEq_hubGraph_k1W1.1 with
      ⟨L, hL, htwL⟩
    exact ⟨L, hL, by simpa using htwL⟩
  · intro w' hw' L hL htw
    have hvar : ∀ (v : Fin 3), varInConstraint k1W1Instance 0 v := fun v => by
      fin_cases v
      · exact ⟨linearTerm 0, by simp [k1W1Instance], by simp [linearTerm]⟩
      · exact ⟨linearTerm 1, by simp [k1W1Instance], by simp [linearTerm]⟩
      · exact ⟨linearTerm 2, by simp [k1W1Instance], by simp [linearTerm]⟩
    have htri : ∀ h : Fin 1, (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 ∧
        varInConstraint k1W1Instance h 0 ∧ varInConstraint k1W1Instance h 1 ∧
        varInConstraint k1W1Instance h 2 := fun h => by
      fin_cases h; exact ⟨by decide, by decide, by decide, hvar 0, hvar 1, hvar 2⟩
    have htwD := hasTreewidthLe_triangleOverlay_of_liftedGraph k1W1Instance
      (fun _ => 0) (fun _ => 1) (fun _ => 2) htri L hL htw
    have hcard := clique_card_le_of_hasTreewidthLe
      (G := triangleOverlayGraph k1W1Instance (fun _ => 0) (fun _ => 1) (fun _ => 2))
      (C := (Finset.univ : Finset (Fin 3)))
      (fun u _ v _ huv => ⟨huv, Or.inr ⟨0, by fin_cases u <;> simp, by fin_cases v <;> simp⟩⟩) htwD
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega

/-- Concrete `k = 1, w = 2` witness on `Fin 4`: `K_{1,3}` core + 1 sum (`hub = K_{2,3}, G_Δ = K_4`). -/
noncomputable def k1W2Instance : CouplingInstance (Fin 4) (Fin 1) where
  coreGraph := SimpleGraph.fromRel (fun u v : Fin 4 => u = 3 ∧ v ≠ 3)
  terms := fun _ => [linearTerm 0, linearTerm 1, linearTerm 2]

theorem k1W2Instance_valid : k1W2Instance.Valid := by
  refine couplingInstance_valid_of_linear _ (fun _ => List.cons_ne_nil _ _) ?_
  intro _ t ht
  simp only [k1W2Instance, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨0, 1, rfl⟩
  · exact ⟨1, 1, rfl⟩
  · exact ⟨2, 1, rfl⟩

theorem treewidthEq_hubGraph_k1W2 : TreewidthEq (hubGraph k1W2Instance) 2 := by
  have hvar : ∀ (v : Fin 4), varInConstraint k1W2Instance 0 v ↔ v.val < 3 := fun v => by
    simp only [varInConstraint, k1W2Instance, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, linearTerm, Finset.mem_singleton]
    fin_cases v <;> decide
  have hcore_adj : ∀ u v : Fin 4, k1W2Instance.coreGraph.Adj u v ↔ u ≠ v ∧ (u = 3 ∨ v = 3) := by
    intro u v
    dsimp only [k1W2Instance]
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact ⟨hne, Or.inl rfl⟩
      · exact ⟨hne, Or.inr rfl⟩
    · rintro ⟨hne, rfl | rfl⟩
      · exact ⟨hne, Or.inl ⟨rfl, hne.symm⟩⟩
      · exact ⟨hne, Or.inr ⟨rfl, hne⟩⟩
  refine ⟨?_, ?_⟩
  · let bag : Fin 3 → Finset (Fin 4 ⊕ Fin 1) :=
      fun i => {Sum.inl 3, Sum.inr 0, Sum.inl ⟨i.val, by omega⟩}
    refine hasTreewidthLe_of_pathTD (by omega : 0 < 3) bag ?_ ?_ ?_ ?_
    · intro x
      rcases x with v | h
      · fin_cases v
        · exact ⟨0, by simp [bag]⟩
        · exact ⟨1, by simp [bag]⟩
        · exact ⟨2, by simp [bag]⟩
        · exact ⟨0, by simp [bag]⟩
      · fin_cases h; exact ⟨0, by simp [bag]⟩
    · intro x y hxy
      rcases x with u | h <;> rcases y with v | h'
      · rcases (hcore_adj u v).mp hxy with ⟨hne, rfl | rfl⟩
        · have hv : v.val < 3 := by have := v.isLt; have hne' : v.val ≠ 3 := fun h => hne (Fin.ext h.symm); omega
          exact ⟨⟨v.val, hv⟩, by simp [bag], by simp [bag]⟩
        · have hu : u.val < 3 := by have := u.isLt; have hne' : u.val ≠ 3 := fun h => hne (Fin.ext h); omega
          exact ⟨⟨u.val, hu⟩, by simp [bag], by simp [bag]⟩
      · fin_cases h'
        have hu : u.val < 3 := (hvar u).mp hxy
        exact ⟨⟨u.val, hu⟩, by simp [bag], by simp [bag]⟩
      · fin_cases h
        have hv : v.val < 3 := (hvar v).mp hxy
        exact ⟨⟨v.val, hv⟩, by simp [bag], by simp [bag]⟩
      · exact False.elim hxy
    · intro x i j k hij hjk hi hk
      rcases x with v | h
      · by_cases hv3 : v = 3
        · subst hv3; simp [bag]
        · simp only [bag, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
            hv3, false_or] at hi hk ⊢
          have h1 : v.val = i.val := by simpa using congrArg Fin.val hi
          have h2 : v.val = k.val := by simpa using congrArg Fin.val hk
          have hij' : i.val ≤ j.val := hij
          have hjk' : j.val ≤ k.val := hjk
          exact Fin.ext (by simp only; omega)
      · fin_cases h; simp [bag]
    · intro i
      dsimp only [bag]
      have h1 := Finset.card_insert_le (Sum.inl (3 : Fin 4) : Fin 4 ⊕ Fin 1)
        ({Sum.inr 0, Sum.inl ⟨i.val, by omega⟩} : Finset (Fin 4 ⊕ Fin 1))
      have h2 := Finset.card_insert_le (Sum.inr (0 : Fin 1) : Fin 4 ⊕ Fin 1)
        ({Sum.inl ⟨i.val, by omega⟩} : Finset (Fin 4 ⊕ Fin 1))
      simp only [Finset.card_singleton] at h2
      omega
  · intro w' hw'
    let br : Fin 3 → Set (Fin 4 ⊕ Fin 1) := fun i => match i.val with
      | 0 => {Sum.inl 3}
      | 1 => {Sum.inl 1}
      | _ => {Sum.inl 0, Sum.inr 0}
    have hmin : IsMinor (⊤ : SimpleGraph (Fin 3)) (hubGraph k1W2Instance) := by
      refine ⟨⟨br⟩, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i
        · exact ⟨Sum.inl 3, rfl⟩
        · exact ⟨Sum.inl 1, rfl⟩
        · exact ⟨Sum.inl 0, Or.inl rfl⟩
      · intro i j hij
        rw [Set.disjoint_left]
        intro x hx hy
        fin_cases i <;> fin_cases j <;> simp [br] at hij hx hy
        · exact absurd (hx.symm.trans hy) (by decide)
        · rcases hy with rfl | rfl <;> exact absurd hx (by decide)
        · exact absurd (hx.symm.trans hy) (by decide)
        · rcases hy with rfl | rfl <;> exact absurd hx (by decide)
        · rcases hx with rfl | rfl <;> exact absurd hy (by decide)
        · rcases hx with rfl | rfl <;> exact absurd hy (by decide)
      · intro i; fin_cases i
        · have : Nonempty (br 0) := ⟨⟨Sum.inl 3, rfl⟩⟩
          exact Connected.mk fun a b => by
            have : a = b := Subtype.ext (a.2.trans b.2.symm); rw [this]
        · have : Nonempty (br 1) := ⟨⟨Sum.inl 1, rfl⟩⟩
          exact Connected.mk fun a b => by
            have : a = b := Subtype.ext (a.2.trans b.2.symm); rw [this]
        · have h0 : Sum.inl (0 : Fin 4) ∈ br 2 := Or.inl rfl
          have h1 : Sum.inr (0 : Fin 1) ∈ br 2 := Or.inr rfl
          have : Nonempty (br 2) := ⟨⟨Sum.inl 0, h0⟩⟩
          have hadj : ((hubGraph k1W2Instance).induce (br 2)).Adj
              ⟨Sum.inl 0, h0⟩ ⟨Sum.inr 0, h1⟩ := (hvar 0).mpr (by decide)
          refine Connected.mk fun a b => ?_
          rcases a with ⟨xa, ha⟩; rcases b with ⟨xb, hb⟩
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact Reachable.refl _
          · exact hadj.reachable
          · exact hadj.symm.reachable
          · exact Reachable.refl _
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact ⟨Sum.inl 3, rfl, Sum.inl 1, rfl, (hcore_adj 3 1).mpr ⟨by decide, Or.inl rfl⟩⟩
        · exact ⟨Sum.inl 3, rfl, Sum.inl 0, Or.inl rfl, (hcore_adj 3 0).mpr ⟨by decide, Or.inl rfl⟩⟩
        · exact ⟨Sum.inl 1, rfl, Sum.inl 3, rfl, (hcore_adj 1 3).mpr ⟨by decide, Or.inr rfl⟩⟩
        · exact absurd rfl hij
        · exact ⟨Sum.inl 1, rfl, Sum.inr 0, Or.inr rfl, (hvar 1).mpr (by decide)⟩
        · exact ⟨Sum.inl 0, Or.inl rfl, Sum.inl 3, rfl, (hcore_adj 0 3).mpr ⟨by decide, Or.inr rfl⟩⟩
        · exact ⟨Sum.inr 0, Or.inr rfl, Sum.inl 1, rfl, (hvar 1).mpr (by decide)⟩
        · exact absurd rfl hij
    exact not_hasTreewidthLe_of_complete_minor hmin (by omega)

theorem optimalLiftedWidthEq_k1W2 : OptimalLiftedWidthEq k1W2Instance 3 := by
  refine ⟨?_, ?_⟩
  · rcases mainTheorem2a_treewidth k1W2Instance 2 k1W2Instance_valid treewidthEq_hubGraph_k1W2.1 with
      ⟨L, hL, htwL⟩
    exact ⟨L, hL, by simpa using htwL⟩
  · intro w' hw' L hL htw
    have hvar : ∀ (v : Fin 4), v.val < 3 → varInConstraint k1W2Instance 0 v := fun v hv => by
      fin_cases v
      · exact ⟨linearTerm 0, by simp [k1W2Instance], by simp [linearTerm]⟩
      · exact ⟨linearTerm 1, by simp [k1W2Instance], by simp [linearTerm]⟩
      · exact ⟨linearTerm 2, by simp [k1W2Instance], by simp [linearTerm]⟩
      · simp at hv
    have htri : ∀ h : Fin 1, (0 : Fin 4) ≠ 1 ∧ (0 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 2 ∧
        varInConstraint k1W2Instance h 0 ∧ varInConstraint k1W2Instance h 1 ∧
        varInConstraint k1W2Instance h 2 := fun h => by
      fin_cases h
      exact ⟨by decide, by decide, by decide,
        hvar 0 (by decide), hvar 1 (by decide), hvar 2 (by decide)⟩
    have htwD := hasTreewidthLe_triangleOverlay_of_liftedGraph k1W2Instance
      (fun _ => 0) (fun _ => 1) (fun _ => 2) htri L hL htw
    have hcard := clique_card_le_of_hasTreewidthLe
      (G := triangleOverlayGraph k1W2Instance (fun _ => 0) (fun _ => 1) (fun _ => 2))
      (C := (Finset.univ : Finset (Fin 4)))
      (fun u _ v _ huv => by
        refine ⟨huv, ?_⟩
        by_cases hu : u = 3
        · left; exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huv, Or.inl ⟨hu, fun hv => huv (hu.trans hv.symm)⟩⟩
        · by_cases hv : v = 3
          · left; exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huv, Or.inr ⟨hv, hu⟩⟩
          · right; exact ⟨0, by fin_cases u <;> simp_all, by fin_cases v <;> simp_all⟩) htwD
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega

/-- **Main Theorem 2c (`k = 1`):** for `k = 1` and every `w : ℕ`, the upper end `w + 1`
is attained by some valid instance on `Fin n` iff `1 ≤ w`. -/
theorem mainTheorem2c_one (w : ℕ) :
    ((∃ (n : ℕ) (I : CouplingInstance (Fin n) (Fin 1)),
      I.Valid ∧ TreewidthEq (hubGraph I) w ∧ OptimalLiftedWidthEq I (w + 1)) ↔ 1 ≤ w) := by
  constructor
  · rintro ⟨n, I, hI, htw_eq, hopt⟩
    by_contra hlt
    have hw0 : w = 0 := by omega
    subst hw0
    rcases mainTheorem2a_treewidth I 0 hI htw_eq.1 with ⟨L, hL, htwL⟩
    have hmin : min (0 + Fintype.card (Fin 1)) (2 * 0) = 0 := by simp
    rw [hmin] at htwL
    exact hopt.2 0 (by omega) L hL htwL
  · intro hw
    match w with
    | 0 => omega
    | 1 => exact ⟨3, k1W1Instance, k1W1Instance_valid, treewidthEq_hubGraph_k1W1,
        optimalLiftedWidthEq_k1W1⟩
    | 2 => exact ⟨4, k1W2Instance, k1W2Instance_valid, treewidthEq_hubGraph_k1W2,
        optimalLiftedWidthEq_k1W2⟩
    | r + 3 =>
      let e : GkrVert 1 r ≃ Fin (Fintype.card (GkrVert 1 r)) := Fintype.equivFin (GkrVert 1 r)
      refine ⟨Fintype.card (GkrVert 1 r), mapCouplingInstance e (gkrInstance 1 r true),
        mapCouplingInstance_valid e (gkrInstance_valid 1 r true), ?_, ?_⟩
      · rw [← treewidthEq_iff_of_iso (hubGraphMapIso e (gkrInstance 1 r true))]
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          treewidthEq_hubGraph_gkr 1 r le_rfl
      · simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          optimalLiftedWidthEq_mapCouplingInstance e (optimalLiftedWidthEq_gkr 1 r le_rfl)

/-! ### 3. Main Theorem 2d Part 1: Local Barrier Graph, `critHubStepInstance`, `critPi` & Helpers -/

private def localBarrierLo (v : Fin 14) : ℕ :=
  match v.val with
  | 0 | 1 | 2 | 3 | 4 | 5 => 0
  | 6 | 7 | 8 | 9 => 1
  | 10 => 2
  | 11 => 3
  | 12 => 4
  | _ => 5

private def localBarrierHi (v : Fin 14) : ℕ :=
  match v.val with
  | 0 => 0
  | 5 => 1
  | 1 | 8 => 2
  | 2 | 9 => 3
  | 3 | 6 => 4
  | _ => 5

theorem hasTreewidthLe_localBarrierGraph : HasTreewidthLe localBarrierGraph 8 := by
  let bag : Fin 6 → Finset (Fin 14) := fun t =>
    Finset.univ.filter fun v : Fin 14 => localBarrierLo v ≤ t.val ∧ t.val ≤ localBarrierHi v
  have hL : ∀ v : Fin 14, v.val < 5 → v ∈ bag 0 := by intro v; fin_cases v <;> decide
  have hR : ∀ v : Fin 14, 5 ≤ v.val → v.val < 10 → v ∈ bag 1 := by intro v; fin_cases v <;> decide
  have hO : ∀ v : Fin 14, 10 ≤ v.val → v ∈ bag 5 := by intro v; fin_cases v <;> decide
  have h05 : (0 : Fin 14) ∈ bag 0 ∧ (5 : Fin 14) ∈ bag 0 := by decide
  have hT1 : ∀ v : Fin 14, (v.val = 1 ∨ v.val = 8 ∨ v.val = 10) → v ∈ bag 2 := by
    intro v; fin_cases v <;> decide
  have hT2 : ∀ v : Fin 14, (v.val = 2 ∨ v.val = 9 ∨ v.val = 11) → v ∈ bag 3 := by
    intro v; fin_cases v <;> decide
  have hT3 : ∀ v : Fin 14, (v.val = 3 ∨ v.val = 6 ∨ v.val = 12) → v ∈ bag 4 := by
    intro v; fin_cases v <;> decide
  have hT4 : ∀ v : Fin 14, (v.val = 4 ∨ v.val = 7 ∨ v.val = 13) → v ∈ bag 5 := by
    intro v; fin_cases v <;> decide
  have hrel : ∀ x y : Fin 14, localBarrierRel x y → ∃ t : Fin 6, x ∈ bag t ∧ y ∈ bag t := by
    intro x y h
    rcases h with ⟨hx, hy⟩ | ⟨hx1, hx2, hy1, hy2⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
      ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨0, hL x hx, hL y hy⟩
    · exact ⟨1, hR x hx1 hx2, hR y hy1 hy2⟩
    · exact ⟨5, hO x hx, hO y hy⟩
    · have hx' : x = 0 := Fin.ext hx
      have hy' : y = 5 := Fin.ext hy
      exact ⟨0, hx' ▸ h05.1, hy' ▸ h05.2⟩
    · exact ⟨2, hT1 x hx, hT1 y hy⟩
    · exact ⟨3, hT2 x hx, hT2 y hy⟩
    · exact ⟨4, hT3 x hx, hT3 y hy⟩
    · exact ⟨5, hT4 x hx, hT4 y hy⟩
  refine hasTreewidthLe_of_pathTD (by omega : 0 < 6) bag ?_ ?_ ?_ ?_
  · intro v
    exact ⟨⟨localBarrierLo v, by fin_cases v <;> decide⟩, by fin_cases v <;> decide⟩
  · intro x y hxy
    rcases (SimpleGraph.fromRel_adj localBarrierRel x y).mp hxy with ⟨_, hr | hr⟩
    · exact hrel x y hr
    · rcases hrel y x hr with ⟨t, hy, hx⟩; exact ⟨t, hx, hy⟩
  · intro v i j k hij hjk hi hk
    simp only [bag, Finset.mem_filter, Finset.mem_univ, true_and] at hi hk ⊢
    have hij' : i.val ≤ j.val := hij
    have hjk' : j.val ≤ k.val := hjk
    omega
  · intro t; fin_cases t <;> decide

theorem treewidthEq_localBarrierGraph : TreewidthEq localBarrierGraph 8 := by
  refine ⟨hasTreewidthLe_localBarrierGraph, fun w' hw' htw => ?_⟩
  rcases htw with ⟨m, _, td, hval, hcard⟩
  have hadj : ∀ x y : Fin 14, x ≠ y → (localBarrierRel x y ∨ localBarrierRel y x) →
      localBarrierGraph.Adj x y := fun x y hne h =>
    (SimpleGraph.fromRel_adj localBarrierRel x y).mpr ⟨hne, h⟩
  let CL : Finset (Fin 14) := {0, 1, 2, 3, 4}
  let CR : Finset (Fin 14) := {5, 6, 7, 8, 9}
  let CO : Finset (Fin 14) := {10, 11, 12, 13}
  have hLcl : ∀ u ∈ CL, ∀ v ∈ CL, u ≠ v → localBarrierGraph.Adj u v := by
    intro u hu v hv huv
    have hu' : u.val < 5 := by fin_cases u <;> simp [CL] at hu ⊢
    have hv' : v.val < 5 := by fin_cases v <;> simp [CL] at hv ⊢
    exact hadj u v huv (Or.inl (Or.inl ⟨hu', hv'⟩))
  have hRcl : ∀ u ∈ CR, ∀ v ∈ CR, u ≠ v → localBarrierGraph.Adj u v := by
    intro u hu v hv huv
    have hu' : 5 ≤ u.val ∧ u.val < 10 := by fin_cases u <;> simp [CR] at hu ⊢
    have hv' : 5 ≤ v.val ∧ v.val < 10 := by fin_cases v <;> simp [CR] at hv ⊢
    exact hadj u v huv (Or.inl (Or.inr (Or.inl ⟨hu'.1, hu'.2, hv'.1, hv'.2⟩)))
  have hOcl : ∀ u ∈ CO, ∀ v ∈ CO, u ≠ v → localBarrierGraph.Adj u v := by
    intro u hu v hv huv
    have hu' : 10 ≤ u.val := by fin_cases u <;> simp [CO] at hu ⊢
    have hv' : 10 ≤ v.val := by fin_cases v <;> simp [CO] at hv ⊢
    exact hadj u v huv (Or.inl (Or.inr (Or.inr (Or.inl ⟨hu', hv'⟩))))
  rcases td.exists_bag_of_clique hval hLcl with ⟨tL, htL⟩
  rcases td.exists_bag_of_clique hval hRcl with ⟨tR, htR⟩
  rcases td.exists_bag_of_clique hval hOcl with ⟨tO, htO⟩
  rcases exists_tree_median hval.1 tL tR tO with ⟨tM, htLR, htRO, htLO⟩
  have h05_adj : localBarrierGraph.Adj 0 5 :=
    hadj 0 5 (by decide) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have h05_mem : (0 : Fin 14) ∈ td.bag tM ∨ (5 : Fin 14) ∈ td.bag tM :=
    td.median_bag_of_adj hval htLR (htL (by decide)) (htR (by decide)) h05_adj
  have hc0 : 1 ≤ (td.bag tM ∩ ({0, 5} : Finset (Fin 14))).card := by
    rcases h05_mem with h0 | h5
    · exact Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨h0, by decide⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_inter.mpr ⟨h5, by decide⟩⟩
  have hc1 : 2 ≤ (td.bag tM ∩ ({1, 8, 10} : Finset (Fin 14))).card :=
    td.median_bag_triangle hval htLR htRO htLO (by decide) (by decide) (by decide)
      (htL (by decide)) (htR (by decide)) (htO (by decide))
      (hadj 1 8 (by decide) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)))))))
      (hadj 8 10 (by decide) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩)))))))
      (hadj 1 10 (by decide) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩)))))))
  have hc2 : 2 ≤ (td.bag tM ∩ ({2, 9, 11} : Finset (Fin 14))).card :=
    td.median_bag_triangle hval htLR htRO htLO (by decide) (by decide) (by decide)
      (htL (by decide)) (htR (by decide)) (htO (by decide))
      (hadj 2 9 (by decide) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩))))))))
      (hadj 9 11 (by decide) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩))))))))
      (hadj 2 11 (by decide) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩))))))))
  have hc3 : 2 ≤ (td.bag tM ∩ ({3, 6, 12} : Finset (Fin 14))).card :=
    td.median_bag_triangle hval htLR htRO htLO (by decide) (by decide) (by decide)
      (htL (by decide)) (htR (by decide)) (htO (by decide))
      (hadj 3 6 (by decide) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)))))))))
      (hadj 6 12 (by decide) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩)))))))))
      (hadj 3 12 (by decide) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩)))))))))
  have hc4 : 2 ≤ (td.bag tM ∩ ({4, 7, 13} : Finset (Fin 14))).card :=
    td.median_bag_triangle hval htLR htRO htLO (by decide) (by decide) (by decide)
      (htL (by decide)) (htR (by decide)) (htO (by decide))
      (hadj 4 7 (by decide) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)))))))))
      (hadj 7 13 (by decide) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩)))))))))
      (hadj 4 13 (by decide) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩)))))))))
  let S0 : Finset (Fin 14) := {0, 5}
  let S1 : Finset (Fin 14) := {1, 8, 10}
  let S2 : Finset (Fin 14) := {2, 9, 11}
  let S3 : Finset (Fin 14) := {3, 6, 12}
  let S4 : Finset (Fin 14) := {4, 7, 13}
  have hsub :
      (td.bag tM ∩ S0) ∪ (td.bag tM ∩ S1) ∪ (td.bag tM ∩ S2) ∪
      (td.bag tM ∩ S3) ∪ (td.bag tM ∩ S4) ⊆ td.bag tM := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_inter] at hx
    rcases hx with ((((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdi : ∀ A B : Finset (Fin 14), Disjoint A B → Disjoint (td.bag tM ∩ A) (td.bag tM ∩ B) :=
    fun _ _ hAB => Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.disjoint_left.mp hAB) (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd1 : Disjoint (td.bag tM ∩ S0) (td.bag tM ∩ S1) := hdi S0 S1 (by decide)
  have hd2 : Disjoint ((td.bag tM ∩ S0) ∪ (td.bag tM ∩ S1)) (td.bag tM ∩ S2) :=
    Finset.disjoint_union_left.mpr ⟨hdi S0 S2 (by decide), hdi S1 S2 (by decide)⟩
  have hd3 : Disjoint ((td.bag tM ∩ S0) ∪ (td.bag tM ∩ S1) ∪ (td.bag tM ∩ S2)) (td.bag tM ∩ S3) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdi S0 S3 (by decide), hdi S1 S3 (by decide)⟩,
       hdi S2 S3 (by decide)⟩
  have hd4 : Disjoint ((td.bag tM ∩ S0) ∪ (td.bag tM ∩ S1) ∪ (td.bag tM ∩ S2) ∪ (td.bag tM ∩ S3))
      (td.bag tM ∩ S4) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdi S0 S4 (by decide), hdi S1 S4 (by decide)⟩,
         hdi S2 S4 (by decide)⟩,
       hdi S3 S4 (by decide)⟩
  have hsum_le :
      (td.bag tM ∩ S0).card + (td.bag tM ∩ S1).card + (td.bag tM ∩ S2).card +
      (td.bag tM ∩ S3).card + (td.bag tM ∩ S4).card ≤ (td.bag tM).card := by
    calc (td.bag tM ∩ S0).card + (td.bag tM ∩ S1).card + (td.bag tM ∩ S2).card +
          (td.bag tM ∩ S3).card + (td.bag tM ∩ S4).card
        = ((td.bag tM ∩ S0) ∪ (td.bag tM ∩ S1) ∪ (td.bag tM ∩ S2) ∪
            (td.bag tM ∩ S3) ∪ (td.bag tM ∩ S4)).card := by
          rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
            Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      _ ≤ (td.bag tM).card := Finset.card_le_card hsub
  have hbag_le := hcard tM
  dsimp only [S0, S1, S2, S3, S4] at hsum_le
  omega

/-- Decidable incidence table for `critHubStepInstance`. -/
def critInc (h : Fin 5) (v : Fin 8) : Bool :=
  match h.val with
  | 0 => v.val < 4
  | 1 => v.val == 0 || v.val == 1 || v.val == 2 || v.val == 4
  | 2 => v.val == 0 || v.val == 1 || v.val == 3 || v.val == 5
  | 3 => v.val == 0 || v.val == 2 || v.val == 3 || v.val == 6
  | _ => v.val == 1 || v.val == 2 || v.val == 3 || v.val == 7

theorem critHubStepInstance_valid : critHubStepInstance.Valid := by
  refine couplingInstance_valid_of_linear _ (fun h => by fin_cases h <;> simp [critHubStepInstance]) ?_
  intro h t ht
  fin_cases h <;> simp only [critHubStepInstance, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
    rcases ht with rfl | rfl | rfl | rfl <;> exact ⟨_, 1, rfl⟩

theorem varInConstraint_crit_iff (h : Fin 5) (v : Fin 8) :
    varInConstraint critHubStepInstance h v ↔ critInc h v = true := by
  fin_cases h <;>
    (simp only [varInConstraint, critHubStepInstance, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, linearTerm, Finset.mem_singleton, critInc];
     fin_cases v <;> decide)

/-- Explicit elimination ordering `π` for `critHubStepInstance`:
`inl 0..3`, then hub `inr 0`, then tail leaves `inl 4..7`, then remaining hubs `inr 1..4`. -/
def critPi13 : Fin 13 ≃ Fin 8 ⊕ Fin 5 where
  toFun := fun i => match i.val with
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inl 2
    | 3 => Sum.inl 3
    | 4 => Sum.inr 0
    | 5 => Sum.inl 4
    | 6 => Sum.inl 5
    | 7 => Sum.inl 6
    | 8 => Sum.inl 7
    | 9 => Sum.inr 1
    | 10 => Sum.inr 2
    | 11 => Sum.inr 3
    | _ => Sum.inr 4
  invFun := fun x => match x with
    | Sum.inl v => if h : v.val < 4 then ⟨v.val, by omega⟩ else ⟨v.val + 1, by omega⟩
    | Sum.inr h => if h.val = 0 then 4 else ⟨h.val + 8, by omega⟩
  left_inv := fun i => by fin_cases i <;> decide
  right_inv := fun x => by
    cases x with
    | inl v => fin_cases v <;> decide
    | inr h => fin_cases h <;> decide

def critPi : EliminationOrdering (Fin 8 ⊕ Fin 5) :=
  (finCongr (by decide : Fintype.card (Fin 8 ⊕ Fin 5) = 13)).trans critPi13

theorem critPi_symm_val_inl (v : Fin 8) :
    (critPi.symm (Sum.inl v)).val = if v.val < 4 then v.val else v.val + 1 := by
  fin_cases v <;> decide

theorem critPi_symm_val_inr (h : Fin 5) :
    (critPi.symm (Sum.inr h)).val = if h.val = 0 then 4 else h.val + 8 := by
  fin_cases h <;> decide

theorem elimWidth_critPi : elimWidth (hubGraph critHubStepInstance) critPi = 4 := by
  classical
  let G := hubGraph critHubStepInstance
  have hge : 4 ≤ elimWidth G critPi := by
    let i0 : Fin (Fintype.card (Fin 8 ⊕ Fin 5)) := ⟨0, by decide⟩
    have hi0 : critPi i0 = Sum.inl 0 := by decide
    have hsub : ({Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3} : Finset (Fin 8 ⊕ Fin 5)) ⊆
        Finset.univ.filter fun u => (elimGraph G critPi i0.val).Adj (critPi i0) u := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change G.Adj (critPi i0) u
      rw [hi0]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> exact (varInConstraint_crit_iff _ _).mpr (by decide)
    have h4 : ({Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3} : Finset (Fin 8 ⊕ Fin 5)).card = 4 := by
      decide
    have hdeg : 4 ≤ elimDegree G critPi i0 := by
      unfold elimDegree
      rw [← h4]
      convert Finset.card_le_card hsub
    exact hdeg.trans (Finset.le_sup (f := elimDegree G critPi) (Finset.mem_univ i0))
  have hle : elimWidth G critPi ≤ 4 := by
    refine Finset.sup_le fun i _ => ?_
    unfold elimDegree
    have hcard_eq : Fintype.card (Fin 8 ⊕ Fin 5) = 13 := by decide
    by_cases hi4 : i.val < 4
    · -- `i ∈ {0, 1, 2, 3}`: internal vertices have `idx < 4` (only `inl`), `coreGraph = ⊥`, so direct neighbor
      have hsub : (Finset.univ.filter fun u => (elimGraph G critPi i.val).Adj (critPi i) u) ⊆
          Finset.univ.filter fun u => G.Adj (critPi i) u := by
        intro u hu
        have hadj := (Finset.mem_filter.mp hu).2
        rcases (elimGraph_adj_iff_walk G critPi (Nat.le_of_lt i.isLt) (critPi i) u).mp hadj with
          ⟨_, _, hne, p, hp⟩
        cases p with
        | nil => exact absurd rfl hne
        | @cons _ b _ hstep rest =>
          have hb_mem : b ∈ (Walk.cons hstep rest).support :=
            List.mem_cons_of_mem _ rest.start_mem_support
          have hv : ∃ v : Fin 8, critPi i = Sum.inl v := by
            have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
            rcases this with h | h | h | h
            · exact ⟨0, by have : i = ⟨0, by decide⟩ := Fin.ext h; subst this; decide⟩
            · exact ⟨1, by have : i = ⟨1, by decide⟩ := Fin.ext h; subst this; decide⟩
            · exact ⟨2, by have : i = ⟨2, by decide⟩ := Fin.ext h; subst this; decide⟩
            · exact ⟨3, by have : i = ⟨3, by decide⟩ := Fin.ext h; subst this; decide⟩
          rcases hv with ⟨v, hv⟩
          cases b with
          | inl w => rw [hv] at hstep; exact False.elim hstep
          | inr h =>
            have hb_ge4 : 4 ≤ (critPi.symm (Sum.inr h)).val := by
              rw [critPi_symm_val_inr]; split_ifs <;> omega
            rcases hp (Sum.inr h) hb_mem with h1 | rfl | h3
            · rw [hv] at h1; cases h1
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩
            · omega
      have hdeg4 : (Finset.univ.filter fun u => G.Adj (critPi i) u).card ≤ 4 := by
        have hv : critPi i = Sum.inl 0 ∨ critPi i = Sum.inl 1 ∨
            critPi i = Sum.inl 2 ∨ critPi i = Sum.inl 3 := by
          have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
          rcases this with h | h | h | h
          · left; have : i = ⟨0, by decide⟩ := Fin.ext h; subst this; decide
          · right; left; have : i = ⟨1, by decide⟩ := Fin.ext h; subst this; decide
          · right; right; left; have : i = ⟨2, by decide⟩ := Fin.ext h; subst this; decide
          · right; right; right; have : i = ⟨3, by decide⟩ := Fin.ext h; subst this; decide
        rcases hv with h | h | h | h <;> rw [h]
        · refine (Finset.card_le_card (t := ({Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3} :
            Finset (Fin 8 ⊕ Fin 5))) fun u hu => ?_).trans (by decide)
          have hgu := (Finset.mem_filter.mp hu).2
          cases u with
          | inl _ => exact False.elim hgu
          | inr k =>
            have hk := (varInConstraint_crit_iff k 0).mp hgu
            fin_cases k <;> simp_all [critInc]
        · refine (Finset.card_le_card (t := ({Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 4} :
            Finset (Fin 8 ⊕ Fin 5))) fun u hu => ?_).trans (by decide)
          have hgu := (Finset.mem_filter.mp hu).2
          cases u with
          | inl _ => exact False.elim hgu
          | inr k =>
            have hk := (varInConstraint_crit_iff k 1).mp hgu
            fin_cases k <;> simp_all [critInc]
        · refine (Finset.card_le_card (t := ({Sum.inr 0, Sum.inr 1, Sum.inr 3, Sum.inr 4} :
            Finset (Fin 8 ⊕ Fin 5))) fun u hu => ?_).trans (by decide)
          have hgu := (Finset.mem_filter.mp hu).2
          cases u with
          | inl _ => exact False.elim hgu
          | inr k =>
            have hk := (varInConstraint_crit_iff k 2).mp hgu
            fin_cases k <;> simp_all [critInc]
        · refine (Finset.card_le_card (t := ({Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inr 4} :
            Finset (Fin 8 ⊕ Fin 5))) fun u hu => ?_).trans (by decide)
          have hgu := (Finset.mem_filter.mp hu).2
          cases u with
          | inl _ => exact False.elim hgu
          | inr k =>
            have hk := (varInConstraint_crit_iff k 3).mp hgu
            fin_cases k <;> simp_all [critInc]
      exact (Finset.card_le_card hsub).trans hdeg4
    · by_cases hi_eq4 : i.val = 4
      · -- `i = 4`: `critPi i = Sum.inr 0`, neighbors are subset of `{inr 1, inr 2, inr 3, inr 4}`
        have hi_eq : critPi i = Sum.inr 0 := by
          have : i = ⟨4, by decide⟩ := Fin.ext hi_eq4; subst this; decide
        refine (Finset.card_le_card (t := ({Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4} :
            Finset (Fin 8 ⊕ Fin 5))) fun u hu => ?_).trans (by decide)
        have hadj := (Finset.mem_filter.mp hu).2
        rw [hi_eq] at hadj
        rcases (elimGraph_adj_iff_walk G critPi (Nat.le_of_lt i.isLt) (Sum.inr 0) u).mp hadj with
          ⟨_, huy, hne, p, hp⟩
        cases u with
        | inr h =>
          have hne0 : h ≠ 0 := fun h0 => hne (by rw [h0])
          fin_cases h <;> simp_all
        | inl v =>
          exfalso
          have hv4 : 4 ≤ v.val := by
            rw [critPi_symm_val_inl] at huy; split_ifs at huy <;> omega
          cases hrev : p.reverse with
          | @cons _ b _ hstep rest =>
            have hb_mem : b ∈ p.support := by
              rw [← List.mem_reverse, ← Walk.support_reverse, hrev]
              exact List.mem_cons_of_mem _ rest.start_mem_support
            cases b with
            | inl _ => exact False.elim hstep
            | inr k =>
              have hk_ge9 : 9 ≤ (critPi.symm (Sum.inr k)).val := by
                have hk_inc : critInc k v = true := (varInConstraint_crit_iff k v).mp hstep
                have hk0 : k.val ≠ 0 := by intro h0; fin_cases k <;> simp_all [critInc]; omega
                rw [critPi_symm_val_inr]; simp [hk0]; omega
              rcases hp (Sum.inr k) hb_mem with h1 | h2 | h3
              · have hk0 : k = 0 := Sum.inr.inj h1
                subst hk0
                have : critInc 0 v = true := (varInConstraint_crit_iff 0 v).mp hstep
                simp [critInc] at this; omega
              · cases h2
              · omega
      · by_cases hi9 : i.val < 9
        · -- `i ∈ {5, 6, 7, 8}`: `critPi i = Sum.inl v` with `v ≥ 4`, unique neighbor `Sum.inr (v - 3)`
          have hsub : ∃ u0 : Fin 8 ⊕ Fin 5,
              (Finset.univ.filter fun u => (elimGraph G critPi i.val).Adj (critPi i) u) ⊆ {u0} := by
            have hv_ex : ∃ (v : Fin 8) (k0 : Fin 5), critPi i = Sum.inl v ∧
                (∀ k : Fin 5, critInc k v = true → k = k0) ∧ 9 ≤ (critPi.symm (Sum.inr k0)).val := by
              have : i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
              rcases this with h | h | h | h
              · refine ⟨4, 1, by have : i = ⟨5, by decide⟩ := Fin.ext h; subst this; decide,
                  fun k hk => by fin_cases k <;> simp_all [critInc], by decide⟩
              · refine ⟨5, 2, by have : i = ⟨6, by decide⟩ := Fin.ext h; subst this; decide,
                  fun k hk => by fin_cases k <;> simp_all [critInc], by decide⟩
              · refine ⟨6, 3, by have : i = ⟨7, by decide⟩ := Fin.ext h; subst this; decide,
                  fun k hk => by fin_cases k <;> simp_all [critInc], by decide⟩
              · refine ⟨7, 4, by have : i = ⟨8, by decide⟩ := Fin.ext h; subst this; decide,
                  fun k hk => by fin_cases k <;> simp_all [critInc], by decide⟩
            rcases hv_ex with ⟨v, k0, hv, hk0_uniq, hk0_ge⟩
            refine ⟨Sum.inr k0, fun u hu => ?_⟩
            have hadj := (Finset.mem_filter.mp hu).2
            rcases (elimGraph_adj_iff_walk G critPi (Nat.le_of_lt i.isLt) (critPi i) u).mp hadj with
              ⟨_, _, hne, p, hp⟩
            cases p with
            | nil => exact absurd rfl hne
            | @cons _ b _ hstep rest =>
              have hb_mem : b ∈ (Walk.cons hstep rest).support :=
                List.mem_cons_of_mem _ rest.start_mem_support
              rw [hv] at hstep
              cases b with
              | inl _ => exact False.elim hstep
              | inr k =>
                have hk_eq : k = k0 := hk0_uniq k ((varInConstraint_crit_iff k v).mp hstep)
                subst hk_eq
                rcases hp (Sum.inr k) hb_mem with h1 | rfl | h3
                · rw [hv] at h1; cases h1
                · exact Finset.mem_singleton_self _
                · omega
          rcases hsub with ⟨u0, hu0⟩
          exact (Finset.card_le_card hu0).trans (by simp)
        · -- `9 ≤ i.val < 13`: at most 3 vertices remain with `i.val < idx`
          have hsub : (Finset.univ.filter fun u => (elimGraph G critPi i.val).Adj (critPi i) u) ⊆
              Finset.univ.filter fun u : Fin 8 ⊕ Fin 5 => 9 < (critPi.symm u).val := by
            intro u hu
            have hadj := (Finset.mem_filter.mp hu).2
            rcases (elimGraph_adj_iff_walk G critPi (Nat.le_of_lt i.isLt) (critPi i) u).mp hadj with
              ⟨_, huy, hne, _, _⟩
            have hne_val : (critPi.symm u).val ≠ i.val := fun hEq =>
              hne (by have : critPi.symm u = i := Fin.ext hEq; rw [← this, Equiv.apply_symm_apply])
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hle3 : (Finset.univ.filter fun u : Fin 8 ⊕ Fin 5 => 9 < (critPi.symm u).val).card ≤ 4 := by
            decide
          exact (Finset.card_le_card hsub).trans hle3
  exact le_antisymm hle hge

/-- Every `GCLExecution` is in particular an `Alg1Execution`. -/
theorem gclExecution_to_alg1Execution {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {π : EliminationOrdering (V ⊕ K)}
    {L : PartialSumLifting I} {π' : EliminationOrdering (V ⊕ AuxVar L)}
    (h : GCLExecution I π L π') : Alg1Execution I π L π' := by
  rcases h with ⟨pieces, stepEmit, h0, hsteps, hflat⟩
  refine ⟨pieces, stepEmit, h0, fun s => ?_, hflat⟩
  rcases hsteps s with ⟨acc, acc', emMerge, emNode, hmerge, hnode, hbd, hnext⟩
  refine ⟨acc, acc', emMerge, emNode, ?_, hnode, hbd, hnext⟩
  cases hadj : (pieces s.castSucc).filter (fun p => π s ∈ p.boundary) with
  | nil => rw [hadj] at hmerge; exact hmerge
  | cons p ps =>
    rw [hadj] at hmerge
    dsimp only [↓reduceIte] at hmerge
    refine ⟨match π s with | Sum.inr hc => some hc | Sum.inl _ => none, ?_, ?_⟩
    · intro hc hEq; cases hv : π s with
      | inl _ => rw [hv] at hEq; cases hEq
      | inr hc' => rw [hv] at hEq; exact congrArg Sum.inr (Option.some.inj hEq)
    · cases hv : π s with
      | inl _ => rw [hv] at hmerge; exact hmerge.1
      | inr hc' => rw [hv] at hmerge; exact hmerge.1

/-- Distance from a node `t` to the root in a valid summation tree. -/
noncomputable def nodeDepth {V K : Type*} {I : CouplingInstance V K} {h : K}
    (T : SummationTree I h) (hT : T.Valid) (t : Fin T.numNodes) : ℕ :=
  Nat.find (hT.2.2.1 t)

theorem nodeDepth_parent_lt {V K : Type*} {I : CouplingInstance V K} {h : K}
    (T : SummationTree I h) (hT : T.Valid) {t : Fin T.numNodes} (ht : t ≠ T.root) :
    nodeDepth T hT (T.parent t) < nodeDepth T hT t := by
  classical
  have hspec : T.parent^[nodeDepth T hT t] t = T.root := Nat.find_spec (hT.2.2.1 t)
  cases hd : nodeDepth T hT t with
  | zero => rw [hd] at hspec; exact absurd hspec ht
  | succ d =>
    rw [hd, Function.iterate_succ_apply] at hspec
    have hle : nodeDepth T hT (T.parent t) ≤ d := Nat.find_le hspec
    omega

/-- Connected eliminated-component bridge lemma: if `S` is preconnected inside `{z | idx z < T}`
and both `x` and `y` have walks into `S` whose non-start vertices all have `idx < T`,
then `x` and `y` are adjacent in `elimGraph G π T`. -/
theorem elimGraph_adj_of_bridge {W : Type*} {N : ℕ} {G : SimpleGraph W} {π : Fin N ≃ W}
    {T : ℕ} (hT : T ≤ N) {S : Set W}
    (hS_lt : ∀ z ∈ S, (π.symm z).val < T)
    (hS_conn : (G.induce S).Preconnected)
    {x y : W} (hxT : T ≤ (π.symm x).val) (hyT : T ≤ (π.symm y).val) (hxy : x ≠ y)
    {cx cy : W} (hcx : cx ∈ S) (hcy : cy ∈ S)
    (px : G.Walk x cx) (hpx : ∀ z ∈ px.support, z = x ∨ (π.symm z).val < T)
    (py : G.Walk y cy) (hpy : ∀ z ∈ py.support, z = y ∨ (π.symm z).val < T) :
    (elimGraph G π T).Adj x y := by
  rw [elimGraph_adj_iff_walk G π hT]
  refine ⟨hxT, hyT, hxy, ?_⟩
  rcases hS_conn ⟨cx, hcx⟩ ⟨cy, hcy⟩ with ⟨q⟩
  let f : (G.induce S) →g G := ⟨Subtype.val, fun h => h⟩
  let qG : G.Walk cx cy := q.map f
  have hqG : ∀ z ∈ qG.support, (π.symm z).val < T := by
    intro z hz
    have hz' : z ∈ q.support.map f := by simpa [qG, Walk.support_map] using hz
    rcases List.mem_map.mp hz' with ⟨⟨w, hw⟩, _, rfl⟩
    exact hS_lt w hw
  refine ⟨(px.append qG).append py.reverse, fun z hz => ?_⟩
  rw [Walk.support_append] at hz
  rcases List.mem_append.mp hz with h1 | h2
  · rw [Walk.support_append] at h1
    rcases List.mem_append.mp h1 with h1a | h1b
    · rcases hpx z h1a with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hlt)
    · exact Or.inr (Or.inr (hqG z (List.mem_of_mem_tail h1b)))
  · have hz_py : z ∈ py.support := by
      have := List.mem_of_mem_tail h2
      rwa [Walk.support_reverse, List.mem_reverse] at this
    rcases hpy z hz_py with rfl | hlt
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hlt)

/-! ### 4. Main Theorem 2d Part 2: Universal `Alg1Execution ≥ 8` Barrier & `MainTheorem2Spec` -/

theorem exists_perm_of_map_perm {α β : Type*} (f : α → β) {xs : List α} {ys : List β}
    (h : (xs.map f).Perm ys) : ∃ zs : List α, xs.Perm zs ∧ ys = zs.map f := by
  induction ys generalizing xs with
  | nil =>
    have hnil : xs.map f = [] := h.symm.nil_eq.symm
    have hxs : xs = [] := List.map_eq_nil_iff.mp hnil
    exact ⟨[], hxs ▸ List.Perm.refl _, rfl⟩
  | cons y ys' ih =>
    have hy : y ∈ xs.map f := h.symm.subset List.mem_cons_self
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    rcases List.append_of_mem hx with ⟨l₁, l₂, rfl⟩
    have hperm_x : (l₁ ++ x :: l₂).Perm (x :: (l₁ ++ l₂)) := List.perm_middle
    have hmap_perm : ((l₁ ++ l₂).map f).Perm ys' := by
      have h1 : (f x :: (l₁ ++ l₂).map f).Perm (f x :: ys') :=
        ((hperm_x.map f).symm.trans h)
      exact List.Perm.cons_inv h1
    rcases ih hmap_perm with ⟨zs', hzs', hys'⟩
    exact ⟨x :: zs', hperm_x.trans (hzs'.cons x), by rw [List.map_cons, hys']⟩

theorem validMergeStep_symm {V K : Type*} [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {L : PartialSumLifting I} {closeH : Option K}
    {p₁ p₂ m : PieceState I L} {em : List (AuxVar L)}
    (h : ValidMergeStep I L closeH p₁ p₂ m em) : ValidMergeStep I L closeH p₂ p₁ m em := by
  rcases h with ⟨hbd, hsums, hem, hnodup⟩
  refine ⟨by rw [hbd, Finset.union_comm], fun k => ?_, fun a => ?_, hnodup⟩
  · have hk := hsums k
    cases h1 : p₁.sums k <;> cases h2 : p₂.sums k <;> simp only [h1, h2] at hk ⊢
    · exact hk
    · exact hk
    · exact hk
    · rcases hk with ⟨hne, hrest⟩
      refine ⟨hne.symm, ?_⟩
      split_ifs at hrest ⊢
      · exact ⟨hrest.1, hrest.2.2, hrest.2.1⟩
      · rcases hrest with ⟨mid, hm, hp1, hp2⟩
        exact ⟨mid, hm, hp2, hp1⟩
  · rw [hem]
    constructor
    · rintro ⟨n₁, n₂, h1, h2, hor⟩
      exact ⟨n₂, n₁, h2, h1, hor.symm⟩
    · rintro ⟨n₁, n₂, h1, h2, hor⟩
      exact ⟨n₂, n₁, h2, h1, hor.symm⟩

theorem list_order_of_eq_map_equiv {W : Type*} {N : ℕ} {π' : Fin N ≃ W}
    {l₁ l₂ l₃ : List W} (heq : l₁ ++ l₂ ++ l₃ = (List.finRange N).map π') :
    l₁.length + l₂.length ≤ N ∧
    (∀ x ∈ l₁, (π'.symm x).val < l₁.length) ∧
    (∀ x ∈ l₂, l₁.length ≤ (π'.symm x).val ∧ (π'.symm x).val < l₁.length + l₂.length) ∧
    (∀ x : W, x ∉ l₁ → x ∉ l₂ → l₁.length + l₂.length ≤ (π'.symm x).val) := by
  have hlen : l₁.length + l₂.length + l₃.length = N := by
    have := congrArg List.length heq
    simp only [List.length_append, List.length_map, List.length_finRange] at this
    exact this
  have hnodup : (l₁ ++ l₂ ++ l₃).Nodup := by
    rw [heq]
    exact (List.nodup_finRange N).map π'.injective
  have hget : ∀ (k : ℕ) (hk : k < (l₁ ++ l₂ ++ l₃).length),
      (l₁ ++ l₂ ++ l₃)[k]'hk = π' ⟨k, by simp only [List.length_append] at hk; omega⟩ := by
    intro k hk
    have hk' : k < ((List.finRange N).map π').length := heq ▸ hk
    calc (l₁ ++ l₂ ++ l₃)[k]'hk
        = ((List.finRange N).map π')[k]'hk' := by simp [heq]
      _ = π' ⟨k, by simp only [List.length_append] at hk; omega⟩ := by simp
  have hidx_eq : ∀ (k : ℕ) (hk : k < (l₁ ++ l₂ ++ l₃).length),
      (π'.symm ((l₁ ++ l₂ ++ l₃)[k]'hk)).val = k := by
    intro k hk
    rw [hget k hk, Equiv.symm_apply_apply]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
    have hj' : j < (l₁ ++ l₂ ++ l₃).length := by simp only [List.length_append]; omega
    have hval : (l₁ ++ l₂ ++ l₃)[j]'hj' = l₁[j]'hj := by
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left hj]
    rw [← hval, hidx_eq j hj']
    exact hj
  · intro x hx
    rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
    have hj' : l₁.length + j < (l₁ ++ l₂ ++ l₃).length := by simp only [List.length_append]; omega
    have hval : (l₁ ++ l₂ ++ l₃)[l₁.length + j]'hj' = l₂[j]'hj := by
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    rw [← hval, hidx_eq (l₁.length + j) hj']
    omega
  · intro x hx1 hx2
    by_contra hlt
    have hk : (π'.symm x).val < (l₁ ++ l₂ ++ l₃).length := by
      simp only [List.length_append]; have := (π'.symm x).isLt; omega
    have hx_get : (l₁ ++ l₂ ++ l₃)[(π'.symm x).val]'hk = x := by
      rw [hget _ hk]; exact π'.apply_symm_apply x
    by_cases h1 : (π'.symm x).val < l₁.length
    · apply hx1
      rw [← hx_get, List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left h1]
      exact List.getElem_mem h1
    · apply hx2
      have h2 : (π'.symm x).val - l₁.length < l₂.length := by omega
      rw [← hx_get, List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      exact List.getElem_mem h2

/-- Unified paired-merge degree lower bound (covers BOTH caterpillar Case A and balanced Case B):
at the earliest completion `T = min_{h ∈ J} max(idx(a h), idx(b h))`, every constraint `h : Fin 5`
contributes pairwise-disjoint uneliminated neighbors of `u* = π' T` in `elimGraph G π' T`. -/
theorem elimWidth_ge_of_paired_merge {L : PartialSumLifting critHubStepInstance}
    (π' : EliminationOrdering (Fin 8 ⊕ AuxVar L))
    {k₀ k₁ : ℕ} (_hk₀ : k₀ ≤ k₁) (hk₁ : k₁ ≤ Fintype.card (Fin 8 ⊕ AuxVar L))
    {S_A S_B : Set (Fin 8 ⊕ AuxVar L)}
    (hSA_lt : ∀ z ∈ S_A, (π'.symm z).val < k₀)
    (hSB_lt : ∀ z ∈ S_B, (π'.symm z).val < k₀)
    (hSA_conn : ((liftedGraph critHubStepInstance L).induce S_A).Preconnected)
    (hSB_conn : ((liftedGraph critHubStepInstance L).induce S_B).Preconnected)
    (J : Finset (Fin 5)) (hJ_ne : J.Nonempty)
    (a : (h : Fin 5) → {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root})
    (b : (h : Fin 5) → {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root})
    (hasP : Fin 5 → Prop) [DecidablePred hasP]
    (p : (h : Fin 5) → {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root})
    (ha_touch : ∀ h : Fin 5, ∃ c ∈ S_A, (liftedGraph critHubStepInstance L).Adj (Sum.inr ⟨h, a h⟩) c)
    (hb_touch : ∀ h ∈ J, ∃ c ∈ S_B, (liftedGraph critHubStepInstance L).Adj (Sum.inr ⟨h, b h⟩) c)
    (hab_ne : ∀ h ∈ J, a h ≠ b h)
    (hab_adj : ∀ h ∈ J, (liftedGraph critHubStepInstance L).Adj (Sum.inr ⟨h, a h⟩) (Sum.inr ⟨h, b h⟩))
    (ha_mid : ∀ h ∈ J, k₀ ≤ (π'.symm (Sum.inr ⟨h, a h⟩)).val ∧ (π'.symm (Sum.inr ⟨h, a h⟩)).val < k₁)
    (hb_mid : ∀ h ∈ J, k₀ ≤ (π'.symm (Sum.inr ⟨h, b h⟩)).val ∧ (π'.symm (Sum.inr ⟨h, b h⟩)).val < k₁)
    (ha_out : ∀ h : Fin 5, h ∉ J → k₁ ≤ (π'.symm (Sum.inr ⟨h, a h⟩)).val)
    (hp_spec : ∀ h ∈ J, hasP h →
      k₁ ≤ (π'.symm (Sum.inr ⟨h, p h⟩)).val ∧
      (liftedGraph critHubStepInstance L).Adj (Sum.inr ⟨h, a h⟩) (Sum.inr ⟨h, p h⟩) ∧
      (liftedGraph critHubStepInstance L).Adj (Sum.inr ⟨h, b h⟩) (Sum.inr ⟨h, p h⟩))
    (hcount : ∀ hStar ∈ J,
      8 ≤ ∑ h : Fin 5,
        if h ∉ J then 1
        else if h = hStar then (if hasP h then 1 else 0)
        else (if hasP h then 2 else 1)) :
    8 ≤ elimWidth (liftedGraph critHubStepInstance L) π' := by
  classical
  let G := liftedGraph critHubStepInstance L
  let tMax : Fin 5 → ℕ := fun h =>
    max (π'.symm (Sum.inr ⟨h, a h⟩)).val (π'.symm (Sum.inr ⟨h, b h⟩)).val
  obtain ⟨hStar, hhStar_J, hhStar_min⟩ := J.exists_min_image tMax hJ_ne
  let T : ℕ := tMax hStar
  have hT_ge : k₀ ≤ T := le_trans (ha_mid hStar hhStar_J).1 (le_max_left _ _)
  have hT_lt : T < k₁ := max_lt (ha_mid hStar hhStar_J).2 (hb_mid hStar hhStar_J).2
  have hT_card : T < Fintype.card (Fin 8 ⊕ AuxVar L) := lt_of_lt_of_le hT_lt hk₁
  let iT : Fin (Fintype.card (Fin 8 ⊕ AuxVar L)) := ⟨T, hT_card⟩
  let uStar : Fin 8 ⊕ AuxVar L := π' iT
  have huStar_idx : (π'.symm uStar).val = T := by simp [uStar, iT]
  -- `uStar` is either `a hStar` or `b hStar` and reaches BOTH `S_A` and `S_B` strictly below `T`
  have huStar_case :
      (uStar = Sum.inr ⟨hStar, a hStar⟩ ∧ (π'.symm (Sum.inr ⟨hStar, b hStar⟩)).val < T) ∨
      (uStar = Sum.inr ⟨hStar, b hStar⟩ ∧ (π'.symm (Sum.inr ⟨hStar, a hStar⟩)).val < T) := by
    have hne_idx : (π'.symm (Sum.inr ⟨hStar, a hStar⟩)).val ≠ (π'.symm (Sum.inr ⟨hStar, b hStar⟩)).val := by
      intro hEq
      have hinj := π'.symm.injective (Fin.ext hEq)
      exact hab_ne hStar hhStar_J (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hinj)).2)
    by_cases hle : (π'.symm (Sum.inr ⟨hStar, b hStar⟩)).val ≤ (π'.symm (Sum.inr ⟨hStar, a hStar⟩)).val
    · left
      have hTeq : T = (π'.symm (Sum.inr ⟨hStar, a hStar⟩)).val := max_eq_left hle
      have hu : uStar = Sum.inr ⟨hStar, a hStar⟩ := by
        apply π'.symm.injective; exact Fin.ext (huStar_idx.trans hTeq)
      exact ⟨hu, by omega⟩
    · right
      have hTeq : T = (π'.symm (Sum.inr ⟨hStar, b hStar⟩)).val := max_eq_right (le_of_not_ge hle)
      have hu : uStar = Sum.inr ⟨hStar, b hStar⟩ := by
        apply π'.symm.injective; exact Fin.ext (huStar_idx.trans hTeq)
      exact ⟨hu, by omega⟩
  have hu_reachA : ∃ c ∈ S_A, ∃ px : G.Walk uStar c, ∀ z ∈ px.support, z = uStar ∨ (π'.symm z).val < T := by
    rcases ha_touch hStar with ⟨cA, hcA, hadjA⟩
    rcases huStar_case with ⟨hu, _⟩ | ⟨hu, ha_lt⟩
    · refine ⟨cA, hcA, Walk.cons (hu ▸ hadjA) Walk.nil, fun z hz => ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr (lt_of_lt_of_le (hSA_lt cA hcA) hT_ge)
    · refine ⟨cA, hcA, Walk.cons (hu ▸ (hab_adj hStar hhStar_J).symm) (Walk.cons hadjA Walk.nil),
        fun z hz => ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr ha_lt
      · exact Or.inr (lt_of_lt_of_le (hSA_lt cA hcA) hT_ge)
  have hu_reachB : ∃ c ∈ S_B, ∃ px : G.Walk uStar c, ∀ z ∈ px.support, z = uStar ∨ (π'.symm z).val < T := by
    rcases hb_touch hStar hhStar_J with ⟨cB, hcB, hadjB⟩
    rcases huStar_case with ⟨hu, hb_lt⟩ | ⟨hu, _⟩
    · refine ⟨cB, hcB, Walk.cons (hu ▸ hab_adj hStar hhStar_J) (Walk.cons hadjB Walk.nil),
        fun z hz => ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr hb_lt
      · exact Or.inr (lt_of_lt_of_le (hSB_lt cB hcB) hT_ge)
    · refine ⟨cB, hcB, Walk.cons (hu ▸ hadjB) Walk.nil, fun z hz => ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr (lt_of_lt_of_le (hSB_lt cB hcB) hT_ge)
  have hadj_of_touchA : ∀ y : Fin 8 ⊕ AuxVar L, T < (π'.symm y).val →
      (∃ c ∈ S_A, G.Adj y c) → (elimGraph G π' T).Adj uStar y := by
    intro y hy ⟨c, hc, hadj⟩
    rcases hu_reachA with ⟨cu, hcu, pu, hpu⟩
    refine elimGraph_adj_of_bridge (Nat.le_of_lt hT_card)
      (fun z hz => lt_of_lt_of_le (hSA_lt z hz) hT_ge) hSA_conn
      (by omega) (by omega) (fun hEq => by subst hEq; omega) hcu hc pu hpu
      (Walk.cons hadj Walk.nil) (fun z hz => ?_)
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (lt_of_lt_of_le (hSA_lt c hc) hT_ge)
  have hadj_of_touchB : ∀ y : Fin 8 ⊕ AuxVar L, T < (π'.symm y).val →
      (∃ c ∈ S_B, G.Adj y c) → (elimGraph G π' T).Adj uStar y := by
    intro y hy ⟨c, hc, hadj⟩
    rcases hu_reachB with ⟨cu, hcu, pu, hpu⟩
    refine elimGraph_adj_of_bridge (Nat.le_of_lt hT_card)
      (fun z hz => lt_of_lt_of_le (hSB_lt z hz) hT_ge) hSB_conn
      (by omega) (by omega) (fun hEq => by subst hEq; omega) hcu hc pu hpu
      (Walk.cons hadj Walk.nil) (fun z hz => ?_)
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (lt_of_lt_of_le (hSB_lt c hc) hT_ge)
  have hadj_of_stepA : ∀ y w : Fin 8 ⊕ AuxVar L, T < (π'.symm y).val → (π'.symm w).val < T → G.Adj y w →
      (∃ c ∈ S_A, G.Adj w c) → (elimGraph G π' T).Adj uStar y := by
    intro y w hy hw hyw ⟨c, hc, hwc⟩
    rcases hu_reachA with ⟨cu, hcu, pu, hpu⟩
    refine elimGraph_adj_of_bridge (Nat.le_of_lt hT_card)
      (fun z hz => lt_of_lt_of_le (hSA_lt z hz) hT_ge) hSA_conn
      (by omega) (by omega) (fun hEq => by subst hEq; omega) hcu hc pu hpu
      (Walk.cons hyw (Walk.cons hwc Walk.nil)) (fun z hz => ?_)
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr hw
    · exact Or.inr (lt_of_lt_of_le (hSA_lt c hc) hT_ge)
  have hadj_of_stepB : ∀ y w : Fin 8 ⊕ AuxVar L, T < (π'.symm y).val → (π'.symm w).val < T → G.Adj y w →
      (∃ c ∈ S_B, G.Adj w c) → (elimGraph G π' T).Adj uStar y := by
    intro y w hy hw hyw ⟨c, hc, hwc⟩
    rcases hu_reachB with ⟨cu, hcu, pu, hpu⟩
    refine elimGraph_adj_of_bridge (Nat.le_of_lt hT_card)
      (fun z hz => lt_of_lt_of_le (hSB_lt z hz) hT_ge) hSB_conn
      (by omega) (by omega) (fun hEq => by subst hEq; omega) hcu hc pu hpu
      (Walk.cons hyw (Walk.cons hwc Walk.nil)) (fun z hz => ?_)
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr hw
    · exact Or.inr (lt_of_lt_of_le (hSB_lt c hc) hT_ge)
  have hadj_direct : ∀ y : Fin 8 ⊕ AuxVar L, T < (π'.symm y).val → G.Adj uStar y →
      (elimGraph G π' T).Adj uStar y := by
    intro y hy hadj
    rw [elimGraph_adj_iff_walk G π' (Nat.le_of_lt hT_card)]
    refine ⟨by omega, by omega, fun hEq => by subst hEq; omega, Walk.cons hadj Walk.nil, fun z hz => ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  -- Per-constraint witness subsets of neighbors of `uStar` at step `T`
  let nbrs : Fin 5 → Finset (Fin 8 ⊕ AuxVar L) := fun h =>
    if h ∉ J then {Sum.inr ⟨h, a h⟩}
    else if h = hStar then (if hasP h then {Sum.inr ⟨h, p h⟩} else ∅)
    else if hasP h then
      if T < (π'.symm (Sum.inr ⟨h, a h⟩)).val ∧ T < (π'.symm (Sum.inr ⟨h, b h⟩)).val then
        {Sum.inr ⟨h, a h⟩, Sum.inr ⟨h, b h⟩}
      else if (π'.symm (Sum.inr ⟨h, a h⟩)).val < T then
        {Sum.inr ⟨h, b h⟩, Sum.inr ⟨h, p h⟩}
      else
        {Sum.inr ⟨h, a h⟩, Sum.inr ⟨h, p h⟩}
    else
      if T < (π'.symm (Sum.inr ⟨h, a h⟩)).val then {Sum.inr ⟨h, a h⟩} else {Sum.inr ⟨h, b h⟩}
  have hnbr_in_h : ∀ (h : Fin 5) (x : Fin 8 ⊕ AuxVar L), x ∈ nbrs h →
      ∃ t, x = Sum.inr ⟨h, t⟩ := by
    intro h x hx
    dsimp only [nbrs] at hx
    by_cases hJ : h ∈ J
    · simp only [hJ, not_true_eq_false, ↓reduceIte] at hx
      by_cases hhEq : h = hStar
      · subst hhEq
        simp only [↓reduceIte] at hx
        by_cases hpH : hasP h
        · simp only [hpH, ↓reduceIte, Finset.mem_singleton] at hx
          exact ⟨p h, hx⟩
        · simp only [hpH, ↓reduceIte, Finset.notMem_empty] at hx
      · simp only [hhEq, ↓reduceIte] at hx
        by_cases hpH : hasP h
        · simp only [hpH, ↓reduceIte] at hx
          split_ifs at hx <;> rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ⟨a h, rfl⟩
          · exact ⟨b h, Finset.mem_singleton.mp hx'⟩
          · exact ⟨b h, rfl⟩
          · exact ⟨p h, Finset.mem_singleton.mp hx'⟩
          · exact ⟨a h, rfl⟩
          · exact ⟨p h, Finset.mem_singleton.mp hx'⟩
        · simp only [hpH, ↓reduceIte] at hx
          split_ifs at hx
          · exact ⟨a h, Finset.mem_singleton.mp hx⟩
          · exact ⟨b h, Finset.mem_singleton.mp hx⟩
    · simp only [hJ, not_false_eq_true, ↓reduceIte, Finset.mem_singleton] at hx
      exact ⟨a h, hx⟩
  have hdisj : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint nbrs := by
    intro h₁ _ h₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases hnbr_in_h h₁ x hx1 with ⟨t₁, rfl⟩
    rcases hnbr_in_h h₂ _ hx2 with ⟨t₂, hEq⟩
    exact hne (Sigma.mk.inj (Sum.inr.inj hEq)).1
  have hcard_h : ∀ h : Fin 5,
      (if h ∉ J then 1
       else if h = hStar then (if hasP h then 1 else 0)
       else (if hasP h then 2 else 1)) ≤ (nbrs h).card := by
    intro h
    dsimp only [nbrs]
    by_cases hJ : h ∈ J
    · simp only [hJ, not_true_eq_false, ↓reduceIte]
      by_cases hhEq : h = hStar
      · simp only [hhEq, ↓reduceIte]
        by_cases hpH : hasP hStar <;> simp [hpH]
      · simp only [hhEq, ↓reduceIte]
        by_cases hpH : hasP h
        · simp only [hpH, ↓reduceIte]
          split_ifs
          · have hne : (Sum.inr ⟨h, a h⟩ : Fin 8 ⊕ AuxVar L) ≠ Sum.inr ⟨h, b h⟩ := fun hEq =>
              hab_ne h hJ (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hEq)).2)
            rw [Finset.card_pair hne]
          · have hne : (Sum.inr ⟨h, b h⟩ : Fin 8 ⊕ AuxVar L) ≠ Sum.inr ⟨h, p h⟩ := fun hEq => by
              have h1 := (hb_mid h hJ).2
              have h2 := (hp_spec h hJ hpH).1
              have h3 := congrArg (fun x => (π'.symm x).val) hEq
              omega
            rw [Finset.card_pair hne]
          · have hne : (Sum.inr ⟨h, a h⟩ : Fin 8 ⊕ AuxVar L) ≠ Sum.inr ⟨h, p h⟩ := fun hEq => by
              have h1 := (ha_mid h hJ).2
              have h2 := (hp_spec h hJ hpH).1
              have h3 := congrArg (fun x => (π'.symm x).val) hEq
              omega
            rw [Finset.card_pair hne]
        · simp only [hpH, ↓reduceIte]
          split_ifs <;> simp
    · simp [hJ]
  have hne_uStar_of_ne : ∀ (h : Fin 5) (t : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root}),
      h ≠ hStar → (π'.symm (Sum.inr ⟨h, t⟩)).val ≠ T := by
    intro h t hhEq hEq
    have hfin : π'.symm (Sum.inr ⟨h, t⟩) = iT := Fin.ext hEq
    have heq : Sum.inr ⟨h, t⟩ = uStar := by simpa [uStar] using congrArg π' hfin
    rcases huStar_case with ⟨hu, _⟩ | ⟨hu, _⟩ <;> rw [hu] at heq
    · exact hhEq (Sigma.mk.inj (Sum.inr.inj heq)).1
    · exact hhEq (Sigma.mk.inj (Sum.inr.inj heq)).1
  have hsub_h : ∀ (h : Fin 5) (y : Fin 8 ⊕ AuxVar L), y ∈ nbrs h →
      (elimGraph G π' T).Adj uStar y := by
    intro h y hy
    dsimp only [nbrs] at hy
    by_cases hJ : h ∈ J
    · simp only [hJ, not_true_eq_false, ↓reduceIte] at hy
      by_cases hhEq : h = hStar
      · subst hhEq
        simp only [↓reduceIte] at hy
        by_cases hpH : hasP h
        · simp only [hpH, ↓reduceIte, Finset.mem_singleton] at hy
          rw [hy]
          rcases hp_spec h hhStar_J hpH with ⟨hp_ge, hap, hbp⟩
          rcases huStar_case with ⟨hu, _⟩ | ⟨hu, _⟩
          · exact hadj_direct _ (lt_of_lt_of_le hT_lt hp_ge) (hu ▸ hap)
          · exact hadj_direct _ (lt_of_lt_of_le hT_lt hp_ge) (hu ▸ hbp)
        · simp only [hpH, ↓reduceIte, Finset.notMem_empty] at hy
      · simp only [hhEq, ↓reduceIte] at hy
        have hT_le_max : T ≤ max (π'.symm (Sum.inr ⟨h, a h⟩)).val (π'.symm (Sum.inr ⟨h, b h⟩)).val :=
          hhStar_min h hJ
        have hne_a : (π'.symm (Sum.inr ⟨h, a h⟩)).val ≠ T := hne_uStar_of_ne h (a h) hhEq
        have hne_b : (π'.symm (Sum.inr ⟨h, b h⟩)).val ≠ T := hne_uStar_of_ne h (b h) hhEq
        by_cases hpH : hasP h
        · simp only [hpH, ↓reduceIte] at hy
          by_cases hboth : T < (π'.symm (Sum.inr ⟨h, a h⟩)).val ∧ T < (π'.symm (Sum.inr ⟨h, b h⟩)).val
          · simp only [hboth] at hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact hadj_of_touchA _ hboth.1 (ha_touch h)
            · rw [Finset.mem_singleton.mp hy']
              exact hadj_of_touchB _ hboth.2 (hb_touch h hJ)
          · simp only [hboth, ↓reduceIte] at hy
            by_cases haLt : (π'.symm (Sum.inr ⟨h, a h⟩)).val < T
            · simp only [haLt, ↓reduceIte] at hy
              have hb_gt : T < (π'.symm (Sum.inr ⟨h, b h⟩)).val := by omega
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact hadj_of_touchB _ hb_gt (hb_touch h hJ)
              · rw [Finset.mem_singleton.mp hy']
                rcases hp_spec h hJ hpH with ⟨hp_ge, hap, _⟩
                exact hadj_of_stepA _ (Sum.inr ⟨h, a h⟩) (lt_of_lt_of_le hT_lt hp_ge) haLt hap.symm (ha_touch h)
            · simp only [haLt, ↓reduceIte] at hy
              have ha_gt : T < (π'.symm (Sum.inr ⟨h, a h⟩)).val := by omega
              have hb_lt : (π'.symm (Sum.inr ⟨h, b h⟩)).val < T := by omega
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact hadj_of_touchA _ ha_gt (ha_touch h)
              · rw [Finset.mem_singleton.mp hy']
                rcases hp_spec h hJ hpH with ⟨hp_ge, _, hbp⟩
                exact hadj_of_stepB _ (Sum.inr ⟨h, b h⟩) (lt_of_lt_of_le hT_lt hp_ge) hb_lt hbp.symm (hb_touch h hJ)
        · simp only [hpH, ↓reduceIte] at hy
          by_cases haGt : T < (π'.symm (Sum.inr ⟨h, a h⟩)).val
          · simp only [haGt, ↓reduceIte, Finset.mem_singleton] at hy
            rw [hy]; exact hadj_of_touchA _ haGt (ha_touch h)
          · simp only [haGt, ↓reduceIte, Finset.mem_singleton] at hy
            have hb_gt : T < (π'.symm (Sum.inr ⟨h, b h⟩)).val := by omega
            rw [hy]; exact hadj_of_touchB _ hb_gt (hb_touch h hJ)
    · simp only [hJ, not_false_eq_true, ↓reduceIte, Finset.mem_singleton] at hy
      rw [hy]
      exact hadj_of_touchA _ (lt_of_lt_of_le hT_lt (ha_out h hJ)) (ha_touch h)
  have hsub_all : Finset.univ.biUnion nbrs ⊆
      Finset.univ.filter fun u => (elimGraph G π' iT.val).Adj (π' iT) u := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨h, _, hyh⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub_h h y hyh⟩
  have hdeg : 8 ≤ elimDegree G π' iT := by
    unfold elimDegree
    calc 8 ≤ ∑ h : Fin 5, (if h ∉ J then 1 else if h = hStar then (if hasP h then 1 else 0)
            else (if hasP h then 2 else 1)) := hcount hStar hhStar_J
      _ ≤ ∑ h : Fin 5, (nbrs h).card := Finset.sum_le_sum fun h _ => hcard_h h
      _ = (Finset.univ.biUnion nbrs).card := (Finset.card_biUnion hdisj).symm
      _ ≤ _ := by convert Finset.card_le_card hsub_all
  exact hdeg.trans (Finset.le_sup (f := elimDegree G π') (Finset.mem_univ iT))

/-- Prefix-step piece invariant for variables `a ∈ {0, 1, 2, 3}` of `critHubStepInstance`. -/
private def CritPrefixPiece (L : PartialSumLifting critHubStepInstance) (a : Fin 4)
    (P : PieceState critHubStepInstance L) : Prop :=
  Sum.inr (0 : Fin 5) ∈ P.boundary ∧
  (∀ v : Fin 8, Sum.inl v ∉ P.boundary) ∧
  (∀ h : Fin 5, (P.sums h).isSome ↔ critInc h ⟨a.val, by omega⟩ = true) ∧
  (∀ (h : Fin 5) (m : {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root}),
    P.sums h = some m →
    (liftedGraph critHubStepInstance L).Adj (Sum.inl ⟨a.val, by omega⟩) (Sum.inr ⟨h, m⟩))

private theorem critPi_lt4 (s : Fin (Fintype.card (Fin 8 ⊕ Fin 5))) (hs : s.val < 4) :
    critPi s = Sum.inl ⟨s.val, by omega⟩ := by
  have : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 := by omega
  rcases this with h | h | h | h
  · have hs' : s = ⟨0, by decide⟩ := Fin.ext h; subst hs'
    exact (by decide : critPi ⟨0, by decide⟩ = Sum.inl 0)
  · have hs' : s = ⟨1, by decide⟩ := Fin.ext h; subst hs'
    exact (by decide : critPi ⟨1, by decide⟩ = Sum.inl 1)
  · have hs' : s = ⟨2, by decide⟩ := Fin.ext h; subst hs'
    exact (by decide : critPi ⟨2, by decide⟩ = Sum.inl 2)
  · have hs' : s = ⟨3, by decide⟩ := Fin.ext h; subst hs'
    exact (by decide : critPi ⟨3, by decide⟩ = Sum.inl 3)

private theorem critInc_pair_cover (a b : Fin 4) (hab : a ≠ b) (h : Fin 5) :
    critInc h ⟨a.val, by omega⟩ = true ∨ critInc h ⟨b.val, by omega⟩ = true := by
  fin_cases a <;> fin_cases b <;> fin_cases h <;> simp_all [critInc]

/-- Merging any two distinct prefix pieces `P_a, P_b` with `closeH = none` produces a piece `M`
open on ALL 5 constraints, touching a connected eliminated component `C ⊆ {inl a, inl b} ∪ em`. -/
private theorem mergePairOfFour {L : PartialSumLifting critHubStepInstance} (hL : L.Valid)
    {a b : Fin 4} (hab : a ≠ b) {Pa Pb M : PieceState critHubStepInstance L}
    {em : List (AuxVar L)}
    (hPa : CritPrefixPiece L a Pa) (hPb : CritPrefixPiece L b Pb)
    (hstep : ValidMergeStep critHubStepInstance L none Pa Pb M em) :
    let C : Set (Fin 8 ⊕ AuxVar L) :=
      {Sum.inl ⟨a.val, by omega⟩, Sum.inl ⟨b.val, by omega⟩} ∪ {x | ∃ u ∈ em, x = Sum.inr u}
    (∀ h : Fin 5, (M.sums h).isSome) ∧
    ((liftedGraph critHubStepInstance L).induce C).Preconnected ∧
    (∀ (h : Fin 5) (m : {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root}),
      M.sums h = some m →
      ∃ c ∈ C, (liftedGraph critHubStepInstance L).Adj (Sum.inr ⟨h, m⟩) c) ∧
    (∀ (h : Fin 5) (m u' : {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root}),
      M.sums h = some m → (⟨h, u'⟩ : AuxVar L) ∈ em →
        nodeDepth (L.tree h) (hL h) m.1 < nodeDepth (L.tree h) (hL h) u'.1) := by
  intro C
  rcases hstep with ⟨_, hsums, hem, _⟩
  let G := liftedGraph critHubStepInstance L
  let xa : Fin 8 ⊕ AuxVar L := Sum.inl ⟨a.val, by omega⟩
  let xb : Fin 8 ⊕ AuxVar L := Sum.inl ⟨b.val, by omega⟩
  have hxaC : xa ∈ C := Or.inl (Or.inl rfl)
  have hxbC : xb ∈ C := Or.inl (Or.inr rfl)
  have h0a : (Pa.sums 0).isSome := (hPa.2.2.1 0).mpr (by dsimp only [critInc]; simp [a.isLt])
  have h0b : (Pb.sums 0).isSome := (hPb.2.2.1 0).mpr (by dsimp only [critInc]; simp [b.isLt])
  rcases Option.isSome_iff_exists.mp h0a with ⟨ma0, hma0⟩
  rcases Option.isSome_iff_exists.mp h0b with ⟨mb0, hmb0⟩
  have h0step := hsums 0
  rw [hma0, hmb0] at h0step
  simp only [reduceCtorEq, ↓reduceIte] at h0step
  rcases h0step with ⟨h0ne, m0, _, hp_a0, hp_b0⟩
  have hma0_em : (⟨0, ma0⟩ : AuxVar L) ∈ em := (hem _).mpr ⟨ma0, mb0, hma0, hmb0, Or.inl rfl⟩
  have hmb0_em : (⟨0, mb0⟩ : AuxVar L) ∈ em := (hem _).mpr ⟨ma0, mb0, hma0, hmb0, Or.inr rfl⟩
  have hma0_C : Sum.inr ⟨0, ma0⟩ ∈ C := Or.inr ⟨⟨0, ma0⟩, hma0_em, rfl⟩
  have hmb0_C : Sum.inr ⟨0, mb0⟩ ∈ C := Or.inr ⟨⟨0, mb0⟩, hmb0_em, rfl⟩
  have hadj_a0 : (G.induce C).Adj ⟨xa, hxaC⟩ ⟨Sum.inr ⟨0, ma0⟩, hma0_C⟩ := hPa.2.2.2 0 ma0 hma0
  have hadj_00 : (G.induce C).Adj ⟨Sum.inr ⟨0, ma0⟩, hma0_C⟩ ⟨Sum.inr ⟨0, mb0⟩, hmb0_C⟩ :=
    ⟨fun hEq => h0ne (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hEq)).2),
      Or.inr ⟨0, m0.1, ⟨rfl, Or.inr hp_a0⟩, ⟨rfl, Or.inr hp_b0⟩⟩⟩
  have hadj_b0 : (G.induce C).Adj ⟨Sum.inr ⟨0, mb0⟩, hmb0_C⟩ ⟨xb, hxbC⟩ := (hPb.2.2.2 0 mb0 hmb0).symm
  have hreach_ab : (G.induce C).Reachable ⟨xb, hxbC⟩ ⟨xa, hxaC⟩ :=
    hadj_b0.symm.reachable.trans (hadj_00.symm.reachable.trans hadj_a0.symm.reachable)
  have hconn : (G.induce C).Preconnected := by
    have hto : ∀ z : C, (G.induce C).Reachable z ⟨xa, hxaC⟩ := by
      rintro ⟨x, hx⟩
      rcases hx with (rfl | rfl) | ⟨u, hu_em, rfl⟩
      · exact Reachable.refl _
      · exact hreach_ab
      · rcases (hem u).mp hu_em with ⟨n₁, n₂, h1, h2, hu_eq | hu_eq⟩
        · have hadj : (G.induce C).Adj ⟨Sum.inr u, Or.inr ⟨u, hu_em, rfl⟩⟩ ⟨xa, hxaC⟩ := by
            change G.Adj (Sum.inr u) xa
            have hu' : u = ⟨u.1, n₁⟩ := Sigma.ext rfl (heq_of_eq hu_eq)
            rw [hu']; exact (hPa.2.2.2 u.1 n₁ h1).symm
          exact hadj.reachable
        · have hadj : (G.induce C).Adj ⟨Sum.inr u, Or.inr ⟨u, hu_em, rfl⟩⟩ ⟨xb, hxbC⟩ := by
            change G.Adj (Sum.inr u) xb
            have hu' : u = ⟨u.1, n₂⟩ := Sigma.ext rfl (heq_of_eq hu_eq)
            rw [hu']; exact (hPb.2.2.2 u.1 n₂ h2).symm
          exact hadj.reachable.trans hreach_ab
    intro z₁ z₂; exact (hto z₁).trans (hto z₂).symm
  refine ⟨?_, hconn, ?_, ?_⟩
  · intro h
    have hk := hsums h
    cases h1 : Pa.sums h <;> cases h2 : Pb.sums h <;> rw [h1, h2] at hk
    · exfalso
      rcases critInc_pair_cover a b hab h with ha_inc | hb_inc
      · have := (hPa.2.2.1 h).mpr ha_inc; rw [h1] at this; simp at this
      · have := (hPb.2.2.1 h).mpr hb_inc; rw [h2] at this; simp at this
    · simp [hk]
    · simp [hk]
    · simp only [reduceCtorEq, ↓reduceIte] at hk
      rcases hk with ⟨_, m, hm, _, _⟩; simp [hm]
  · intro h m hm
    have hk := hsums h
    cases h1 : Pa.sums h with
    | none =>
      cases h2 : Pb.sums h with
      | none => rw [h1, h2] at hk; rw [hk] at hm; cases hm
      | some n₂ =>
        rw [h1, h2] at hk
        have hEq : n₂ = m := Option.some.inj (hk.symm.trans hm)
        subst hEq; exact ⟨xb, hxbC, (hPb.2.2.2 h n₂ h2).symm⟩
    | some n₁ =>
      cases h2 : Pb.sums h with
      | none =>
        rw [h1, h2] at hk
        have hEq : n₁ = m := Option.some.inj (hk.symm.trans hm)
        subst hEq; exact ⟨xa, hxaC, (hPa.2.2.2 h n₁ h1).symm⟩
      | some n₂ =>
        rw [h1, h2] at hk; simp only [reduceCtorEq, ↓reduceIte] at hk
        rcases hk with ⟨_, m', hm', hp1, _⟩
        have hEq : m' = m := Option.some.inj (hm'.symm.trans hm)
        subst hEq
        have hlt := nodeDepth_parent_lt (L.tree h) (hL h) n₁.2
        rw [hp1] at hlt
        have hne : m'.1 ≠ n₁.1 := fun hEq' => by rw [hEq'] at hlt; exact lt_irrefl _ hlt
        have hn1_em : (⟨h, n₁⟩ : AuxVar L) ∈ em := (hem _).mpr ⟨n₁, n₂, h1, h2, Or.inl rfl⟩
        exact ⟨Sum.inr ⟨h, n₁⟩, Or.inr ⟨⟨h, n₁⟩, hn1_em, rfl⟩,
          ⟨fun hEq' => hne (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hEq')).2)),
            Or.inr ⟨h, m'.1, ⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr hp1⟩⟩⟩⟩
  · intro h m u' hm hu_em
    rcases (hem ⟨h, u'⟩).mp hu_em with ⟨n₁, n₂, h1, h2, hu_eq⟩
    dsimp only at h1 h2 hu_eq
    have hk := hsums h
    rw [h1, h2] at hk; simp only [reduceCtorEq, ↓reduceIte] at hk
    rcases hk with ⟨_, m', hm', hp1, hp2⟩
    have hEq : m' = m := Option.some.inj (hm'.symm.trans hm)
    subst hEq
    rcases hu_eq with hu1 | hu2
    · rw [hu1, ← hp1]; exact nodeDepth_parent_lt (L.tree h) (hL h) n₁.2
    · rw [hu2, ← hp2]; exact nodeDepth_parent_lt (L.tree h) (hL h) n₂.2

private theorem crit_caseA_count (e : Fin 4) (hStar : Fin 5) :
    critInc hStar ⟨e.val, by omega⟩ = true →
    8 ≤ ∑ h : Fin 5,
      if ¬ critInc h ⟨e.val, by omega⟩ = true then 1
      else if h = hStar then 1 else 2 := by
  fin_cases e <;> fin_cases hStar <;> decide

/-- Universal `Alg1Execution` lower bound on `(critHubStepInstance, critPi)`:
EVERY valid lifting and elimination schedule produced by `Algorithm 1` has `elimWidth ≥ 8`. -/
theorem alg1_critPi_elimWidth_ge_eight
    (L : PartialSumLifting critHubStepInstance)
    (π' : EliminationOrdering (Fin 8 ⊕ AuxVar L))
    (hL : L.Valid) (hexec : Alg1Execution critHubStepInstance critPi L π') :
    8 ≤ elimWidth (liftedGraph critHubStepInstance L) π' := by
  classical
  rcases hexec with ⟨pieces, stepEmit, h0, hsteps, hflat⟩
  have hprefix : ∀ (s : Fin (Fintype.card (Fin 8 ⊕ Fin 5))) (hs : s.val < 4),
      (∀ q ∈ pieces s.castSucc, ∀ v : Fin 8, Sum.inl v ∉ q.boundary) →
      stepEmit s = [Sum.inl ⟨s.val, by omega⟩] ∧
      ∃ P : PieceState critHubStepInstance L,
        pieces s.succ = P :: pieces s.castSucc ∧ CritPrefixPiece L ⟨s.val, hs⟩ P := by
    intro s hs hprev
    have hv : critPi s = Sum.inl ⟨s.val, by omega⟩ := critPi_lt4 s hs
    have hadj_nil : (pieces s.castSucc).filter (fun p => critPi s ∈ p.boundary) = [] :=
      List.filter_eq_nil_iff.mpr fun q hq => by
        simp only [decide_eq_true_eq, hv]; exact hprev q hq ⟨s.val, by omega⟩
    have hstay_eq : (pieces s.castSucc).filter (fun p => critPi s ∉ p.boundary) = pieces s.castSucc :=
      List.filter_eq_self.mpr fun q hq => by
        simp only [decide_eq_true_eq, hv]; exact hprev q hq ⟨s.val, by omega⟩
    rcases hsteps s with ⟨acc, acc', emMerge, emNode, hmerge, hnode, hbd, hnext⟩
    rw [hadj_nil] at hmerge
    rcases hmerge with ⟨rfl, rfl⟩
    rw [hv] at hnode hbd
    rcases hnode with ⟨hemit, hact, hemNode_mem, _⟩
    have hemNode_nil : emNode = [] := by
      cases emNode with
      | nil => rfl
      | cons a _ => rcases hemNode_mem a List.mem_cons_self with ⟨na, hsome, _⟩; cases hsome
    rw [hemNode_nil] at hemit
    have h0_in : Sum.inr (0 : Fin 5) ∈ acc'.boundary := by
      rw [hbd, Finset.mem_erase, Finset.mem_union]
      refine ⟨by simp, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)⟩
      · rw [critPi_symm_val_inr]; simp; omega
      · exact (varInConstraint_crit_iff 0 ⟨s.val, by omega⟩).mpr (by dsimp only [critInc]; simp [hs])
    have hno_inl : ∀ v : Fin 8, Sum.inl v ∉ acc'.boundary := by
      intro v hv_in
      rw [hbd, Finset.mem_erase, Finset.mem_union] at hv_in
      rcases hv_in.2 with h1 | h2
      · exact Finset.notMem_empty _ h1
      · exact False.elim (Finset.mem_filter.mp h2).2.2
    have hsupp_singleton : ∀ (h : Fin 5) (i : Fin (critHubStepInstance.terms h).length) (u : Fin 8),
        (⟨s.val, by omega⟩ : Fin 8) ∈ ((critHubStepInstance.terms h).get i).supp →
        u ∈ ((critHubStepInstance.terms h).get i).supp → u = ⟨s.val, by omega⟩ := by
      intro h i u hxi hui
      have hmem : (critHubStepInstance.terms h).get i ∈ critHubStepInstance.terms h := List.get_mem _ _
      have hlin : ∃ w : Fin 8, (critHubStepInstance.terms h).get i = linearTerm w := by
        fin_cases h <;> simp only [critHubStepInstance, List.mem_cons, List.not_mem_nil, or_false] at hmem <;>
          rcases hmem with h | h | h | h <;> exact ⟨_, h⟩
      rcases hlin with ⟨w, hw⟩
      rw [hw] at hxi hui
      simp only [linearTerm, Finset.mem_singleton] at hxi hui
      exact hui.trans hxi.symm
    have hact_iff : ∀ h : Fin 5,
        (∃ i : Fin (critHubStepInstance.terms h).length,
          (⟨s.val, by omega⟩ : Fin 8) ∈ ((critHubStepInstance.terms h).get i).supp ∧
          s.val < (critPi.symm (Sum.inr h)).val ∧
          (∀ u ∈ ((critHubStepInstance.terms h).get i).supp, s.val ≤ (critPi.symm (Sum.inl u)).val)) ↔
        critInc h ⟨s.val, by omega⟩ = true := by
      intro h
      constructor
      · rintro ⟨i, hxi, _, _⟩
        exact (varInConstraint_crit_iff h _).mp ⟨(critHubStepInstance.terms h).get i, List.get_mem _ _, hxi⟩
      · intro hinc
        rcases (varInConstraint_crit_iff h _).mpr hinc with ⟨t, ht, hxt⟩
        rcases List.mem_iff_get.mp ht with ⟨i, rfl⟩
        refine ⟨i, hxt, ?_, fun u hu => ?_⟩
        · rw [critPi_symm_val_inr]; split_ifs <;> omega
        · rw [hsupp_singleton h i u hxt hu, critPi_symm_val_inl]; simp [hs]
    refine ⟨by simpa using hemit, acc', ?_, h0_in, hno_inl, ?_, ?_⟩
    · rw [hstay_eq] at hnext
      have hne : acc'.boundary.Nonempty ∨ ∃ h, (acc'.sums h).isSome := Or.inl ⟨Sum.inr 0, h0_in⟩
      simpa [hne] using hnext
    · intro h
      by_cases hinc : critInc h ⟨s.val, by omega⟩ = true
      · rcases (hact h).1 ((hact_iff h).mpr hinc) with ⟨m, hm, _⟩
        simp [hm, hinc]
      · have hnone : acc'.sums h = none := (hact h).2 (fun ha => hinc ((hact_iff h).mp ha))
        simp [hnone, hinc]
    · intro h m hm
      have hinc : critInc h ⟨s.val, by omega⟩ = true := by
        by_contra hno
        have hnone : acc'.sums h = none := (hact h).2 (fun ha => hno ((hact_iff h).mp ha))
        rw [hnone] at hm; cases hm
      rcases (hact_iff h).mpr hinc with ⟨i, hxi, _, hu_le⟩
      rcases (hact h).1 ⟨i, hxi, by rw [critPi_symm_val_inr]; split_ifs <;> omega, hu_le⟩ with
        ⟨m', hm', hass⟩
      have hm_eq : m' = m := Option.some.inj (hm'.symm.trans hm)
      subst hm_eq
      exact ⟨by simp, Or.inr ⟨h, m'.1, ⟨i, hass i hxi hu_le, hxi⟩, ⟨rfl, Or.inl rfl⟩⟩⟩
  let s0 : Fin (Fintype.card (Fin 8 ⊕ Fin 5)) := ⟨0, by decide⟩
  let s1 : Fin (Fintype.card (Fin 8 ⊕ Fin 5)) := ⟨1, by decide⟩
  let s2 : Fin (Fintype.card (Fin 8 ⊕ Fin 5)) := ⟨2, by decide⟩
  let s3 : Fin (Fintype.card (Fin 8 ⊕ Fin 5)) := ⟨3, by decide⟩
  let s4 : Fin (Fintype.card (Fin 8 ⊕ Fin 5)) := ⟨4, by decide⟩
  have hp0_nil : pieces s0.castSucc = [] := h0
  rcases hprefix s0 (by decide) (by rw [hp0_nil]; intro _ h; cases h) with ⟨he0, P0, hp1, hP0⟩
  have hp1' : pieces s1.castSucc = [P0] := by
    rw [show s1.castSucc = s0.succ from rfl, hp1, hp0_nil]
  have hprev1 : ∀ q ∈ pieces s1.castSucc, ∀ v : Fin 8, Sum.inl v ∉ q.boundary := by
    rw [hp1']; intro q hq; rcases List.mem_singleton.mp hq with rfl; exact hP0.2.1
  rcases hprefix s1 (by decide) hprev1 with ⟨he1, P1, hp2, hP1⟩
  have hp2' : pieces s2.castSucc = [P1, P0] := by
    rw [show s2.castSucc = s1.succ from rfl, hp2, hp1']
  have hprev2 : ∀ q ∈ pieces s2.castSucc, ∀ v : Fin 8, Sum.inl v ∉ q.boundary := by
    rw [hp2']; intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'; · exact hP1.2.1
    · rcases List.mem_singleton.mp hq' with rfl; exact hP0.2.1
  rcases hprefix s2 (by decide) hprev2 with ⟨he2, P2, hp3, hP2⟩
  have hp3' : pieces s3.castSucc = [P2, P1, P0] := by
    rw [show s3.castSucc = s2.succ from rfl, hp3, hp2']
  have hprev3 : ∀ q ∈ pieces s3.castSucc, ∀ v : Fin 8, Sum.inl v ∉ q.boundary := by
    rw [hp3']; intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'; · exact hP2.2.1
    · rcases List.mem_cons.mp hq' with rfl | hq''; · exact hP1.2.1
      · rcases List.mem_singleton.mp hq'' with rfl; exact hP0.2.1
  rcases hprefix s3 (by decide) hprev3 with ⟨he3, P3, hp4, hP3⟩
  have hp4' : pieces s4.castSucc = [P3, P2, P1, P0] := by
    rw [show s4.castSucc = s3.succ from rfl, hp4, hp3']
  let P : Fin 4 → PieceState critHubStepInstance L := fun i => match i.val with
    | 0 => P0
    | 1 => P1
    | 2 => P2
    | _ => P3
  have hP_spec : ∀ i : Fin 4, CritPrefixPiece L i (P i) := fun i => by
    fin_cases i; exact hP0; exact hP1; exact hP2; exact hP3
  -- Step `s4`: `critPi s4 = Sum.inr 0`, all 4 pieces are adjacent!
  have hv4 : critPi s4 = Sum.inr 0 := by decide
  have hadj4 : (pieces s4.castSucc).filter (fun p => critPi s4 ∈ p.boundary) = [P3, P2, P1, P0] := by
    rw [hp4', hv4]
    exact List.filter_eq_self.mpr fun q hq => by
      simp only [decide_eq_true_eq]
      rcases List.mem_cons.mp hq with rfl | hq; · exact hP3.1
      rcases List.mem_cons.mp hq with rfl | hq; · exact hP2.1
      rcases List.mem_cons.mp hq with rfl | hq; · exact hP1.1
      rcases List.mem_singleton.mp hq with rfl; exact hP0.1
  rcases hsteps s4 with ⟨acc, _, emMerge, emNode4, hmerge4, hnode4, _, _⟩
  rw [hadj4] at hmerge4
  rcases hmerge4 with ⟨cH, hcH_spec, steps, state, em, hst0, hstN, hst_step, hemMerge⟩
  rw [hv4] at hnode4 hcH_spec
  have he4 : stepEmit s4 = (emMerge ++ emNode4).map Sum.inr := hnode4.1
  -- Length decreases by 1 per merge step, so `steps = 3`
  have hlen_dec : ∀ k : ℕ, (hk : k ≤ steps) → (state ⟨k, Nat.lt_succ_of_le hk⟩).length + k = 4 := by
    intro k
    induction k with
    | zero => intro _; rw [hst0]; rfl
    | succ k ih =>
      intro hk
      rcases hst_step ⟨k, by omega⟩ with ⟨p₁, p₂, m, rest, hp_prev, hp_next, _⟩
      have h1 := hp_prev.length_eq
      have h2 := hp_next.length_eq
      have hcast : (⟨k, by omega⟩ : Fin steps).castSucc = ⟨k, by omega⟩ := rfl
      have hsucc : (⟨k, by omega⟩ : Fin steps).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      rw [hcast] at h1; rw [hsucc] at h2
      have ih' := ih (by omega)
      simp only [List.length_cons] at h1 h2
      omega
  have hsteps3 : steps = 3 := by
    have h := hlen_dec steps le_rfl
    rw [hstN] at h; simp at h; omega
  subst hsteps3
  have hem_split : emMerge = em 0 ++ em 1 ++ em 2 := by
    rw [hemMerge]
    simp [List.finRange, List.append_assoc]
  have hinl4 : ∀ v : Fin 4,
      (Sum.inl ⟨v.val, by omega⟩ : Fin 8 ⊕ AuxVar L) ∈ [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3] :=
    fun v => by fin_cases v <;> simp
  -- Split `hflat` into `[inl 0..3] ++ em 0 ++ em 1 ++ em 2 ++ rest`
  have hfin_split : ∃ tail : List (Fin (Fintype.card (Fin 8 ⊕ Fin 5))),
      List.finRange (Fintype.card (Fin 8 ⊕ Fin 5)) = [s0, s1, s2, s3, s4] ++ tail :=
    ⟨(List.finRange (Fintype.card (Fin 8 ⊕ Fin 5))).drop 5, by decide⟩
  rcases hfin_split with ⟨tail, hfin_eq⟩
  have hflat_split :
      ([Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3] : List (Fin 8 ⊕ AuxVar L)) ++
        (em 0).map Sum.inr ++ (em 1).map Sum.inr ++ (em 2).map Sum.inr ++
        (emNode4.map Sum.inr ++ tail.flatMap stepEmit) =
      (List.finRange (Fintype.card (Fin 8 ⊕ AuxVar L))).map π' := by
    rw [← hflat, hfin_eq, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, he0, he1, he2, he3, he4,
      hem_split, List.map_append, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  -- Step `j = 0`: merges `P a, P b` into `M₀`, leaving `[P c, P d]`
  rcases hst_step ⟨0, by omega⟩ with ⟨p₁, p₂, M₀, rest0, hperm0_in, hperm0_out, hms0⟩
  have hms0' : ValidMergeStep critHubStepInstance L none p₁ p₂ M₀ (em 0) := by
    simpa using hms0
  have hperm0_map : (([3, 2, 1, 0] : List (Fin 4)).map P).Perm (p₁ :: p₂ :: rest0) := by
    rw [show (⟨0, by omega⟩ : Fin 3).castSucc = ⟨0, by omega⟩ from rfl, hst0] at hperm0_in
    simpa [P] using hperm0_in
  rcases exists_perm_of_map_perm P hperm0_map with ⟨ids, hids_perm, hids_eq⟩
  have hids_ex : ∃ a b c d : Fin 4, ids = [a, b, c, d] := by
    have hlen := hids_perm.length_eq
    match ids with
    | [a, b, c, d] => exact ⟨a, b, c, d, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
  rcases hids_ex with ⟨a, b, c, d, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hids_eq
  rcases hids_eq with ⟨rfl, rfl, rfl⟩
  have hids_nd : ([a, b, c, d] : List (Fin 4)).Nodup := hids_perm.nodup_iff.mp (by decide)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hids_nd
  have hab : a ≠ b := hids_nd.1.1
  have hcd : c ≠ d := hids_nd.2.2.1
  have hM0 := mergePairOfFour hL hab (hP_spec a) (hP_spec b) hms0'
  -- Step `j = 1`: merges 2 of `[M₀, P c, P d]` into `M₁`
  rcases hst_step ⟨1, by omega⟩ with ⟨r₁, r₂, M₁, rest1, hperm1_in, hperm1_out, hms1⟩
  have hms1_none : ValidMergeStep critHubStepInstance L none r₁ r₂ M₁ (em 1) := by
    simpa using hms1
  let f3 : Fin 3 → PieceState critHubStepInstance L := fun i => match i.val with
    | 0 => M₀
    | 1 => P c
    | _ => P d
  have hperm1_map : (([0, 1, 2] : List (Fin 3)).map f3).Perm (r₁ :: r₂ :: rest1) := by
    have : ([M₀, P c, P d]).Perm (r₁ :: r₂ :: rest1) := hperm0_out.symm.trans hperm1_in
    simpa [f3] using this
  rcases exists_perm_of_map_perm f3 hperm1_map with ⟨idx3, hidx3_perm, hidx3_eq⟩
  have hidx3_ex : ∃ ix iy iz : Fin 3, idx3 = [ix, iy, iz] := by
    have hlen := hidx3_perm.length_eq
    match idx3 with
    | [ix, iy, iz] => exact ⟨ix, iy, iz, rfl⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen
  rcases hidx3_ex with ⟨ix, iy, iz, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hidx3_eq
  rcases hidx3_eq with ⟨rfl, rfl, rfl⟩
  have hidx3_nd : ([ix, iy, iz] : List (Fin 3)).Nodup := hidx3_perm.nodup_iff.mp (by decide)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hidx3_nd
  -- Split into Case A (`iz ≠ 0`, caterpillar: `M₀` merges with `P e` at `j = 1`) vs Case B (`iz = 0`, balanced at `j = 2`)
  by_cases hiz0 : iz = 0
  · -- **Case B (Balanced):** `{f3 ix, f3 iy} = {P c, P d}`, `f3 iz = M₀`, merged at `j = 2`!
    subst hiz0
    have hix_ne0 : ix ≠ 0 := hidx3_nd.1.2
    have hiy_ne0 : iy ≠ 0 := hidx3_nd.2.1
    have hixy : ix ≠ iy := hidx3_nd.1.1
    have hcd_pair : ∃ c' d' : Fin 4, c' ≠ d' ∧ f3 ix = P c' ∧ f3 iy = P d' := by
      fin_cases ix <;> fin_cases iy
      all_goals try exact absurd rfl hix_ne0
      all_goals try exact absurd rfl hiy_ne0
      all_goals try exact absurd rfl hixy
      · exact ⟨c, d, hcd, rfl, rfl⟩
      · exact ⟨d, c, hcd.symm, rfl, rfl⟩
    rcases hcd_pair with ⟨c', d', hc'd', hfx, hfy⟩
    rw [hfx, hfy] at hms1_none
    have hM1 := mergePairOfFour hL hc'd' (hP_spec c') (hP_spec d') hms1_none
    -- Step `j = 2`: `state 2` is a permutation of `[M₁, M₀]`, so `{M₀, M₁}` merge!
    rcases hst_step ⟨2, by omega⟩ with ⟨q₁, q₂, acc2, rest2, hperm2_in, _, hms2⟩
    have hms2_cH : ValidMergeStep critHubStepInstance L cH q₁ q₂ acc2 (em 2) := by
      simpa using hms2
    have hperm2_pair : ([M₁, M₀]).Perm (q₁ :: q₂ :: rest2) :=
      (by simpa [f3] using hperm1_out : (state ⟨2, by omega⟩).Perm [M₁, M₀]).symm.trans hperm2_in
    let f2 : Fin 2 → PieceState critHubStepInstance L := fun i => if i = 0 then M₁ else M₀
    have hperm2_map : (([0, 1] : List (Fin 2)).map f2).Perm (q₁ :: q₂ :: rest2) := by
      simpa [f2] using hperm2_pair
    rcases exists_perm_of_map_perm f2 hperm2_map with ⟨idx2, hidx2_p, hidx2_eq⟩
    have hidx2_ex : ∃ i1 i2 : Fin 2, idx2 = [i1, i2] := by
      have hlen := hidx2_p.length_eq
      match idx2 with
      | [i1, i2] => exact ⟨i1, i2, rfl⟩
      | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
    rcases hidx2_ex with ⟨i1, i2, rfl⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hidx2_eq
    rcases hidx2_eq with ⟨rfl, rfl, _⟩
    have hi12 : i1 ≠ i2 := by
      have hnd : ([i1, i2] : List (Fin 2)).Nodup := hidx2_p.nodup_iff.mp (by decide)
      simp only [List.nodup_cons, List.mem_singleton] at hnd
      exact hnd.1
    have hms2' : ValidMergeStep critHubStepInstance L cH M₀ M₁ acc2 (em 2) := by
      fin_cases i1 <;> fin_cases i2
      · exact absurd rfl hi12
      · exact validMergeStep_symm (by simpa [f2] using hms2_cH)
      · simpa [f2] using hms2_cH
      · exact absurd rfl hi12
    -- Apply `list_order_of_eq_map_equiv` to `l₁ = [inl 0..3] ++ em 0 ++ em 1`, `l₂ = em 2`
    let l₁ : List (Fin 8 ⊕ AuxVar L) :=
      [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3] ++ (em 0).map Sum.inr ++ (em 1).map Sum.inr
    let l₂ : List (Fin 8 ⊕ AuxVar L) := (em 2).map Sum.inr
    let l₃ : List (Fin 8 ⊕ AuxVar L) := emNode4.map Sum.inr ++ tail.flatMap stepEmit
    have hord := list_order_of_eq_map_equiv (l₁ := l₁) (l₂ := l₂) (l₃ := l₃)
      (by simpa [l₁, l₂, l₃, List.append_assoc] using hflat_split)
    let aNode : (h : Fin 5) → {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root} :=
      fun h => Option.get (M₀.sums h) (hM0.1 h)
    let bNode : (h : Fin 5) → {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root} :=
      fun h => Option.get (M₁.sums h) (hM1.1 h)
    have ha_eq : ∀ h : Fin 5, M₀.sums h = some (aNode h) := fun h => (Option.some_get _).symm
    have hb_eq : ∀ h : Fin 5, M₁.sums h = some (bNode h) := fun h => (Option.some_get _).symm
    have hp_ex : ∀ h : Fin 5, h ≠ 0 →
        ∃ m : {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root},
          acc2.sums h = some m ∧ (L.tree h).parent (aNode h).1 = m.1 ∧
          (L.tree h).parent (bNode h).1 = m.1 := by
      intro h hh0
      have hk := hms2'.2.1 h
      rw [ha_eq h, hb_eq h] at hk
      have hnot_cH : cH ≠ some h := fun hEq => hh0 (Sum.inr.inj (hcH_spec h hEq)).symm
      simpa [hnot_cH] using hk.2
    let pNode : (h : Fin 5) → {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root} :=
      fun h => if hh : h ≠ 0 then (hp_ex h hh).choose else aNode h
    have hC0_lt : ∀ z ∈ ({Sum.inl ⟨a.val, by omega⟩, Sum.inl ⟨b.val, by omega⟩} ∪
        {x | ∃ u ∈ em 0, x = Sum.inr u} : Set (Fin 8 ⊕ AuxVar L)), (π'.symm z).val < l₁.length := by
      intro z hz
      apply hord.2.1
      rcases hz with (rfl | rfl) | ⟨u, hu, rfl⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (hinl4 a))
      · exact List.mem_append_left _ (List.mem_append_left _ (hinl4 b))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩))
    have hC1_lt : ∀ z ∈ ({Sum.inl ⟨c'.val, by omega⟩, Sum.inl ⟨d'.val, by omega⟩} ∪
        {x | ∃ u ∈ em 1, x = Sum.inr u} : Set (Fin 8 ⊕ AuxVar L)), (π'.symm z).val < l₁.length := by
      intro z hz
      apply hord.2.1
      rcases hz with (rfl | rfl) | ⟨u, hu, rfl⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (hinl4 c'))
      · exact List.mem_append_left _ (List.mem_append_left _ (hinl4 d'))
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
    refine elimWidth_ge_of_paired_merge π' (Nat.le_add_right _ _) hord.1
      hC0_lt hC1_lt hM0.2.1 hM1.2.1 Finset.univ ⟨0, Finset.mem_univ _⟩
      aNode bNode (fun h => h ≠ 0) pNode
      (fun h => hM0.2.2.1 h (aNode h) (ha_eq h))
      (fun h _ => hM1.2.2.1 h (bNode h) (hb_eq h))
      (fun h _ => by have hk := hms2'.2.1 h; rw [ha_eq h, hb_eq h] at hk; exact hk.1)
      (fun h _ => by
        have hk := hms2'.2.1 h; rw [ha_eq h, hb_eq h] at hk; dsimp only at hk
        refine ⟨fun hEq => hk.1 (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hEq)).2), Or.inr ?_⟩
        by_cases hc : cH = some h
        · simp only [hc, ↓reduceIte] at hk
          exact ⟨h, (L.tree h).root, ⟨rfl, Or.inr hk.2.2.1⟩, ⟨rfl, Or.inr hk.2.2.2⟩⟩
        · simp only [hc, ↓reduceIte] at hk
          rcases hk.2 with ⟨m, _, hp1, hp2⟩
          exact ⟨h, m.1, ⟨rfl, Or.inr hp1⟩, ⟨rfl, Or.inr hp2⟩⟩)
      (fun h _ => hord.2.2.1 _ (List.mem_map.mpr
        ⟨⟨h, aNode h⟩, (hms2'.2.2.1 _).mpr ⟨aNode h, bNode h, ha_eq h, hb_eq h, Or.inl rfl⟩, rfl⟩))
      (fun h _ => hord.2.2.1 _ (List.mem_map.mpr
        ⟨⟨h, bNode h⟩, (hms2'.2.2.1 _).mpr ⟨aNode h, bNode h, ha_eq h, hb_eq h, Or.inr rfl⟩, rfl⟩))
      (fun h hnot => absurd (Finset.mem_univ h) hnot)
      (fun h _ hh0 => by
        have hps := (hp_ex h hh0).choose_spec
        have hp_eq : pNode h = (hp_ex h hh0).choose := by
          dsimp only [pNode]; split_ifs; rfl
        rw [hp_eq]
        set pm := (hp_ex h hh0).choose
        have hda : nodeDepth (L.tree h) (hL h) pm.1 < nodeDepth (L.tree h) (hL h) (aNode h).1 := by
          rw [← hps.2.1]; exact nodeDepth_parent_lt (L.tree h) (hL h) (aNode h).2
        have hdb : nodeDepth (L.tree h) (hL h) pm.1 < nodeDepth (L.tree h) (hL h) (bNode h).1 := by
          rw [← hps.2.2]; exact nodeDepth_parent_lt (L.tree h) (hL h) (bNode h).2
        refine ⟨hord.2.2.2 _ ?_ ?_,
          ⟨fun hEq => by
            have := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hEq)).2
            rw [this] at hda; exact lt_irrefl _ hda,
           Or.inr ⟨h, pm.1, ⟨rfl, Or.inr hps.2.1⟩, ⟨rfl, Or.inl rfl⟩⟩⟩,
          ⟨fun hEq => by
            have := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hEq)).2
            rw [this] at hdb; exact lt_irrefl _ hdb,
           Or.inr ⟨h, pm.1, ⟨rfl, Or.inr hps.2.2⟩, ⟨rfl, Or.inl rfl⟩⟩⟩⟩
        · intro hmem
          simp only [l₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hmem
          rcases hmem with ((h1 | ⟨u, hu, hEq⟩) | ⟨u, hu, hEq⟩)
          · rcases h1 with h1 | h1 | h1 | h1 <;> cases h1
          · have hu_eq : u = ⟨h, pm⟩ := Sum.inr.inj hEq
            have hlt := hM0.2.2.2 h (aNode h) pm (ha_eq h) (hu_eq ▸ hu)
            omega
          · have hu_eq : u = ⟨h, pm⟩ := Sum.inr.inj hEq
            have hlt := hM1.2.2.2 h (bNode h) pm (hb_eq h) (hu_eq ▸ hu)
            omega
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨u, hu, hEq⟩
          have hu_eq : u = ⟨h, pm⟩ := Sum.inr.inj hEq
          subst hu_eq
          rcases (hms2'.2.2.1 ⟨h, pm⟩).mp hu with ⟨n₁, n₂, h1, h2, hor⟩
          dsimp only at h1 h2 hor
          have hn1 : n₁ = aNode h := Option.some.inj (h1.symm.trans (ha_eq h))
          have hn2 : n₂ = bNode h := Option.some.inj (h2.symm.trans (hb_eq h))
          rcases hor with heq1 | heq2
          · rw [heq1, hn1] at hda; exact lt_irrefl _ hda
          · rw [heq2, hn2] at hdb; exact lt_irrefl _ hdb)
      (fun hStar _ => by fin_cases hStar <;> decide)
  · -- **Case A (Caterpillar):** `iz ≠ 0`, so `M₀` merges with `P e` (`e ∈ {c, d}`) at step `j = 1`!
    have he_ex : ∃ e : Fin 4, ValidMergeStep critHubStepInstance L none M₀ (P e) M₁ (em 1) := by
      have hixy : ix ≠ iy := hidx3_nd.1.1
      have hixz : ix ≠ iz := hidx3_nd.1.2
      have hiyz : iy ≠ iz := hidx3_nd.2.1
      fin_cases ix <;> fin_cases iy <;> fin_cases iz
      all_goals try exact absurd rfl hiz0
      all_goals try exact absurd rfl hixy
      all_goals try exact absurd rfl hixz
      all_goals try exact absurd rfl hiyz
      · exact ⟨c, by simpa [f3] using hms1_none⟩
      · exact ⟨d, by simpa [f3] using hms1_none⟩
      · exact ⟨c, validMergeStep_symm (by simpa [f3] using hms1_none)⟩
      · exact ⟨d, validMergeStep_symm (by simpa [f3] using hms1_none)⟩
    rcases he_ex with ⟨e, hms1'⟩
    let l₁ : List (Fin 8 ⊕ AuxVar L) :=
      [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3] ++ (em 0).map Sum.inr
    let l₂ : List (Fin 8 ⊕ AuxVar L) := (em 1).map Sum.inr
    let l₃ : List (Fin 8 ⊕ AuxVar L) :=
      (em 2).map Sum.inr ++ (emNode4.map Sum.inr ++ tail.flatMap stepEmit)
    have hord := list_order_of_eq_map_equiv (l₁ := l₁) (l₂ := l₂) (l₃ := l₃)
      (by simpa [l₁, l₂, l₃, List.append_assoc] using hflat_split)
    let J : Finset (Fin 5) := Finset.univ.filter fun h : Fin 5 => critInc h ⟨e.val, by omega⟩ = true
    have hJ_ne : J.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [critInc]; simp [e.isLt]⟩⟩
    let aNode : (h : Fin 5) → {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root} :=
      fun h => Option.get (M₀.sums h) (hM0.1 h)
    have ha_eq : ∀ h : Fin 5, M₀.sums h = some (aNode h) := fun h => (Option.some_get _).symm
    have hb_isSome : ∀ h ∈ J, ((P e).sums h).isSome := fun h hJ =>
      ((hP_spec e).2.2.1 h).mpr (Finset.mem_filter.mp hJ).2
    let bNode : (h : Fin 5) → {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root} :=
      fun h => if hJ : h ∈ J then Option.get ((P e).sums h) (hb_isSome h hJ) else aNode h
    have hb_eq : ∀ h ∈ J, (P e).sums h = some (bNode h) := fun h hJ => by
      simp [bNode, hJ]
    have hp_ex : ∀ h ∈ J,
        ∃ m : {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root},
          M₁.sums h = some m ∧ (L.tree h).parent (aNode h).1 = m.1 ∧
          (L.tree h).parent (bNode h).1 = m.1 := by
      intro h hJ
      have hk := hms1'.2.1 h
      rw [ha_eq h, hb_eq h hJ] at hk
      simpa using hk.2
    let pNode : (h : Fin 5) → {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root} :=
      fun h => if hJ : h ∈ J then (hp_ex h hJ).choose else aNode h
    have hC0_lt : ∀ z ∈ ({Sum.inl ⟨a.val, by omega⟩, Sum.inl ⟨b.val, by omega⟩} ∪
        {x | ∃ u ∈ em 0, x = Sum.inr u} : Set (Fin 8 ⊕ AuxVar L)), (π'.symm z).val < l₁.length := by
      intro z hz
      apply hord.2.1
      rcases hz with (rfl | rfl) | ⟨u, hu, rfl⟩
      · exact List.mem_append_left _ (hinl4 a)
      · exact List.mem_append_left _ (hinl4 b)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
    have hSe_lt : ∀ z ∈ ({Sum.inl ⟨e.val, by omega⟩} : Set (Fin 8 ⊕ AuxVar L)), (π'.symm z).val < l₁.length := by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]
      exact hord.2.1 _ (List.mem_append_left _ (hinl4 e))
    have hSe_conn : ((liftedGraph critHubStepInstance L).induce
        ({Sum.inl ⟨e.val, by omega⟩} : Set (Fin 8 ⊕ AuxVar L))).Preconnected := fun u v => by
      have : u = v := Subtype.ext (u.2.trans v.2.symm); rw [this]
    refine elimWidth_ge_of_paired_merge π' (Nat.le_add_right _ _) hord.1
      hC0_lt hSe_lt hM0.2.1 hSe_conn J hJ_ne
      aNode bNode (fun _ => True) pNode
      (fun h => hM0.2.2.1 h (aNode h) (ha_eq h))
      (fun h hJ => ⟨Sum.inl ⟨e.val, by omega⟩, rfl, ((hP_spec e).2.2.2 h (bNode h) (hb_eq h hJ)).symm⟩)
      (fun h hJ => by have hk := hms1'.2.1 h; rw [ha_eq h, hb_eq h hJ] at hk; exact hk.1)
      (fun h hJ => by
        have hk := hms1'.2.1 h; rw [ha_eq h, hb_eq h hJ] at hk
        simp only [reduceCtorEq, ↓reduceIte] at hk
        rcases hk.2 with ⟨m, _, hp1, hp2⟩
        exact ⟨fun hEq => hk.1 (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hEq)).2),
          Or.inr ⟨h, m.1, ⟨rfl, Or.inr hp1⟩, ⟨rfl, Or.inr hp2⟩⟩⟩)
      (fun h hJ => hord.2.2.1 _ (List.mem_map.mpr
        ⟨⟨h, aNode h⟩, (hms1'.2.2.1 _).mpr ⟨aNode h, bNode h, ha_eq h, hb_eq h hJ, Or.inl rfl⟩, rfl⟩))
      (fun h hJ => hord.2.2.1 _ (List.mem_map.mpr
        ⟨⟨h, bNode h⟩, (hms1'.2.2.1 _).mpr ⟨aNode h, bNode h, ha_eq h, hb_eq h hJ, Or.inr rfl⟩, rfl⟩))
      (fun h hnotJ => by
        have hPnone : (P e).sums h = none := by
          cases hPe : (P e).sums h with
          | none => rfl
          | some _ =>
            exfalso; apply hnotJ
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hP_spec e).2.2.1 h).mp (by simp [hPe])⟩
        refine hord.2.2.2 _ ?_ ?_
        · intro hmem
          simp only [l₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hmem
          rcases hmem with h1 | ⟨u, hu, hEq⟩
          · rcases h1 with h1 | h1 | h1 | h1 <;> cases h1
          · have hu_eq : u = ⟨h, aNode h⟩ := Sum.inr.inj hEq
            exact lt_irrefl _ (hM0.2.2.2 h (aNode h) (aNode h) (ha_eq h) (hu_eq ▸ hu))
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨u, hu, hEq⟩
          have hu_eq : u = ⟨h, aNode h⟩ := Sum.inr.inj hEq
          subst hu_eq
          rcases (hms1'.2.2.1 ⟨h, aNode h⟩).mp hu with ⟨_, _, _, h2, _⟩
          dsimp only at h2
          rw [hPnone] at h2; cases h2)
      (fun h hJ _ => by
        have hps := (hp_ex h hJ).choose_spec
        have hp_eq : pNode h = (hp_ex h hJ).choose := by simp only [pNode, hJ, ↓reduceDIte]
        rw [hp_eq]
        set pm := (hp_ex h hJ).choose
        have hda : nodeDepth (L.tree h) (hL h) pm.1 < nodeDepth (L.tree h) (hL h) (aNode h).1 := by
          rw [← hps.2.1]; exact nodeDepth_parent_lt (L.tree h) (hL h) (aNode h).2
        have hdb : nodeDepth (L.tree h) (hL h) pm.1 < nodeDepth (L.tree h) (hL h) (bNode h).1 := by
          rw [← hps.2.2]; exact nodeDepth_parent_lt (L.tree h) (hL h) (bNode h).2
        refine ⟨hord.2.2.2 _ ?_ ?_,
          ⟨fun hEq => by
            have := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hEq)).2
            rw [this] at hda; exact lt_irrefl _ hda,
           Or.inr ⟨h, pm.1, ⟨rfl, Or.inr hps.2.1⟩, ⟨rfl, Or.inl rfl⟩⟩⟩,
          ⟨fun hEq => by
            have := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hEq)).2
            rw [this] at hdb; exact lt_irrefl _ hdb,
           Or.inr ⟨h, pm.1, ⟨rfl, Or.inr hps.2.2⟩, ⟨rfl, Or.inl rfl⟩⟩⟩⟩
        · intro hmem
          simp only [l₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hmem
          rcases hmem with h1 | ⟨u, hu, hEq⟩
          · rcases h1 with h1 | h1 | h1 | h1 <;> cases h1
          · have hu_eq : u = ⟨h, pm⟩ := Sum.inr.inj hEq
            have hlt := hM0.2.2.2 h (aNode h) pm (ha_eq h) (hu_eq ▸ hu)
            omega
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨u, hu, hEq⟩
          have hu_eq : u = ⟨h, pm⟩ := Sum.inr.inj hEq
          subst hu_eq
          rcases (hms1'.2.2.1 ⟨h, pm⟩).mp hu with ⟨n₁, n₂, h1, h2, hor⟩
          dsimp only at h1 h2 hor
          have hn1 : n₁ = aNode h := Option.some.inj (h1.symm.trans (ha_eq h))
          have hn2 : n₂ = bNode h := Option.some.inj (h2.symm.trans (hb_eq h hJ))
          rcases hor with heq1 | heq2
          · rw [heq1, hn1] at hda; exact lt_irrefl _ hda
          · rw [heq2, hn2] at hdb; exact lt_irrefl _ hdb)
      (fun hStar hhStar => by
        have h := crit_caseA_count e hStar (Finset.mem_filter.mp hhStar).2
        simpa only [J, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte] using h)

private theorem gcl_eq_eight_of_bounds {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {π : EliminationOrdering (V ⊕ K)}
    (L : PartialSumLifting I) (π' : EliminationOrdering (V ⊕ AuxVar L))
    (hL : L.Valid) (hgcl : GCLExecution I π L π')
    (hle : elimWidth (liftedGraph I L) π' ≤ 2 * 4)
    (hge : 8 ≤ elimWidth (liftedGraph I L) π') :
    ∃ (L₀ : PartialSumLifting I) (π₀ : EliminationOrdering (V ⊕ AuxVar L₀)),
      L₀.Valid ∧ GCLExecution I π L₀ π₀ ∧ elimWidth (liftedGraph I L₀) π₀ = 8 :=
  ⟨L, π', hL, hgcl, le_antisymm hle hge⟩

/-- **Main Theorem 2d (`w = 4, k = 5` local merge barrier):** exact `TreewidthEq localBarrierGraph 8`,
valid `critHubStepInstance`, width-4 ordering `critPi`, universal `Alg1Execution ≥ 8` barrier,
and sharp `GCLExecution = 8` attainment. -/
theorem mainTheorem2d_barrier :
    TreewidthEq localBarrierGraph 8 ∧ critHubStepInstance.Valid ∧
    ∃ (π : EliminationOrdering (Fin 8 ⊕ Fin 5)),
      elimWidth (hubGraph critHubStepInstance) π = 4 ∧
      (∀ (L : PartialSumLifting critHubStepInstance)
         (π' : EliminationOrdering (Fin 8 ⊕ AuxVar L)),
        L.Valid → Alg1Execution critHubStepInstance π L π' →
        8 ≤ elimWidth (liftedGraph critHubStepInstance L) π') ∧
      (∃ (L : PartialSumLifting critHubStepInstance)
         (π' : EliminationOrdering (Fin 8 ⊕ AuxVar L)),
        L.Valid ∧ GCLExecution critHubStepInstance π L π' ∧
        elimWidth (liftedGraph critHubStepInstance L) π' = 8) := by
  refine ⟨treewidthEq_localBarrierGraph, critHubStepInstance_valid, critPi, elimWidth_critPi,
    alg1_critPi_elimWidth_ge_eight, ?_⟩
  exact gcl_eq_eight_of_bounds
    (finalizeLifting critHubStepInstance critHubStepInstance_valid critPi (gclPolicy (Fin 8) (Fin 5)))
    (finalizeOrdering critHubStepInstance critHubStepInstance_valid critPi (gclPolicy (Fin 8) (Fin 5)))
    (finalizeLifting_valid critHubStepInstance critHubStepInstance_valid critPi (gclPolicy (Fin 8) (Fin 5)))
    (gclPolicy_exec critHubStepInstance critHubStepInstance_valid critPi)
    (gclPolicy_elimWidth_le_two_mul critHubStepInstance critHubStepInstance_valid critPi
      4 (by omega) (le_of_eq elimWidth_critPi))
    (alg1_critPi_elimWidth_ge_eight _ _
      (finalizeLifting_valid critHubStepInstance critHubStepInstance_valid critPi (gclPolicy (Fin 8) (Fin 5)))
      (gclExecution_to_alg1Execution (gclPolicy_exec critHubStepInstance critHubStepInstance_valid critPi)))

/-- Full proof of **Main Theorem 2** (`2a`–`2d`), closing `MainTheorem2Spec`. -/
theorem mainTheorem2_proof : MainTheorem2Spec := by
  refine ⟨?_, ?_, ?_, mainTheorem2c_ge2, mainTheorem2c_one, mainTheorem2d_barrier⟩
  · intro V K _ _ _ _ I w π hI hw
    exact mainTheorem2a_alg1 I w π hI hw
  · intro V K _ _ I w hI htw
    exact mainTheorem2a_treewidth I w hI htw
  · intro V K _ _ _ _ I w π hI hw
    exact mainTheorem2b_gcl I w π hI hw

end

end LiftedTreewidth
