module

public import LiftedTreewidth.Main2cd
/-!
# Module 10: Star Exact Lifted Width & `Alg. 1` / `GCL` Suboptimality (`LiftedTreewidth/Star.lean`)

Proves:
- **Main Theorem 3a (`Open Problem 2`, exact star optimal lifted width):**
  for all `1 ≤ k` and `max 3 (k + 1) ≤ m`, `(starInstance m k).Valid`,
  `TreewidthEq (hubGraph (starInstance m k)) (k + 1)`, and
  `OptimalLiftedWidthEq (starInstance m k) (k + 2)` (via direct `K_{k+3}` minor and
  explicit leaf-to-leaf running-sum lifting `starRunningLifting`).
- **Main Theorem 3b(i) (universal `Alg. 1` / `GCL` closed-form suboptimality):**
  for all `2 ≤ k` and `k + 1 ≤ m`, every `Alg1Execution` on `starInstance m k` has
  `elimWidth ≥ min (m + 1) (2 * k)`, and `GCLExecution` attains `min (m + 1) (2 * k)`.
-/

namespace LiftedTreewidth

@[expose] public section

open Finset SimpleGraph

/-! ### 1. `starInstance` Basic API -/

theorem starInstance_valid (m k : ℕ) : (starInstance m k).Valid := by
  refine couplingInstance_valid_of_linear (starInstance m k) ?_ ?_
  · intro h
    simp [starInstance]
  · intro h t ht
    simp only [starInstance, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at ht
    rcases ht with rfl | ⟨i, rfl⟩
    · exact ⟨starCenter, 1, rfl⟩
    · exact ⟨starLeaf i, 1, rfl⟩

theorem starCoreGraph_adj_iff {m : ℕ} (u v : StarVert m) :
    (starInstance m 0).coreGraph.Adj u v ↔
      (u = starCenter ∧ ∃ i : Fin m, v = starLeaf i) ∨
      (v = starCenter ∧ ∃ i : Fin m, u = starLeaf i) := by
  simp only [starInstance, SimpleGraph.fromRel_adj]
  cases u with
  | inl u =>
    cases u
    cases v with
    | inl v => cases v; simp [starCoreRel, starCenter, starLeaf]
    | inr j => simp [starCoreRel, starCenter, starLeaf]
  | inr i =>
    cases v with
    | inl v => cases v; simp [starCoreRel, starCenter, starLeaf]
    | inr j => simp [starCoreRel, starCenter, starLeaf]

theorem starCoreGraph_adj_center_leaf {m k : ℕ} (i : Fin m) :
    (starInstance m k).coreGraph.Adj starCenter (starLeaf i) := by
  simp [starInstance, SimpleGraph.fromRel_adj, starCoreRel, starCenter, starLeaf]

theorem starCoreGraph_not_adj_leaf_leaf {m k : ℕ} (i j : Fin m) :
    ¬ (starInstance m k).coreGraph.Adj (starLeaf i) (starLeaf j) := by
  simp [starInstance, SimpleGraph.fromRel_adj, starCoreRel, starLeaf]

theorem varInConstraint_star {m k : ℕ} (h : Fin k) (v : StarVert m) :
    varInConstraint (starInstance m k) h v := by
  cases v with
  | inl u =>
    cases u
    refine ⟨linearTerm starCenter, by simp [starInstance], by simp [linearTerm, starCenter]⟩
  | inr i =>
    refine ⟨linearTerm (starLeaf i), ?_, by simp [linearTerm, starLeaf]⟩
    simp only [starInstance, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
    exact Or.inr ⟨i, rfl⟩

theorem star_terms_length (m k : ℕ) (h : Fin k) :
    ((starInstance m k).terms h).length = m + 1 := by
  simp [starInstance]

theorem star_terms_get_zero {m k : ℕ} (h : Fin k) (h0 : 0 < ((starInstance m k).terms h).length) :
    ((starInstance m k).terms h).get ⟨0, h0⟩ = linearTerm starCenter := by
  simp [starInstance]

theorem star_terms_get_succ {m k : ℕ} (h : Fin k) (i : Fin m)
    (hi : i.val + 1 < ((starInstance m k).terms h).length) :
    ((starInstance m k).terms h).get ⟨i.val + 1, hi⟩ = linearTerm (starLeaf i) := by
  simp only [starInstance, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_map,
    List.getElem_finRange, Fin.cast_mk, Fin.eta]

/-! ### 2. Exact Hub Graph Treewidth `TreewidthEq (hubGraph (starInstance m k)) (k + 1)` -/

theorem hasTreewidthLe_hubGraph_star (k m : ℕ) (hm : 1 ≤ m) :
    HasTreewidthLe (hubGraph (starInstance m k)) (k + 1) := by
  classical
  let bag : Fin m → Finset (StarVert m ⊕ Fin k) := fun i =>
    insert (Sum.inl starCenter) (insert (Sum.inl (starLeaf i))
      (Finset.univ.image (fun h : Fin k => (Sum.inr h : StarVert m ⊕ Fin k))))
  refine hasTreewidthLe_of_pathTD (by omega : 0 < m) bag ?_ ?_ ?_ ?_
  · intro x
    cases x with
    | inl v =>
      cases v with
      | inl u => cases u; exact ⟨⟨0, by omega⟩, by simp [bag, starCenter]⟩
      | inr i => exact ⟨i, by simp [bag, starLeaf]⟩
    | inr h =>
      exact ⟨⟨0, by omega⟩, by simp [bag]⟩
  · intro x y hadj
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        have hcore : (starInstance m 0).coreGraph.Adj u v := hadj
        rw [starCoreGraph_adj_iff] at hcore
        rcases hcore with ⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩
        · exact ⟨i, by simp [bag], by simp [bag]⟩
        · exact ⟨i, by simp [bag], by simp [bag]⟩
      | inr h =>
        cases u with
        | inl u => cases u; exact ⟨⟨0, by omega⟩, by simp [bag, starCenter], by simp [bag]⟩
        | inr i => exact ⟨i, by simp [bag, starLeaf], by simp [bag]⟩
    | inr h =>
      cases y with
      | inl v =>
        cases v with
        | inl u => cases u; exact ⟨⟨0, by omega⟩, by simp [bag], by simp [bag, starCenter]⟩
        | inr i => exact ⟨i, by simp [bag], by simp [bag, starLeaf]⟩
      | inr _ => exact False.elim hadj
  · intro x i j l hij hjl hxi hxl
    cases x with
    | inl v =>
      cases v with
      | inl u => cases u; simp [bag, starCenter]
      | inr idx =>
        simp only [bag, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
          Sum.inl.injEq, starLeaf, starCenter, reduceCtorEq, false_or, Sum.inr.injEq,
          exists_false, or_false] at hxi hxl ⊢
        have h1 : idx = i := hxi
        have h2 : idx = l := hxl
        have hil : i = l := h1.symm.trans h2
        have : j = i := le_antisymm (hil ▸ hjl) hij
        exact h1.trans this.symm
    | inr h => simp [bag]
  · intro i
    have hcard : (bag i).card ≤ 1 + (1 + (Finset.univ.image
        (fun h : Fin k => (Sum.inr h : StarVert m ⊕ Fin k))).card) := by
      calc (bag i).card
          ≤ (insert (Sum.inl (starLeaf i))
              (Finset.univ.image (fun h : Fin k => (Sum.inr h : StarVert m ⊕ Fin k)))).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ((Finset.univ.image (fun h : Fin k => (Sum.inr h : StarVert m ⊕ Fin k))).card + 1) + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 1 + (1 + (Finset.univ.image (fun h : Fin k => (Sum.inr h : StarVert m ⊕ Fin k))).card) := by
            omega
    have himg : (Finset.univ.image (fun h : Fin k => (Sum.inr h : StarVert m ⊕ Fin k))).card ≤ k := by
      calc (Finset.univ.image (fun h : Fin k => (Sum.inr h : StarVert m ⊕ Fin k))).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
    omega

theorem isMinor_complete_hubGraph_star (k m : ℕ) (hm : k + 1 ≤ m) :
    IsMinor (⊤ : SimpleGraph (Fin (k + 2))) (hubGraph (starInstance m k)) := by
  let branch : Fin (k + 2) → Set (StarVert m ⊕ Fin k) := fun u =>
    if h0 : u.val = 0 then
      {Sum.inl starCenter}
    else if hk : u.val ≤ k then
      {Sum.inr ⟨u.val - 1, by omega⟩, Sum.inl (starLeaf ⟨u.val - 1, by omega⟩)}
    else
      {Sum.inl (starLeaf ⟨k, by omega⟩)}
  refine ⟨⟨branch⟩, ?_, ?_, ?_, ?_⟩
  · intro u
    dsimp only [branch]
    split_ifs with h0 hk
    · exact ⟨Sum.inl starCenter, rfl⟩
    · exact ⟨Sum.inr ⟨u.val - 1, by omega⟩, Or.inl rfl⟩
    · exact ⟨Sum.inl (starLeaf ⟨k, by omega⟩), rfl⟩
  · intro u₁ u₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hmem : ∀ u : Fin (k + 2), x ∈ branch u →
        match x with
        | Sum.inl (Sum.inl ()) => u.val = 0
        | Sum.inl (Sum.inr idx) =>
            (1 ≤ u.val ∧ u.val ≤ k ∧ idx.val = u.val - 1) ∨ (u.val = k + 1 ∧ idx.val = k)
        | Sum.inr h => 1 ≤ u.val ∧ u.val ≤ k ∧ h.val = u.val - 1 := by
      intro u hu
      dsimp only [branch] at hu
      split_ifs at hu with h0 hk
      · simp only [Set.mem_singleton_iff] at hu
        subst hu; exact h0
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact ⟨by omega, hk, rfl⟩
        · exact Or.inl ⟨by omega, hk, rfl⟩
      · simp only [Set.mem_singleton_iff] at hu
        subst hu; exact Or.inr ⟨by omega, rfl⟩
    have h1 := hmem u₁ hx₁
    have h2 := hmem u₂ hx₂
    cases x with
    | inl v =>
      cases v with
      | inl u => cases u; exact hne (Fin.ext (h1.trans h2.symm))
      | inr idx =>
        rcases h1 with ⟨_, _, e1⟩ | ⟨e1, _⟩ <;> rcases h2 with ⟨_, _, e2⟩ | ⟨e2, _⟩ <;>
          exact hne (Fin.ext (by omega))
    | inr h => exact hne (Fin.ext (by omega))
  · intro u
    dsimp only
    by_cases h0 : u.val = 0
    · have hbr : branch u = {Sum.inl starCenter} := by simp only [branch, h0, ↓reduceDIte]
      rw [hbr]
      have : Nonempty ({Sum.inl starCenter} : Set (StarVert m ⊕ Fin k)) := ⟨⟨_, rfl⟩⟩
      exact Connected.mk fun a b => by
        have : a = b := Subtype.ext (a.2.trans b.2.symm); rw [this]
    · by_cases hk : u.val ≤ k
      · set j : Fin k := ⟨u.val - 1, by omega⟩
        set lj : Fin m := ⟨u.val - 1, by omega⟩
        let S : Set (StarVert m ⊕ Fin k) := {Sum.inr j, Sum.inl (starLeaf lj)}
        have hbr : branch u = S := by simp only [branch, h0, hk, ↓reduceDIte, S, j, lj]
        rw [hbr]
        have : Nonempty S := ⟨⟨Sum.inr j, Or.inl rfl⟩⟩
        have hadj : ((hubGraph (starInstance m k)).induce S).Adj
            ⟨Sum.inr j, Or.inl rfl⟩ ⟨Sum.inl (starLeaf lj), Or.inr rfl⟩ :=
          varInConstraint_star j (starLeaf lj)
        refine Connected.mk fun a b => ?_
        have hto : ∀ z : S, ((hubGraph (starInstance m k)).induce S).Reachable z ⟨Sum.inr j, Or.inl rfl⟩ := by
          rintro ⟨v, hv⟩
          rcases hv with rfl | rfl
          · exact Reachable.refl _
          · exact hadj.symm.reachable
        exact (hto a).trans (hto b).symm
      · have hbr : branch u = {Sum.inl (starLeaf ⟨k, by omega⟩)} := by
          simp only [branch, h0, hk, ↓reduceDIte]
        rw [hbr]
        have : Nonempty ({Sum.inl (starLeaf ⟨k, by omega⟩)} : Set (StarVert m ⊕ Fin k)) := ⟨⟨_, rfl⟩⟩
        exact Connected.mk fun a b => by
          have : a = b := Subtype.ext (a.2.trans b.2.symm); rw [this]
  · intro u₁ u₂ hadj
    have hne : u₁ ≠ u₂ := hadj
    have hlt_case : ∀ a b : Fin (k + 2), a.val < b.val →
        ∃ v₁ ∈ branch a, ∃ v₂ ∈ branch b, (hubGraph (starInstance m k)).Adj v₁ v₂ := by
      intro a b hab
      by_cases ha0 : a.val = 0
      · have hb0 : b.val ≠ 0 := by omega
        by_cases hbk : b.val ≤ k
        · refine ⟨Sum.inl starCenter, by simp only [branch, ha0, ↓reduceDIte]; rfl,
            Sum.inr ⟨b.val - 1, by omega⟩, by simp only [branch, hb0, hbk, ↓reduceDIte]; exact Or.inl rfl,
            varInConstraint_star _ starCenter⟩
        · refine ⟨Sum.inl starCenter, by simp only [branch, ha0, ↓reduceDIte]; rfl,
            Sum.inl (starLeaf ⟨k, by omega⟩), by simp only [branch, hb0, hbk, ↓reduceDIte]; rfl,
            starCoreGraph_adj_center_leaf (k := k) _⟩
      · have hak : a.val ≤ k := by omega
        have hb0 : b.val ≠ 0 := by omega
        by_cases hbk : b.val ≤ k
        · refine ⟨Sum.inl (starLeaf ⟨a.val - 1, by omega⟩),
            by simp only [branch, ha0, hak, ↓reduceDIte]; exact Or.inr rfl,
            Sum.inr ⟨b.val - 1, by omega⟩,
            by simp only [branch, hb0, hbk, ↓reduceDIte]; exact Or.inl rfl,
            varInConstraint_star _ _⟩
        · refine ⟨Sum.inr ⟨a.val - 1, by omega⟩,
            by simp only [branch, ha0, hak, ↓reduceDIte]; exact Or.inl rfl,
            Sum.inl (starLeaf ⟨k, by omega⟩),
            by simp only [branch, hb0, hbk, ↓reduceDIte]; rfl,
            varInConstraint_star _ _⟩
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hlt_case u₁ u₂ hlt
    · rcases hlt_case u₂ u₁ hgt with ⟨v₂, hv₂, v₁, hv₁, h⟩
      exact ⟨v₁, hv₁, v₂, hv₂, h.symm⟩

theorem treewidthEq_hubGraph_star (k m : ℕ) (hm : k + 1 ≤ m) :
    TreewidthEq (hubGraph (starInstance m k)) (k + 1) := by
  refine ⟨hasTreewidthLe_hubGraph_star k m (by omega), fun w' hw' => ?_⟩
  exact not_hasTreewidthLe_of_complete_minor (isMinor_complete_hubGraph_star k m hm) (by omega)

/-! ### 3. Direct `K_{k+3}` Minor of `liftedGraph (starInstance m k) L` -/

/-- Helper: in any valid lifting `L`, any variable `v ∈ var(h)` is adjacent in `liftedGraph` to
some auxiliary variable of constraint `h`. -/
theorem exists_aux_adj_of_varInConstraint {V K : Type*} {I : CouplingInstance V K}
    {L : PartialSumLifting I} (hL : L.Valid) {h : K} {v : V}
    (hv : varInConstraint I h v) :
    ∃ c : { t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root },
      (liftedGraph I L).Adj (Sum.inl v) (Sum.inr ⟨h, c⟩) := by
  rcases hv with ⟨t, ht_mem, hv_supp⟩
  rcases List.mem_iff_get.mp ht_mem with ⟨i, rfl⟩
  let node := (L.tree h).assign i
  by_cases hroot : node = (L.tree h).root
  · rcases (L.tree h).exists_root_child (hL h) with ⟨c, hc⟩
    exact ⟨c, liftedGraph_adj_of_inNodeClique (by simp) (t := (L.tree h).root)
      ⟨i, hroot, hv_supp⟩ ⟨rfl, Or.inr hc⟩⟩
  · exact ⟨⟨node, hroot⟩, liftedGraph_adj_of_inNodeClique (by simp) (t := node)
      ⟨i, rfl, hv_supp⟩ ⟨rfl, Or.inl rfl⟩⟩

/-- Direct `K_{k+3}` minor of `liftedGraph (starInstance m k) L` for any valid lifting `L`,
`1 ≤ k`, and `max 3 (k + 1) ≤ m`. -/
theorem isMinor_complete_lifted_star (k m : ℕ) (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m)
    (L : PartialSumLifting (starInstance m k)) (hL : L.Valid) :
    IsMinor (⊤ : SimpleGraph (Fin (k + 3))) (liftedGraph (starInstance m k) L) := by
  classical
  have hm3 : 3 ≤ m := le_trans (le_max_left _ _) hm
  have hmk : k + 1 ≤ m := le_trans (le_max_right _ _) hm
  let h0 : Fin k := ⟨0, by omega⟩
  let l0 : StarVert m := starLeaf ⟨0, by omega⟩
  let l1 : StarVert m := starLeaf ⟨1, by omega⟩
  let l2 : StarVert m := starLeaf ⟨2, by omega⟩
  have hterm : ∀ v : StarVert m,
      ∃ i : Fin ((starInstance m k).terms h0).length,
        v ∈ (((starInstance m k).terms h0).get i).supp := by
    intro v
    rcases varInConstraint_star h0 v with ⟨t, ht, hv⟩
    rcases List.mem_iff_get.mp ht with ⟨i, rfl⟩
    exact ⟨i, hv⟩
  let i0 := (hterm l0).choose
  let i1 := (hterm l1).choose
  let i2 := (hterm l2).choose
  have hi0 : l0 ∈ (((starInstance m k).terms h0).get i0).supp := (hterm l0).choose_spec
  have hi1 : l1 ∈ (((starInstance m k).terms h0).get i1).supp := (hterm l1).choose_spec
  have hi2 : l2 ∈ (((starInstance m k).terms h0).get i2).supp := (hterm l2).choose_spec
  let t0 := (L.tree h0).assign i0
  let t1 := (L.tree h0).assign i1
  let t2 := (L.tree h0).assign i2
  let med := (exists_tree_median ((L.tree h0).isTree (hL h0)) t0 t1 t2).choose
  have hmed := (exists_tree_median ((L.tree h0).isTree (hL h0)) t0 t1 t2).choose_spec
  let p0 : (L.tree h0).treeGraph.Path t0 med :=
    ⟨(((L.tree h0).isTree (hL h0)).connected.exists_isPath t0 med).choose,
     (((L.tree h0).isTree (hL h0)).connected.exists_isPath t0 med).choose_spec⟩
  let p1 : (L.tree h0).treeGraph.Path t1 med :=
    ⟨(((L.tree h0).isTree (hL h0)).connected.exists_isPath t1 med).choose,
     (((L.tree h0).isTree (hL h0)).connected.exists_isPath t1 med).choose_spec⟩
  let p2 : (L.tree h0).treeGraph.Path t2 med :=
    ⟨(((L.tree h0).isTree (hL h0)).connected.exists_isPath t2 med).choose,
     (((L.tree h0).isTree (hL h0)).connected.exists_isPath t2 med).choose_spec⟩
  let branch : Fin (k + 3) → Set (StarVert m ⊕ AuxVar L) := fun u =>
    if u.val = 0 then
      {Sum.inl starCenter}
    else if u.val = 1 then
      {x | x = Sum.inl l0 ∨ ∃ c, x = Sum.inr ⟨h0, c⟩ ∧
        s(c.1, (L.tree h0).parent c.1) ∈ p0.1.edges}
    else if u.val = 2 then
      {x | x = Sum.inl l1 ∨ ∃ c, x = Sum.inr ⟨h0, c⟩ ∧
        s(c.1, (L.tree h0).parent c.1) ∈ p1.1.edges}
    else if u.val = 3 then
      {x | x = Sum.inl l2 ∨ ∃ c, x = Sum.inr ⟨h0, c⟩ ∧
        s(c.1, (L.tree h0).parent c.1) ∈ p2.1.edges}
    else if hu : u.val < k + 2 then
      let j : Fin k := ⟨u.val - 3, by omega⟩
      {x : StarVert m ⊕ AuxVar L | x = Sum.inl (starLeaf ⟨u.val - 1, by omega⟩) ∨
        ∃ c : {t : Fin (L.tree j).numNodes // t ≠ (L.tree j).root}, x = Sum.inr ⟨j, c⟩}
    else
      let j : Fin k := ⟨u.val - 3, by omega⟩
      {x : StarVert m ⊕ AuxVar L |
        ∃ c : {t : Fin (L.tree j).numNodes // t ≠ (L.tree j).root}, x = Sum.inr ⟨j, c⟩}
  have hdisj : Pairwise (fun u₁ u₂ => Disjoint (branch u₁) (branch u₂)) := by
    intro u₁ u₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h01 := tree_median_paths_edges_disjoint ((L.tree h0).isTree (hL h0)) hmed.1 p0.2 p1.2
    have h12 := tree_median_paths_edges_disjoint ((L.tree h0).isTree (hL h0)) hmed.2.1 p1.2 p2.2
    have h02 := tree_median_paths_edges_disjoint ((L.tree h0).isTree (hL h0)) hmed.2.2 p0.2 p2.2
    cases x with
    | inl v =>
      have hmem_inl : ∀ u : Fin (k + 3), Sum.inl v ∈ branch u →
          match v with
          | Sum.inl () => u.val = 0
          | Sum.inr idx => u.val = idx.val + 1 := by
        intro u hu
        dsimp only [branch] at hu
        split_ifs at hu with h0u h1u h2u h3u hlt
        · simp only [Set.mem_singleton_iff, Sum.inl.injEq] at hu
          subst hu; exact h0u
        · rcases hu with hu | ⟨_, hu, _⟩
          · have hv := Sum.inl.inj hu; subst hv; dsimp only [l0, starLeaf]; omega
          · exact absurd hu (by simp)
        · rcases hu with hu | ⟨_, hu, _⟩
          · have hv := Sum.inl.inj hu; subst hv; dsimp only [l1, starLeaf]; omega
          · exact absurd hu (by simp)
        · rcases hu with hu | ⟨_, hu, _⟩
          · have hv := Sum.inl.inj hu; subst hv; dsimp only [l2, starLeaf]; omega
          · exact absurd hu (by simp)
        · rcases hu with hu | ⟨_, hu⟩
          · have hv := Sum.inl.inj hu; subst hv; dsimp only [starLeaf]; omega
          · exact absurd hu (by simp)
        · rcases hu with ⟨_, hu⟩; exact absurd hu (by simp)
      have h1 := hmem_inl u₁ hx₁
      have h2 := hmem_inl u₂ hx₂
      cases v with
      | inl u => cases u; exact hne (Fin.ext (h1.trans h2.symm))
      | inr idx => exact hne (Fin.ext (h1.trans h2.symm))
    | inr a =>
      rcases a with ⟨ha, ca⟩
      have hmem_inr : ∀ u : Fin (k + 3), Sum.inr ⟨ha, ca⟩ ∈ branch u →
          (∃ eq : ha = h0,
            (u.val = 1 ∧ s((eq ▸ ca).1, (L.tree h0).parent (eq ▸ ca).1) ∈ p0.1.edges) ∨
            (u.val = 2 ∧ s((eq ▸ ca).1, (L.tree h0).parent (eq ▸ ca).1) ∈ p1.1.edges) ∨
            (u.val = 3 ∧ s((eq ▸ ca).1, (L.tree h0).parent (eq ▸ ca).1) ∈ p2.1.edges)) ∨
          (ha ≠ h0 ∧ u.val = ha.val + 3) := by
        intro u hu
        dsimp only [branch] at hu
        split_ifs at hu with h0u h1u h2u h3u hlt
        · simp only [Set.mem_singleton_iff] at hu; exact absurd hu (by simp)
        · rcases hu with hu | ⟨c, hu, hp⟩
          · exact absurd hu (by simp)
          · have hinj := Sum.inr.inj hu
            rcases Sigma.mk.inj_iff.mp hinj with ⟨rfl, hca⟩
            exact Or.inl ⟨rfl, Or.inl ⟨h1u, (eq_of_heq hca) ▸ hp⟩⟩
        · rcases hu with hu | ⟨c, hu, hp⟩
          · exact absurd hu (by simp)
          · have hinj := Sum.inr.inj hu
            rcases Sigma.mk.inj_iff.mp hinj with ⟨rfl, hca⟩
            exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨h2u, (eq_of_heq hca) ▸ hp⟩)⟩
        · rcases hu with hu | ⟨c, hu, hp⟩
          · exact absurd hu (by simp)
          · have hinj := Sum.inr.inj hu
            rcases Sigma.mk.inj_iff.mp hinj with ⟨rfl, hca⟩
            exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨h3u, (eq_of_heq hca) ▸ hp⟩)⟩
        · rcases hu with hu | ⟨c, hu⟩
          · exact absurd hu (by simp)
          · have hheq : ha = ⟨u.val - 3, by omega⟩ := (Sigma.mk.inj_iff.mp (Sum.inr.inj hu)).1
            have hv : ha.val = u.val - 3 := congrArg Fin.val hheq
            exact Or.inr ⟨fun he => by have := congrArg Fin.val he; simp [h0] at this; omega, by omega⟩
        · rcases hu with ⟨c, hu⟩
          have hheq : ha = ⟨u.val - 3, by omega⟩ := (Sigma.mk.inj_iff.mp (Sum.inr.inj hu)).1
          have hv : ha.val = u.val - 3 := congrArg Fin.val hheq
          exact Or.inr ⟨fun he => by have := congrArg Fin.val he; simp [h0] at this; omega, by omega⟩
      rcases hmem_inr u₁ hx₁ with ⟨eq1, hor1⟩ | ⟨hne0, hv1⟩
      · rcases hmem_inr u₂ hx₂ with ⟨eq2, hor2⟩ | ⟨hne0, _⟩
        · subst eq1
          rcases hor1 with ⟨hu1, hp1⟩ | ⟨hu1, hp1⟩ | ⟨hu1, hp1⟩ <;>
          rcases hor2 with ⟨hu2, hp2⟩ | ⟨hu2, hp2⟩ | ⟨hu2, hp2⟩
          · exact hne (Fin.ext (by omega))
          · exact h01 _ hp1 hp2
          · exact h02 _ hp1 hp2
          · exact h01 _ hp2 hp1
          · exact hne (Fin.ext (by omega))
          · exact h12 _ hp1 hp2
          · exact h02 _ hp2 hp1
          · exact h12 _ hp2 hp1
          · exact hne (Fin.ext (by omega))
        · exact hne0 eq1
      · rcases hmem_inr u₂ hx₂ with ⟨eq2, _⟩ | ⟨_, hv2⟩
        · exact hne0 eq2
        · exact hne (Fin.ext (by omega))
  refine ⟨⟨branch⟩, ?_, hdisj, ?_, ?_⟩
  · intro u
    dsimp only [branch]
    split_ifs
    · exact ⟨Sum.inl starCenter, rfl⟩
    · exact ⟨Sum.inl l0, Or.inl rfl⟩
    · exact ⟨Sum.inl l1, Or.inl rfl⟩
    · exact ⟨Sum.inl l2, Or.inl rfl⟩
    · exact ⟨Sum.inl (starLeaf ⟨u.val - 1, by omega⟩), Or.inl rfl⟩
    · rcases (L.tree ⟨u.val - 3, by omega⟩).exists_root_child (hL _) with ⟨c₀, _⟩
      exact ⟨Sum.inr ⟨⟨u.val - 3, by omega⟩, c₀⟩, c₀, rfl⟩
  · intro u
    dsimp only
    by_cases h0u : u.val = 0
    · have hbr : branch u = {Sum.inl starCenter} := by simp only [branch, h0u, ↓reduceIte]
      rw [hbr]
      have : Nonempty ({Sum.inl starCenter} : Set (StarVert m ⊕ AuxVar L)) := ⟨⟨_, rfl⟩⟩
      exact Connected.mk fun a b => by
        have : a = b := Subtype.ext (a.2.trans b.2.symm); rw [this]
    · by_cases h1u : u.val = 1
      · let S := {x : StarVert m ⊕ AuxVar L | x = Sum.inl l0 ∨
          ∃ c, x = Sum.inr ⟨h0, c⟩ ∧ s(c.1, (L.tree h0).parent c.1) ∈ p0.1.edges}
        have hbr : branch u = S := by dsimp only [branch, S]; split_ifs; rfl
        rw [hbr]
        have hconn := (walk_edgeAux_connected hL h0 p0.1 (S := S) (x₀ := Sum.inl l0)
          (fun c hc => Or.inr ⟨c, rfl, hc⟩) (Or.inl rfl) ⟨i0, rfl, hi0⟩).1
        have : Nonempty S := ⟨⟨Sum.inl l0, Or.inl rfl⟩⟩
        refine Connected.mk fun a b => ?_
        have hto : ∀ z : S, ((liftedGraph (starInstance m k) L).induce S).Reachable z
            ⟨Sum.inl l0, Or.inl rfl⟩ := by
          rintro ⟨v, rfl | ⟨c, rfl, hc⟩⟩
          · exact Reachable.refl _
          · exact hconn c hc
        exact (hto a).trans (hto b).symm
      · by_cases h2u : u.val = 2
        · let S := {x : StarVert m ⊕ AuxVar L | x = Sum.inl l1 ∨
            ∃ c, x = Sum.inr ⟨h0, c⟩ ∧ s(c.1, (L.tree h0).parent c.1) ∈ p1.1.edges}
          have hbr : branch u = S := by dsimp only [branch, S]; split_ifs; rfl
          rw [hbr]
          have hconn := (walk_edgeAux_connected hL h0 p1.1 (S := S) (x₀ := Sum.inl l1)
            (fun c hc => Or.inr ⟨c, rfl, hc⟩) (Or.inl rfl) ⟨i1, rfl, hi1⟩).1
          have : Nonempty S := ⟨⟨Sum.inl l1, Or.inl rfl⟩⟩
          refine Connected.mk fun a b => ?_
          have hto : ∀ z : S, ((liftedGraph (starInstance m k) L).induce S).Reachable z
              ⟨Sum.inl l1, Or.inl rfl⟩ := by
            rintro ⟨v, rfl | ⟨c, rfl, hc⟩⟩
            · exact Reachable.refl _
            · exact hconn c hc
          exact (hto a).trans (hto b).symm
        · by_cases h3u : u.val = 3
          · let S := {x : StarVert m ⊕ AuxVar L | x = Sum.inl l2 ∨
              ∃ c, x = Sum.inr ⟨h0, c⟩ ∧ s(c.1, (L.tree h0).parent c.1) ∈ p2.1.edges}
            have hbr : branch u = S := by dsimp only [branch, S]; split_ifs; rfl
            rw [hbr]
            have hconn := (walk_edgeAux_connected hL h0 p2.1 (S := S) (x₀ := Sum.inl l2)
              (fun c hc => Or.inr ⟨c, rfl, hc⟩) (Or.inl rfl) ⟨i2, rfl, hi2⟩).1
            have : Nonempty S := ⟨⟨Sum.inl l2, Or.inl rfl⟩⟩
            refine Connected.mk fun a b => ?_
            have hto : ∀ z : S, ((liftedGraph (starInstance m k) L).induce S).Reachable z
                ⟨Sum.inl l2, Or.inl rfl⟩ := by
              rintro ⟨v, rfl | ⟨c, rfl, hc⟩⟩
              · exact Reachable.refl _
              · exact hconn c hc
            exact (hto a).trans (hto b).symm
          · by_cases hlt : u.val < k + 2
            · set j : Fin k := ⟨u.val - 3, by omega⟩
              set lf : StarVert m := starLeaf ⟨u.val - 1, by omega⟩
              let S : Set (StarVert m ⊕ AuxVar L) := {x | x = Sum.inl lf ∨ ∃ c, x = Sum.inr ⟨j, c⟩}
              have hbr : branch u = S := by
                simp only [branch, h0u, h1u, h2u, h3u, hlt, ↓reduceIte, ↓reduceDIte, S, j, lf]
              rw [hbr]
              have haux := auxSet_connected hL j
              rcases exists_aux_adj_of_varInConstraint hL (varInConstraint_star j lf) with ⟨c₀, hc₀⟩
              have : Nonempty S := ⟨⟨Sum.inl lf, Or.inl rfl⟩⟩
              have hlift_reach : ∀ c : {t : Fin (L.tree j).numNodes // t ≠ (L.tree j).root},
                  ((liftedGraph (starInstance m k) L).induce S).Reachable
                    ⟨Sum.inr ⟨j, c⟩, Or.inr ⟨c, rfl⟩⟩ ⟨Sum.inr ⟨j, c₀⟩, Or.inr ⟨c₀, rfl⟩⟩ := by
                intro c
                rcases haux.preconnected ⟨Sum.inr ⟨j, c⟩, c, rfl⟩ ⟨Sum.inr ⟨j, c₀⟩, c₀, rfl⟩ with ⟨w⟩
                let f : ((liftedGraph (starInstance m k) L).induce {x | ∃ c, x = Sum.inr ⟨j, c⟩}) →g
                    ((liftedGraph (starInstance m k) L).induce S) :=
                  ⟨fun z => ⟨z.1, Or.inr z.2⟩, fun h => h⟩
                exact ⟨w.map f⟩
              have hto : ∀ z : S, ((liftedGraph (starInstance m k) L).induce S).Reachable z
                  ⟨Sum.inr ⟨j, c₀⟩, Or.inr ⟨c₀, rfl⟩⟩ := by
                rintro ⟨v, rfl | ⟨c, rfl⟩⟩
                · exact (show ((liftedGraph (starInstance m k) L).induce S).Adj
                    ⟨Sum.inl lf, Or.inl rfl⟩ ⟨Sum.inr ⟨j, c₀⟩, Or.inr ⟨c₀, rfl⟩⟩ from hc₀).reachable
                · exact hlift_reach c
              exact Connected.mk fun a b => (hto a).trans (hto b).symm
            · set j : Fin k := ⟨u.val - 3, by omega⟩
              have hbr : branch u = {x | ∃ c, x = Sum.inr ⟨j, c⟩} := by
                simp only [branch, h0u, h1u, h2u, h3u, hlt, ↓reduceIte, ↓reduceDIte, j]
              rw [hbr]
              exact auxSet_connected hL j
  · intro u₁ u₂ hadj
    have hne : u₁ ≠ u₂ := hadj
    have hlt_case : ∀ a b : Fin (k + 3), a.val < b.val →
        ∃ v₁ ∈ branch a, ∃ v₂ ∈ branch b, (liftedGraph (starInstance m k) L).Adj v₁ v₂ := by
      intro a b hab
      have haux_mem : ∀ (u : Fin (k + 3)) (hu : 4 ≤ u.val)
          (c : {t : Fin (L.tree ⟨u.val - 3, by omega⟩).numNodes //
            t ≠ (L.tree ⟨u.val - 3, by omega⟩).root}),
          Sum.inr ⟨⟨u.val - 3, by omega⟩, c⟩ ∈ branch u := by
        intro u hu c
        dsimp only [branch]
        have h0 : u.val ≠ 0 := by omega
        have h1 : u.val ≠ 1 := by omega
        have h2 : u.val ≠ 2 := by omega
        have h3 : u.val ≠ 3 := by omega
        simp only [h0, h1, h2, h3, ↓reduceIte]
        split_ifs
        · exact Or.inr ⟨c, rfl⟩
        · exact ⟨c, rfl⟩
      have hmed_pt : ∀ (u : Fin (k + 3)), (u.val = 1 ∨ u.val = 2 ∨ u.val = 3) →
          ∃ y ∈ branch u, inNodeClique (starInstance m k) L h0 med y := by
        intro u hu
        rcases hu with h1 | h2 | h3
        · have he := (walk_edgeAux_connected hL h0 p0.1 (S := branch u) (x₀ := Sum.inl l0)
            (fun c hc => by dsimp only [branch]; simp only [h1, ↓reduceIte, show ¬(1 = 0) by omega]; exact Or.inr ⟨c, rfl, hc⟩)
            (by dsimp only [branch]; simp only [h1, ↓reduceIte, show ¬(1 = 0) by omega]; exact Or.inl rfl)
            ⟨i0, rfl, hi0⟩).2
          exact he
        · have he := (walk_edgeAux_connected hL h0 p1.1 (S := branch u) (x₀ := Sum.inl l1)
            (fun c hc => by dsimp only [branch]; simp only [h2, ↓reduceIte, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega]; exact Or.inr ⟨c, rfl, hc⟩)
            (by dsimp only [branch]; simp only [h2, ↓reduceIte, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega]; exact Or.inl rfl)
            ⟨i1, rfl, hi1⟩).2
          exact he
        · have he := (walk_edgeAux_connected hL h0 p2.1 (S := branch u) (x₀ := Sum.inl l2)
            (fun c hc => by dsimp only [branch]; simp only [h3, ↓reduceIte, show ¬(3 = 0) by omega, show ¬(3 = 1) by omega, show ¬(3 = 2) by omega]; exact Or.inr ⟨c, rfl, hc⟩)
            (by dsimp only [branch]; simp only [h3, ↓reduceIte, show ¬(3 = 0) by omega, show ¬(3 = 1) by omega, show ¬(3 = 2) by omega]; exact Or.inl rfl)
            ⟨i2, rfl, hi2⟩).2
          exact he
      by_cases ha0 : a.val = 0
      · have hca : Sum.inl starCenter ∈ branch a := by dsimp only [branch]; simp [ha0]
        by_cases hb1 : b.val = 1
        · exact ⟨Sum.inl starCenter, hca, Sum.inl l0, by dsimp only [branch]; simp [hb1],
            ⟨by simp [starCenter, l0, starLeaf], Or.inl (starCoreGraph_adj_center_leaf _)⟩⟩
        · by_cases hb2 : b.val = 2
          · exact ⟨Sum.inl starCenter, hca, Sum.inl l1, by dsimp only [branch]; simp [hb2],
              ⟨by simp [starCenter, l1, starLeaf], Or.inl (starCoreGraph_adj_center_leaf _)⟩⟩
          · by_cases hb3 : b.val = 3
            · exact ⟨Sum.inl starCenter, hca, Sum.inl l2, by dsimp only [branch]; simp [hb3],
                ⟨by simp [starCenter, l2, starLeaf], Or.inl (starCoreGraph_adj_center_leaf _)⟩⟩
            · have hb4 : 4 ≤ b.val := by omega
              rcases exists_aux_adj_of_varInConstraint hL
                (varInConstraint_star ⟨b.val - 3, by omega⟩ starCenter) with ⟨c, hc⟩
              exact ⟨Sum.inl starCenter, hca, Sum.inr ⟨⟨b.val - 3, by omega⟩, c⟩,
                haux_mem b hb4 c, hc⟩
      · by_cases ha3 : a.val ≤ 3
        · by_cases hb3 : b.val ≤ 3
          · have ha_or : a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
            have hb_or : b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by omega
            rcases hmed_pt a ha_or with ⟨ya, hya, hca⟩
            rcases hmed_pt b hb_or with ⟨yb, hyb, hcb⟩
            have hyne : ya ≠ yb := fun heq =>
              Set.disjoint_left.mp (hdisj (fun h => by omega : a ≠ b)) hya (heq ▸ hyb)
            exact ⟨ya, hya, yb, hyb, liftedGraph_adj_of_inNodeClique hyne hca hcb⟩
          · have hb4 : 4 ≤ b.val := by omega
            have hleaf_a : ∃ idx : Fin m, Sum.inl (starLeaf idx) ∈ branch a := by
              by_cases h1 : a.val = 1
              · exact ⟨⟨0, by omega⟩, by dsimp only [branch]; simp [h1, l0]⟩
              · by_cases h2 : a.val = 2
                · exact ⟨⟨1, by omega⟩, by dsimp only [branch]; simp [h2, l1]⟩
                · have h3 : a.val = 3 := by omega
                  exact ⟨⟨2, by omega⟩, by dsimp only [branch]; simp [h3, l2]⟩
            rcases hleaf_a with ⟨idx, hidx⟩
            rcases exists_aux_adj_of_varInConstraint hL
              (varInConstraint_star ⟨b.val - 3, by omega⟩ (starLeaf idx)) with ⟨c, hc⟩
            exact ⟨Sum.inl (starLeaf idx), hidx, Sum.inr ⟨⟨b.val - 3, by omega⟩, c⟩,
              haux_mem b hb4 c, hc⟩
        · have ha4 : 4 ≤ a.val := by omega
          have hb4 : 4 ≤ b.val := by omega
          have halt : a.val < k + 2 := by omega
          have hleaf_a : Sum.inl (starLeaf ⟨a.val - 1, by omega⟩) ∈ branch a := by
            dsimp only [branch]
            have h1 : a.val ≠ 1 := by omega
            have h2 : a.val ≠ 2 := by omega
            have h3 : a.val ≠ 3 := by omega
            simp only [ha0, h1, h2, h3, halt, ↓reduceIte]
            exact Or.inl rfl
          rcases exists_aux_adj_of_varInConstraint hL
            (varInConstraint_star ⟨b.val - 3, by omega⟩ (starLeaf ⟨a.val - 1, by omega⟩)) with ⟨c, hc⟩
          exact ⟨Sum.inl (starLeaf ⟨a.val - 1, by omega⟩), hleaf_a,
            Sum.inr ⟨⟨b.val - 3, by omega⟩, c⟩, haux_mem b hb4 c, hc⟩
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hlt_case u₁ u₂ hlt
    · rcases hlt_case u₂ u₁ hgt with ⟨v₂, hv₂, v₁, hv₁, h⟩
      exact ⟨v₁, hv₁, v₂, hv₂, h.symm⟩

theorem not_hasTreewidthLe_lifted_star (k m w : ℕ) (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m)
    (hw : w < k + 2) (L : PartialSumLifting (starInstance m k)) (hL : L.Valid) :
    ¬ HasTreewidthLe (liftedGraph (starInstance m k) L) w :=
  not_hasTreewidthLe_of_complete_minor (isMinor_complete_lifted_star k m hk hm L hL) (by omega)

/-! ### 4. Leaf-to-Leaf Running-Sum Lifting & Ordering (`Main Thm 3a` Upper Bound) -/

/-- Leaf-to-leaf path summation tree on `starInstance m k` (`0 → 1 → ... → m - 1 = root`). -/
def starRunningTree (m k : ℕ) (hm : 2 ≤ m) (h : Fin k) :
    SummationTree (starInstance m k) h where
  numNodes := m
  root := ⟨m - 1, by omega⟩
  parent t := if ht : t.val + 1 < m then ⟨t.val + 1, ht⟩ else ⟨m - 1, by omega⟩
  assign i :=
    if hi : i.val = 0 then ⟨m - 1, by omega⟩
    else ⟨i.val - 1, by have := lt_of_lt_of_eq i.isLt (star_terms_length m k h); omega⟩

theorem starRunningTree_valid (m k : ℕ) (hm : 2 ≤ m) (h : Fin k) :
    (starRunningTree m k hm h).Valid := by
  refine ⟨hm, ?_, ?_, ?_⟩
  · apply Fin.ext; dsimp only [starRunningTree]; split_ifs
    · omega
    · rfl
  · have hreach : ∀ d : ℕ, ∀ t : Fin (starRunningTree m k hm h).numNodes, t.val + d = m - 1 →
        (starRunningTree m k hm h).parent^[d] t = (starRunningTree m k hm h).root := by
      intro d
      induction d with
      | zero =>
        intro t ht
        exact Fin.ext (show t.val = m - 1 by omega)
      | succ d ih =>
        intro t ht
        rw [Function.iterate_succ_apply]
        have hlt : t.val + 1 < m := by omega
        have hp : (starRunningTree m k hm h).parent t = ⟨t.val + 1, hlt⟩ := by
          apply Fin.ext; simp only [starRunningTree, hlt, ↓reduceDIte]
        rw [hp]
        exact ih ⟨t.val + 1, hlt⟩ (by dsimp only; omega)
    intro t
    have ht_lt : t.val < m := t.isLt
    exact ⟨m - 1 - t.val, hreach (m - 1 - t.val) t (by omega)⟩
  · intro t _
    have ht_lt : t.val < m := t.isLt
    refine ⟨⟨t.val + 1, by rw [star_terms_length]; omega⟩, ?_⟩
    apply Fin.ext
    simp [starRunningTree]

/-- Leaf-to-leaf running-sum lifting `L_run` achieving optimal lifted width `k + 2` on `K_{1, m}`. -/
def starRunningLifting (m k : ℕ) (hm : 2 ≤ m) :
    PartialSumLifting (starInstance m k) where
  tree := starRunningTree m k hm

theorem starRunningLifting_valid (m k : ℕ) (hm : 2 ≤ m) :
    (starRunningLifting m k hm).Valid :=
  fun h => starRunningTree_valid m k hm h

/-- Closed-form elimination position for `starRunningLifting`:
`starLeaf j ↦ j * (k + 1)`, `aux (h, t) ↦ t * (k + 1) + h + 1`, `starCenter ↦ (m - 1) * (k + 1) + 1`. -/
def starRunningPos (m k : ℕ) (hm : 2 ≤ m) :
    StarVert m ⊕ AuxVar (starRunningLifting m k hm) → ℕ
  | Sum.inl (Sum.inl ()) => (m - 1) * (k + 1) + 1
  | Sum.inl (Sum.inr j) => j.val * (k + 1)
  | Sum.inr ⟨h, t⟩ => t.1.val * (k + 1) + h.val + 1

theorem starRunningPos_lt (m k : ℕ) (hm : 2 ≤ m)
    (z : StarVert m ⊕ AuxVar (starRunningLifting m k hm)) :
    starRunningPos m k hm z < (m - 1) * (k + 1) + 2 := by
  cases z with
  | inl v =>
    cases v with
    | inl u => cases u; simp [starRunningPos]
    | inr j =>
      simp only [starRunningPos]
      have hj : j.val ≤ m - 1 := by omega
      have hmul : j.val * (k + 1) ≤ (m - 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) hj
      omega
  | inr a =>
    rcases a with ⟨h, ⟨t, ht⟩⟩
    simp only [starRunningPos]
    have ht_lt : t.val < m := t.isLt
    have ht_ne : t.val ≠ m - 1 := fun heq => ht (Fin.ext heq)
    have ht_le : t.val + 1 ≤ m - 1 := by omega
    have hmul : (t.val + 1) * (k + 1) ≤ (m - 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) ht_le
    rw [Nat.add_mul, one_mul] at hmul
    omega

theorem starRunningPos_inj (m k : ℕ) (hm : 2 ≤ m) :
    Function.Injective (starRunningPos m k hm) := by
  intro x y hxy
  have hdiv : ∀ (q₁ q₂ r₁ r₂ : ℕ), r₁ < k + 1 → r₂ < k + 1 →
      q₁ * (k + 1) + r₁ = q₂ * (k + 1) + r₂ → q₁ = q₂ ∧ r₁ = r₂ := by
    intro q₁ q₂ r₁ r₂ hr₁ hr₂ heq
    have heq' : (k + 1) * q₁ + r₁ = (k + 1) * q₂ + r₂ := by
      rw [Nat.mul_comm _ q₁, Nat.mul_comm _ q₂]; exact heq
    have h1 : ((k + 1) * q₁ + r₁) / (k + 1) = ((k + 1) * q₂ + r₂) / (k + 1) :=
      congrArg (· / (k + 1)) heq'
    have h2 : ((k + 1) * q₁ + r₁) % (k + 1) = ((k + 1) * q₂ + r₂) % (k + 1) :=
      congrArg (· % (k + 1)) heq'
    rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂] at h1
    rw [Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at h2
    exact ⟨by omega, h2⟩
  cases x with
  | inl vx =>
    cases vx with
    | inl ux =>
      cases ux
      cases y with
      | inl vy =>
        cases vy with
        | inl uy => cases uy; rfl
        | inr j =>
          simp only [starRunningPos] at hxy
          have : j.val * (k + 1) ≤ (m - 1) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
      | inr ay =>
        rcases ay with ⟨hy, ⟨ty, hty⟩⟩
        simp only [starRunningPos] at hxy
        have hty_lt : ty.val < m := ty.isLt
        have hne : ty.val ≠ m - 1 := fun he => hty (Fin.ext he)
        have hmul : (ty.val + 1) * (k + 1) ≤ (m - 1) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hmul
        omega
    | inr jx =>
      cases y with
      | inl vy =>
        cases vy with
        | inl uy =>
          cases uy; simp only [starRunningPos] at hxy
          have : jx.val * (k + 1) ≤ (m - 1) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        | inr jy =>
          simp only [starRunningPos] at hxy
          have h := hdiv jx.val jy.val 0 0 (by omega) (by omega) (by omega)
          exact congrArg (fun a => Sum.inl (Sum.inr a)) (Fin.ext h.1)
      | inr ay =>
        rcases ay with ⟨hy, ⟨ty, hty⟩⟩
        simp only [starRunningPos] at hxy
        have h := hdiv jx.val ty.val 0 (hy.val + 1) (by omega) (by omega) (by omega)
        omega
  | inr ax =>
    rcases ax with ⟨hx, ⟨tx, htx⟩⟩
    cases y with
    | inl vy =>
      cases vy with
      | inl uy =>
        cases uy; simp only [starRunningPos] at hxy
        have htx_lt : tx.val < m := tx.isLt
        have hne : tx.val ≠ m - 1 := fun he => htx (Fin.ext he)
        have hmul : (tx.val + 1) * (k + 1) ≤ (m - 1) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hmul
        omega
      | inr jy =>
        simp only [starRunningPos] at hxy
        have h := hdiv tx.val jy.val (hx.val + 1) 0 (by omega) (by omega) (by omega)
        omega
    | inr ay =>
      rcases ay with ⟨hy, ⟨ty, hty⟩⟩
      simp only [starRunningPos] at hxy
      have h := hdiv tx.val ty.val (hx.val + 1) (hy.val + 1) (by omega) (by omega) (by omega)
      have hheq : hx = hy := Fin.ext (by omega)
      subst hheq
      have hteq : tx = ty := Fin.ext h.1
      subst hteq
      rfl

/-- Explicit elimination ordering realizing `elimWidth = k + 2` for `starRunningLifting`. -/
noncomputable def starRunningOrdering (m k : ℕ) (hm : 2 ≤ m) :
    EliminationOrdering (StarVert m ⊕ AuxVar (starRunningLifting m k hm)) := by
  let N := (m - 1) * (k + 1) + 2
  let f : StarVert m ⊕ AuxVar (starRunningLifting m k hm) → Fin N :=
    fun z => ⟨starRunningPos m k hm z, starRunningPos_lt m k hm z⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => starRunningPos_inj m k hm (congrArg Fin.val hxy), fun p => ?_⟩
    by_cases hlast : p.val = (m - 1) * (k + 1) + 1
    · exact ⟨Sum.inl starCenter, Fin.ext (by simp [f, starRunningPos, starCenter, hlast])⟩
    · by_cases hlastL : p.val = (m - 1) * (k + 1)
      · exact ⟨Sum.inl (starLeaf ⟨m - 1, by omega⟩),
          Fin.ext (by simp [f, starRunningPos, starLeaf, hlastL])⟩
      · have hlt : p.val < (m - 1) * (k + 1) := by omega
        let q := p.val / (k + 1)
        let r := p.val % (k + 1)
        have hq : q < m - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
        have hr : r < k + 1 := Nat.mod_lt _ (by omega)
        have hqr : q * (k + 1) + r = p.val := by
          have := Nat.div_add_mod p.val (k + 1)
          rw [Nat.mul_comm] at this; exact this
        by_cases hr0 : r = 0
        · exact ⟨Sum.inl (starLeaf ⟨q, by omega⟩),
            Fin.ext (by simp [f, starRunningPos, starLeaf]; omega)⟩
        · have hne_root : (⟨q, by omega⟩ : Fin m) ≠ (starRunningTree m k hm ⟨r - 1, by omega⟩).root := by
            intro he; have : q = m - 1 := by simpa [starRunningTree] using congrArg Fin.val he
            omega
          exact ⟨Sum.inr ⟨⟨r - 1, by omega⟩, ⟨⟨q, show q < m by omega⟩, hne_root⟩⟩,
            Fin.ext (by dsimp only [f, starRunningPos]; omega)⟩
  let e : Fin N ≃ (StarVert m ⊕ AuxVar (starRunningLifting m k hm)) :=
    (Equiv.ofBijective f hbij).symm
  have hcard : Fintype.card (StarVert m ⊕ AuxVar (starRunningLifting m k hm)) = N := by
    simpa [Fintype.card_fin] using (Fintype.card_congr e).symm
  exact (finCongr hcard).trans e

theorem starRunningOrdering_symm_val (m k : ℕ) (hm : 2 ≤ m)
    (z : StarVert m ⊕ AuxVar (starRunningLifting m k hm)) :
    ((starRunningOrdering m k hm).symm z).val = starRunningPos m k hm z := by
  dsimp only [starRunningOrdering, Equiv.symm_trans_apply, Equiv.symm_symm]
  rfl

/-- Key bandwidth bound for `starRunningLifting`: every non-center edge jumps by at most `k + 1`. -/
theorem starRunningPos_adj_le (m k : ℕ) (hm : 2 ≤ m)
    {z y : StarVert m ⊕ AuxVar (starRunningLifting m k hm)}
    (hadj : (liftedGraph (starInstance m k) (starRunningLifting m k hm)).Adj z y) :
    y = Sum.inl starCenter ∨
      starRunningPos m k hm y ≤ starRunningPos m k hm z + (k + 1) := by
  by_cases hyc : y = Sum.inl starCenter
  · exact Or.inl hyc
  · right
    by_cases hzc : z = Sum.inl starCenter
    · subst hzc
      have hlt := starRunningPos_lt m k hm y
      simp only [starRunningPos, starCenter] at hlt ⊢
      omega
    · rcases hadj.2 with hcore | ⟨h, t, hz, hy⟩
      · cases z with
        | inl uz =>
          cases y with
          | inl uy =>
            have h' : (starInstance m 0).coreGraph.Adj uz uy := hcore
            rw [starCoreGraph_adj_iff] at h'
            rcases h' with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
            · exact absurd rfl hzc
            · exact absurd rfl hyc
          | inr _ => exact False.elim hcore
        | inr _ => exact False.elim hcore
      · have ht_lt : t.val < m := t.isLt
        have hstep : ∀ a : ℕ, 1 ≤ a → (a - 1) * (k + 1) + (k + 1) = a * (k + 1) := fun a ha => by
          rw [← Nat.succ_mul]; congr 1; omega
        have hband : ∀ w : StarVert m ⊕ AuxVar (starRunningLifting m k hm),
            w ≠ Sum.inl starCenter →
            inNodeClique (starInstance m k) (starRunningLifting m k hm) h t w →
            (if t.val = 0 then 0 else (t.val - 1) * (k + 1) + h.val + 1) ≤ starRunningPos m k hm w ∧
            starRunningPos m k hm w ≤
              (if t.val + 1 < m then t.val * (k + 1) + h.val + 1 else (m - 1) * (k + 1)) := by
          intro w hwne hcl
          cases w with
          | inl v =>
            rcases hcl with ⟨i, hi_assign, hv_supp⟩
            by_cases hi0 : i.val = 0
            · have hterm0 : ((starInstance m k).terms h).get i = linearTerm starCenter := by
                have heq : i = ⟨0, by rw [star_terms_length]; omega⟩ := Fin.ext hi0
                rw [heq]; exact star_terms_get_zero h _
              rw [hterm0] at hv_supp
              simp only [linearTerm, Finset.mem_singleton] at hv_supp
              exact absurd (congrArg Sum.inl hv_supp) hwne
            · have hilt : i.val - 1 < m := by
                have := lt_of_lt_of_eq i.isLt (star_terms_length m k h); omega
              let idx : Fin m := ⟨i.val - 1, hilt⟩
              have htermi : ((starInstance m k).terms h).get i = linearTerm (starLeaf idx) := by
                have heq : i = ⟨idx.val + 1, by rw [star_terms_length]; omega⟩ := Fin.ext (by simp [idx]; omega)
                rw [heq]; exact star_terms_get_succ h idx _
              rw [htermi] at hv_supp
              simp only [linearTerm, Finset.mem_singleton] at hv_supp
              subst hv_supp
              have hteq : idx.val = t.val := by
                have := congrArg Fin.val hi_assign
                simp only [starRunningLifting, starRunningTree, hi0, ↓reduceDIte] at this
                exact this
              simp only [starRunningPos, starLeaf, hteq]
              split_ifs with ht0 ht1
              · omega
              · omega
              · have := hstep t.val (by omega); omega
              · have htm : t.val = m - 1 := by omega
                have := hstep t.val (by omega); rw [htm] at this ⊢; omega
          | inr a =>
            rcases a with ⟨h', ⟨u, hu⟩⟩
            rcases hcl with ⟨rfl, hor⟩
            dsimp only at hor
            have hu_ltm : u.val < m := u.isLt
            have hu_ne : u.val ≠ m - 1 := fun he => hu (Fin.ext he)
            have hu_lt : u.val + 1 < m := by omega
            simp only [starRunningPos]
            rcases hor with rfl | hpar
            · simp only [hu_lt, ↓reduceIte]
              split_ifs with ht0
              · simp [ht0]
              · have := hstep u.val (by omega); omega
            · have hparv : u.val + 1 = t.val := by
                have := congrArg Fin.val hpar
                simp only [starRunningLifting, starRunningTree, hu_lt, ↓reduceDIte] at this
                exact this
              have ht0 : t.val ≠ 0 := by omega
              simp only [ht0, ↓reduceIte]
              have hu_eq : u.val = t.val - 1 := by omega
              rw [hu_eq]
              split_ifs with ht1
              · have := hstep t.val (by omega); omega
              · have htm : t.val = m - 1 := by omega
                have := hstep t.val (by omega); rw [htm] at this ⊢; omega
        have hzB := hband z hzc hz
        have hyB := hband y hyc hy
        split_ifs at hzB hyB with ht0 ht1
        · simp only [ht0, zero_mul, zero_add] at hzB hyB; omega
        · omega
        · have := hstep t.val (by omega); omega
        · have htm : t.val = m - 1 := by omega
          have := hstep t.val (by omega); rw [htm] at this hzB hyB; omega

theorem elimWidth_starRunning_le (m k : ℕ) (hm : 2 ≤ m) :
    elimWidth (liftedGraph (starInstance m k) (starRunningLifting m k hm))
      (starRunningOrdering m k hm) ≤ k + 2 := by
  classical
  let L := starRunningLifting m k hm
  let π' := starRunningOrdering m k hm
  refine Finset.sup_le fun i _ => ?_
  set u := π' i
  have hi_pos : i.val = starRunningPos m k hm u := by
    have := starRunningOrdering_symm_val m k hm u
    simpa [u, π'] using this
  by_cases huc : u = Sum.inl starCenter
  · let Comp : Set (StarVert m ⊕ AuxVar L) := Set.univ
    have hle := elimDegree_le_of_separator (liftedGraph (starInstance m k) L) π' i Comp ∅
      (Set.mem_univ _)
      (fun z _ => by
        by_cases hzu : z = u
        · exact Or.inl hzu
        · right
          rw [starRunningOrdering_symm_val, hi_pos, huc]
          have hlt := starRunningPos_lt m k hm z
          have hne : starRunningPos m k hm z ≠ starRunningPos m k hm (Sum.inl starCenter) :=
            fun he => hzu (starRunningPos_inj m k hm he |>.trans huc.symm)
          simp only [starRunningPos, starCenter] at hlt hne ⊢
          omega)
      (fun _ hb => by simp at hb)
      (fun _ _ y _ => Or.inl (Set.mem_univ y))
    exact hle.trans (by simp)
  · let Comp : Set (StarVert m ⊕ AuxVar L) :=
      {z | starRunningPos m k hm z ≤ starRunningPos m k hm u}
    let W : Finset (StarVert m ⊕ AuxVar L) :=
      Finset.univ.filter fun y =>
        starRunningPos m k hm u < starRunningPos m k hm y ∧
        starRunningPos m k hm y ≤ starRunningPos m k hm u + (k + 1)
    let B : Finset (StarVert m ⊕ AuxVar L) := insert (Sum.inl starCenter) W
    have hle := elimDegree_le_of_separator (liftedGraph (starInstance m k) L) π' i Comp B
      (show starRunningPos m k hm u ≤ starRunningPos m k hm u from le_rfl)
      (fun z hz => by
        change starRunningPos m k hm z ≤ starRunningPos m k hm u at hz
        by_cases hzu : z = u
        · exact Or.inl hzu
        · right
          rw [starRunningOrdering_symm_val, hi_pos]
          have hne : starRunningPos m k hm z ≠ starRunningPos m k hm u :=
            fun he => hzu (starRunningPos_inj m k hm he)
          omega)
      (fun b hb => by
        rw [starRunningOrdering_symm_val, hi_pos]
        simp only [B, W, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rcases hb with rfl | ⟨hlt, _⟩
        · have hlt := starRunningPos_lt m k hm u
          have hne : starRunningPos m k hm u ≠ starRunningPos m k hm (Sum.inl starCenter) :=
            fun he => huc (starRunningPos_inj m k hm he)
          simp only [starRunningPos, starCenter] at hlt hne ⊢
          omega
        · exact hlt)
      (fun z hz y hadj => by
        change starRunningPos m k hm z ≤ starRunningPos m k hm u at hz
        by_cases hy : starRunningPos m k hm y ≤ starRunningPos m k hm u
        · exact Or.inl hy
        · right
          rcases starRunningPos_adj_le m k hm hadj with rfl | hjump
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_univ y, by omega, by omega⟩))
    have hWcard : W.card ≤ k + 1 := by
      have hinj : (W.image (starRunningPos m k hm)).card = W.card :=
        Finset.card_image_of_injective W (starRunningPos_inj m k hm)
      have hsub : W.image (starRunningPos m k hm) ⊆
          Finset.Ioc (starRunningPos m k hm u) (starRunningPos m k hm u + (k + 1)) := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨y, hy, rfl⟩
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact Finset.mem_Ioc.mpr hy
      calc W.card = (W.image (starRunningPos m k hm)).card := hinj.symm
        _ ≤ (Finset.Ioc (starRunningPos m k hm u) (starRunningPos m k hm u + (k + 1))).card :=
          Finset.card_le_card hsub
        _ = k + 1 := by simp [Nat.card_Ioc]
    calc elimDegree (liftedGraph (starInstance m k) L) π' i
        ≤ B.card := hle
      _ ≤ W.card + 1 := Finset.card_insert_le _ _
      _ ≤ k + 2 := by omega

theorem elimWidth_starRunning_eq (k m : ℕ) (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m) :
    elimWidth (liftedGraph (starInstance m k) (starRunningLifting m k (by omega)))
      (starRunningOrdering m k (by omega)) = k + 2 := by
  have hm2 : 2 ≤ m := by have := le_trans (le_max_left 3 (k + 1)) hm; omega
  have hle := elimWidth_starRunning_le m k hm2
  have hge : k + 2 ≤ elimWidth (liftedGraph (starInstance m k) (starRunningLifting m k hm2))
      (starRunningOrdering m k hm2) := by
    by_contra hlt
    exact not_hasTreewidthLe_lifted_star k m _ hk hm (by omega)
      (starRunningLifting m k hm2) (starRunningLifting_valid m k hm2)
      (hasTreewidthLe_of_elimWidth_le
        (liftedGraph (starInstance m k) (starRunningLifting m k hm2))
        (starRunningOrdering m k hm2) le_rfl)
  omega

theorem optimalLiftedWidthEq_star (k m : ℕ) (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m) :
    OptimalLiftedWidthEq (starInstance m k) (k + 2) := by
  have hm2 : 2 ≤ m := by have := le_trans (le_max_left 3 (k + 1)) hm; omega
  refine ⟨⟨starRunningLifting m k hm2, starRunningLifting_valid m k hm2,
    hasTreewidthLe_of_elimWidth_le _ _ (elimWidth_starRunning_le m k hm2)⟩,
    fun w' hw' L hL => not_hasTreewidthLe_lifted_star k m w' hk hm hw' L hL⟩

/-- **Main Theorem 3a:** exact hub width `k + 1` and exact optimal lifted width `k + 2` on `K_{1, m}`. -/
theorem mainTheorem3a (k m : ℕ) (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m) :
    (starInstance m k).Valid ∧
    TreewidthEq (hubGraph (starInstance m k)) (k + 1) ∧
    OptimalLiftedWidthEq (starInstance m k) (k + 2) :=
  ⟨starInstance_valid m k, treewidthEq_hubGraph_star k m (le_trans (le_max_right _ _) hm),
   optimalLiftedWidthEq_star k m hk hm⟩

/-! ### 5A. `GCL` Attainment of `min (m + 1) (2 * k)` on `K_{1, m}` (`Main Thm 3b` Upper Bound) -/

/-- Hubs-first ordering on `hubGraph (starInstance m k)`: `z_0, ..., z_{k-1}, c, l_0, ..., l_{m-1}`. -/
def starHubsFirstPos (m k : ℕ) : StarVert m ⊕ Fin k → ℕ
  | Sum.inr h => h.val
  | Sum.inl (Sum.inl ()) => k
  | Sum.inl (Sum.inr i) => k + 1 + i.val

theorem starHubsFirstPos_lt (m k : ℕ) (x : StarVert m ⊕ Fin k) :
    starHubsFirstPos m k x < k + 1 + m := by
  cases x with
  | inr h => simp only [starHubsFirstPos]; omega
  | inl v =>
    cases v with
    | inl u => cases u; simp only [starHubsFirstPos]; omega
    | inr i => simp only [starHubsFirstPos]; omega

theorem starHubsFirstPos_inj (m k : ℕ) : Function.Injective (starHubsFirstPos m k) := by
  intro x y hxy
  cases x with
  | inr hx =>
    cases y with
    | inr hy => exact congrArg Sum.inr (Fin.ext hxy)
    | inl vy =>
      cases vy with
      | inl u => cases u; simp only [starHubsFirstPos] at hxy; omega
      | inr j => simp only [starHubsFirstPos] at hxy; omega
  | inl vx =>
    cases vx with
    | inl ux =>
      cases ux
      cases y with
      | inr hy => simp only [starHubsFirstPos] at hxy; omega
      | inl vy =>
        cases vy with
        | inl uy => cases uy; rfl
        | inr j => simp only [starHubsFirstPos] at hxy; omega
    | inr ix =>
      cases y with
      | inr hy => simp only [starHubsFirstPos] at hxy; omega
      | inl vy =>
        cases vy with
        | inl uy => cases uy; simp only [starHubsFirstPos] at hxy; omega
        | inr jy => simp only [starHubsFirstPos] at hxy; exact congrArg (fun a => Sum.inl (Sum.inr a)) (Fin.ext (by omega))

noncomputable def starHubsFirstOrdering (m k : ℕ) :
    EliminationOrdering (StarVert m ⊕ Fin k) := by
  let f : StarVert m ⊕ Fin k → Fin (k + 1 + m) :=
    fun x => ⟨starHubsFirstPos m k x, starHubsFirstPos_lt m k x⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => starHubsFirstPos_inj m k (congrArg Fin.val hxy), fun p => ?_⟩
    by_cases hp1 : p.val < k
    · exact ⟨Sum.inr ⟨p.val, hp1⟩, Fin.ext (by simp [f, starHubsFirstPos])⟩
    · by_cases hp2 : p.val = k
      · exact ⟨Sum.inl starCenter, Fin.ext (by simp [f, starHubsFirstPos, starCenter, hp2])⟩
      · exact ⟨Sum.inl (starLeaf ⟨p.val - (k + 1), by omega⟩),
          Fin.ext (by simp [f, starHubsFirstPos, starLeaf]; omega)⟩
  let e : Fin (k + 1 + m) ≃ (StarVert m ⊕ Fin k) := (Equiv.ofBijective f hbij).symm
  have hcard : Fintype.card (StarVert m ⊕ Fin k) = k + 1 + m := by
    simpa [Fintype.card_fin] using (Fintype.card_congr e).symm
  exact (finCongr hcard).trans e

theorem starHubsFirstOrdering_symm_val (m k : ℕ) (x : StarVert m ⊕ Fin k) :
    ((starHubsFirstOrdering m k).symm x).val = starHubsFirstPos m k x := by
  dsimp only [starHubsFirstOrdering, Equiv.symm_trans_apply, Equiv.symm_symm]
  rfl

/-- `GCL` along `starHubsFirstOrdering` achieves `elimWidth ≤ m + 1`. -/
theorem gcl_star_hubsFirst_le (m k : ℕ) :
    ∃ (π : EliminationOrdering (StarVert m ⊕ Fin k))
      (L : PartialSumLifting (starInstance m k))
      (π' : EliminationOrdering (StarVert m ⊕ AuxVar L)),
      L.Valid ∧ GCLExecution (starInstance m k) π L π' ∧
      elimWidth (liftedGraph (starInstance m k) L) π' ≤ m + 1 := by
  classical
  let π := starHubsFirstOrdering m k
  let hI := starInstance_valid m k
  let L := finalizeLifting (starInstance m k) hI π (gclPolicy (StarVert m) (Fin k))
  let π' := finalizeOrdering (starInstance m k) hI π (gclPolicy (StarVert m) (Fin k))
  have hL : L.Valid := finalizeLifting_valid (starInstance m k) hI π (gclPolicy (StarVert m) (Fin k))
  have hGCL : GCLExecution (starInstance m k) π L π' :=
    gclPolicy_exec (starInstance m k) hI π
  refine ⟨π, L, π', hL, hGCL, ?_⟩
  rcases hGCL with ⟨pieces, stepEmit, h0, hsteps, hflat⟩
  let n := Fintype.card (StarVert m ⊕ Fin k)
  have hn : n = k + 1 + m := by simp [n, StarVert]; omega
  -- Invariant: at every step `t`, every piece in `pieces t` has `sums = none` and no hub in boundary
  -- (while `t ≤ k`), and `stepEmit` emits `[Sum.inr ⟨h, lf⟩]` for `s < k` and `[Sum.inl v]` for `s ≥ k`.
  have hinv : ∀ t : ℕ, (ht : t ≤ n) →
      (∀ p ∈ pieces ⟨t, Nat.lt_succ_of_le ht⟩, ∀ h : Fin k, p.sums h = none) ∧
      (t ≤ k → ∀ p ∈ pieces ⟨t, Nat.lt_succ_of_le ht⟩, ∀ h : Fin k, Sum.inr h ∉ p.boundary) ∧
      (∀ s : Fin n, s.val < t →
        (∀ hsk : s.val < k, ∃ lf : {u : Fin (L.tree ⟨s.val, hsk⟩).numNodes // u ≠ (L.tree ⟨s.val, hsk⟩).root},
          stepEmit s = [Sum.inr ⟨⟨s.val, hsk⟩, lf⟩]) ∧
        (k ≤ s.val → ∃ v : StarVert m, stepEmit s = [Sum.inl v])) := by
    intro t
    induction t with
    | zero =>
      intro ht
      refine ⟨?_, ?_, ?_⟩
      · intro p hp; rw [h0] at hp; cases hp
      · intro _ p hp; rw [h0] at hp; cases hp
      · intro s hs; omega
    | succ t ih =>
      intro ht
      obtain ⟨hsum_prev, hhub_prev, hemit_prev⟩ := ih (Nat.le_of_succ_le ht)
      let st : Fin n := ⟨t, by omega⟩
      have hst_succ : (⟨t + 1, Nat.lt_succ_of_le ht⟩ : Fin (n + 1)) = st.succ := Fin.ext rfl
      rcases hsteps st with ⟨acc, acc', emMerge, emNode, hmerge, hnode, hbd, hnext⟩
      have hmerge_all : (∀ h, acc.sums h = none) ∧ emMerge = [] := by
        cases hadj : (pieces st.castSucc).filter (fun p => π st ∈ p.boundary) with
        | nil =>
          rw [hadj] at hmerge; rcases hmerge with ⟨rfl, rfl⟩; exact ⟨fun _ => rfl, rfl⟩
        | cons p ps =>
          rw [hadj] at hmerge
          rcases hmerge.1 with ⟨steps, state, ems, hs0, hsend, hst, hem_eq⟩
          have hall : ∀ j : ℕ, (hj : j ≤ steps) →
              (∀ q ∈ state ⟨j, Nat.lt_succ_of_le hj⟩, ∀ h, q.sums h = none) ∧
              (∀ j' : Fin steps, j'.val < j → ems j' = []) := by
            intro j
            induction j with
            | zero =>
              intro _
              refine ⟨?_, fun j' hj' => by omega⟩
              intro q hq
              exact hsum_prev q (List.mem_filter.mp (hadj ▸ (hs0 ▸ hq))).1
            | succ j ihj =>
              intro hj
              obtain ⟨hsp, hemp⟩ := ihj (Nat.le_of_succ_le hj)
              let jf : Fin steps := ⟨j, by omega⟩
              rcases hst jf with ⟨p₁, p₂, mg', rest, hperm1, hperm2, hvm⟩
              have hp1 : ∀ h, p₁.sums h = none :=
                hsp p₁ (hperm1.symm.subset List.mem_cons_self)
              have hp2 : ∀ h, p₂.sums h = none :=
                hsp p₂ (hperm1.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
              have hmg' : ∀ h, mg'.sums h = none := by
                intro h; have := hvm.2.1 h; simp only [hp1 h, hp2 h] at this; exact this
              have hem_jf : ems jf = [] := by
                cases hem : ems jf with
                | nil => rfl
                | cons a as =>
                  rcases (hvm.2.2.1 a).mp (hem ▸ List.mem_cons_self) with ⟨n₁, _, h1, _⟩
                  rw [hp1 a.1] at h1; cases h1
              refine ⟨fun q hq => ?_, fun j' hj' => ?_⟩
              · rcases List.mem_cons.mp (hperm2.subset hq) with rfl | hrest
                · exact hmg'
                · exact hsp q (hperm1.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)))
              · by_cases hjeq : j'.val = j
                · have : j' = jf := Fin.ext hjeq; subst this; exact hem_jf
                · exact hemp j' (by omega)
          obtain ⟨hend, hem_all⟩ := hall steps le_rfl
          refine ⟨hend acc (hsend ▸ List.mem_cons_self), ?_⟩
          rw [hem_eq, List.flatMap_eq_nil_iff]
          intro j' _; exact hem_all j' j'.isLt
      obtain ⟨hacc_none, hemMerge_nil⟩ := hmerge_all
      by_cases htk : t < k
      · have hpi_st : π st = Sum.inr ⟨t, htk⟩ := by
          apply π.symm.injective; apply Fin.ext
          rw [Equiv.symm_apply_apply, starHubsFirstOrdering_symm_val]
          simp [starHubsFirstPos, st]
        have hadj_nil : (pieces st.castSucc).filter (fun p => π st ∈ p.boundary) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp; simp only [decide_eq_true_eq, hpi_st]
          exact hhub_prev (Nat.le_of_lt htk) p hp ⟨t, htk⟩
        have hadj_nil' : (pieces st.castSucc).filter (fun p => Sum.inr ⟨t, htk⟩ ∈ p.boundary) = [] := by
          simpa [hpi_st] using hadj_nil
        rw [hpi_st] at hnode
        rcases hnode with ⟨hstep_eq, hsums_ne, hsums_eq, hbranch, _⟩
        have hacc'_none : ∀ h, acc'.sums h = none := by
          intro h
          by_cases he : h = ⟨t, htk⟩
          · subst he; exact hsums_eq
          · rw [hsums_ne h he, hacc_none h]
        have hacc'_nohub : ∀ h : Fin k, Sum.inr h ∉ acc'.boundary := by
          intro h hmem
          rw [hbd] at hmem
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hmem) with hacc_m | hunelim
          · rw [hadj_nil] at hmerge
            rw [hmerge.1] at hacc_m; simp at hacc_m
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpi_st] at hunelim
            exact False.elim hunelim.2
        have hem_single : ∃ lf, stepEmit st = [Sum.inr ⟨⟨t, htk⟩, lf⟩] := by
          rcases hbranch with ⟨hlen, _, _⟩ | ⟨na, hna, _, _⟩ | ⟨_, lf, _, hemn, _⟩
          · rw [hadj_nil'] at hlen; simp at hlen
          · rw [hacc_none _] at hna; cases hna
          · exact ⟨lf, by rw [hstep_eq, hemMerge_nil, hemn]; rfl⟩
        refine ⟨fun p hp => ?_, fun _ p hp => ?_, fun s hs => ?_⟩
        · rw [hst_succ, hnext] at hp
          split_ifs at hp
          · rcases List.mem_cons.mp hp with rfl | hstay
            · exact hacc'_none
            · exact hsum_prev p (List.mem_filter.mp hstay).1
          · exact hsum_prev p (List.mem_filter.mp hp).1
        · rw [hst_succ, hnext] at hp
          split_ifs at hp
          · rcases List.mem_cons.mp hp with rfl | hstay
            · exact hacc'_nohub
            · exact hhub_prev (Nat.le_of_lt htk) p (List.mem_filter.mp hstay).1
          · exact hhub_prev (Nat.le_of_lt htk) p (List.mem_filter.mp hp).1
        · by_cases hst_eq : s.val = t
          · have : s = st := Fin.ext hst_eq; subst this
            exact ⟨fun _ => hem_single, fun h => by omega⟩
          · exact hemit_prev s (by omega)
      · have hpi_inl : ∃ v : StarVert m, π st = Sum.inl v := by
          cases hv : π st with
          | inl v => exact ⟨v, rfl⟩
          | inr h =>
            have hval := congrArg (fun x => (π.symm x).val) hv
            rw [Equiv.symm_apply_apply, starHubsFirstOrdering_symm_val] at hval
            simp only [starHubsFirstPos, st] at hval; omega
        rcases hpi_inl with ⟨v, hpi_st⟩
        rw [hpi_st] at hnode
        rcases hnode with ⟨hstep_eq, hact, hem_node_sub, _⟩
        have hacc'_none : ∀ h, acc'.sums h = none := by
          intro h
          have hnot_act : ¬ (∃ i : Fin ((starInstance m k).terms h).length,
              v ∈ (((starInstance m k).terms h).get i).supp ∧
              st.val < (π.symm (Sum.inr h)).val ∧
              ∀ u ∈ (((starInstance m k).terms h).get i).supp, st.val ≤ (π.symm (Sum.inl u)).val) := by
            rintro ⟨_, _, hlt, _⟩
            rw [starHubsFirstOrdering_symm_val] at hlt
            simp only [starHubsFirstPos, st] at hlt; omega
          rw [(hact h).2 hnot_act, hacc_none h]
        have hemNode_nil : emNode = [] := by
          cases hemn : emNode with
          | nil => rfl
          | cons a as =>
            rcases hem_node_sub a (hemn ▸ List.mem_cons_self) with ⟨na, hna, _⟩
            rw [hacc_none a.1] at hna; cases hna
        refine ⟨fun p hp => ?_, fun hle => by omega, fun s hs => ?_⟩
        · rw [hst_succ, hnext] at hp
          split_ifs at hp
          · rcases List.mem_cons.mp hp with rfl | hstay
            · exact hacc'_none
            · exact hsum_prev p (List.mem_filter.mp hstay).1
          · exact hsum_prev p (List.mem_filter.mp hp).1
        · by_cases hst_eq : s.val = t
          · have : s = st := Fin.ext hst_eq; subst this
            exact ⟨fun h => by omega, fun _ => ⟨v, by rw [hstep_eq, hemMerge_nil, hemNode_nil]; rfl⟩⟩
          · exact hemit_prev s (by omega)
  have hemit_all := (hinv n le_rfl).2.2
  have hlen_lt : ∀ s : Fin n, (stepEmit s).length = 1 := by
    intro s
    by_cases hsk : s.val < k
    · rcases (hemit_all s s.isLt).1 hsk with ⟨_, heq⟩; simp [heq]
    · rcases (hemit_all s s.isLt).2 (by omega) with ⟨_, heq⟩; simp [heq]
  have hN : Fintype.card (StarVert m ⊕ AuxVar L) = n := by
    have h1 := congrArg List.length hflat
    rw [List.length_map, List.length_finRange, List.length_flatMap] at h1
    have h2 : ((List.finRange n).map (List.length ∘ stepEmit)).sum = n := by
      have : (List.finRange n).map (List.length ∘ stepEmit) = List.replicate n 1 := by
        apply List.ext_getElem <;> simp [hlen_lt]
      rw [this]; simp
    have h3 : (List.finRange n).map (fun s => (stepEmit s).length) =
        (List.finRange n).map (List.length ∘ stepEmit) := rfl
    rw [h3, h2] at h1
    omega
  have hpi'_at : ∀ i : Fin (Fintype.card (StarVert m ⊕ AuxVar L)),
      (∀ hik : i.val < k,
        ∃ lf : {u : Fin (L.tree ⟨i.val, hik⟩).numNodes // u ≠ (L.tree ⟨i.val, hik⟩).root},
          π' i = Sum.inr ⟨⟨i.val, hik⟩, lf⟩) ∧
      (k ≤ i.val → ∃ v : StarVert m, π' i = Sum.inl v) := by
    intro i
    have hi_n : i.val < n := by omega
    let si : Fin n := ⟨i.val, hi_n⟩
    have hsplit := finRange_split si
    let l₁ := ((List.finRange si.val).map (fun j => Fin.castLE (Nat.le_of_lt si.isLt) j)).flatMap stepEmit
    let l₂ := stepEmit si
    let l₃ := ((List.finRange (n - (si.val + 1))).map
      (fun j => (⟨si.val + 1 + j.val, by omega⟩ : Fin n))).flatMap stepEmit
    have hl₁_len : l₁.length = i.val := by
      dsimp only [l₁, si]
      rw [List.length_flatMap]
      have : (((List.finRange i.val).map (fun j => Fin.castLE (Nat.le_of_lt hi_n) j)).map
          (fun s => (stepEmit s).length)) = List.replicate i.val 1 := by
        apply List.ext_getElem <;> simp [hlen_lt]
      rw [this]; simp
    have hl_eq : l₁ ++ l₂ ++ l₃ = (List.finRange (Fintype.card (StarVert m ⊕ AuxVar L))).map π' := by
      rw [← hflat]
      conv_rhs => rw [hsplit]
      simp [l₁, l₂, l₃, List.flatMap_append]
    have hord := list_order_of_eq_map_equiv hl_eq
    have hmem_step : π' i ∈ stepEmit si := by
      have hne : l₂ ≠ [] := by
        intro hnil; have := hlen_lt si; rw [show stepEmit si = l₂ from rfl, hnil] at this; simp at this
      rcases List.exists_mem_of_ne_nil l₂ hne with ⟨x, hx⟩
      have hpos := hord.2.2.1 x hx
      have hlen2 : l₂.length = 1 := hlen_lt si
      have hidx : (π'.symm x).val = i.val := by omega
      have hx_eq : x = π' i := by
        have : π'.symm x = i := Fin.ext hidx
        simpa using congrArg π' this
      exact hx_eq ▸ hx
    constructor
    · intro hik
      rcases (hemit_all si hi_n).1 hik with ⟨lf, heq⟩
      rw [heq, List.mem_singleton] at hmem_step
      exact ⟨lf, hmem_step⟩
    · intro hki
      rcases (hemit_all si hi_n).2 hki with ⟨v, heq⟩
      rw [heq, List.mem_singleton] at hmem_step
      exact ⟨v, hmem_step⟩
  have haux_no_adj : ∀ a b : AuxVar L, ¬ (liftedGraph (starInstance m k) L).Adj (Sum.inr a) (Sum.inr b) := by
    intro a b hadj
    rcases hadj with ⟨hne, hcore | ⟨h, t, ha, hb⟩⟩
    · exact False.elim hcore
    · rcases ha with ⟨rfl, _⟩
      rcases hb with ⟨hba, _⟩
      have hidx_fst : ∀ z : AuxVar L, (π'.symm (Sum.inr z)).val = z.1.val := by
        intro z
        have hz_lt : (π'.symm (Sum.inr z)).val < k := by
          by_contra hge
          rcases (hpi'_at (π'.symm (Sum.inr z))).2 (by omega) with ⟨v, hv⟩
          rw [Equiv.apply_symm_apply] at hv; cases hv
        rcases (hpi'_at (π'.symm (Sum.inr z))).1 hz_lt with ⟨lf, hlf⟩
        rw [Equiv.apply_symm_apply] at hlf
        exact (congrArg Fin.val (congrArg Sigma.fst (Sum.inr.inj hlf))).symm
      have hsymm_eq : π'.symm (Sum.inr a) = π'.symm (Sum.inr b) :=
        Fin.ext (by rw [hidx_fst a, hidx_fst b, hba])
      exact hne (π'.symm.injective hsymm_eq)
  refine Finset.sup_le fun i _ => ?_
  let B : Finset (StarVert m ⊕ AuxVar L) := Finset.univ.image Sum.inl
  have hBcard : B.card = m + 1 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
    simp [StarVert]; omega
  by_cases hik : i.val < k
  · rcases (hpi'_at i).1 hik with ⟨lf, ha⟩
    have hle := elimDegree_le_of_separator (liftedGraph (starInstance m k) L) π' i {π' i} B
      rfl
      (fun _ hz => Or.inl hz)
      (fun b hb => by
        rcases Finset.mem_image.mp hb with ⟨v, _, rfl⟩
        by_contra hle
        rcases (hpi'_at (π'.symm (Sum.inl v))).1 (by omega) with ⟨_, ha'⟩
        rw [Equiv.apply_symm_apply] at ha'; cases ha')
      (fun z hz y hadj => by
        rw [Set.mem_singleton_iff] at hz; subst hz
        rw [ha] at hadj
        cases y with
        | inl v => exact Or.inr (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
        | inr b => exact False.elim (haux_no_adj ⟨⟨i.val, hik⟩, lf⟩ b hadj))
    omega
  · have hle : elimDegree (liftedGraph (starInstance m k) L) π' i ≤ B.card := by
      dsimp only [elimDegree]
      refine Finset.card_le_card fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases (elimGraph_adj_iff_walk _ π' (Nat.le_of_lt i.isLt) (π' i) y).mp hy with ⟨_, hy_ge, _, _⟩
      cases y with
      | inl v => exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      | inr a =>
        exfalso
        rcases (hpi'_at (π'.symm (Sum.inr a))).2 (by omega) with ⟨v, hv⟩
        rw [Equiv.apply_symm_apply] at hv; cases hv
    omega

/-- Leaves-first ordering on `hubGraph (starInstance m k)`: `l_0, ..., l_{m-1}, c, z_0, ..., z_{k-1}`. -/
def starLeavesFirstPos (m k : ℕ) : StarVert m ⊕ Fin k → ℕ
  | Sum.inl (Sum.inr i) => i.val
  | Sum.inl (Sum.inl ()) => m
  | Sum.inr h => m + 1 + h.val

theorem starLeavesFirstPos_lt (m k : ℕ) (x : StarVert m ⊕ Fin k) :
    starLeavesFirstPos m k x < m + 1 + k := by
  cases x with
  | inr h => simp only [starLeavesFirstPos]; omega
  | inl v =>
    cases v with
    | inl u => cases u; simp only [starLeavesFirstPos]; omega
    | inr i => simp only [starLeavesFirstPos]; omega

theorem starLeavesFirstPos_inj (m k : ℕ) : Function.Injective (starLeavesFirstPos m k) := by
  intro x y hxy
  cases x with
  | inr hx =>
    cases y with
    | inr hy => simp only [starLeavesFirstPos] at hxy; exact congrArg Sum.inr (Fin.ext (by omega))
    | inl vy =>
      cases vy with
      | inl u => cases u; simp only [starLeavesFirstPos] at hxy; omega
      | inr j => simp only [starLeavesFirstPos] at hxy; omega
  | inl vx =>
    cases vx with
    | inl ux =>
      cases ux
      cases y with
      | inr hy => simp only [starLeavesFirstPos] at hxy; omega
      | inl vy =>
        cases vy with
        | inl uy => cases uy; rfl
        | inr j => simp only [starLeavesFirstPos] at hxy; omega
    | inr ix =>
      cases y with
      | inr hy => simp only [starLeavesFirstPos] at hxy; omega
      | inl vy =>
        cases vy with
        | inl uy => cases uy; simp only [starLeavesFirstPos] at hxy; omega
        | inr jy => simp only [starLeavesFirstPos] at hxy; exact congrArg (fun a => Sum.inl (Sum.inr a)) (Fin.ext hxy)

noncomputable def starLeavesFirstOrdering (m k : ℕ) :
    EliminationOrdering (StarVert m ⊕ Fin k) := by
  let f : StarVert m ⊕ Fin k → Fin (m + 1 + k) :=
    fun x => ⟨starLeavesFirstPos m k x, starLeavesFirstPos_lt m k x⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => starLeavesFirstPos_inj m k (congrArg Fin.val hxy), fun p => ?_⟩
    by_cases hp1 : p.val < m
    · exact ⟨Sum.inl (starLeaf ⟨p.val, hp1⟩), Fin.ext (by simp [f, starLeavesFirstPos, starLeaf])⟩
    · by_cases hp2 : p.val = m
      · exact ⟨Sum.inl starCenter, Fin.ext (by simp [f, starLeavesFirstPos, starCenter, hp2])⟩
      · exact ⟨Sum.inr ⟨p.val - (m + 1), by omega⟩,
          Fin.ext (by simp [f, starLeavesFirstPos]; omega)⟩
  let e : Fin (m + 1 + k) ≃ (StarVert m ⊕ Fin k) := (Equiv.ofBijective f hbij).symm
  have hcard : Fintype.card (StarVert m ⊕ Fin k) = m + 1 + k := by
    simpa [Fintype.card_fin] using (Fintype.card_congr e).symm
  exact (finCongr hcard).trans e

theorem starLeavesFirstOrdering_symm_val (m k : ℕ) (x : StarVert m ⊕ Fin k) :
    ((starLeavesFirstOrdering m k).symm x).val = starLeavesFirstPos m k x := by
  dsimp only [starLeavesFirstOrdering, Equiv.symm_trans_apply, Equiv.symm_symm]
  rfl

/-- `GCL` along `starLeavesFirstOrdering` achieves `elimWidth ≤ 2 * k` for all `2 ≤ k`. -/
theorem gcl_star_leavesFirst_le (m k : ℕ) (hk : 2 ≤ k) :
    ∃ (π : EliminationOrdering (StarVert m ⊕ Fin k))
      (L : PartialSumLifting (starInstance m k))
      (π' : EliminationOrdering (StarVert m ⊕ AuxVar L)),
      L.Valid ∧ GCLExecution (starInstance m k) π L π' ∧
      elimWidth (liftedGraph (starInstance m k) L) π' ≤ 2 * k := by
  classical
  let π := starLeavesFirstOrdering m k
  let hI := starInstance_valid m k
  let pol := gclPolicy (StarVert m) (Fin k)
  let L := finalizeLifting (starInstance m k) hI π pol
  let π' := finalizeOrdering (starInstance m k) hI π pol
  refine ⟨π, L, π', finalizeLifting_valid _ hI π pol, gclPolicy_exec _ hI π, ?_⟩
  let S_hub : Finset (StarVert m ⊕ Fin k) :=
    insert (Sum.inl starCenter) (Finset.univ.image Sum.inr)
  have hShub_card : S_hub.card = k + 1 := by
    rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
    simp
  have hShub_hubPart : hubPart S_hub = Finset.univ := by
    ext h; simp [mem_hubPart_iff, S_hub]
  have hw : elimWidth (hubGraph (starInstance m k)) π ≤ k + 1 := by
    refine Finset.sup_le fun s _ => ?_
    by_cases hsm : s.val < m
    · have hpi_s : π s = Sum.inl (starLeaf ⟨s.val, hsm⟩) := by
        apply π.symm.injective; apply Fin.ext
        rw [Equiv.symm_apply_apply, starLeavesFirstOrdering_symm_val]
        simp [starLeavesFirstPos, starLeaf]
      have hle := elimDegree_le_of_separator (hubGraph (starInstance m k)) π s {π s} S_hub
        rfl
        (fun _ hz => Or.inl hz)
        (fun b hb => by
          rw [starLeavesFirstOrdering_symm_val]
          simp only [S_hub, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hb
          rcases hb with rfl | ⟨h, rfl⟩ <;> simp only [starLeavesFirstPos, starCenter] <;> omega)
        (fun z hz y hadj => by
          rw [Set.mem_singleton_iff] at hz; subst hz; rw [hpi_s] at hadj
          cases y with
          | inr h => exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨h, Finset.mem_univ h, rfl⟩))
          | inl v =>
            cases v with
            | inl u => cases u; exact Or.inr (Finset.mem_insert_self _ _)
            | inr j => exact False.elim (starCoreGraph_not_adj_leaf_leaf (k := k) _ j hadj))
      omega
    · have hle : elimDegree (hubGraph (starInstance m k)) π s ≤ S_hub.card := by
        dsimp only [elimDegree]
        refine Finset.card_le_card fun y hy => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rcases (elimGraph_adj_iff_walk _ π (Nat.le_of_lt s.isLt) (π s) y).mp hy with ⟨_, hy_ge, _, _⟩
        rw [starLeavesFirstOrdering_symm_val] at hy_ge
        cases y with
        | inr h => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨h, Finset.mem_univ h, rfl⟩)
        | inl v =>
          cases v with
          | inl u => cases u; exact Finset.mem_insert_self _ _
          | inr j => simp only [starLeavesFirstPos] at hy_ge; omega
      omega
  -- Track piece boundaries along `runRawEGLState`
  let n := Fintype.card (StarVert m ⊕ Fin k)
  have hn : n = m + 1 + k := by simp [n, StarVert]; omega
  have hstate : ∀ t : ℕ, (ht : t ≤ n) →
      (t ≤ m → ∀ p ∈ (runRawEGLState (starInstance m k) π pol t).1, p.boundary = S_hub) ∧
      (m < t → (runRawEGLState (starInstance m k) π pol t).1.length ≤ 1 ∧
        ∀ p ∈ (runRawEGLState (starInstance m k) π pol t).1,
          ∀ h : Fin k, t ≤ m + 1 + h.val → Sum.inr h ∈ p.boundary) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ p hp => by simp [runRawEGLState] at hp, fun h => by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨hle_m, hgt_m⟩ := ih (Nat.le_of_succ_le ht)
      let st : Fin n := ⟨t, by omega⟩
      have hstep_eq : (runRawEGLState (starInstance m k) π pol (t + 1)).1 =
          (rawMacroStep (starInstance m k) π pol st
            (runRawEGLState (starInstance m k) π pol t).1
            (runRawEGLState (starInstance m k) π pol t).2).nextPieces := by
        have hlt_n : t < Fintype.card (StarVert m ⊕ Fin k) := by omega
        dsimp only [runRawEGLState]; simp only [hlt_n, ↓reduceDIte, st]
      set prev := runRawEGLState (starInstance m k) π pol t
      by_cases htm : t < m
      · have hpi_st : π st = Sum.inl (starLeaf ⟨t, htm⟩) := by
          apply π.symm.injective; apply Fin.ext
          rw [Equiv.symm_apply_apply, starLeavesFirstOrdering_symm_val]
          simp [starLeavesFirstPos, starLeaf, st]
        have hadj_nil : prev.1.filter (fun p => π st ∈ p.boundary) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          rw [hle_m (Nat.le_of_lt htm) p hp, hpi_st]
          simp [S_hub, starCenter, starLeaf]
        have hnbrs : rawUnelimNbrs (starInstance m k) π st = S_hub := by
          ext u
          simp only [rawUnelimNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hpi_st,
            S_hub, Finset.mem_insert, Finset.mem_image]
          cases u with
          | inr h =>
            have hlt : st.val < (π.symm (Sum.inr h)).val := by
              rw [show π = starLeavesFirstOrdering m k from rfl, starLeavesFirstOrdering_symm_val]
              simp only [starLeavesFirstPos, st]; omega
            simp only [reduceCtorEq, false_or, Sum.inr.injEq, exists_eq, iff_true]
            exact ⟨hlt, varInConstraint_star h _⟩
          | inl v =>
            cases v with
            | inl u =>
              cases u
              have hlt : st.val < (π.symm (Sum.inl starCenter)).val := by
                rw [show π = starLeavesFirstOrdering m k from rfl, starLeavesFirstOrdering_symm_val]
                simp only [starLeavesFirstPos, starCenter, st]; omega
              simp only [starCenter, reduceCtorEq, exists_false, or_false, iff_true]
              exact ⟨hlt, (starCoreGraph_adj_center_leaf (k := k) _).symm⟩
            | inr j =>
              simp only [starCenter, starLeaf, Sum.inl.injEq, reduceCtorEq,
                exists_false, or_false, iff_false, not_and]
              intro _; exact starCoreGraph_not_adj_leaf_leaf (k := k) _ j
        have hout := rawMacroStep_eq_inl (starInstance m k) π pol st prev.1 prev.2
          (starLeaf ⟨t, htm⟩) hpi_st
        have hmres_bd : (rawMergeRes (starInstance m k) π pol st prev.1 prev.2).1.boundary = ∅ := by
          dsimp only [rawMergeRes]; simp [hadj_nil]
        have hacc'_bd : (rawMacroStep (starInstance m k) π pol st prev.1 prev.2).acc'.boundary = S_hub := by
          rw [rawMacroStep_acc'_boundary_eq, hmres_bd, Finset.empty_union, hnbrs, hpi_st]
          exact Finset.erase_eq_of_notMem (by simp [S_hub, starCenter, starLeaf])
        refine ⟨fun _ p hp => ?_, fun h => by omega⟩
        rw [hstep_eq, hout] at hp
        dsimp only at hp
        split_ifs at hp
        · rcases List.mem_cons.mp hp with rfl | hstay
          · simpa [hout] using hacc'_bd
          · exact hle_m (Nat.le_of_lt htm) p (List.mem_filter.mp hstay).1
        · exact hle_m (Nat.le_of_lt htm) p (List.mem_filter.mp hp).1
      · by_cases hteq : t = m
        · have hpi_st : π st = Sum.inl starCenter := by
            apply π.symm.injective; apply Fin.ext
            rw [Equiv.symm_apply_apply, starLeavesFirstOrdering_symm_val]
            simp [starLeavesFirstPos, starCenter, st, hteq]
          have hstay_nil : prev.1.filter (fun p => π st ∉ p.boundary) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp
            rw [hle_m (by omega) p hp, hpi_st]
            simp [S_hub]
          have hout := rawMacroStep_eq_inl (starInstance m k) π pol st prev.1 prev.2 starCenter hpi_st
          refine ⟨fun h => by omega, fun _ => ?_⟩
          have hacc'_hubs : ∀ h : Fin k, Sum.inr h ∈
              (rawMacroStep (starInstance m k) π pol st prev.1 prev.2).acc'.boundary := by
            intro h
            rw [rawMacroStep_acc'_boundary_eq]
            refine Finset.mem_erase.mpr ⟨by rw [hpi_st]; simp, Finset.mem_union_right _ ?_⟩
            simp only [rawUnelimNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hpi_st]
            have hlt : st.val < (π.symm (Sum.inr h)).val := by
              rw [show π = starLeavesFirstOrdering m k from rfl, starLeavesFirstOrdering_symm_val]
              simp only [starLeavesFirstPos, st]; omega
            exact ⟨hlt, varInConstraint_star h starCenter⟩
          rw [hstep_eq, hout]; dsimp only
          rw [hstay_nil]
          split_ifs
          · refine ⟨by simp, fun p hp h _ => ?_⟩
            rw [List.mem_singleton] at hp; subst hp
            simpa [hout] using hacc'_hubs h
          · exact ⟨by simp, fun p hp => by cases hp⟩
        · have htm_gt : m < t := by omega
          obtain ⟨hlen_prev, hhub_prev⟩ := hgt_m htm_gt
          have htk : t - (m + 1) < k := by omega
          let hc : Fin k := ⟨t - (m + 1), htk⟩
          have hpi_st : π st = Sum.inr hc := by
            apply π.symm.injective; apply Fin.ext
            rw [Equiv.symm_apply_apply, starLeavesFirstOrdering_symm_val]
            simp [starLeavesFirstPos, hc, st]; omega
          have hstay_nil : prev.1.filter (fun p => π st ∉ p.boundary) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp; simp only [decide_eq_true_eq, not_not, hpi_st]
            exact hhub_prev p hp hc (by simp [hc]; omega)
          have hout := rawMacroStep_eq_inr (starInstance m k) π pol st prev.1 prev.2 hc hpi_st
          refine ⟨fun h => by omega, fun _ => ?_⟩
          set out := rawMacroStep (starInstance m k) π pol st prev.1 prev.2
          have hnext_eq : out.nextPieces =
              if out.acc'.boundary.Nonempty ∨ ∃ h, (out.acc'.sums h).isSome then [out.acc'] else [] := by
            simp only [out, hout, hstay_nil]
          rw [hstep_eq, hnext_eq]
          by_cases hcond : out.acc'.boundary.Nonempty ∨ ∃ h, (out.acc'.sums h).isSome
          · simp only [hcond, ↓reduceIte]
            refine ⟨by simp, fun p hp h hge => ?_⟩
            rw [List.mem_singleton] at hp; subst hp
            cases hprev : prev.1 with
            | nil =>
              exfalso
              have hadj_nil : prev.1.filter (fun p => π st ∈ p.boundary) = [] := by rw [hprev]; rfl
              have hmres_eq : (rawMergeRes (starInstance m k) π pol st prev.1 prev.2).1 =
                  ⟨∅, ∅, fun _ => none⟩ := by dsimp only [rawMergeRes]; simp [hadj_nil]
              have hnbrs_nil : rawUnelimNbrs (starInstance m k) π st = ∅ := by
                ext u; simp only [rawUnelimNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false, hpi_st]
                rintro ⟨hlt, hadj⟩
                rw [show π = starLeavesFirstOrdering m k from rfl, starLeavesFirstOrdering_symm_val] at hlt
                cases u with
                | inr _ => exact False.elim hadj
                | inl v =>
                  cases v with
                  | inl u => cases u; simp only [starLeavesFirstPos, st] at hlt; omega
                  | inr j => simp only [starLeavesFirstPos, st] at hlt; omega
              have hbd_nil : out.acc'.boundary = ∅ := by
                dsimp only [out]; rw [rawMacroStep_acc'_boundary_eq, hmres_eq, hnbrs_nil]; simp
              have hsums_nil : ∀ h', out.acc'.sums h' = none := by
                intro h'
                have h1 := congrArg (fun o => o.acc'.sums h') hout
                dsimp only [out] at h1 ⊢
                rw [h1, hmres_eq]; dsimp only
                have hlen0 : ¬ (2 ≤ (prev.1.filter (fun p => π st ∈ p.boundary)).length) := by
                  rw [hadj_nil]; simp
                simp only [hlen0, ↓reduceIte]
                split_ifs <;> rfl
              rcases hcond with hne_bd | ⟨h', hh'⟩
              · rw [hbd_nil] at hne_bd; simp at hne_bd
              · rw [hsums_nil h'] at hh'; simp at hh'
            | cons p₀ ps =>
              have hps_nil : ps = [] := by rw [hprev] at hlen_prev; cases ps <;> simp at hlen_prev ⊢
              subst hps_nil
              have hp0_mem : p₀ ∈ prev.1 := by rw [hprev]; exact List.mem_cons_self
              have hadj_eq : prev.1.filter (fun p => π st ∈ p.boundary) = [p₀] := by
                rw [hprev]; simp [hpi_st, hhub_prev p₀ hp0_mem hc (by simp [hc]; omega)]
              have hmres_bd : (rawMergeRes (starInstance m k) π pol st prev.1 prev.2).1.boundary =
                  p₀.boundary := by
                dsimp only [rawMergeRes]
                split
                · rename_i hne
                  rw [evalMergeTree_boundary_eq]
                  have hadj_eq' : List.filter (fun p => decide (π st ∈ p.boundary)) prev.1 = [p₀] := by
                    convert hadj_eq
                  have hperm : (pol.buildTree (π st) _ hne).leaves.Perm [p₀] :=
                    (pol.leaves_perm (π st) _ hne).trans (by rw [hadj_eq'])
                  have hleaves : (pol.buildTree (π st) _ hne).leaves = [p₀] := hperm.symm.singleton_eq.symm
                  cases htr : pol.buildTree (π st) _ hne with
                  | leaf q =>
                    rw [htr, MergeTree.leaves] at hleaves
                    have hqp : q = p₀ := List.cons.inj hleaves |>.1
                    subst hqp; rfl
                  | node l r =>
                    exfalso
                    have hlen := congrArg List.length hleaves
                    rw [htr, MergeTree.leaves, List.length_append, List.length_singleton] at hlen
                    have hl1 := l.leaves_length; have hr1 := r.leaves_length; omega
                · rename_i hne
                  exfalso
                  have hadj_eq' : List.filter (fun p => decide (π st ∈ p.boundary)) prev.1 = [p₀] := by
                    convert hadj_eq
                  exact hne (by rw [hadj_eq']; exact List.cons_ne_nil p₀ [])
              dsimp only [out]
              rw [rawMacroStep_acc'_boundary_eq]
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_union_left _ ?_⟩
              · rw [hpi_st]; intro heq; have := congrArg Fin.val (Sum.inr.inj heq); simp [hc] at this; omega
              · rw [hmres_bd]; exact hhub_prev p₀ hp0_mem h (by omega)
          · simp only [hcond, ↓reduceIte]
            exact ⟨by simp, fun p hp => by cases hp⟩
  -- Now apply `buildEGL_elimWidth_le` with `w = k + 1` and `B = 2 * k`!
  refine buildEGL_elimWidth_le (starInstance m k) hI π pol (k + 1) (2 * k) hw (by omega)
    (fun _ _ => by omega) ?_
  intro s
  dsimp only
  intro hne
  by_cases hsm : s.val < m
  · exfalso
    have hpi_s : π s = Sum.inl (starLeaf ⟨s.val, hsm⟩) := by
      apply π.symm.injective; apply Fin.ext
      rw [Equiv.symm_apply_apply, starLeavesFirstOrdering_symm_val]
      simp [starLeavesFirstPos, starLeaf]
    apply hne
    rw [List.filter_eq_nil_iff]
    intro p hp
    rw [(hstate s.val (Nat.le_of_lt s.isLt)).1 (Nat.le_of_lt hsm) p hp, hpi_s]
    simp [S_hub, starCenter, starLeaf]
  · by_cases hseq : s.val = m
    · have hpi_s : π s = Sum.inl starCenter := by
        apply π.symm.injective; apply Fin.ext
        rw [Equiv.symm_apply_apply, starLeavesFirstOrdering_symm_val]
        simp [starLeavesFirstPos, starCenter, hseq]
      have hleaves_bd : ∀ p ∈ (pol.buildTree (π s)
          ((runRawEGLState (starInstance m k) π pol s.val).1.filter
            (fun p => π s ∈ p.boundary)) hne).leaves, p.boundary = S_hub := by
        intro p hp
        have hperm := pol.leaves_perm (π s) _ hne
        have hmem := hperm.subset hp
        exact (hstate s.val (Nat.le_of_lt s.isLt)).1 (by omega) p (List.mem_filter.mp hmem).1
      have htree_cost : ∀ (tr : MergeTree (RawPiece (StarVert m) (Fin k))),
          (∀ p ∈ tr.leaves, p.boundary = S_hub) →
          tr.boundary = S_hub ∧
          MergeTreeCostLe (varPart (rawUnelimNbrs (starInstance m k) π s)) none (2 * k) tr := by
        intro tr
        induction tr with
        | leaf p =>
          intro hp; exact ⟨hp p List.mem_cons_self, trivial⟩
        | node l r ihl ihr =>
          intro hlr
          have hl := ihl fun p hp => hlr p (by simp [MergeTree.leaves, hp])
          have hr := ihr fun p hp => hlr p (by simp [MergeTree.leaves, hp])
          refine ⟨by simp [MergeTree.boundary, hl.1, hr.1], hl.2, hr.2, ?_⟩
          rw [hl.1, hr.1]
          dsimp only [localMergeCost]
          rw [hShub_hubPart, Finset.inter_self, Finset.union_idempotent]
          have hne_u : (Finset.univ : Finset (Fin k)) ≠ ∅ :=
            Finset.nonempty_iff_ne_empty.mp ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          simp only [hne_u, ↓reduceIte, hShub_card, Finset.card_univ, Fintype.card_fin]
          omega
      suffices h : ∀ c : Option (Fin k), c = none →
          MergeTreeCostLe (varPart (rawUnelimNbrs (starInstance m k) π s)) c (2 * k)
            (pol.buildTree (π s)
              ((runRawEGLState (starInstance m k) π pol s.val).1.filter
                (fun p => π s ∈ p.boundary)) hne) from h _ (by rw [hpi_s])
      rintro _ rfl
      exact (htree_cost _ hleaves_bd).2
    · have hlen1 : ((runRawEGLState (starInstance m k) π pol s.val).1.filter
          (fun p => π s ∈ p.boundary)).length ≤ 1 :=
        (List.length_filter_le _ _).trans ((hstate s.val (Nat.le_of_lt s.isLt)).2 (by omega)).1
      have hperm := pol.leaves_perm (π s) _ hne
      have hllen : (pol.buildTree (π s) _ hne).leaves.length ≤ 1 := hperm.length_eq ▸ hlen1
      cases htr : pol.buildTree (π s) _ hne with
      | leaf _ => trivial
      | node l r =>
        exfalso
        rw [htr, MergeTree.leaves, List.length_append] at hllen
        have := l.leaves_length; have := r.leaves_length; omega

end

end LiftedTreewidth
