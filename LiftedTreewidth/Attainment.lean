module

public import LiftedTreewidth.Core
/-!
# Module 2: Universal Attainment (`G_{k,r}`), `Q = K̄_3` Necessity & Lower-Regime Sharpness (`H_k`)
(`LiftedTreewidth/Attainment.lean`)

Proves `Main Theorem 1b`, `1c`, `1d`, and assembles the full `MainTheorem1Spec`:
1. Leaf-bag attachment builder & standard 1-auxiliary lifting `oneAuxTree`.
2. **Main Theorem 1b (`Open Problem 1`):** `TreewidthEq (hubGraph (gkrInstance k r true)) (k + 2 + r)`
   and `OptimalLiftedWidthEq (gkrInstance k r true) (2 * k + 2 + r)` for all `k ≥ 1, r ≥ 0`.
3. **Main Theorem 1c (`Q = K̄_3` necessity):** `TreewidthEq (hubGraph (gkrInstance k 0 false)) (k + 2)`
   (`K_4` minor at `k = 1`, `G*` min-degree `δ(G*) ≥ k + 2` for `k ≥ 2`) while
   `HasTreewidthLe (G_Δ (gkrInstance k 0 false)) (2 * k + 1)` via explicit `(k + 2)`-bag path TD.
4. **Main Theorem 1d (`H_k, H_k^{+1}` sharpness):** `TreewidthEq` & `OptimalLiftedWidthEq` for
   `H_k` (`k, 2k - 1`) and `H_k^{+1}` (`k + 1, 2k`) for all `k ≥ 2`.
-/

namespace LiftedTreewidth

@[expose] public section

open Finset SimpleGraph

/-! ### 1. Reusable Tree-Decomposition Builders & Standard 1-Aux Lifting -/

/-- Attach `p` disjoint private-vertex leaf bags to an existing valid tree decomposition of a graph
on `V`, producing a valid tree decomposition of an extended graph `G_ext` on `V ⊕ Fin p`. -/
theorem hasTreewidthLe_attach_private_leaves {V : Type*} {p m w : ℕ}
    {G_ext : SimpleGraph (V ⊕ Fin p)}
    (hm : 0 < m)
    (td_tree : SimpleGraph (Fin m)) (htree : td_tree.IsTree)
    (baseBag : Fin m → Finset V)
    (hcov : ∀ v : V, ∃ t : Fin m, v ∈ baseBag t)
    (hedge_base : ∀ u v : V, G_ext.Adj (Sum.inl u) (Sum.inl v) →
      ∃ t : Fin m, u ∈ baseBag t ∧ v ∈ baseBag t)
    (hconn : ∀ v : V, (td_tree.induce {t : Fin m | v ∈ baseBag t}).Connected)
    (hbase_card : ∀ t : Fin m, (baseBag t).card ≤ w + 1)
    (attach : Fin p → Fin m)
    (leafNbrs : Fin p → Finset V)
    (hleaf_sub : ∀ j : Fin p, leafNbrs j ⊆ baseBag (attach j))
    (hleaf_edge : ∀ (j : Fin p) (v : V), G_ext.Adj (Sum.inr j) (Sum.inl v) → v ∈ leafNbrs j)
    (hleaf_indep : ∀ (j₁ j₂ : Fin p), ¬ G_ext.Adj (Sum.inr j₁) (Sum.inr j₂))
    (hleaf_card : ∀ j : Fin p, (leafNbrs j).card + 1 ≤ w + 1) :
    HasTreewidthLe G_ext w := by
  classical
  let e : Fin (m + p) ≃ Fin m ⊕ Fin p :=
    { toFun := fun i => if h : i.val < m then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - m, by omega⟩
      invFun := fun s => match s with
        | Sum.inl t => ⟨t.val, by omega⟩
        | Sum.inr j => ⟨m + j.val, by omega⟩
      left_inv := fun i => by
        by_cases h : i.val < m
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact Fin.ext (show m + (i.val - m) = i.val by omega)
      right_inv := fun s => by
        cases s with
        | inl t => simp [t.isLt]
        | inr j =>
          have hnot : ¬ m + j.val < m := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg Sum.inr (Fin.ext (show m + j.val - m = j.val by omega)) }
  let extTreeSum : SimpleGraph (Fin m ⊕ Fin p) :=
    SimpleGraph.fromRel fun x y => match x, y with
      | Sum.inl t₁, Sum.inl t₂ => td_tree.Adj t₁ t₂
      | Sum.inr j, Sum.inl t => t = attach j
      | _, _ => False
  have hext_adj : ∀ x y : Fin m ⊕ Fin p, extTreeSum.Adj x y ↔
      match x, y with
      | Sum.inl t₁, Sum.inl t₂ => td_tree.Adj t₁ t₂
      | Sum.inr j, Sum.inl t => t = attach j
      | Sum.inl t, Sum.inr j => t = attach j
      | Sum.inr _, Sum.inr _ => False := by
    intro x y
    cases x <;> cases y <;> simp only [extTreeSum, SimpleGraph.fromRel_adj, ne_eq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true, true_and, or_false, false_or,
      and_false]
    exact ⟨fun ⟨_, h⟩ => h.elim id SimpleGraph.Adj.symm, fun h => ⟨h.ne, Or.inl h⟩⟩
  have hext_tree : extTreeSum.IsTree := by
    have hconn_ext : extTreeSum.Connected := by
      have : Nonempty (Fin m ⊕ Fin p) := ⟨Sum.inl ⟨0, hm⟩⟩
      refine Connected.mk fun x y => ?_
      have hbase_reach : ∀ t₁ t₂ : Fin m, extTreeSum.Reachable (Sum.inl t₁) (Sum.inl t₂) := by
        intro t₁ t₂
        rcases htree.connected.preconnected t₁ t₂ with ⟨q⟩
        let f : td_tree →g extTreeSum := ⟨Sum.inl, fun h => (hext_adj _ _).mpr h⟩
        exact ⟨q.map f⟩
      cases x with
      | inl t₁ =>
        cases y with
        | inl t₂ => exact hbase_reach t₁ t₂
        | inr j₂ =>
          have hadj : extTreeSum.Adj (Sum.inl (attach j₂)) (Sum.inr j₂) := (hext_adj _ _).mpr rfl
          exact (hbase_reach t₁ (attach j₂)).trans hadj.reachable
      | inr j₁ =>
        have hadj₁ : extTreeSum.Adj (Sum.inr j₁) (Sum.inl (attach j₁)) := (hext_adj _ _).mpr rfl
        cases y with
        | inl t₂ => exact hadj₁.reachable.trans (hbase_reach (attach j₁) t₂)
        | inr j₂ =>
          have hadj₂ : extTreeSum.Adj (Sum.inl (attach j₂)) (Sum.inr j₂) := (hext_adj _ _).mpr rfl
          exact hadj₁.reachable.trans ((hbase_reach (attach j₁) (attach j₂)).trans hadj₂.reachable)
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn_ext, ?_⟩
    let _ := Classical.decRel td_tree.Adj
    let _ := Classical.decRel extTreeSum.Adj
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    have hbase_edges : td_tree.edgeFinset.card + 1 = m := by
      simpa [Fintype.card_fin] using htree.card_edgeFinset
    have hedge_ext : extTreeSum.edgeFinset.card = td_tree.edgeFinset.card + p := by
      let S₁ : Finset (Sym2 (Fin m ⊕ Fin p)) :=
        td_tree.edgeFinset.image (Sym2.map Sum.inl)
      let S₂ : Finset (Sym2 (Fin m ⊕ Fin p)) :=
        Finset.univ.image (fun j : Fin p => s(Sum.inr j, Sum.inl (attach j)))
      have hunion : extTreeSum.edgeFinset = S₁ ∪ S₂ := by
        ext e'
        induction e' using Sym2.ind with
        | _ x y =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
            S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and]
          rw [hext_adj]
          cases x with
          | inl t₁ =>
            cases y with
            | inl t₂ =>
              dsimp only
              constructor
              · intro h; left; exact ⟨s(t₁, t₂), h, rfl⟩
              · rintro (⟨e₀, he₀, hmap⟩ | ⟨j, h⟩)
                · induction e₀ using Sym2.ind with
                  | _ a b =>
                    change s(Sum.inl a, Sum.inl b) = s(Sum.inl t₁, Sum.inl t₂) at hmap
                    rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · exact Sum.inl.inj h1 ▸ Sum.inl.inj h2 ▸ he₀
                    · exact (Sum.inl.inj h1 ▸ Sum.inl.inj h2 ▸ he₀).symm
                · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by simp)
            | inr j₂ =>
              dsimp only
              constructor
              · intro h; right; exact ⟨j₂, by simp [h]⟩
              · rintro (⟨e₀, _, hmap⟩ | ⟨j, h⟩)
                · induction e₀ using Sym2.ind with
                  | _ a b =>
                    change s(Sum.inl a, Sum.inl b) = s(Sum.inl t₁, Sum.inr j₂) at hmap
                    rcases Sym2.eq_iff.mp hmap with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact absurd h2 (by simp)
                    · exact absurd h1 (by simp)
                · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
                  · exact absurd h1 (by simp)
                  · have hj : j = j₂ := Sum.inr.inj h1
                    subst hj; exact (Sum.inl.inj h2).symm
          | inr j₁ =>
            cases y with
            | inl t₂ =>
              dsimp only
              constructor
              · intro h; right; exact ⟨j₁, by simp [h]⟩
              · rintro (⟨e₀, _, hmap⟩ | ⟨j, h⟩)
                · induction e₀ using Sym2.ind with
                  | _ a b =>
                    change s(Sum.inl a, Sum.inl b) = s(Sum.inr j₁, Sum.inl t₂) at hmap
                    rcases Sym2.eq_iff.mp hmap with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact absurd h1 (by simp)
                    · exact absurd h2 (by simp)
                · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
                  · have hj : j = j₁ := Sum.inr.inj h1
                    subst hj; exact (Sum.inl.inj h2).symm
                  · exact absurd h1 (by simp)
            | inr j₂ =>
              dsimp only
              simp only [false_iff, not_or, not_exists, not_and]
              refine ⟨fun e₀ _ hmap => ?_, fun j h => ?_⟩
              · induction e₀ using Sym2.ind with
                | _ a b =>
                  change s(Sum.inl a, Sum.inl b) = s(Sum.inr j₁, Sum.inr j₂) at hmap
                  rcases Sym2.eq_iff.mp hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by simp)
              · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact absurd h2 (by simp)
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro e' h1 h2
        rcases Finset.mem_image.mp h1 with ⟨e₀, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨j, _, h2'⟩
        induction e₀ using Sym2.ind with
        | _ a b =>
          rcases Sym2.eq_iff.mp h2' with ⟨h1', _⟩ | ⟨h1', _⟩ <;> exact absurd h1' (by simp)
      have hS₁ : S₁.card = td_tree.edgeFinset.card :=
        Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)
      have hS₂ : S₂.card = p := by
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ heq => by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Sum.inr.inj h1
          · exact absurd h1 (by simp)), Finset.card_univ, Fintype.card_fin]
      rw [hunion, Finset.card_union_of_disjoint hdisj, hS₁, hS₂]
    rw [← SimpleGraph.edgeFinset_card, hedge_ext]
    omega
  let bagSum : Fin m ⊕ Fin p → Finset (V ⊕ Fin p)
    | Sum.inl t => (baseBag t).map ⟨Sum.inl, Sum.inl_injective⟩
    | Sum.inr j => insert (Sum.inr j) ((leafNbrs j).map ⟨Sum.inl, Sum.inl_injective⟩)
  let td : TreeDecomposition G_ext (Fin (m + p)) :=
    { tree := extTreeSum.comap e
      bag := fun idx => bagSum (e idx) }
  have hiso : td.tree ≃g extTreeSum := { toEquiv := e, map_rel_iff' := Iff.rfl }
  refine ⟨m + p, by omega, td, ⟨hiso.isTree_iff.mpr hext_tree, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    cases x with
    | inl v =>
      rcases hcov v with ⟨t, ht⟩
      exact ⟨e.symm (Sum.inl t), by simp [td, bagSum, ht]⟩
    | inr j =>
      exact ⟨e.symm (Sum.inr j), by simp [td, bagSum]⟩
  · intro x y hxy
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        rcases hedge_base u v hxy with ⟨t, hu, hv⟩
        exact ⟨e.symm (Sum.inl t), by simp [td, bagSum, hu], by simp [td, bagSum, hv]⟩
      | inr j =>
        have hu : u ∈ leafNbrs j := hleaf_edge j u hxy.symm
        exact ⟨e.symm (Sum.inr j), by simp [td, bagSum, hu], by simp [td, bagSum]⟩
    | inr j =>
      cases y with
      | inl v =>
        have hv : v ∈ leafNbrs j := hleaf_edge j v hxy
        exact ⟨e.symm (Sum.inr j), by simp [td, bagSum], by simp [td, bagSum, hv]⟩
      | inr j' => exact False.elim (hleaf_indep j j' hxy)
  · intro x
    suffices hsum : (extTreeSum.induce {s : Fin m ⊕ Fin p | x ∈ bagSum s}).Connected by
      let eS : {idx : Fin (m + p) | x ∈ td.bag idx} ≃
          {s : Fin m ⊕ Fin p | x ∈ bagSum s} :=
        { toFun := fun a => ⟨e a.1, a.2⟩
          invFun := fun b => ⟨e.symm b.1, by
            change x ∈ bagSum (e (e.symm b.1)); rw [e.apply_symm_apply]; exact b.2⟩
          left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
          right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1) }
      let isoS : (td.tree.induce {idx : Fin (m + p) | x ∈ td.bag idx}) ≃g
          (extTreeSum.induce {s : Fin m ⊕ Fin p | x ∈ bagSum s}) :=
        { toEquiv := eS, map_rel_iff' := Iff.rfl }
      exact isoS.connected_iff.mpr hsum
    cases x with
    | inr j =>
      have hmem_iff : ∀ s : Fin m ⊕ Fin p, Sum.inr j ∈ bagSum s ↔ s = Sum.inr j := by
        intro s; cases s <;> simp [bagSum, eq_comm]
      have : Nonempty {s : Fin m ⊕ Fin p | Sum.inr j ∈ bagSum s} :=
        ⟨⟨Sum.inr j, (hmem_iff _).mpr rfl⟩⟩
      exact Connected.mk fun a b => by
        have ha : a.1 = Sum.inr j := (hmem_iff a.1).mp a.2
        have hb : b.1 = Sum.inr j := (hmem_iff b.1).mp b.2
        have : a = b := Subtype.ext (ha.trans hb.symm)
        rw [this]
    | inl v =>
      rcases hcov v with ⟨t₀, ht₀⟩
      have hv0 : Sum.inl v ∈ bagSum (Sum.inl t₀) := by simp [bagSum, ht₀]
      have : Nonempty {s : Fin m ⊕ Fin p | Sum.inl v ∈ bagSum s} := ⟨⟨Sum.inl t₀, hv0⟩⟩
      refine Connected.mk ?_
      have hto_base : ∀ (s : Fin m ⊕ Fin p) (hs : Sum.inl v ∈ bagSum s),
          (extTreeSum.induce {s | Sum.inl v ∈ bagSum s}).Reachable ⟨s, hs⟩ ⟨Sum.inl t₀, hv0⟩ := by
        intro s hs
        cases s with
        | inl t =>
          have ht : v ∈ baseBag t := by simpa [bagSum] using hs
          rcases (hconn v).preconnected ⟨t, ht⟩ ⟨t₀, ht₀⟩ with ⟨q⟩
          let f : (td_tree.induce {u : Fin m | v ∈ baseBag u}) →g
              (extTreeSum.induce {s | Sum.inl v ∈ bagSum s}) :=
            ⟨fun u => ⟨Sum.inl u.1, Finset.mem_map.mpr ⟨v, u.2, rfl⟩⟩, fun h => (hext_adj _ _).mpr h⟩
          exact ⟨q.map f⟩
        | inr j =>
          have hvj : v ∈ leafNbrs j := by simpa [bagSum] using hs
          have hva : v ∈ baseBag (attach j) := hleaf_sub j hvj
          have hva' : Sum.inl v ∈ bagSum (Sum.inl (attach j)) := by simp [bagSum, hva]
          have hstep : (extTreeSum.induce {s | Sum.inl v ∈ bagSum s}).Adj
              ⟨Sum.inr j, hs⟩ ⟨Sum.inl (attach j), hva'⟩ := (hext_adj _ _).mpr rfl
          rcases (hconn v).preconnected ⟨attach j, hva⟩ ⟨t₀, ht₀⟩ with ⟨q⟩
          let f : (td_tree.induce {u : Fin m | v ∈ baseBag u}) →g
              (extTreeSum.induce {s | Sum.inl v ∈ bagSum s}) :=
            ⟨fun u => ⟨Sum.inl u.1, Finset.mem_map.mpr ⟨v, u.2, rfl⟩⟩, fun h => (hext_adj _ _).mpr h⟩
          exact hstep.reachable.trans ⟨q.map f⟩
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
      exact (hto_base s₁ hs₁).trans (hto_base s₂ hs₂).symm
  · intro idx
    dsimp only [td]
    cases h : e idx with
    | inl t => simpa [bagSum] using hbase_card t
    | inr j =>
      have hcard_j : (bagSum (Sum.inr j)).card ≤ (leafNbrs j).card + 1 := by
        dsimp only [bagSum]
        calc (insert (Sum.inr j) ((leafNbrs j).map ⟨Sum.inl, Sum.inl_injective⟩)).card
            ≤ ((leafNbrs j).map ⟨Sum.inl, Sum.inl_injective⟩).card + 1 := Finset.card_insert_le _ _
          _ = (leafNbrs j).card + 1 := by simp
      exact hcard_j.trans (hleaf_card j)

/-- Standard 1-auxiliary summation tree for a 3-term constraint (`assign = [0, 0, 1]`, `root = 1`). -/
abbrev oneAuxTree {V K : Type*} (I : CouplingInstance V K) (h : K) :
    SummationTree I h where
  numNodes := 2
  root := 1
  parent := fun _ => 1
  assign := fun i => if i.val < 2 then 0 else 1

theorem oneAuxTree_valid {V K : Type*} (I : CouplingInstance V K) (h : K)
    (hlen : (I.terms h).length = 3) : (oneAuxTree I h).Valid := by
  refine ⟨le_rfl, rfl, fun t => ⟨1, rfl⟩, fun t hleaf => ?_⟩
  fin_cases t
  · exact ⟨⟨0, by omega⟩, by simp [oneAuxTree]⟩
  · exact False.elim (hleaf 0 (by simp [oneAuxTree]) rfl)

/-- Helper: in `oneAuxTree`, `AuxVar` is canonically equivalent to `K` (unique non-root node `0`). -/
def oneAuxEquiv {V K : Type*} (I : CouplingInstance V K) :
    AuxVar (⟨fun h => oneAuxTree I h⟩ : PartialSumLifting I) ≃ K where
  toFun := fun x => x.1
  invFun := fun h => ⟨h, ⟨0, by simp [oneAuxTree]⟩⟩
  left_inv := fun ⟨h, ⟨t, ht⟩⟩ => by
    fin_cases t
    · rfl
    · exact False.elim (ht rfl)
  right_inv := fun _ => rfl

/-- Helper: filter cardinality bounds for `Fin k` suffixes and prefixes. -/
theorem card_filter_ge_fin {k : ℕ} (j : Fin k) :
    (Finset.univ.filter fun i : Fin k => j.val ≤ i.val).card ≤ k - j.val := by
  have hsum : (Finset.univ.filter fun i : Fin k => j.val ≤ i.val).card +
      (Finset.univ.filter fun i : Fin k => ¬ j.val ≤ i.val).card = k := by
    simpa [Fintype.card_fin] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (p := fun i : Fin k => j.val ≤ i.val)
  have hlt_card : j.val ≤ (Finset.univ.filter fun i : Fin k => ¬ j.val ≤ i.val).card := by
    have hinj : (Finset.range j.val).card ≤
        (Finset.univ.filter fun i : Fin k => ¬ j.val ≤ i.val).card := by
      refine Finset.card_le_card_of_injOn (fun x => ⟨x % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := j.isLt; omega))⟩) ?_ ?_
      · intro x hx
        have hxj : x < j.val := Finset.mem_range.mp hx
        have hxk : x < k := lt_trans hxj j.isLt
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        simpa [Nat.mod_eq_of_lt hxk] using hxj
      · intro x hx y hy hxy
        have hxj : x < j.val := Finset.mem_range.mp hx
        have hyj : y < j.val := Finset.mem_range.mp hy
        have := congrArg Fin.val hxy
        simp only [Nat.mod_eq_of_lt (lt_trans hxj j.isLt),
          Nat.mod_eq_of_lt (lt_trans hyj j.isLt)] at this
        exact this
    simpa using hinj
  omega

theorem card_filter_le_fin {k : ℕ} (j : Fin k) :
    (Finset.univ.filter fun i : Fin k => i.val ≤ j.val).card ≤ j.val + 1 := by
  have hle : (Finset.univ.filter fun i : Fin k => i.val ≤ j.val).card ≤
      (Finset.range (j.val + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun i => i.val) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_coe, Finset.mem_range]; omega
    · intro i _ i' _ h; exact Fin.ext h
  simpa using hle

/-! ### 2. Main Theorem 1b: Universal Attainment Family `G_{k, r}` (`k ≥ 1, r ≥ 0`) -/

theorem gkrInstance_valid (k r : ℕ) (qClique : Bool) : (gkrInstance k r qClique).Valid := by
  refine couplingInstance_valid_of_linear _ (fun _ => List.cons_ne_nil _ _) ?_
  intro j t ht
  simp only [gkrInstance, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨gkrA j, 1, rfl⟩
  · exact ⟨gkrB j, 1, rfl⟩
  · exact ⟨gkrC j, 1, rfl⟩

theorem gkrCoreGraph_adj_iff {k r : ℕ} {qClique : Bool} (x y : GkrVert k r) :
    (gkrCoreGraph k r qClique).Adj x y ↔
      x ≠ y ∧ (gkrCoreRel k r qClique x y ∨ gkrCoreRel k r qClique y x) :=
  SimpleGraph.fromRel_adj _ x y

theorem varInConstraint_gkr_iff {k r : ℕ} {qClique : Bool} (j : Fin k) (v : GkrVert k r) :
    varInConstraint (gkrInstance k r qClique) j v ↔
      v = gkrA j ∨ v = gkrB j ∨ v = gkrC j := by
  simp only [varInConstraint, gkrInstance, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, linearTerm, Finset.mem_singleton]

/-- Unified 3-branch star-of-paths upper bound for `hubGraph (gkrInstance k r qClique)`:
`HasTreewidthLe (hubGraph (gkrInstance k r qClique)) (k + 2 + r)` for ALL `k ≥ 1, r ≥ 0`,
BOTH `qClique = true` AND `qClique = false`! -/
theorem hasTreewidthLe_hubGraph_gkr (k r : ℕ) (qClique : Bool) (hk : 1 ≤ k) :
    HasTreewidthLe (hubGraph (gkrInstance k r qClique)) (k + 2 + r) := by
  classical
  let m := 3 * k + 1
  have hm : 0 < m := by omega
  let root : Fin m := ⟨3 * k, by omega⟩
  let bIdx : Fin 3 → Fin k → Fin m := fun s j => ⟨s.val * k + j.val, by
    have hsm : s.val * k ≤ 2 * k := Nat.mul_le_mul_right k (by have := s.isLt; omega)
    have hj := j.isLt; omega⟩
  let par : Fin m → Fin m := fun idx =>
    if h : idx.val < 3 * k then
      if hlast : idx.val % k + 1 < k then ⟨idx.val + 1, by omega⟩ else root
    else root
  have hpar_root : par root = root := by simp [par, root]
  have hpar_gt : ∀ idx : Fin m, idx ≠ root → idx.val < (par idx).val := by
    intro idx hne
    have hlt : idx.val < 3 * k := by
      have := idx.isLt; have hne' : idx.val ≠ 3 * k := fun h => hne (Fin.ext h); omega
    dsimp only [par]
    simp only [hlt, ↓reduceDIte]
    split_ifs with hlast
    · simp
    · show idx.val < 3 * k; exact hlt
  have hreach : ∀ idx : Fin m, ∃ d : ℕ, par^[d] idx = root := by
    intro idx
    suffices h : ∀ c : ℕ, ∀ t : Fin m, 3 * k - t.val ≤ c → ∃ d, par^[d] t = root by
      exact h (3 * k) idx (by omega)
    intro c
    induction c with
    | zero =>
      intro t ht; refine ⟨0, Fin.ext ?_⟩; have := t.isLt; show t.val = 3 * k; omega
    | succ c ih =>
      intro t ht
      by_cases htr : t = root
      · exact ⟨0, htr⟩
      · have hgt := hpar_gt t htr
        rcases ih (par t) (by omega) with ⟨d, hd⟩
        exact ⟨d + 1, by rw [Function.iterate_succ_apply]; exact hd⟩
  let allU : Finset (GkrVert k r ⊕ Fin k) := Finset.univ.image (fun i : Fin r => Sum.inl (gkrU i))
  let allQ : Finset (GkrVert k r ⊕ Fin k) := Finset.univ.image (fun i : Fin 3 => Sum.inl (gkrQ i))
  let allZ : Finset (GkrVert k r ⊕ Fin k) := Finset.univ.image (fun j : Fin k => Sum.inr j)
  let branchBag : Fin 3 → Fin k → Finset (GkrVert k r ⊕ Fin k) := fun s j =>
    ((Finset.univ.filter fun i : Fin k => j.val ≤ i.val).image (fun i => Sum.inl (Sum.inl (s, i)))) ∪
    ((Finset.univ.filter fun i : Fin k => i.val ≤ j.val).image (fun i => Sum.inr i)) ∪
    ((Finset.univ.filter fun q : Fin 3 => q ≠ s).image (fun q => Sum.inl (gkrQ q))) ∪
    allU
  let bag : Fin m → Finset (GkrVert k r ⊕ Fin k) := fun idx =>
    if h : idx.val < 3 * k then
      branchBag ⟨idx.val / k, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨idx.val % k, Nat.mod_lt _ (by omega)⟩
    else allZ ∪ allQ ∪ allU
  have hbag_bIdx : ∀ (s : Fin 3) (j : Fin k), bag (bIdx s j) = branchBag s j := by
    intro s j
    have hlt : (bIdx s j).val < 3 * k := by
      dsimp only [bIdx]; have := Nat.mul_le_mul_right k (show s.val ≤ 2 by have := s.isLt; omega); have := j.isLt; omega
    have hdiv : (s.val * k + j.val) / k = s.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (s.val * k + j.val) % k = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    dsimp only [bag]; simp only [hlt, ↓reduceDIte]
    congr 1 <;> exact Fin.ext (by dsimp only [bIdx]; assumption)
  have hbag_root : bag root = allZ ∪ allQ ∪ allU := by dsimp only [bag, root]; simp
  have hpar_bIdx_lt : ∀ (s : Fin 3) (j : Fin k) (hj : j.val + 1 < k),
      par (bIdx s j) = bIdx s ⟨j.val + 1, hj⟩ := by
    intro s j hj
    have hlt : (bIdx s j).val < 3 * k := by
      dsimp only [bIdx]; have := Nat.mul_le_mul_right k (show s.val ≤ 2 by have := s.isLt; omega); have := j.isLt; omega
    have hmod : (s.val * k + j.val) % k = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hcond : (bIdx s j).val % k + 1 < k := by dsimp only [bIdx]; rw [hmod]; exact hj
    dsimp only [par]; simp only [hlt, hcond, ↓reduceDIte]
    exact Fin.ext (by dsimp only [bIdx]; omega)
  have hpar_bIdx_last : ∀ (s : Fin 3) (j : Fin k) (hj : ¬ j.val + 1 < k),
      par (bIdx s j) = root := by
    intro s j hj
    have hlt : (bIdx s j).val < 3 * k := by
      dsimp only [bIdx]; have := Nat.mul_le_mul_right k (show s.val ≤ 2 by have := s.isLt; omega); have := j.isLt; omega
    have hmod : (s.val * k + j.val) % k = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hcond : ¬ (bIdx s j).val % k + 1 < k := by dsimp only [bIdx]; rw [hmod]; exact hj
    dsimp only [par]; simp only [hlt, hcond, ↓reduceDIte]
  have hbIdx_decomp : ∀ idx : Fin m, idx ≠ root → ∃ (s : Fin 3) (j : Fin k), idx = bIdx s j := by
    intro idx hne
    have hlt : idx.val < 3 * k := by
      have := idx.isLt; have hne' : idx.val ≠ 3 * k := fun h => hne (Fin.ext h); omega
    refine ⟨⟨idx.val / k, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨idx.val % k, Nat.mod_lt _ (by omega)⟩,
      Fin.ext ?_⟩
    dsimp only [bIdx]; rw [Nat.mul_comm]; exact (Nat.div_add_mod idx.val k).symm
  let T := rootedTreeGraph root par
  have hT : T.IsTree := isTree_rootedTreeGraph hm root par hpar_root hreach
  have hstep_bIdx : ∀ (s : Fin 3) (j : Fin k) (hj : j.val + 1 < k),
      T.Adj (bIdx s j) (bIdx s ⟨j.val + 1, hj⟩) := by
    intro s j hj
    have hne_r : bIdx s j ≠ root := fun h => by
      have h1 := congrArg Fin.val h; dsimp only [bIdx, root] at h1
      have := Nat.mul_le_mul_right k (show s.val ≤ 2 by have := s.isLt; omega); have := j.isLt; omega
    exact ⟨fun h => by have := congrArg Fin.val h; dsimp only [bIdx] at this; omega,
      Or.inl ⟨hne_r, hpar_bIdx_lt s j hj⟩⟩
  have hstep_last : ∀ (s : Fin 3) (j : Fin k) (hj : ¬ j.val + 1 < k),
      T.Adj (bIdx s j) root := by
    intro s j hj
    have hne_r : bIdx s j ≠ root := fun h => by
      have h1 := congrArg Fin.val h; dsimp only [bIdx, root] at h1
      have := Nat.mul_le_mul_right k (show s.val ≤ 2 by have := s.isLt; omega); have := j.isLt; omega
    exact ⟨hne_r, Or.inl ⟨hne_r, hpar_bIdx_last s j hj⟩⟩
  refine ⟨m, hm, ⟨T, bag⟩, ⟨hT, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    dsimp only
    rcases x with (⟨s, j⟩ | (q | u)) | z
    · refine ⟨bIdx s ⟨0, by omega⟩, ?_⟩
      rw [hbag_bIdx]; simp [branchBag, -Fin.val_fin_le]
    · refine ⟨root, ?_⟩; rw [hbag_root]; simp [allQ, gkrQ]
    · refine ⟨root, ?_⟩; rw [hbag_root]; simp [allU, gkrU]
    · refine ⟨root, ?_⟩; rw [hbag_root]; simp [allZ]
  · intro x y hxy
    dsimp only
    have hcore_cov : ∀ (u v : GkrVert k r), (gkrCoreGraph k r qClique).Adj u v →
        ∃ t : Fin m, Sum.inl u ∈ bag t ∧ Sum.inl v ∈ bag t := by
      intro u v huv
      have hrel : ∀ (a b : GkrVert k r), gkrCoreRel k r qClique a b →
          ∃ t : Fin m, Sum.inl a ∈ bag t ∧ Sum.inl b ∈ bag t := by
        intro a b hab
        rcases a with ⟨s₁, j₁⟩ | (q₁ | u₁) <;> rcases b with ⟨s₂, j₂⟩ | (q₂ | u₂) <;>
          simp only [gkrCoreRel] at hab
        · subst hab; exact ⟨bIdx s₁ ⟨0, by omega⟩,
            by rw [hbag_bIdx]; simp [branchBag, -Fin.val_fin_le],
            by rw [hbag_bIdx]; simp [branchBag, -Fin.val_fin_le]⟩
        · exact ⟨bIdx s₁ ⟨0, by omega⟩,
            by rw [hbag_bIdx]; simp [branchBag, -Fin.val_fin_le],
            by rw [hbag_bIdx]; simp [branchBag, gkrQ, hab.symm]⟩
        · exact ⟨root, by rw [hbag_root]; simp [allQ, gkrQ], by rw [hbag_root]; simp [allQ, gkrQ]⟩
        · exact ⟨bIdx s₂ ⟨0, by omega⟩, by rw [hbag_bIdx]; simp [branchBag, allU, gkrU],
            by rw [hbag_bIdx]; simp [branchBag, -Fin.val_fin_le]⟩
        · exact ⟨root, by rw [hbag_root]; simp [allU, gkrU], by rw [hbag_root]; simp [allQ, gkrQ]⟩
        · exact ⟨root, by rw [hbag_root]; simp [allU, gkrU], by rw [hbag_root]; simp [allU, gkrU]⟩
      rcases (gkrCoreGraph_adj_iff u v).mp huv with ⟨_, h | h⟩
      · exact hrel u v h
      · rcases hrel v u h with ⟨t, hv, hu⟩; exact ⟨t, hu, hv⟩
    have hhub_cov : ∀ (u : GkrVert k r) (z : Fin k),
        varInConstraint (gkrInstance k r qClique) z u →
        ∃ t : Fin m, Sum.inl u ∈ bag t ∧ Sum.inr z ∈ bag t := by
      intro u z hu
      rw [varInConstraint_gkr_iff] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨bIdx 0 z, by rw [hbag_bIdx]; simp [branchBag, gkrA], by rw [hbag_bIdx]; simp [branchBag]⟩
      · exact ⟨bIdx 1 z, by rw [hbag_bIdx]; simp [branchBag, gkrB], by rw [hbag_bIdx]; simp [branchBag]⟩
      · exact ⟨bIdx 2 z, by rw [hbag_bIdx]; simp [branchBag, gkrC], by rw [hbag_bIdx]; simp [branchBag]⟩
    cases x with
    | inl u => cases y with
      | inl v => exact hcore_cov u v hxy
      | inr z => exact hhub_cov u z hxy
    | inr z => cases y with
      | inl v => rcases hhub_cov v z hxy with ⟨t, hv, hz⟩; exact ⟨t, hz, hv⟩
      | inr _ => exact False.elim hxy
  · have hclimb_root : ∀ (x : GkrVert k r ⊕ Fin k) (hx_r : x ∈ bag root)
        (s : Fin 3) (j : Fin k) (hup : ∀ j' : Fin k, j.val ≤ j'.val → x ∈ bag (bIdx s j')),
        (T.induce {t : Fin m | x ∈ bag t}).Reachable ⟨bIdx s j, hup j le_rfl⟩ ⟨root, hx_r⟩ := by
      intro x hx_r s j hup
      suffices h : ∀ d : ℕ, ∀ j' : Fin k, k - j'.val ≤ d →
          (hup' : ∀ j'' : Fin k, j'.val ≤ j''.val → x ∈ bag (bIdx s j'')) →
          (T.induce {t : Fin m | x ∈ bag t}).Reachable ⟨bIdx s j', hup' j' le_rfl⟩ ⟨root, hx_r⟩ by
        exact h k j (by omega) hup
      intro d; induction d with
      | zero => intro j' hj'; omega
      | succ d ih =>
        intro j' hj' hup'
        by_cases hlt : j'.val + 1 < k
        · have hstep : (T.induce {t : Fin m | x ∈ bag t}).Adj
              ⟨bIdx s j', hup' j' le_rfl⟩
              ⟨bIdx s ⟨j'.val + 1, hlt⟩, hup' ⟨j'.val + 1, hlt⟩ (by dsimp only; omega)⟩ :=
            hstep_bIdx s j' hlt
          exact hstep.reachable.trans (ih ⟨j'.val + 1, hlt⟩ (by dsimp only; omega)
            (fun j'' hle => hup' j'' (by dsimp only at hle; omega)))
        · have hstep : (T.induce {t : Fin m | x ∈ bag t}).Adj
              ⟨bIdx s j', hup' j' le_rfl⟩ ⟨root, hx_r⟩ := hstep_last s j' hlt
          exact hstep.reachable
    have hdown_zero : ∀ (x : GkrVert k r ⊕ Fin k) (s : Fin 3) (j : Fin k)
        (hdn : ∀ j' : Fin k, j'.val ≤ j.val → x ∈ bag (bIdx s j')),
        (T.induce {t : Fin m | x ∈ bag t}).Reachable
          ⟨bIdx s j, hdn j le_rfl⟩ ⟨bIdx s ⟨0, by omega⟩, hdn ⟨0, by omega⟩ (Nat.zero_le _)⟩ := by
      intro x s j hdn
      suffices h : ∀ d : ℕ, ∀ j' : Fin k, j'.val = d →
          (hdn' : ∀ j'' : Fin k, j''.val ≤ j'.val → x ∈ bag (bIdx s j'')) →
          (T.induce {t : Fin m | x ∈ bag t}).Reachable
            ⟨bIdx s j', hdn' j' le_rfl⟩ ⟨bIdx s ⟨0, by omega⟩, hdn' ⟨0, by omega⟩ (Nat.zero_le _)⟩ by
        exact h j.val j rfl hdn
      intro d; induction d with
      | zero =>
        intro j' hj' hdn'
        have hj0 : j' = ⟨0, by omega⟩ := Fin.ext hj'
        have hsub : (⟨bIdx s j', hdn' j' le_rfl⟩ : {t : Fin m | x ∈ bag t}) =
            ⟨bIdx s ⟨0, by omega⟩, hdn' ⟨0, by omega⟩ (Nat.zero_le _)⟩ :=
          Subtype.ext (congrArg (bIdx s) hj0)
        rw [hsub]
      | succ d ih =>
        intro j' hj' hdn'
        have hd_lt : d < k := by omega
        have hj'_eq : j' = ⟨d + 1, by omega⟩ := Fin.ext hj'
        have hstep : (T.induce {t : Fin m | x ∈ bag t}).Adj
            ⟨bIdx s ⟨d, hd_lt⟩, hdn' ⟨d, hd_lt⟩ (by dsimp only; omega)⟩ ⟨bIdx s j', hdn' j' le_rfl⟩ := by
          simpa [hj'_eq] using hstep_bIdx s ⟨d, hd_lt⟩ (by dsimp only; omega)
        exact hstep.symm.reachable.trans (ih ⟨d, hd_lt⟩ rfl
          (fun j'' hle => hdn' j'' (by dsimp only at hle; omega)))
    intro x
    dsimp only
    rcases x with (⟨s₀, j₀⟩ | (q₀ | u₀)) | z₀
    · have h0 : Sum.inl (Sum.inl (s₀, j₀)) ∈ bag (bIdx s₀ ⟨0, by omega⟩) := by
        rw [hbag_bIdx]; simp [branchBag, -Fin.val_fin_le]
      have : Nonempty {t : Fin m | Sum.inl (Sum.inl (s₀, j₀)) ∈ bag t} := ⟨⟨bIdx s₀ ⟨0, by omega⟩, h0⟩⟩
      refine Connected.mk ?_
      have hto : ∀ (t : Fin m) (ht : Sum.inl (Sum.inl (s₀, j₀)) ∈ bag t),
          (T.induce {t | Sum.inl (Sum.inl (s₀, j₀)) ∈ bag t}).Reachable ⟨t, ht⟩ ⟨bIdx s₀ ⟨0, by omega⟩, h0⟩ := by
        intro t ht
        by_cases htr : t = root
        · subst htr; rw [hbag_root] at ht; simp [allZ, allQ, allU, gkrQ, gkrU] at ht
        · rcases hbIdx_decomp t htr with ⟨s, j, rfl⟩
          rw [hbag_bIdx] at ht
          have hmem : s = s₀ ∧ j.val ≤ j₀.val := by
            simp only [branchBag, allU, gkrQ, gkrU, Finset.mem_union, Finset.mem_image,
              Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq,
              reduceCtorEq, and_false, exists_false, or_false] at ht
            rcases ht with ⟨i, hji, hs, rfl⟩; exact ⟨hs, hji⟩
          rcases hmem with ⟨rfl, hle⟩
          exact hdown_zero _ s j fun j' hj' => by
            rw [hbag_bIdx]; simp only [branchBag, Finset.mem_union, Finset.mem_image,
              Finset.mem_filter, Finset.mem_univ, true_and]
            left; left; left; exact ⟨j₀, by omega, rfl⟩
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩; exact (hto t₁ ht₁).trans (hto t₂ ht₂).symm
    · change (T.induce {t : Fin m | Sum.inl (gkrQ q₀) ∈ bag t}).Connected
      have hr : Sum.inl (gkrQ q₀) ∈ bag root := by rw [hbag_root]; simp [allQ]
      have : Nonempty {t : Fin m | Sum.inl (gkrQ q₀) ∈ bag t} := ⟨⟨root, hr⟩⟩
      refine Connected.mk ?_
      have hto : ∀ (t : Fin m) (ht : Sum.inl (gkrQ q₀) ∈ bag t),
          (T.induce {t | Sum.inl (gkrQ q₀) ∈ bag t}).Reachable ⟨t, ht⟩ ⟨root, hr⟩ := by
        intro t ht
        by_cases htr : t = root
        · subst htr; exact Reachable.refl _
        · rcases hbIdx_decomp t htr with ⟨s, j, rfl⟩
          rw [hbag_bIdx] at ht
          have hne : q₀ ≠ s := by
            simp only [branchBag, allU, gkrQ, gkrU, Finset.mem_union, Finset.mem_image,
              Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq, Sum.inr.injEq,
              reduceCtorEq, and_false, exists_false, or_false, false_or] at ht
            rcases ht with ⟨q, hqs, rfl⟩; exact hqs
          exact hclimb_root _ hr s j fun j' _ => by
            rw [hbag_bIdx]; simp [branchBag, gkrQ, hne]
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩; exact (hto t₁ ht₁).trans (hto t₂ ht₂).symm
    · change (T.induce {t : Fin m | Sum.inl (gkrU u₀) ∈ bag t}).Connected
      have hall : ∀ t : Fin m, Sum.inl (gkrU u₀) ∈ bag t := by
        intro t; by_cases htr : t = root
        · subst htr; rw [hbag_root]; simp [allU]
        · rcases hbIdx_decomp t htr with ⟨s, j, rfl⟩; rw [hbag_bIdx]; simp [branchBag, allU]
      have : Nonempty {t : Fin m | Sum.inl (gkrU u₀) ∈ bag t} := ⟨⟨root, hall root⟩⟩
      refine Connected.mk fun a b => ?_
      rcases hT.connected.preconnected a.1 b.1 with ⟨q⟩
      let f : T →g (T.induce {t : Fin m | Sum.inl (gkrU u₀) ∈ bag t}) :=
        ⟨fun t => ⟨t, hall t⟩, fun h => h⟩
      exact ⟨q.map f⟩
    · have hr : Sum.inr z₀ ∈ bag root := by rw [hbag_root]; simp [allZ]
      have : Nonempty {t : Fin m | Sum.inr z₀ ∈ bag t} := ⟨⟨root, hr⟩⟩
      refine Connected.mk ?_
      have hto : ∀ (t : Fin m) (ht : Sum.inr z₀ ∈ bag t),
          (T.induce {t | Sum.inr z₀ ∈ bag t}).Reachable ⟨t, ht⟩ ⟨root, hr⟩ := by
        intro t ht
        by_cases htr : t = root
        · subst htr; exact Reachable.refl _
        · rcases hbIdx_decomp t htr with ⟨s, j, rfl⟩
          rw [hbag_bIdx] at ht
          have hle : z₀.val ≤ j.val := by
            simp only [branchBag, allU, gkrQ, gkrU, Finset.mem_union, Finset.mem_image,
              Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
              reduceCtorEq, and_false, exists_false, or_false, false_or] at ht
            rcases ht with ⟨i, hij, rfl⟩; exact hij
          exact hclimb_root _ hr s j fun j' hj' => by
            rw [hbag_bIdx]; simp only [branchBag, Finset.mem_union, Finset.mem_image,
              Finset.mem_filter, Finset.mem_univ, true_and]
            left; left; right; exact ⟨z₀, by omega, rfl⟩
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩; exact (hto t₁ ht₁).trans (hto t₂ ht₂).symm
  · intro t
    dsimp only
    have hallU : allU.card ≤ r := Finset.card_image_le.trans (by simp)
    have hallQ : allQ.card ≤ 3 := Finset.card_image_le.trans (by simp)
    have hallZ : allZ.card ≤ k := Finset.card_image_le.trans (by simp)
    by_cases htr : t = root
    · subst htr; rw [hbag_root]
      have h1 := Finset.card_union_le (allZ ∪ allQ) allU
      have h2 := Finset.card_union_le allZ allQ
      omega
    · rcases hbIdx_decomp t htr with ⟨s, j, rfl⟩
      rw [hbag_bIdx]
      have hA : ((Finset.univ.filter fun i : Fin k => j.val ≤ i.val).image
          (fun i => (Sum.inl (Sum.inl (s, i)) : GkrVert k r ⊕ Fin k))).card ≤ k - j.val :=
        Finset.card_image_le.trans (card_filter_ge_fin j)
      have hZ : ((Finset.univ.filter fun i : Fin k => i.val ≤ j.val).image
          (fun i => (Sum.inr i : GkrVert k r ⊕ Fin k))).card ≤ j.val + 1 :=
        Finset.card_image_le.trans (card_filter_le_fin j)
      have hQ : ((Finset.univ.filter fun q : Fin 3 => q ≠ s).image
          (fun q => (Sum.inl (gkrQ q) : GkrVert k r ⊕ Fin k))).card ≤ 2 := by
        refine Finset.card_image_le.trans ?_
        have heq : Finset.univ.filter (fun q : Fin 3 => q ≠ s) = Finset.univ.erase s := by
          ext q; simp [and_comm]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ s)]; simp
      have hu1 := Finset.card_union_le
        (((Finset.univ.filter fun i : Fin k => j.val ≤ i.val).image (fun i => (Sum.inl (Sum.inl (s, i)) : GkrVert k r ⊕ Fin k))) ∪
         ((Finset.univ.filter fun i : Fin k => i.val ≤ j.val).image (fun i => (Sum.inr i : GkrVert k r ⊕ Fin k))) ∪
         ((Finset.univ.filter fun q : Fin 3 => q ≠ s).image (fun q => (Sum.inl (gkrQ q) : GkrVert k r ⊕ Fin k)))) allU
      have hu2 := Finset.card_union_le
        (((Finset.univ.filter fun i : Fin k => j.val ≤ i.val).image (fun i => (Sum.inl (Sum.inl (s, i)) : GkrVert k r ⊕ Fin k))) ∪
         ((Finset.univ.filter fun i : Fin k => i.val ≤ j.val).image (fun i => (Sum.inr i : GkrVert k r ⊕ Fin k))))
        ((Finset.univ.filter fun q : Fin 3 => q ≠ s).image (fun q => (Sum.inl (gkrQ q) : GkrVert k r ⊕ Fin k)))
      have hu3 := Finset.card_union_le
        ((Finset.univ.filter fun i : Fin k => j.val ≤ i.val).image (fun i => (Sum.inl (Sum.inl (s, i)) : GkrVert k r ⊕ Fin k)))
        ((Finset.univ.filter fun i : Fin k => i.val ≤ j.val).image (fun i => (Sum.inr i : GkrVert k r ⊕ Fin k)))
      dsimp only [branchBag]; have hjlt := j.isLt; omega

/-- Hub lower bound for `G_{k, r}` (`qClique = true`, `1 ≤ k`): universal `K_{k + 3 + r}` minor. -/
theorem isMinor_complete_hubGraph_gkr (k r : ℕ) (_hk : 1 ≤ k) :
    IsMinor (⊤ : SimpleGraph (Fin (k + 3 + r))) (hubGraph (gkrInstance k r true)) := by
  let branch : Fin (k + 3 + r) → Set (GkrVert k r ⊕ Fin k) := fun idx =>
    if h1 : idx.val < k then {Sum.inl (gkrA ⟨idx.val, h1⟩)}
    else if h2 : idx.val = k then {Sum.inl (gkrQ 1)}
    else if h3 : idx.val = k + 1 then {Sum.inl (gkrQ 2)}
    else if h4 : idx.val < k + 2 + r then {Sum.inl (gkrU ⟨idx.val - (k + 2), by omega⟩)}
    else {x | x = Sum.inl (gkrQ 0) ∨ (∃ j : Fin k, x = Sum.inl (gkrB j)) ∨ (∃ j : Fin k, x = Sum.inr j)}
  refine ⟨⟨branch⟩, ?_, ?_, ?_, ?_⟩
  · intro idx; dsimp only [branch]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨Sum.inl (gkrQ 0), Or.inl rfl⟩
  · intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    dsimp only [branch] at hx₁ hx₂
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt
    split_ifs at hx₁ hx₂ <;> simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq,
      gkrA, gkrB, gkrQ, gkrU] at hx₁ hx₂
    all_goals first
      | exact hne (Fin.ext (by omega))
      | (rcases hx₁ with rfl; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
           Fin.mk.injEq, reduceCtorEq, true_and] at hx₂;
         exact hne (Fin.ext (by omega)))
      | (rcases hx₁ with rfl; rcases hx₂ with h | ⟨j, h⟩ | ⟨j, h⟩ <;> simp at h)
      | (rcases hx₂ with rfl; rcases hx₁ with h | ⟨j, h⟩ | ⟨j, h⟩ <;> simp at h)
  · intro idx
    have hsing : ∀ v : GkrVert k r ⊕ Fin k,
        ((hubGraph (gkrInstance k r true)).induce ({v} : Set _)).Connected := by
      intro v; have : Nonempty ({v} : Set (GkrVert k r ⊕ Fin k)) := ⟨⟨v, rfl⟩⟩
      exact Connected.mk fun a b => by have : a = b := Subtype.ext (a.2.trans b.2.symm); rw [this]
    dsimp only
    by_cases h1 : idx.val < k
    · rw [show branch idx = {Sum.inl (gkrA ⟨idx.val, h1⟩)} by dsimp only [branch]; rw [dite_eq_left h1]]
      exact hsing _
    · by_cases h2 : idx.val = k
      · rw [show branch idx = {Sum.inl (gkrQ 1)} by dsimp only [branch]; rw [dite_eq_right h1, dite_eq_left h2]]
        exact hsing _
      · by_cases h3 : idx.val = k + 1
        · rw [show branch idx = {Sum.inl (gkrQ 2)} by dsimp only [branch]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]]
          exact hsing _
        · by_cases h4 : idx.val < k + 2 + r
          · rw [show branch idx = {Sum.inl (gkrU ⟨idx.val - (k + 2), by omega⟩)} by
              dsimp only [branch]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]]
            exact hsing _
          · let S : Set (GkrVert k r ⊕ Fin k) :=
              {x | x = Sum.inl (gkrQ 0) ∨ (∃ j : Fin k, x = Sum.inl (gkrB j)) ∨ (∃ j : Fin k, x = Sum.inr j)}
            rw [show branch idx = S by dsimp only [branch, S]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]]
            have hq0 : Sum.inl (gkrQ 0) ∈ S := Or.inl rfl
            have : Nonempty S := ⟨⟨Sum.inl (gkrQ 0), hq0⟩⟩
            refine Connected.mk ?_
            have hto : ∀ (x : GkrVert k r ⊕ Fin k) (hx : x ∈ S),
                ((hubGraph (gkrInstance k r true)).induce S).Reachable ⟨x, hx⟩ ⟨Sum.inl (gkrQ 0), hq0⟩ := by
              intro x hx
              rcases hx with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
              · exact Reachable.refl _
              · have hadj : ((hubGraph (gkrInstance k r true)).induce S).Adj
                    ⟨Sum.inl (gkrB j), Or.inr (Or.inl ⟨j, rfl⟩)⟩ ⟨Sum.inl (gkrQ 0), hq0⟩ :=
                  (gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrB, gkrQ], Or.inl (by simp [gkrB, gkrQ, gkrCoreRel])⟩
                exact hadj.reachable
              · have hbj : Sum.inl (gkrB j) ∈ S := Or.inr (Or.inl ⟨j, rfl⟩)
                have h1' : ((hubGraph (gkrInstance k r true)).induce S).Adj
                    ⟨Sum.inr j, Or.inr (Or.inr ⟨j, rfl⟩)⟩ ⟨Sum.inl (gkrB j), hbj⟩ :=
                  (varInConstraint_gkr_iff j (gkrB j)).mpr (Or.inr (Or.inl rfl))
                have h2' : ((hubGraph (gkrInstance k r true)).induce S).Adj
                    ⟨Sum.inl (gkrB j), hbj⟩ ⟨Sum.inl (gkrQ 0), hq0⟩ :=
                  (gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrB, gkrQ], Or.inl (by simp [gkrB, gkrQ, gkrCoreRel])⟩
                exact h1'.reachable.trans h2'.reachable
            rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩; exact (hto x₁ hx₁).trans (hto x₂ hx₂).symm
  · intro i₁ i₂ hne
    have hsym : ∀ (u v : Fin (k + 3 + r)), u.val < v.val →
        ∃ x ∈ branch u, ∃ y ∈ branch v, (hubGraph (gkrInstance k r true)).Adj x y := by
      intro u v hlt; dsimp only [branch]
      have hu_lt := u.isLt; have hv_lt := v.isLt
      split_ifs with hu1 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 hv16 hv17 hv18 hv19
      all_goals try omega
      · exact ⟨_, rfl, _, rfl, (gkrCoreGraph_adj_iff _ _).mpr
          ⟨fun h => by simp [gkrA] at h; omega, Or.inl (by simp [gkrA, gkrCoreRel])⟩⟩
      · exact ⟨_, rfl, _, rfl, (gkrCoreGraph_adj_iff _ _).mpr
          ⟨by simp [gkrA, gkrQ], Or.inl (by simp [gkrA, gkrQ, gkrCoreRel])⟩⟩
      · exact ⟨_, rfl, _, rfl, (gkrCoreGraph_adj_iff _ _).mpr
          ⟨by simp [gkrA, gkrQ], Or.inl (by simp [gkrA, gkrQ, gkrCoreRel])⟩⟩
      · exact ⟨_, rfl, _, rfl, (gkrCoreGraph_adj_iff _ _).mpr
          ⟨by simp [gkrA, gkrU], Or.inr (by simp [gkrA, gkrU, gkrCoreRel])⟩⟩
      · exact ⟨Sum.inl (gkrA ⟨u.val, hu1⟩), rfl, Sum.inr ⟨u.val, hu1⟩, Or.inr (Or.inr ⟨_, rfl⟩),
          (varInConstraint_gkr_iff _ _).mpr (Or.inl rfl)⟩
      · exact ⟨_, rfl, _, rfl, (gkrCoreGraph_adj_iff _ _).mpr
          ⟨by simp [gkrQ], Or.inl (by simp [gkrQ, gkrCoreRel])⟩⟩
      · exact ⟨_, rfl, _, rfl, (gkrCoreGraph_adj_iff _ _).mpr
          ⟨by simp [gkrQ, gkrU], Or.inr (by simp [gkrQ, gkrU, gkrCoreRel])⟩⟩
      · exact ⟨Sum.inl (gkrQ 1), rfl, Sum.inl (gkrQ 0), Or.inl rfl,
          (gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrQ], Or.inl (by simp [gkrQ, gkrCoreRel])⟩⟩
      · exact ⟨_, rfl, _, rfl, (gkrCoreGraph_adj_iff _ _).mpr
          ⟨by simp [gkrQ, gkrU], Or.inr (by simp [gkrQ, gkrU, gkrCoreRel])⟩⟩
      · exact ⟨Sum.inl (gkrQ 2), rfl, Sum.inl (gkrQ 0), Or.inl rfl,
          (gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrQ], Or.inl (by simp [gkrQ, gkrCoreRel])⟩⟩
      · exact ⟨_, rfl, _, rfl, (gkrCoreGraph_adj_iff _ _).mpr
          ⟨fun h => by simp [gkrU] at h; omega, Or.inl (by simp [gkrU, gkrCoreRel])⟩⟩
      · exact ⟨_, rfl, Sum.inl (gkrQ 0), Or.inl rfl,
          (gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrU, gkrQ], Or.inl (by simp [gkrU, gkrQ, gkrCoreRel])⟩⟩
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hsym i₁ i₂ hlt
    · rcases hsym i₂ i₁ hgt with ⟨y, hy, x, hx, h⟩; exact ⟨x, hx, y, hy, h.symm⟩

theorem treewidthEq_hubGraph_gkr (k r : ℕ) (hk : 1 ≤ k) :
    TreewidthEq (hubGraph (gkrInstance k r true)) (k + 2 + r) :=
  ⟨hasTreewidthLe_hubGraph_gkr k r true hk,
   fun w' hw' => not_hasTreewidthLe_of_complete_minor (isMinor_complete_hubGraph_gkr k r hk) (by omega)⟩

/-- Median-bag lower bound on `G_Δ(G_{k, r})`: `tw(G_Δ(G_{k, r})) ≥ 2k + 2 + r` for all `k, r`. -/
theorem not_hasTreewidthLe_gkr_delta (k r w : ℕ) (hw : w < 2 * k + 2 + r) :
    ¬ HasTreewidthLe (triangleOverlayGraph (gkrInstance k r true) gkrA gkrB gkrC) w := by
  intro htw
  rcases htw with ⟨m, _, td, hval, hcard⟩
  let G := triangleOverlayGraph (gkrInstance k r true) gkrA gkrB gkrC
  have hcore_le : gkrCoreGraph k r true ≤ G := fun _ _ h => ⟨h.ne, Or.inl h⟩
  -- Three cliques: `C_s = {Sum.inl (s, j) | j} ∪ {gkrQ q | q ≠ s} ∪ {gkrU i | i}`
  let clq : Fin 3 → Finset (GkrVert k r) := fun s =>
    (Finset.univ.image fun j : Fin k => Sum.inl (s, j)) ∪
    ((Finset.univ.filter fun q : Fin 3 => q ≠ s).image gkrQ) ∪
    (Finset.univ.image gkrU)
  have hclq_bag : ∀ s : Fin 3, ∃ t : Fin m, clq s ⊆ td.bag t := by
    intro s
    refine td.exists_bag_of_clique hval fun x hx y hy hxy => hcore_le ((gkrCoreGraph_adj_iff x y).mpr ⟨hxy, ?_⟩)
    simp only [clq, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx hy
    rcases hx with (⟨j₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩) | ⟨u₁, rfl⟩ <;>
      rcases hy with (⟨j₂, rfl⟩ | ⟨q₂, hq₂, rfl⟩) | ⟨u₂, rfl⟩
    · exact Or.inl (by simp [gkrCoreRel])
    · exact Or.inl (by simp [gkrQ, gkrCoreRel, hq₂.symm])
    · exact Or.inr (by simp [gkrU, gkrCoreRel])
    · exact Or.inr (by simp [gkrQ, gkrCoreRel, hq₁.symm])
    · exact Or.inl (by simp [gkrQ, gkrCoreRel])
    · exact Or.inr (by simp [gkrU, gkrCoreRel])
    · exact Or.inl (by simp [gkrU, gkrCoreRel])
    · exact Or.inl (by simp [gkrU, gkrCoreRel])
    · exact Or.inl (by simp [gkrU, gkrCoreRel])
  rcases hclq_bag 0 with ⟨t₀, ht₀⟩
  rcases hclq_bag 1 with ⟨t₁, ht₁⟩
  rcases hclq_bag 2 with ⟨t₂, ht₂⟩
  rcases exists_tree_median hval.1 t₀ t₁ t₂ with ⟨t, hm₀₁, hm₁₂, hm₀₂⟩
  -- Every `q ∈ Q` and `u ∈ R` lies in `td.bag t`
  have hq0_in : gkrQ 0 ∈ td.bag t := by
    obtain ⟨p, hp⟩ := hval.1.connected.exists_isPath t₁ t₂
    exact td.mem_bag_of_mem_path hval (ht₁ (by simp [clq, gkrQ])) (ht₂ (by simp [clq, gkrQ])) hp (hm₁₂ p hp)
  have hq1_in : gkrQ 1 ∈ td.bag t := by
    obtain ⟨p, hp⟩ := hval.1.connected.exists_isPath t₀ t₂
    exact td.mem_bag_of_mem_path hval (ht₀ (by simp [clq, gkrQ])) (ht₂ (by simp [clq, gkrQ])) hp (hm₀₂ p hp)
  have hq2_in : gkrQ 2 ∈ td.bag t := by
    obtain ⟨p, hp⟩ := hval.1.connected.exists_isPath t₀ t₁
    exact td.mem_bag_of_mem_path hval (ht₀ (by simp [clq, gkrQ])) (ht₁ (by simp [clq, gkrQ])) hp (hm₀₁ p hp)
  have hu_in : ∀ i : Fin r, gkrU i ∈ td.bag t := by
    intro i
    obtain ⟨p, hp⟩ := hval.1.connected.exists_isPath t₀ t₁
    exact td.mem_bag_of_mem_path hval (ht₀ (by simp [clq, gkrU])) (ht₁ (by simp [clq, gkrU])) hp (hm₀₁ p hp)
  -- Each disjoint triangle `{a_j, b_j, c_j}` contributes ≥ 2 vertices to `td.bag t`
  have htri : ∀ j : Fin k, 2 ≤ (td.bag t ∩ {gkrA j, gkrB j, gkrC j}).card := by
    intro j
    refine td.median_bag_triangle hval hm₀₁ hm₁₂ hm₀₂
      (by simp [gkrA, gkrB]) (by simp [gkrA, gkrC]) (by simp [gkrB, gkrC])
      (ht₀ (by simp [clq, gkrA])) (ht₁ (by simp [clq, gkrB])) (ht₂ (by simp [clq, gkrC]))
      ⟨by simp [gkrA, gkrB], Or.inr ⟨j, Or.inl rfl, Or.inr (Or.inl rfl)⟩⟩
      ⟨by simp [gkrB, gkrC], Or.inr ⟨j, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩⟩
      ⟨by simp [gkrA, gkrC], Or.inr ⟨j, Or.inl rfl, Or.inr (Or.inr rfl)⟩⟩
  -- Disjoint union count inside `td.bag t`: `Q` (3) + `R` (r) + `⋃_j (bag t ∩ {a_j, b_j, c_j})` (≥ 2k)
  let Qset : Finset (GkrVert k r) := Finset.univ.image gkrQ
  let Rset : Finset (GkrVert k r) := Finset.univ.image gkrU
  let Tset : Finset (GkrVert k r) :=
    Finset.univ.biUnion fun j : Fin k => td.bag t ∩ {gkrA j, gkrB j, gkrC j}
  have hsub : Qset ∪ Rset ∪ Tset ⊆ td.bag t := by
    intro v hv
    simp only [Qset, Rset, Tset, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_inter] at hv
    rcases hv with (⟨q, rfl⟩ | ⟨i, rfl⟩) | ⟨j, hvt, _⟩
    · fin_cases q <;> assumption
    · exact hu_in i
    · exact hvt
  have hd_QR : Disjoint Qset Rset := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Qset, Rset, gkrQ, gkrU, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; simp at h
  have hd_QRT : Disjoint (Qset ∪ Rset) Tset := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Qset, Rset, Tset, gkrQ, gkrU, gkrA, gkrB, gkrC, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton] at h1 h2
    rcases h2 with ⟨j, _, rfl | rfl | rfl⟩ <;> rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
  have hd_T : Set.PairwiseDisjoint (Set.univ : Set (Fin k))
      (fun j : Fin k => td.bag t ∩ {gkrA j, gkrB j, gkrC j}) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [gkrA, gkrB, gkrC, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1.2 with rfl | rfl | rfl <;> rcases h2.2 with h | h | h <;> simp at h
    all_goals exact hne h
  have hQcard : Qset.card = 3 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by unfold gkrQ at h; exact Sum.inl.inj (Sum.inr.inj h))]
    simp
  have hRcard : Rset.card = r := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by unfold gkrU at h; exact Sum.inr.inj (Sum.inr.inj h))]
    simp
  have hTcard : 2 * k ≤ Tset.card := by
    rw [Finset.card_biUnion (fun i _ j _ hne => hd_T (Set.mem_univ i) (Set.mem_univ j) hne)]
    calc 2 * k = ∑ _j : Fin k, 2 := by simp [mul_comm]
      _ ≤ ∑ j : Fin k, (td.bag t ∩ {gkrA j, gkrB j, gkrC j}).card := Finset.sum_le_sum fun j _ => htri j
  have htot := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd_QRT, Finset.card_union_of_disjoint hd_QR, hQcard, hRcard] at htot
  have hbag_le := hcard t
  omega

/-- Lifted upper bound for `G_{k, r}` (`1 ≤ k, r ≥ 0`): explicit `(2k + 1)`-bag path TD of width `2k + 2 + r`
for the standard 1-auxiliary lifting `oneAuxTree`. -/
theorem hasTreewidthLe_lifted_gkr (k r : ℕ) (hk : 1 ≤ k) :
    ∃ L : PartialSumLifting (gkrInstance k r true),
      L.Valid ∧ HasTreewidthLe (liftedGraph (gkrInstance k r true) L) (2 * k + 2 + r) := by
  classical
  let I := gkrInstance k r true
  let L : PartialSumLifting I := ⟨fun j => oneAuxTree I j⟩
  have hL : L.Valid := fun j => oneAuxTree_valid I j rfl
  refine ⟨L, hL, ?_⟩
  let aux0 : Fin k → AuxVar L := fun j => ⟨j, ⟨0, by simp [L, oneAuxTree]⟩⟩
  have haux_eq : ∀ a : AuxVar L, a = aux0 a.1 := fun ⟨j, ⟨t, ht⟩⟩ => by
    fin_cases t
    · rfl
    · exact False.elim (ht rfl)
  -- Explicit `(2 * k + 1)`-bag path TD on `Fin (2 * k + 1)`
  let allB : Finset (GkrVert k r ⊕ AuxVar L) := Finset.univ.image (fun i : Fin k => Sum.inl (gkrB i))
  let allC : Finset (GkrVert k r ⊕ AuxVar L) := Finset.univ.image (fun i : Fin k => Sum.inl (gkrC i))
  let allQ : Finset (GkrVert k r ⊕ AuxVar L) := Finset.univ.image (fun i : Fin 3 => Sum.inl (gkrQ i))
  let allQ12 : Finset (GkrVert k r ⊕ AuxVar L) := {Sum.inl (gkrQ 1), Sum.inl (gkrQ 2)}
  let allR : Finset (GkrVert k r ⊕ AuxVar L) := Finset.univ.image (fun i : Fin r => Sum.inl (gkrU i))
  let bag : Fin (2 * k + 1) → Finset (GkrVert k r ⊕ AuxVar L) := fun idx =>
    if idx.val < k then
      ((Finset.univ.filter fun i : Fin k => idx.val ≤ i.val).image (fun i => Sum.inl (gkrA i))) ∪
      ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val).image (fun i => Sum.inl (gkrB i))) ∪
      ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val).image (fun i => Sum.inr (aux0 i))) ∪
      allQ12 ∪ allR
    else if idx.val < 2 * k then
      ((Finset.univ.filter fun i : Fin k => idx.val - k ≤ i.val).image (fun i => Sum.inr (aux0 i))) ∪
      allB ∪
      ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val - k).image (fun i => Sum.inl (gkrC i))) ∪
      allQ12 ∪ allR
    else
      allB ∪ allC ∪ allQ ∪ allR
  -- Interval membership characterization for every vertex
  have hmem_A : ∀ (idx : Fin (2 * k + 1)) (i : Fin k),
      Sum.inl (gkrA i) ∈ bag idx ↔ idx.val ≤ i.val := by
    intro idx i; have := i.isLt; dsimp only [bag]; split_ifs with h1 h2
    · simp only [allQ12, allR, gkrA, gkrB, gkrQ, gkrU, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one,
        show (1 : ℕ) ≠ 0 by omega, false_and, and_false, exists_false, or_false]
      exact ⟨fun ⟨a, h, he⟩ => he ▸ h, fun h => ⟨i, h, rfl⟩⟩
    · simp only [allB, allQ12, allR, gkrA, gkrB, gkrC, gkrQ, gkrU, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (1 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 0 by omega, false_and, and_false, exists_false, or_false, false_iff, not_le]
      omega
    · simp only [allB, allC, allQ, allR, gkrA, gkrB, gkrC, gkrQ, gkrU, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq,
        Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, show (1 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 0 by omega, false_and, and_false, exists_false, or_false, false_iff, not_le]
      omega
  have hmem_B : ∀ (idx : Fin (2 * k + 1)) (i : Fin k),
      Sum.inl (gkrB i) ∈ bag idx ↔ i.val ≤ idx.val := by
    intro idx i; have := i.isLt; dsimp only [bag]; split_ifs with h1 h2
    · simp only [allQ12, allR, gkrA, gkrB, gkrQ, gkrU, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one,
        show (0 : ℕ) ≠ 1 by omega, false_and, and_false, exists_false, or_false, false_or]
      exact ⟨fun ⟨a, h, he⟩ => he ▸ h, fun h => ⟨i, h, rfl⟩⟩
    · constructor
      · intro _; omega
      · intro _; simp only [allB, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        left; left; left; right; exact ⟨i, rfl⟩
    · simp only [allB, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro _; omega
      · intro _; left; left; left; exact ⟨i, rfl⟩
  have hmem_C : ∀ (idx : Fin (2 * k + 1)) (i : Fin k),
      Sum.inl (gkrC i) ∈ bag idx ↔ k + i.val ≤ idx.val := by
    intro idx i; have := i.isLt; dsimp only [bag]; split_ifs with h1 h2
    · simp only [allQ12, allR, gkrA, gkrB, gkrC, gkrQ, gkrU, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one,
        Fin.val_two, show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 2 by omega, false_and, and_false,
        exists_false, or_false, false_iff, not_le]
      omega
    · simp only [allB, allQ12, allR, gkrB, gkrC, gkrQ, gkrU, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_one, Fin.val_two,
        show (1 : ℕ) ≠ 2 by omega, false_and, and_false, exists_false, or_false, false_or]
      exact ⟨fun ⟨a, h, he⟩ => by omega, fun h => ⟨i, by omega, rfl⟩⟩
    · simp only [allC, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro _; omega
      · intro _; left; left; right; exact ⟨i, rfl⟩
  have hmem_S : ∀ (idx : Fin (2 * k + 1)) (i : Fin k),
      Sum.inr (aux0 i) ∈ bag idx ↔ i.val ≤ idx.val ∧ idx.val ≤ k + i.val := by
    intro idx i; dsimp only [bag]; split_ifs with h1 h2
    · simp only [allQ12, allR, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
        reduceCtorEq, and_false, exists_false, or_false, false_or]
      constructor
      · rintro ⟨j, hj, heq⟩
        have hji : j = i := congrArg Sigma.fst heq
        subst hji; omega
      · intro h; exact ⟨i, h.1, rfl⟩
    · simp only [allB, allQ12, allR, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
        reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · rintro ⟨j, hj, heq⟩
        have hji : j = i := congrArg Sigma.fst heq
        subst hji; omega
      · intro h; exact ⟨i, by omega, rfl⟩
    · simp only [allB, allC, allQ, allR, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, reduceCtorEq, exists_false, or_false, false_iff, not_and, not_le]
      intro _; have := i.isLt; omega
  have hmem_Q0 : ∀ idx : Fin (2 * k + 1), Sum.inl (gkrQ 0) ∈ bag idx ↔ idx.val = 2 * k := by
    intro idx; dsimp only [bag]; split_ifs with h1 h2
    · simp only [allQ12, allR, gkrA, gkrB, gkrQ, gkrU, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · rintro (h | h) <;> simp at h
      · intro h; omega
    · simp only [allB, allQ12, allR, gkrB, gkrC, gkrQ, gkrU, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · rintro (h | h) <;> simp at h
      · intro h; omega
    · have heq : idx.val = 2 * k := by have := idx.isLt; omega
      simp only [allQ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, heq, iff_true]
      left; right; exact ⟨0, rfl⟩
  have hmem_Q12 : ∀ (idx : Fin (2 * k + 1)) (q : Fin 3), q ≠ 0 → Sum.inl (gkrQ q) ∈ bag idx := by
    intro idx q hq; dsimp only [bag]; split_ifs
    · simp only [Finset.mem_union]; left; right
      fin_cases q
      · exact absurd rfl hq
      · simp [allQ12]
      · simp [allQ12]
    · simp only [Finset.mem_union]; left; right
      fin_cases q
      · exact absurd rfl hq
      · simp [allQ12]
      · simp [allQ12]
    · simp only [Finset.mem_union]; left; right; exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  have hmem_R : ∀ (idx : Fin (2 * k + 1)) (i : Fin r), Sum.inl (gkrU i) ∈ bag idx := by
    intro idx i; dsimp only [bag]; split_ifs <;>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  refine hasTreewidthLe_of_pathTD (by omega) bag ?_ ?_ ?_ ?_
  · -- cover_vert
    intro x
    rcases x with (⟨s, j⟩ | (q | u)) | a
    · fin_cases s <;> dsimp only
      · exact ⟨⟨0, by omega⟩, (hmem_A _ j).mpr (Nat.zero_le _)⟩
      · exact ⟨⟨2 * k, by omega⟩, (hmem_B _ j).mpr (by dsimp only; have := j.isLt; omega)⟩
      · exact ⟨⟨2 * k, by omega⟩, (hmem_C _ j).mpr (by dsimp only; have := j.isLt; omega)⟩
    · fin_cases q <;> dsimp only
      · exact ⟨⟨2 * k, by omega⟩, (hmem_Q0 _).mpr rfl⟩
      · exact ⟨⟨0, by omega⟩, hmem_Q12 _ 1 (by decide)⟩
      · exact ⟨⟨0, by omega⟩, hmem_Q12 _ 2 (by decide)⟩
    · exact ⟨⟨0, by omega⟩, hmem_R _ u⟩
    · rw [haux_eq a]
      exact ⟨⟨a.1.val, by have := a.1.isLt; omega⟩, (hmem_S _ a.1).mpr ⟨le_rfl, by dsimp only; omega⟩⟩
  · -- cover_edge
    intro x y ⟨_, hkind⟩
    rcases hkind with hcore | ⟨j, node, hx_cl, hy_cl⟩
    · -- Core graph edge
      cases x with
      | inr _ => exact False.elim hcore
      | inl u =>
        cases y with
        | inr _ => exact False.elim hcore
        | inl v =>
          have hrel : ∀ a b : GkrVert k r, gkrCoreRel k r true a b →
              ∃ t : Fin (2 * k + 1), Sum.inl a ∈ bag t ∧ Sum.inl b ∈ bag t := by
            intro a b hab
            rcases a with ⟨s₁, j₁⟩ | (q₁ | u₁) <;> rcases b with ⟨s₂, j₂⟩ | (q₂ | u₂) <;>
              simp only [gkrCoreRel] at hab
            · subst hab; fin_cases s₁ <;> dsimp only
              · exact ⟨⟨0, by omega⟩, (hmem_A _ j₁).mpr (Nat.zero_le _), (hmem_A _ j₂).mpr (Nat.zero_le _)⟩
              · exact ⟨⟨2 * k, by omega⟩, (hmem_B _ j₁).mpr (by dsimp only; have := j₁.isLt; omega),
                  (hmem_B _ j₂).mpr (by dsimp only; have := j₂.isLt; omega)⟩
              · exact ⟨⟨2 * k, by omega⟩, (hmem_C _ j₁).mpr (by dsimp only; have := j₁.isLt; omega),
                  (hmem_C _ j₂).mpr (by dsimp only; have := j₂.isLt; omega)⟩
            · fin_cases s₁ <;> dsimp only
              · exact ⟨⟨0, by omega⟩, (hmem_A _ j₁).mpr (Nat.zero_le _), hmem_Q12 _ q₂ hab.symm⟩
              · exact ⟨⟨2 * k, by omega⟩, (hmem_B _ j₁).mpr (by dsimp only; have := j₁.isLt; omega),
                  by fin_cases q₂ <;> dsimp only; exact (hmem_Q0 _).mpr rfl; exact hmem_Q12 _ 1 (by decide); exact hmem_Q12 _ 2 (by decide)⟩
              · exact ⟨⟨2 * k, by omega⟩, (hmem_C _ j₁).mpr (by dsimp only; have := j₁.isLt; omega),
                  by fin_cases q₂ <;> dsimp only; exact (hmem_Q0 _).mpr rfl; exact hmem_Q12 _ 1 (by decide); exact hmem_Q12 _ 2 (by decide)⟩
            · exact ⟨⟨2 * k, by omega⟩,
                by fin_cases q₁ <;> dsimp only; exact (hmem_Q0 _).mpr rfl; exact hmem_Q12 _ 1 (by decide); exact hmem_Q12 _ 2 (by decide),
                by fin_cases q₂ <;> dsimp only; exact (hmem_Q0 _).mpr rfl; exact hmem_Q12 _ 1 (by decide); exact hmem_Q12 _ 2 (by decide)⟩
            · fin_cases s₂ <;> dsimp only
              · exact ⟨⟨0, by omega⟩, hmem_R _ u₁, (hmem_A _ j₂).mpr (Nat.zero_le _)⟩
              · exact ⟨⟨2 * k, by omega⟩, hmem_R _ u₁, (hmem_B _ j₂).mpr (by dsimp only; have := j₂.isLt; omega)⟩
              · exact ⟨⟨2 * k, by omega⟩, hmem_R _ u₁, (hmem_C _ j₂).mpr (by dsimp only; have := j₂.isLt; omega)⟩
            · exact ⟨⟨2 * k, by omega⟩, hmem_R _ u₁,
                by fin_cases q₂ <;> dsimp only; exact (hmem_Q0 _).mpr rfl; exact hmem_Q12 _ 1 (by decide); exact hmem_Q12 _ 2 (by decide)⟩
            · exact ⟨⟨0, by omega⟩, hmem_R _ u₁, hmem_R _ u₂⟩
          rcases (gkrCoreGraph_adj_iff u v).mp hcore with ⟨_, hr | hr⟩
          · exact hrel u v hr
          · rcases hrel v u hr with ⟨t, hv, hu⟩; exact ⟨t, hu, hv⟩
    · -- Node clique edge of `oneAuxTree` at constraint `j`
      fin_cases node <;> dsimp only at hx_cl hy_cl
      · -- Node 0 clique ⊆ `{a_j, b_j, s_j}` ⊆ `bag j`
        have hcl0 : ∀ z, inNodeClique I L j 0 z → z ∈ bag ⟨j.val, by have := j.isLt; omega⟩ := by
          intro z hz
          cases z with
          | inl v =>
            rcases hz with ⟨idx_t, hassign, hv_supp⟩
            have hlt2 : idx_t.val < 2 := by
              dsimp only [L, oneAuxTree] at hassign
              by_contra hge; simp [hge] at hassign
            rcases idx_t with ⟨tval, htlt⟩
            dsimp only at hlt2
            match tval, htlt, hlt2 with
            | 0, _, _ =>
              have hv : v = gkrA j := Finset.mem_singleton.mp hv_supp
              subst hv; exact (hmem_A _ j).mpr le_rfl
            | 1, _, _ =>
              have hv : v = gkrB j := Finset.mem_singleton.mp hv_supp
              subst hv; exact (hmem_B _ j).mpr le_rfl
            | _ + 2, _, h => exact absurd h (by omega)
          | inr a =>
            rcases a with ⟨h', ⟨t', ht'⟩⟩
            rcases hz with ⟨rfl, _⟩
            rw [haux_eq ⟨h', ⟨t', ht'⟩⟩]
            exact (hmem_S _ h').mpr ⟨le_rfl, by dsimp only; omega⟩
        exact ⟨⟨j.val, by have := j.isLt; omega⟩, hcl0 x hx_cl, hcl0 y hy_cl⟩
      · -- Node 1 (root) clique ⊆ `{c_j, s_j}` ⊆ `bag (k + j)`
        have hcl1 : ∀ z, inNodeClique I L j 1 z → z ∈ bag ⟨k + j.val, by have := j.isLt; omega⟩ := by
          intro z hz
          cases z with
          | inl v =>
            rcases hz with ⟨idx_t, hassign, hv_supp⟩
            have hge2 : ¬ idx_t.val < 2 := by
              dsimp only [L, oneAuxTree] at hassign
              intro hlt; simp [hlt] at hassign
            rcases idx_t with ⟨tval, htlt⟩
            dsimp only at hge2
            have htval : tval = 2 := by dsimp only [I, gkrInstance] at htlt; simp at htlt; omega
            subst htval
            have hv : v = gkrC j := Finset.mem_singleton.mp hv_supp
            subst hv; exact (hmem_C _ j).mpr le_rfl
          | inr a =>
            rcases a with ⟨h', ⟨t', ht'⟩⟩
            rcases hz with ⟨rfl, _⟩
            rw [haux_eq ⟨h', ⟨t', ht'⟩⟩]
            exact (hmem_S _ h').mpr ⟨by dsimp only; omega, le_rfl⟩
        exact ⟨⟨k + j.val, by have := j.isLt; omega⟩, hcl1 x hx_cl, hcl1 y hy_cl⟩
  · -- Contiguous intervals on `Fin (2 * k + 1)`
    intro x i₁ i₂ i₃ h₁₂ h₂₃ hx₁ hx₃
    rcases x with (⟨s, j⟩ | (q | u)) | a
    · fin_cases s <;> dsimp only at hx₁ hx₃ ⊢
      · change Sum.inl (gkrA j) ∈ bag i₁ at hx₁; change Sum.inl (gkrA j) ∈ bag i₃ at hx₃
        change Sum.inl (gkrA j) ∈ bag i₂; rw [hmem_A] at hx₁ hx₃ ⊢; exact le_trans h₂₃ hx₃
      · change Sum.inl (gkrB j) ∈ bag i₁ at hx₁; change Sum.inl (gkrB j) ∈ bag i₃ at hx₃
        change Sum.inl (gkrB j) ∈ bag i₂; rw [hmem_B] at hx₁ hx₃ ⊢; exact le_trans hx₁ h₁₂
      · change Sum.inl (gkrC j) ∈ bag i₁ at hx₁; change Sum.inl (gkrC j) ∈ bag i₃ at hx₃
        change Sum.inl (gkrC j) ∈ bag i₂; rw [hmem_C] at hx₁ hx₃ ⊢; exact le_trans hx₁ h₁₂
    · fin_cases q <;> dsimp only at hx₁ hx₃ ⊢
      · change Sum.inl (gkrQ 0) ∈ bag i₁ at hx₁; change Sum.inl (gkrQ 0) ∈ bag i₃ at hx₃
        change Sum.inl (gkrQ 0) ∈ bag i₂; rw [hmem_Q0] at hx₁ hx₃ ⊢; omega
      · exact hmem_Q12 _ 1 (by decide)
      · exact hmem_Q12 _ 2 (by decide)
    · exact hmem_R _ u
    · rw [haux_eq a] at hx₁ hx₃ ⊢
      rw [hmem_S] at hx₁ hx₃ ⊢
      exact ⟨le_trans hx₁.1 h₁₂, le_trans h₂₃ hx₃.2⟩
  · -- Bag size ≤ 2 * k + 3 + r
    intro idx
    have hR : allR.card ≤ r := Finset.card_image_le.trans (by simp)
    have hQ : allQ.card ≤ 3 := Finset.card_image_le.trans (by simp)
    have hQ12 : allQ12.card ≤ 2 := Finset.card_insert_le _ _
    have hB : allB.card ≤ k := Finset.card_image_le.trans (by simp)
    have hC : allC.card ≤ k := Finset.card_image_le.trans (by simp)
    dsimp only [bag]
    split_ifs with h1 h2
    · let j : Fin k := ⟨idx.val, h1⟩
      have c1 : ((Finset.univ.filter fun i : Fin k => idx.val ≤ i.val).image
          (fun i => (Sum.inl (gkrA i) : GkrVert k r ⊕ AuxVar L))).card ≤ k - idx.val :=
        Finset.card_image_le.trans (card_filter_ge_fin j)
      have c2 : ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val).image
          (fun i => (Sum.inl (gkrB i) : GkrVert k r ⊕ AuxVar L))).card ≤ idx.val + 1 :=
        Finset.card_image_le.trans (card_filter_le_fin j)
      have c3 : ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val).image
          (fun i => (Sum.inr (aux0 i) : GkrVert k r ⊕ AuxVar L))).card ≤ idx.val + 1 :=
        Finset.card_image_le.trans (card_filter_le_fin j)
      have u1 := Finset.card_union_le
        (((Finset.univ.filter fun i : Fin k => idx.val ≤ i.val).image (fun i => (Sum.inl (gkrA i) : GkrVert k r ⊕ AuxVar L))) ∪
         ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val).image (fun i => (Sum.inl (gkrB i) : GkrVert k r ⊕ AuxVar L))) ∪
         ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val).image (fun i => (Sum.inr (aux0 i) : GkrVert k r ⊕ AuxVar L))) ∪ allQ12) allR
      have u2 := Finset.card_union_le
        (((Finset.univ.filter fun i : Fin k => idx.val ≤ i.val).image (fun i => (Sum.inl (gkrA i) : GkrVert k r ⊕ AuxVar L))) ∪
         ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val).image (fun i => (Sum.inl (gkrB i) : GkrVert k r ⊕ AuxVar L))) ∪
         ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val).image (fun i => (Sum.inr (aux0 i) : GkrVert k r ⊕ AuxVar L)))) allQ12
      have u3 := Finset.card_union_le
        (((Finset.univ.filter fun i : Fin k => idx.val ≤ i.val).image (fun i => (Sum.inl (gkrA i) : GkrVert k r ⊕ AuxVar L))) ∪
         ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val).image (fun i => (Sum.inl (gkrB i) : GkrVert k r ⊕ AuxVar L))))
        ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val).image (fun i => (Sum.inr (aux0 i) : GkrVert k r ⊕ AuxVar L)))
      have u4 := Finset.card_union_le
        ((Finset.univ.filter fun i : Fin k => idx.val ≤ i.val).image (fun i => (Sum.inl (gkrA i) : GkrVert k r ⊕ AuxVar L)))
        ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val).image (fun i => (Sum.inl (gkrB i) : GkrVert k r ⊕ AuxVar L)))
      omega
    · let j : Fin k := ⟨idx.val - k, by omega⟩
      have c1 : ((Finset.univ.filter fun i : Fin k => idx.val - k ≤ i.val).image
          (fun i => (Sum.inr (aux0 i) : GkrVert k r ⊕ AuxVar L))).card ≤ k - (idx.val - k) :=
        Finset.card_image_le.trans (card_filter_ge_fin j)
      have c3 : ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val - k).image
          (fun i => (Sum.inl (gkrC i) : GkrVert k r ⊕ AuxVar L))).card ≤ (idx.val - k) + 1 :=
        Finset.card_image_le.trans (card_filter_le_fin j)
      have u1 := Finset.card_union_le
        (((Finset.univ.filter fun i : Fin k => idx.val - k ≤ i.val).image (fun i => (Sum.inr (aux0 i) : GkrVert k r ⊕ AuxVar L))) ∪
         allB ∪
         ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val - k).image (fun i => (Sum.inl (gkrC i) : GkrVert k r ⊕ AuxVar L))) ∪ allQ12) allR
      have u2 := Finset.card_union_le
        (((Finset.univ.filter fun i : Fin k => idx.val - k ≤ i.val).image (fun i => (Sum.inr (aux0 i) : GkrVert k r ⊕ AuxVar L))) ∪
         allB ∪
         ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val - k).image (fun i => (Sum.inl (gkrC i) : GkrVert k r ⊕ AuxVar L)))) allQ12
      have u3 := Finset.card_union_le
        (((Finset.univ.filter fun i : Fin k => idx.val - k ≤ i.val).image (fun i => (Sum.inr (aux0 i) : GkrVert k r ⊕ AuxVar L))) ∪ allB)
        ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val - k).image (fun i => (Sum.inl (gkrC i) : GkrVert k r ⊕ AuxVar L)))
      have u4 := Finset.card_union_le
        ((Finset.univ.filter fun i : Fin k => idx.val - k ≤ i.val).image (fun i => (Sum.inr (aux0 i) : GkrVert k r ⊕ AuxVar L))) allB
      omega
    · have u1 := Finset.card_union_le (allB ∪ allC ∪ allQ) allR
      have u2 := Finset.card_union_le (allB ∪ allC) allQ
      have u3 := Finset.card_union_le allB allC
      omega

/-- **Main Theorem 1b:** `OptimalLiftedWidthEq (gkrInstance k r true) (2 * k + 2 + r)` for all `k ≥ 1, r ≥ 0`. -/
theorem optimalLiftedWidthEq_gkr (k r : ℕ) (hk : 1 ≤ k) :
    OptimalLiftedWidthEq (gkrInstance k r true) (2 * k + 2 + r) := by
  refine ⟨hasTreewidthLe_lifted_gkr k r hk, fun w' hw' L hL htw => ?_⟩
  have htriple : ∀ j : Fin k,
      gkrA (r := r) j ≠ gkrB j ∧ gkrA (r := r) j ≠ gkrC j ∧ gkrB (r := r) j ≠ gkrC j ∧
      varInConstraint (gkrInstance k r true) j (gkrA j) ∧
      varInConstraint (gkrInstance k r true) j (gkrB j) ∧
      varInConstraint (gkrInstance k r true) j (gkrC j) := fun j =>
    ⟨by simp [gkrA, gkrB], by simp [gkrA, gkrC], by simp [gkrB, gkrC],
     (varInConstraint_gkr_iff j _).mpr (Or.inl rfl),
     (varInConstraint_gkr_iff j _).mpr (Or.inr (Or.inl rfl)),
     (varInConstraint_gkr_iff j _).mpr (Or.inr (Or.inr rfl))⟩
  exact not_hasTreewidthLe_gkr_delta k r w' hw'
    (hasTreewidthLe_triangleOverlay_of_liftedGraph (gkrInstance k r true) gkrA gkrB gkrC htriple L hL htw)

/-! ### 3. Main Theorem 1c: Necessity of `Q = K_3` (`Q = K̄_3` Drops `tw(G_Δ)` to `≤ 2k + 1`) -/

/-- Hub lower bound for `G_{k, 0}` with independent `Q = K̄_3` (`1 ≤ k`):
`K_4` minor at `k = 1`, and contracted `G*` with `δ(G*) ≥ k + 2` for `k ≥ 2`. -/
theorem not_hasTreewidthLe_hubGraph_gkr_indep (k w : ℕ) (hk : 1 ≤ k) (hw : w < k + 2) :
    ¬ HasTreewidthLe (hubGraph (gkrInstance k 0 false)) w := by
  by_cases hk1 : k = 1
  · subst hk1
    let G := hubGraph (gkrInstance 1 0 false)
    let br : Fin 4 → Set (GkrVert 1 0 ⊕ Fin 1) := fun i => match i.val with
      | 0 => {Sum.inl (gkrA 0), Sum.inl (gkrQ 1)}
      | 1 => {Sum.inl (gkrB 0), Sum.inl (gkrQ 2)}
      | 2 => {Sum.inl (gkrC 0), Sum.inl (gkrQ 0)}
      | _ => {Sum.inr 0}
    have hpair_conn : ∀ (u v : GkrVert 1 0 ⊕ Fin 1), G.Adj u v →
        (G.induce ({u, v} : Set (GkrVert 1 0 ⊕ Fin 1))).Connected := by
      intro u v huv
      have : Nonempty ({u, v} : Set (GkrVert 1 0 ⊕ Fin 1)) := ⟨⟨u, Or.inl rfl⟩⟩
      refine Connected.mk ?_
      have hadj : (G.induce ({u, v} : Set _)).Adj ⟨u, Or.inl rfl⟩ ⟨v, Or.inr rfl⟩ := huv
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Reachable.refl _
      · exact hadj.reachable
      · exact hadj.symm.reachable
      · exact Reachable.refl _
    have hmin : IsMinor (⊤ : SimpleGraph (Fin 4)) G := by
      refine ⟨⟨br⟩, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i
        · exact ⟨_, Or.inl rfl⟩
        · exact ⟨_, Or.inl rfl⟩
        · exact ⟨_, Or.inl rfl⟩
        · exact ⟨_, rfl⟩
      · intro i₁ i₂ hne
        rw [Set.disjoint_left]; intro x h1 h2
        fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [br] at h1 h2
        all_goals first
          | exact absurd rfl hne
          | (rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp [gkrA, gkrB, gkrC, gkrQ] at h)
      · intro i; fin_cases i <;> dsimp only [br]
        · exact hpair_conn _ _ ((gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrA, gkrQ], Or.inl (by simp [gkrA, gkrQ, gkrCoreRel])⟩)
        · exact hpair_conn _ _ ((gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrB, gkrQ], Or.inl (by simp [gkrB, gkrQ, gkrCoreRel])⟩)
        · exact hpair_conn _ _ ((gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrC, gkrQ], Or.inl (by simp [gkrC, gkrQ, gkrCoreRel])⟩)
        · have : Nonempty ({Sum.inr (0 : Fin 1)} : Set (GkrVert 1 0 ⊕ Fin 1)) := ⟨⟨_, rfl⟩⟩
          exact Connected.mk fun a b => by have : a = b := Subtype.ext (a.2.trans b.2.symm); rw [this]
      · intro i₁ i₂ hne
        fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [br]
        · exact absurd rfl hne
        · exact ⟨Sum.inl (gkrA 0), Or.inl rfl, Sum.inl (gkrQ 2), Or.inr rfl,
            (gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrA, gkrQ], Or.inl (by simp [gkrA, gkrQ, gkrCoreRel])⟩⟩
        · exact ⟨Sum.inl (gkrQ 1), Or.inr rfl, Sum.inl (gkrC 0), Or.inl rfl,
            (gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrQ, gkrC], Or.inr (by simp [gkrQ, gkrC, gkrCoreRel])⟩⟩
        · exact ⟨Sum.inl (gkrA 0), Or.inl rfl, Sum.inr 0, rfl, (varInConstraint_gkr_iff 0 _).mpr (Or.inl rfl)⟩
        · exact ⟨Sum.inl (gkrQ 2), Or.inr rfl, Sum.inl (gkrA 0), Or.inl rfl,
            (gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrQ, gkrA], Or.inr (by simp [gkrQ, gkrA, gkrCoreRel])⟩⟩
        · exact absurd rfl hne
        · exact ⟨Sum.inl (gkrB 0), Or.inl rfl, Sum.inl (gkrQ 0), Or.inr rfl,
            (gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrB, gkrQ], Or.inl (by simp [gkrB, gkrQ, gkrCoreRel])⟩⟩
        · exact ⟨Sum.inl (gkrB 0), Or.inl rfl, Sum.inr 0, rfl, (varInConstraint_gkr_iff 0 _).mpr (Or.inr (Or.inl rfl))⟩
        · exact ⟨Sum.inl (gkrC 0), Or.inl rfl, Sum.inl (gkrQ 1), Or.inr rfl,
            (gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrC, gkrQ], Or.inl (by simp [gkrC, gkrQ, gkrCoreRel])⟩⟩
        · exact ⟨Sum.inl (gkrQ 0), Or.inr rfl, Sum.inl (gkrB 0), Or.inl rfl,
            (gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrQ, gkrB], Or.inr (by simp [gkrQ, gkrB, gkrCoreRel])⟩⟩
        · exact absurd rfl hne
        · exact ⟨Sum.inl (gkrC 0), Or.inl rfl, Sum.inr 0, rfl, (varInConstraint_gkr_iff 0 _).mpr (Or.inr (Or.inr rfl))⟩
        · exact ⟨Sum.inr 0, rfl, Sum.inl (gkrA 0), Or.inl rfl, (varInConstraint_gkr_iff 0 _).mpr (Or.inl rfl)⟩
        · exact ⟨Sum.inr 0, rfl, Sum.inl (gkrB 0), Or.inl rfl, (varInConstraint_gkr_iff 0 _).mpr (Or.inr (Or.inl rfl))⟩
        · exact ⟨Sum.inr 0, rfl, Sum.inl (gkrC 0), Or.inl rfl, (varInConstraint_gkr_iff 0 _).mpr (Or.inr (Or.inr rfl))⟩
        · exact absurd rfl hne
    exact not_hasTreewidthLe_of_complete_minor hmin (by omega)
  · have hk2 : 2 ≤ k := by omega
    intro htw
    let gstarRel : ((Fin 3 × Fin k) ⊕ Fin 3) → ((Fin 3 × Fin k) ⊕ Fin 3) → Prop
      | Sum.inl (s₁, j₁), Sum.inl (s₂, j₂) => s₁ = s₂ ∨ (s₁ = 0 ∧ j₁ = j₂)
      | Sum.inl (s, _), Sum.inr q => s ≠ q
      | _, _ => False
    let Gstar : SimpleGraph ((Fin 3 × Fin k) ⊕ Fin 3) := SimpleGraph.fromRel gstarRel
    let br : (Fin 3 × Fin k) ⊕ Fin 3 → Set (GkrVert k 0 ⊕ Fin k)
      | Sum.inl (s, j) => if s = 0 then {Sum.inl (gkrA j), Sum.inr j} else {Sum.inl (Sum.inl (s, j))}
      | Sum.inr q => {Sum.inl (gkrQ q)}
    have hmin : IsMinor Gstar (hubGraph (gkrInstance k 0 false)) := by
      refine ⟨⟨br⟩, ?_, ?_, ?_, ?_⟩
      · intro v
        rcases v with ⟨s, j⟩ | q
        · dsimp only [br]; split_ifs
          · exact ⟨Sum.inl (gkrA j), Or.inl rfl⟩
          · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · intro v₁ v₂ hne
        rw [Set.disjoint_left]; intro x h1 h2
        rcases v₁ with ⟨s₁, j₁⟩ | q₁ <;> rcases v₂ with ⟨s₂, j₂⟩ | q₂ <;> dsimp only [br] at h1 h2
        · split_ifs at h1 h2 with hs₁ hs₂ hs₂
          · subst hs₁; subst hs₂
            rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp [gkrA] at h
            all_goals exact hne (congrArg Sum.inl (Prod.ext rfl h))
          · subst hs₁; rcases h2 with rfl
            rcases h1 with h | h <;> simp [gkrA] at h
            exact hs₂ h.1
          · subst hs₂; rcases h1 with rfl
            rcases h2 with h | h <;> simp [gkrA] at h
            exact hs₁ h.1
          · rcases h1 with rfl; simp only [Set.mem_singleton_iff, Sum.inl.injEq, Prod.mk.injEq] at h2
            exact hne (congrArg Sum.inl (Prod.ext h2.1 h2.2))
        · split_ifs at h1 with hs₁
          · rcases h2 with rfl; rcases h1 with h | h <;> simp [gkrA, gkrQ] at h
          · rcases h1 with rfl; simp [gkrQ] at h2
        · split_ifs at h2 with hs₂
          · rcases h1 with rfl; rcases h2 with h | h <;> simp [gkrA, gkrQ] at h
          · rcases h2 with rfl; simp [gkrQ] at h1
        · rcases h1 with rfl; simp [gkrQ] at h2; exact hne (congrArg Sum.inr h2)
      · intro v
        dsimp only
        have hsing : ∀ x : GkrVert k 0 ⊕ Fin k,
            ((hubGraph (gkrInstance k 0 false)).induce ({x} : Set _)).Connected := by
          intro x; have : Nonempty ({x} : Set (GkrVert k 0 ⊕ Fin k)) := ⟨⟨x, rfl⟩⟩
          exact Connected.mk fun a b => by have : a = b := Subtype.ext (a.2.trans b.2.symm); rw [this]
        rcases v with ⟨s, j⟩ | q
        · by_cases hs : s = 0
          · rw [show br (Sum.inl (s, j)) = {Sum.inl (gkrA j), Sum.inr j} by simp [br, hs]]
            have : Nonempty ({Sum.inl (gkrA j), Sum.inr j} : Set (GkrVert k 0 ⊕ Fin k)) :=
              ⟨⟨Sum.inl (gkrA j), Or.inl rfl⟩⟩
            have hadj : ((hubGraph (gkrInstance k 0 false)).induce {Sum.inl (gkrA j), Sum.inr j}).Adj
                ⟨Sum.inl (gkrA j), Or.inl rfl⟩ ⟨Sum.inr j, Or.inr rfl⟩ :=
              (varInConstraint_gkr_iff j (gkrA j)).mpr (Or.inl rfl)
            refine Connected.mk ?_
            rintro ⟨x, hx⟩ ⟨y, hy⟩
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact Reachable.refl _
            · exact hadj.reachable
            · exact hadj.symm.reachable
            · exact Reachable.refl _
          · rw [show br (Sum.inl (s, j)) = {Sum.inl (Sum.inl (s, j))} by simp [br, hs]]
            exact hsing _
        · exact hsing _
      · intro v₁ v₂ huv
        have hrel : ∀ u v : (Fin 3 × Fin k) ⊕ Fin 3, u ≠ v → gstarRel u v →
            ∃ x ∈ br u, ∃ y ∈ br v, (hubGraph (gkrInstance k 0 false)).Adj x y := by
          intro u v hne hgr
          have hmem_s : ∀ (s : Fin 3) (j : Fin k), Sum.inl (Sum.inl (s, j)) ∈ br (Sum.inl (s, j)) := by
            intro s j; dsimp only [br]; split_ifs with hs
            · subst hs; exact Or.inl rfl
            · exact rfl
          cases u with
          | inr _ => cases v <;> exact False.elim hgr
          | inl p₁ =>
            rcases p₁ with ⟨s₁, j₁⟩
            cases v with
            | inl p₂ =>
              rcases p₂ with ⟨s₂, j₂⟩
              rcases hgr with rfl | ⟨rfl, rfl⟩
              · refine ⟨Sum.inl (Sum.inl (s₁, j₁)), hmem_s s₁ j₁, Sum.inl (Sum.inl (s₁, j₂)), hmem_s s₁ j₂, ?_⟩
                exact (gkrCoreGraph_adj_iff _ _).mpr ⟨fun h => hne (congrArg Sum.inl (Sum.inl.inj h)),
                  Or.inl (by simp [gkrCoreRel])⟩
              · refine ⟨Sum.inr j₁, by simp [br], Sum.inl (Sum.inl (s₂, j₁)), hmem_s s₂ j₁, ?_⟩
                fin_cases s₂
                · exact absurd rfl hne
                · exact (varInConstraint_gkr_iff j₁ (gkrB j₁)).mpr (Or.inr (Or.inl rfl))
                · exact (varInConstraint_gkr_iff j₁ (gkrC j₁)).mpr (Or.inr (Or.inr rfl))
            | inr q₂ =>
              refine ⟨Sum.inl (Sum.inl (s₁, j₁)), hmem_s s₁ j₁, Sum.inl (gkrQ q₂), rfl, ?_⟩
              exact (gkrCoreGraph_adj_iff _ _).mpr ⟨by simp [gkrQ], Or.inl hgr⟩
        rcases huv with ⟨hne, hr | hr⟩
        · exact hrel v₁ v₂ hne hr
        · rcases hrel v₂ v₁ hne.symm hr with ⟨y, hy, x, hx, h⟩; exact ⟨x, hx, y, hy, h.symm⟩
    have htw_star : HasTreewidthLe Gstar w := hasTreewidthLe_of_isMinor hmin htw
    have : Nonempty ((Fin 3 × Fin k) ⊕ Fin 3) := ⟨Sum.inr 0⟩
    have hmin_deg : ∀ v : (Fin 3 × Fin k) ⊕ Fin 3,
        letI := Classical.decRel Gstar.Adj
        k + 2 ≤ (Finset.univ.filter (Gstar.Adj v)).card := by
      intro v
      let _ := Classical.decRel Gstar.Adj
      rcases v with ⟨s, j⟩ | q
      · let o : Fin 3 := if s = 0 then 1 else 0
        let q₁ : Fin 3 := if s = 0 then 1 else 0
        let q₂ : Fin 3 := if s = 2 then 1 else 2
        have ho : o ≠ s := by fin_cases s <;> decide
        have hq₁ : s ≠ q₁ := by fin_cases s <;> decide
        have hq₂ : s ≠ q₂ := by fin_cases s <;> decide
        have hq₁₂ : q₁ ≠ q₂ := by fin_cases s <;> decide
        let S₁ : Finset ((Fin 3 × Fin k) ⊕ Fin 3) :=
          (Finset.univ.erase j).image (fun i => Sum.inl (s, i))
        let S₂ : Finset ((Fin 3 × Fin k) ⊕ Fin 3) :=
          {Sum.inl (o, j), Sum.inr q₁, Sum.inr q₂}
        have hsub : S₁ ∪ S₂ ⊆ Finset.univ.filter (Gstar.Adj (Sum.inl (s, j))) := by
          intro u hu; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with ⟨i, hij, rfl⟩ | (rfl | rfl | rfl)
          · exact ⟨fun h => hij (Prod.mk.inj (Sum.inl.inj h)).2.symm, Or.inl (Or.inl rfl)⟩
          · refine ⟨fun h => ho (Prod.mk.inj (Sum.inl.inj h)).1.symm, ?_⟩
            fin_cases s
            · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact ⟨by simp, Or.inl hq₁⟩
          · exact ⟨by simp, Or.inl hq₂⟩
        have hd : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]; intro u h1 h2
          simp only [S₁, S₂, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with ⟨i, _, rfl⟩
          rcases h2 with h | h | h
          · exact ho (Prod.mk.inj (Sum.inl.inj h)).1.symm
          · exact absurd h (by simp)
          · exact absurd h (by simp)
        have hc1 : S₁.card = k - 1 := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2),
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        have hc2 : S₂.card = 3 := by
          dsimp only [S₂]
          rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp [hq₁₂]), Finset.card_singleton]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hd, hc1, hc2] at hle; omega
      · let s₁ : Fin 3 := if q = 0 then 1 else 0
        let s₂ : Fin 3 := if q = 2 then 1 else 2
        have hs₁ : s₁ ≠ q := by fin_cases q <;> decide
        have hs₂ : s₂ ≠ q := by fin_cases q <;> decide
        have hs₁₂ : s₁ ≠ s₂ := by fin_cases q <;> decide
        let S₁ : Finset ((Fin 3 × Fin k) ⊕ Fin 3) := Finset.univ.image (fun j : Fin k => Sum.inl (s₁, j))
        let S₂ : Finset ((Fin 3 × Fin k) ⊕ Fin 3) := Finset.univ.image (fun j : Fin k => Sum.inl (s₂, j))
        have hsub : S₁ ∪ S₂ ⊆ Finset.univ.filter (Gstar.Adj (Sum.inr q)) := by
          intro u hu; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu
          rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact ⟨by simp, Or.inr hs₁⟩
          · exact ⟨by simp, Or.inr hs₂⟩
        have hd : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]; intro u h1 h2
          simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
          rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩
          exact hs₁₂ (Prod.mk.inj (Sum.inl.inj h)).1.symm
        have hc1 : S₁.card = k := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2),
            Finset.card_univ, Fintype.card_fin]
        have hc2 : S₂.card = k := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2),
            Finset.card_univ, Fintype.card_fin]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hd, hc1, hc2] at hle; omega
    have := minDegree_le_of_hasTreewidthLe Gstar hmin_deg htw_star
    omega

theorem treewidthEq_hubGraph_gkr_indep (k : ℕ) (hk : 1 ≤ k) :
    TreewidthEq (hubGraph (gkrInstance k 0 false)) (k + 2) :=
  ⟨by simpa using hasTreewidthLe_hubGraph_gkr k 0 false hk,
   fun w' hw' => not_hasTreewidthLe_hubGraph_gkr_indep k w' hk hw'⟩

/-- Explicit `(k + 2)`-bag path tree decomposition of `G_Δ(G_{k, 0}^{Q = K̄_3})` of width `2k + 1`. -/
theorem hasTreewidthLe_gkr_indep_delta (k : ℕ) (hk : 1 ≤ k) :
    HasTreewidthLe (triangleOverlayGraph (gkrInstance k 0 false) gkrA gkrB gkrC) (2 * k + 1) := by
  let allA : Finset (GkrVert k 0) := Finset.univ.image gkrA
  let allB : Finset (GkrVert k 0) := Finset.univ.image gkrB
  let allC : Finset (GkrVert k 0) := Finset.univ.image gkrC
  let bag : Fin (k + 2) → Finset (GkrVert k 0) := fun idx =>
    if idx.val = 0 then allB ∪ allC ∪ {gkrQ 0}
    else if idx.val ≤ k then
      allB ∪
      ((Finset.univ.filter fun i : Fin k => idx.val - 1 ≤ i.val).image gkrC) ∪
      ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val - 1).image gkrA) ∪
      {gkrQ 1}
    else allA ∪ allB ∪ {gkrQ 2}
  have hmem_A : ∀ (idx : Fin (k + 2)) (i : Fin k), gkrA i ∈ bag idx ↔ i.val + 1 ≤ idx.val := by
    intro idx i; have := i.isLt; dsimp only [bag]; split_ifs with h0 hle
    · simp only [allB, allC, gkrA, gkrB, gkrC, gkrQ, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq,
        reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, false_and, exists_false, or_false,
        false_iff, not_le]; omega
    · simp only [allB, gkrA, gkrB, gkrC, gkrQ, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inl.injEq,
        Prod.mk.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, false_and, and_false,
        exists_false, or_false, false_or]
      exact ⟨fun ⟨a, ha, he⟩ => by omega, fun h => ⟨i, by omega, rfl⟩⟩
    · constructor
      · intro _; omega
      · intro _; simp only [allA, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        left; left; exact ⟨i, rfl⟩
  have hmem_B : ∀ (idx : Fin (k + 2)) (i : Fin k), gkrB i ∈ bag idx := by
    intro idx i; dsimp only [bag]; split_ifs
    · simp only [allB, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      left; left; exact ⟨i, rfl⟩
    · simp only [allB, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      left; left; left; exact ⟨i, rfl⟩
    · simp only [allB, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      left; right; exact ⟨i, rfl⟩
  have hmem_C : ∀ (idx : Fin (k + 2)) (i : Fin k), gkrC i ∈ bag idx ↔ idx.val ≤ i.val + 1 := by
    intro idx i; have := i.isLt; dsimp only [bag]; split_ifs with h0 hle
    · constructor
      · intro _; omega
      · intro _; simp only [allC, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        left; right; exact ⟨i, rfl⟩
    · simp only [allB, gkrA, gkrB, gkrC, gkrQ, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inl.injEq,
        Prod.mk.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 2 by omega, false_and, and_false,
        exists_false, or_false, false_or]
      exact ⟨fun ⟨a, ha, he⟩ => by omega, fun h => ⟨i, by omega, rfl⟩⟩
    · simp only [allA, allB, gkrA, gkrB, gkrC, gkrQ, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq,
        reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 2 by omega, false_and, exists_false, or_false,
        false_iff, not_le]; omega
  have hmem_Q0 : ∀ idx : Fin (k + 2), gkrQ 0 ∈ bag idx ↔ idx.val = 0 := by
    intro idx; dsimp only [bag]; split_ifs with h0 hle
    · simp [h0]
    · simp only [allB, gkrA, gkrB, gkrC, gkrQ, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inr.injEq,
        Sum.inl.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one,
        show (0 : ℕ) ≠ 1 by omega, and_false, exists_false, or_false, false_iff]; exact h0
    · simp only [allA, allB, gkrA, gkrB, gkrQ, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inr.injEq, Sum.inl.injEq,
        reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_two, show (0 : ℕ) ≠ 2 by omega,
        exists_false, or_false, false_iff]; exact h0
  have hmem_Q1 : ∀ idx : Fin (k + 2), gkrQ 1 ∈ bag idx ↔ 1 ≤ idx.val ∧ idx.val ≤ k := by
    intro idx; dsimp only [bag]; split_ifs with h0 hle
    · simp only [allB, allC, gkrB, gkrC, gkrQ, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inr.injEq, Sum.inl.injEq,
        reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, show (1 : ℕ) ≠ 0 by omega,
        exists_false, or_false, false_iff]; omega
    · simp only [Finset.mem_union, Finset.mem_singleton, or_true, true_iff]; omega
    · simp only [allA, allB, gkrA, gkrB, gkrQ, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inr.injEq, Sum.inl.injEq,
        reduceCtorEq, Fin.ext_iff, Fin.val_one, Fin.val_two, show (1 : ℕ) ≠ 2 by omega,
        exists_false, or_false, false_iff]; omega
  have hmem_Q2 : ∀ idx : Fin (k + 2), gkrQ 2 ∈ bag idx ↔ idx.val = k + 1 := by
    intro idx; have := idx.isLt; dsimp only [bag]; split_ifs with h0 hle
    · simp only [allB, allC, gkrB, gkrC, gkrQ, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inr.injEq, Sum.inl.injEq,
        reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_two, show (2 : ℕ) ≠ 0 by omega,
        exists_false, or_false, false_iff]; omega
    · simp only [allB, gkrA, gkrB, gkrC, gkrQ, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inr.injEq,
        Sum.inl.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_one, Fin.val_two,
        show (2 : ℕ) ≠ 1 by omega, and_false, exists_false, or_false, false_iff]; omega
    · simp only [Finset.mem_union, Finset.mem_singleton, or_true, true_iff]; omega
  refine hasTreewidthLe_of_pathTD (by omega) bag ?_ ?_ ?_ ?_
  · intro x
    rcases x with ⟨s, j⟩ | (q | u)
    · fin_cases s <;> dsimp only
      · exact ⟨⟨k + 1, by omega⟩, (hmem_A _ j).mpr (by dsimp only; have := j.isLt; omega)⟩
      · exact ⟨⟨0, by omega⟩, hmem_B _ j⟩
      · exact ⟨⟨0, by omega⟩, (hmem_C _ j).mpr (Nat.zero_le _)⟩
    · fin_cases q <;> dsimp only
      · exact ⟨⟨0, by omega⟩, (hmem_Q0 _).mpr rfl⟩
      · exact ⟨⟨1, by omega⟩, (hmem_Q1 _).mpr ⟨le_rfl, hk⟩⟩
      · exact ⟨⟨k + 1, by omega⟩, (hmem_Q2 _).mpr rfl⟩
    · exact Fin.elim0 u
  · intro x y ⟨_, hkind⟩
    rcases hkind with hcore | ⟨j, hx, hy⟩
    · have hrel : ∀ a b : GkrVert k 0, gkrCoreRel k 0 false a b →
          ∃ t : Fin (k + 2), a ∈ bag t ∧ b ∈ bag t := by
        intro a b hab
        rcases a with ⟨s₁, j₁⟩ | (q₁ | u₁) <;> rcases b with ⟨s₂, j₂⟩ | (q₂ | u₂) <;>
          simp only [gkrCoreRel] at hab
        · subst hab; fin_cases s₁ <;> dsimp only
          · exact ⟨⟨k + 1, by omega⟩, (hmem_A _ j₁).mpr (by dsimp only; have := j₁.isLt; omega),
              (hmem_A _ j₂).mpr (by dsimp only; have := j₂.isLt; omega)⟩
          · exact ⟨⟨0, by omega⟩, hmem_B _ j₁, hmem_B _ j₂⟩
          · exact ⟨⟨0, by omega⟩, (hmem_C _ j₁).mpr (Nat.zero_le _), (hmem_C _ j₂).mpr (Nat.zero_le _)⟩
        · fin_cases s₁ <;> fin_cases q₂ <;> dsimp only at hab ⊢
          · exact absurd rfl hab
          · exact ⟨⟨j₁.val + 1, by have := j₁.isLt; omega⟩, (hmem_A _ j₁).mpr le_rfl,
              (hmem_Q1 _).mpr (by dsimp only; have := j₁.isLt; omega)⟩
          · exact ⟨⟨k + 1, by omega⟩, (hmem_A _ j₁).mpr (by dsimp only; have := j₁.isLt; omega),
              (hmem_Q2 _).mpr rfl⟩
          · exact ⟨⟨0, by omega⟩, hmem_B _ j₁, (hmem_Q0 _).mpr rfl⟩
          · exact absurd rfl hab
          · exact ⟨⟨k + 1, by omega⟩, hmem_B _ j₁, (hmem_Q2 _).mpr rfl⟩
          · exact ⟨⟨0, by omega⟩, (hmem_C _ j₁).mpr (Nat.zero_le _), (hmem_Q0 _).mpr rfl⟩
          · exact ⟨⟨j₁.val + 1, by have := j₁.isLt; omega⟩, (hmem_C _ j₁).mpr le_rfl,
              (hmem_Q1 _).mpr (by dsimp only; have := j₁.isLt; omega)⟩
          · exact absurd rfl hab
        · exact absurd hab (by decide)
        · exact Fin.elim0 u₁
        · exact Fin.elim0 u₁
        · exact Fin.elim0 u₁
      rcases (gkrCoreGraph_adj_iff x y).mp hcore with ⟨_, hr | hr⟩
      · exact hrel x y hr
      · rcases hrel y x hr with ⟨t, hy, hx⟩; exact ⟨t, hx, hy⟩
    · refine ⟨⟨j.val + 1, by have := j.isLt; omega⟩, ?_, ?_⟩
      · rcases hx with rfl | rfl | rfl
        · exact (hmem_A _ j).mpr le_rfl
        · exact hmem_B _ j
        · exact (hmem_C _ j).mpr le_rfl
      · rcases hy with rfl | rfl | rfl
        · exact (hmem_A _ j).mpr le_rfl
        · exact hmem_B _ j
        · exact (hmem_C _ j).mpr le_rfl
  · intro x i₁ i₂ i₃ h₁₂ h₂₃ hx₁ hx₃
    rcases x with ⟨s, j⟩ | (q | u)
    · fin_cases s <;> dsimp only at hx₁ hx₃ ⊢
      · change gkrA j ∈ bag i₁ at hx₁; change gkrA j ∈ bag i₃ at hx₃; change gkrA j ∈ bag i₂
        rw [hmem_A] at hx₁ hx₃ ⊢; exact le_trans hx₁ h₁₂
      · exact hmem_B _ j
      · change gkrC j ∈ bag i₁ at hx₁; change gkrC j ∈ bag i₃ at hx₃; change gkrC j ∈ bag i₂
        rw [hmem_C] at hx₁ hx₃ ⊢; exact le_trans h₂₃ hx₃
    · fin_cases q <;> dsimp only at hx₁ hx₃ ⊢
      · change gkrQ 0 ∈ bag i₁ at hx₁; change gkrQ 0 ∈ bag i₃ at hx₃; change gkrQ 0 ∈ bag i₂
        rw [hmem_Q0] at hx₁ hx₃ ⊢; omega
      · change gkrQ 1 ∈ bag i₁ at hx₁; change gkrQ 1 ∈ bag i₃ at hx₃; change gkrQ 1 ∈ bag i₂
        rw [hmem_Q1] at hx₁ hx₃ ⊢; omega
      · change gkrQ 2 ∈ bag i₁ at hx₁; change gkrQ 2 ∈ bag i₃ at hx₃; change gkrQ 2 ∈ bag i₂
        rw [hmem_Q2] at hx₁ hx₃ ⊢; omega
    · exact Fin.elim0 u
  · intro idx
    have hA : allA.card ≤ k := Finset.card_image_le.trans (by simp)
    have hB : allB.card ≤ k := Finset.card_image_le.trans (by simp)
    have hC : allC.card ≤ k := Finset.card_image_le.trans (by simp)
    dsimp only [bag]; split_ifs with h0 hle
    · have u1 := Finset.card_union_le (allB ∪ allC) {gkrQ 0}
      have u2 := Finset.card_union_le allB allC
      have h1 : ({gkrQ 0} : Finset (GkrVert k 0)).card = 1 := Finset.card_singleton _
      omega
    · let j : Fin k := ⟨idx.val - 1, by omega⟩
      have c1 : ((Finset.univ.filter fun i : Fin k => idx.val - 1 ≤ i.val).image (gkrC (r := 0))).card ≤
          k - (idx.val - 1) := Finset.card_image_le.trans (card_filter_ge_fin j)
      have c2 : ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val - 1).image (gkrA (r := 0))).card ≤
          (idx.val - 1) + 1 := Finset.card_image_le.trans (card_filter_le_fin j)
      have u1 := Finset.card_union_le
        (allB ∪ ((Finset.univ.filter fun i : Fin k => idx.val - 1 ≤ i.val).image (gkrC (r := 0))) ∪
         ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val - 1).image (gkrA (r := 0)))) {gkrQ 1}
      have u2 := Finset.card_union_le
        (allB ∪ ((Finset.univ.filter fun i : Fin k => idx.val - 1 ≤ i.val).image (gkrC (r := 0))))
        ((Finset.univ.filter fun i : Fin k => i.val ≤ idx.val - 1).image (gkrA (r := 0)))
      have u3 := Finset.card_union_le allB
        ((Finset.univ.filter fun i : Fin k => idx.val - 1 ≤ i.val).image (gkrC (r := 0)))
      have h1 : ({gkrQ 1} : Finset (GkrVert k 0)).card = 1 := Finset.card_singleton _
      omega
    · have u1 := Finset.card_union_le (allA ∪ allB) {gkrQ 2}
      have u2 := Finset.card_union_le allA allB
      have h1 : ({gkrQ 2} : Finset (GkrVert k 0)).card = 1 := Finset.card_singleton _
      omega

/-! ### 4. Main Theorem 1d: Sharp Lower-Regime Families `H_k` (`r = 0`) & `H_k^{+1}` (`r = 1`) -/

theorem hkInstance_valid (k r : ℕ) : (hkInstance k r).Valid := by
  refine couplingInstance_valid_of_linear (hkInstance k r) (fun _ => by simp [hkInstance]) fun j t ht => ?_
  dsimp only [hkInstance] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> exact ⟨_, 1, rfl⟩

theorem hkCoreGraph_adj_iff {k r : ℕ} (u v : HkVert k r) :
    (hkInstance k r).coreGraph.Adj u v ↔ u ≠ v ∧ (hkCoreRel k r u v ∨ hkCoreRel k r v u) :=
  Iff.rfl

theorem varInConstraint_hk_iff {k r : ℕ} (j : Fin k) (v : HkVert k r) :
    varInConstraint (hkInstance k r) j v ↔ v = hkA j ∨ v = hkB j ∨ v = hkC j := by
  unfold varInConstraint
  constructor
  · rintro ⟨t, ht, hv⟩
    dsimp only [hkInstance] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (Finset.mem_singleton.mp hv)
    · exact Or.inr (Or.inl (Finset.mem_singleton.mp hv))
    · exact Or.inr (Or.inr (Finset.mem_singleton.mp hv))
  · rintro (rfl | rfl | rfl)
    · exact ⟨linearTerm (hkA j), by simp [hkInstance], Finset.mem_singleton_self _⟩
    · exact ⟨linearTerm (hkB j), by simp [hkInstance], Finset.mem_singleton_self _⟩
    · exact ⟨linearTerm (hkC j), by simp [hkInstance], Finset.mem_singleton_self _⟩

/-- Hub upper bound for `H_k^{+r}` (`1 ≤ k, r ≥ 0`): explicit elimination ordering `A, B, C, Z, R`
achieves `elimWidth ≤ k + r`, hence `HasTreewidthLe (hubGraph (hkInstance k r)) (k + r)`. -/
theorem hasTreewidthLe_hubGraph_hk (k r : ℕ) (hk : 1 ≤ k) :
    HasTreewidthLe (hubGraph (hkInstance k r)) (k + r) := by
  classical
  let G := hubGraph (hkInstance k r)
  have hcard : Fintype.card (HkVert k r ⊕ Fin k) = 4 * k + r := by
    simp [HkVert]; omega
  let e : Fin (4 * k + r) ≃ HkVert k r ⊕ Fin k :=
    { toFun := fun i =>
        if h1 : i.val < 3 * k then
          Sum.inl (Sum.inl (⟨i.val / k, by have := Nat.div_lt_of_lt_mul (by omega : i.val < k * 3); omega⟩,
            ⟨i.val % k, Nat.mod_lt _ hk⟩))
        else if h2 : i.val < 4 * k then Sum.inr ⟨i.val - 3 * k, by omega⟩
        else Sum.inl (Sum.inr ⟨i.val - 4 * k, by omega⟩)
      invFun := fun x => match x with
        | Sum.inl (Sum.inl (s, j)) =>
            ⟨s.val * k + j.val, by have := Nat.mul_le_mul_right k (show s.val ≤ 2 by have := s.isLt; omega); have := j.isLt; omega⟩
        | Sum.inr j => ⟨3 * k + j.val, by have := j.isLt; omega⟩
        | Sum.inl (Sum.inr u) => ⟨4 * k + u.val, by have := u.isLt; omega⟩
      left_inv := fun i => by
        by_cases h1 : i.val < 3 * k
        · simp only [h1, ↓reduceDIte]
          exact Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.div_add_mod])
        · by_cases h2 : i.val < 4 * k
          · simp only [h1, h2, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
          · simp only [h1, h2, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
      right_inv := fun x => by
        rcases x with (⟨s, j⟩ | u) | j
        · have hlt : s.val * k + j.val < 3 * k := by
            have := Nat.mul_le_mul_right k (show s.val ≤ 2 by have := s.isLt; omega); have := j.isLt; omega
          simp only [hlt, ↓reduceDIte]
          have hdiv : (s.val * k + j.val) / k = s.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
          have hmod : (s.val * k + j.val) % k = j.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
          exact congrArg (fun p => Sum.inl (Sum.inl p)) (Prod.ext (Fin.ext hdiv) (Fin.ext hmod))
        · have h1 : ¬ 4 * k + u.val < 3 * k := by omega
          have h2 : ¬ 4 * k + u.val < 4 * k := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg (fun u' => Sum.inl (Sum.inr u')) (Fin.ext (by dsimp only; omega))
        · have h1 : ¬ 3 * k + j.val < 3 * k := by omega
          have h2 : 3 * k + j.val < 4 * k := by have := j.isLt; omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg Sum.inr (Fin.ext (by dsimp only; omega)) }
  let π : EliminationOrdering (HkVert k r ⊕ Fin k) := (finCongr hcard).trans e
  have hrank_s : ∀ (s : Fin 3) (j : Fin k), (π.symm (Sum.inl (Sum.inl (s, j)))).val = s.val * k + j.val :=
    fun _ _ => rfl
  have hrank_z : ∀ j : Fin k, (π.symm (Sum.inr j)).val = 3 * k + j.val := fun _ => rfl
  have hrank_u : ∀ u : Fin r, (π.symm (Sum.inl (Sum.inr u))).val = 4 * k + u.val := fun _ => rfl
  refine hasTreewidthLe_of_elimWidth_le G π ?_
  rw [elimWidth, Finset.sup_le_iff]
  intro t _
  dsimp only [elimDegree]
  have hpi_rank : (π.symm (π t)).val = t.val := by simp
  rcases hpt : π t with (⟨s, j⟩ | u) | j
  · -- Case 1: `π t = Sum.inl (Sum.inl (s, j))`, `t.val = s.val * k + j.val`
    have ht_eq : t.val = s.val * k + j.val := by rw [← hpi_rank, hpt, hrank_s]
    let U : Finset (HkVert k r ⊕ Fin k) :=
      ((Finset.univ.filter fun i : Fin k => j.val < i.val).image (fun i => Sum.inl (Sum.inl (s, i)))) ∪
      ((Finset.univ.filter fun i : Fin k => i.val ≤ j.val).image Sum.inr) ∪
      (Finset.univ.image fun l : Fin r => Sum.inl (hkU l))
    have hsub : Finset.univ.filter (fun w => (elimGraph G π t.val).Adj (Sum.inl (Sum.inl (s, j))) w) ⊆ U := by
      intro w hw
      have hadj : (elimGraph G π t.val).Adj (π t) w := hpt ▸ (Finset.mem_filter.mp hw).2
      rcases (elimGraph_adj_iff_walk G π (Nat.le_of_lt t.isLt) (π t) w).mp hadj with
        ⟨_, htw_le, hne, p, hp⟩
      have htw_lt : t.val < (π.symm w).val := by
        have hne_idx : π.symm w ≠ t := fun h => hne ((by rw [← h, Equiv.apply_symm_apply] : w = π t).symm)
        have : (π.symm w).val ≠ t.val := fun h => hne_idx (Fin.ext h)
        omega
      have hwalk_U : ∀ {a c : HkVert k r ⊕ Fin k} (q : G.Walk a c),
          t.val < (π.symm c).val →
          (∃ i : Fin k, i.val ≤ j.val ∧ a = Sum.inl (Sum.inl (s, i))) →
          (∀ z ∈ q.support, z = c ∨ (π.symm z).val ≤ t.val) → c ∈ U := by
        intro a c q
        induction q with
        | nil =>
          rintro hlt ⟨i, hij, rfl⟩ _
          have := hrank_s s i; omega
        | @cons a b c hab q' ih =>
          rintro hlt ⟨i, hij, rfl⟩ hq
          have hb_ok : b = c ∨ (π.symm b).val ≤ t.val := hq b (by simp)
          have hq' : ∀ z ∈ q'.support, z = c ∨ (π.symm z).val ≤ t.val :=
            fun z hz => hq z (List.mem_cons_of_mem _ hz)
          rcases b with (⟨s', i'⟩ | l) | z
          · have hs' : s' = s := by
              rcases (hkCoreGraph_adj_iff _ _).mp hab with ⟨_, h | h⟩ <;> simp [hkCoreRel] at h
              · exact h.symm
              · exact h
            subst hs'
            rcases hb_ok with rfl | hble
            · simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              have hrw := hrank_s s' i'
              left; left; exact ⟨i', by omega, rfl⟩
            · have hrb := hrank_s s' i'
              exact ih hlt ⟨i', by omega, rfl⟩ hq'
          · rcases hb_ok with rfl | hble
            · simp only [U, hkU, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
              right; exact ⟨l, rfl⟩
            · have := hrank_u l
              have := Nat.mul_le_mul_right k (show s.val ≤ 2 by have := s.isLt; omega); have := j.isLt; omega
          · have hzi : i = z := by
              have hvc := (varInConstraint_hk_iff z (Sum.inl (s, i))).mp hab
              rcases hvc with h | h | h <;> simp [hkA, hkB, hkC] at h <;> exact h.2
            subst hzi
            rcases hb_ok with rfl | hble
            · simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              left; right; exact ⟨i, hij, rfl⟩
            · have := hrank_z i
              have := Nat.mul_le_mul_right k (show s.val ≤ 2 by have := s.isLt; omega); have := j.isLt; omega
      exact hwalk_U p htw_lt ⟨j, le_rfl, hpt⟩ fun z hz => by
        rcases hp z hz with rfl | rfl | hlt
        · right; omega
        · left; rfl
        · right; omega
    have hcard_lt : (Finset.univ.filter fun i : Fin k => j.val < i.val).card ≤ k - j.val - 1 := by
      have heq : Finset.univ.filter (fun i : Fin k => j.val < i.val) =
          (Finset.univ.filter fun i : Fin k => j.val ≤ i.val).erase j := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        omega
      rw [heq, Finset.card_erase_of_mem (by simp)]
      have := card_filter_ge_fin j; omega
    have c1 : ((Finset.univ.filter fun i : Fin k => j.val < i.val).image
        (fun i => (Sum.inl (Sum.inl (s, i)) : HkVert k r ⊕ Fin k))).card ≤ k - j.val - 1 :=
      Finset.card_image_le.trans hcard_lt
    have c2 : ((Finset.univ.filter fun i : Fin k => i.val ≤ j.val).image
        (Sum.inr : Fin k → HkVert k r ⊕ Fin k)).card ≤ j.val + 1 :=
      Finset.card_image_le.trans (card_filter_le_fin j)
    have c3 : (Finset.univ.image fun l : Fin r => (Sum.inl (hkU l) : HkVert k r ⊕ Fin k)).card ≤ r :=
      Finset.card_image_le.trans (by simp)
    have hu1 := Finset.card_union_le
      (((Finset.univ.filter fun i : Fin k => j.val < i.val).image (fun i => (Sum.inl (Sum.inl (s, i)) : HkVert k r ⊕ Fin k))) ∪
       ((Finset.univ.filter fun i : Fin k => i.val ≤ j.val).image (Sum.inr : Fin k → HkVert k r ⊕ Fin k)))
      (Finset.univ.image fun l : Fin r => (Sum.inl (hkU l) : HkVert k r ⊕ Fin k))
    have hu2 := Finset.card_union_le
      ((Finset.univ.filter fun i : Fin k => j.val < i.val).image (fun i => (Sum.inl (Sum.inl (s, i)) : HkVert k r ⊕ Fin k)))
      ((Finset.univ.filter fun i : Fin k => i.val ≤ j.val).image (Sum.inr : Fin k → HkVert k r ⊕ Fin k))
    have hle := (Finset.card_le_card hsub).trans hu1
    have hjlt := j.isLt; omega
  · -- Case 2: `π t = Sum.inl (Sum.inr u)`, every higher-ranked vertex lies in `R` (`card ≤ r ≤ k + r`)
    have ht_eq : t.val = 4 * k + u.val := by rw [← hpi_rank, hpt, hrank_u]
    let U : Finset (HkVert k r ⊕ Fin k) := Finset.univ.image fun l : Fin r => Sum.inl (hkU l)
    have hsub : Finset.univ.filter (fun w => (elimGraph G π t.val).Adj (Sum.inl (Sum.inr u)) w) ⊆ U := by
      intro w hw
      have hadj : (elimGraph G π t.val).Adj (π t) w := hpt ▸ (Finset.mem_filter.mp hw).2
      rcases (elimGraph_adj_iff_walk G π (Nat.le_of_lt t.isLt) (π t) w).mp hadj with ⟨_, htw_le, _, _, _⟩
      rcases w with (⟨s', i'⟩ | l) | z
      · have := hrank_s s' i'
        have := Nat.mul_le_mul_right k (show s'.val ≤ 2 by have := s'.isLt; omega); have := i'.isLt; omega
      · exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
      · have := hrank_z z; have := z.isLt; omega
    have hU : U.card ≤ r := Finset.card_image_le.trans (by simp)
    have := Finset.card_le_card hsub; omega
  · -- Case 3: `π t = Sum.inr j`, every higher-ranked vertex lies in `Z ∪ R` (`card ≤ k + r`)
    have ht_eq : t.val = 3 * k + j.val := by rw [← hpi_rank, hpt, hrank_z]
    let U : Finset (HkVert k r ⊕ Fin k) :=
      (Finset.univ.image Sum.inr) ∪ (Finset.univ.image fun l : Fin r => Sum.inl (hkU l))
    have hsub : Finset.univ.filter (fun w => (elimGraph G π t.val).Adj (Sum.inr j) w) ⊆ U := by
      intro w hw
      have hadj : (elimGraph G π t.val).Adj (π t) w := hpt ▸ (Finset.mem_filter.mp hw).2
      rcases (elimGraph_adj_iff_walk G π (Nat.le_of_lt t.isLt) (π t) w).mp hadj with ⟨_, htw_le, _, _, _⟩
      rcases w with (⟨s', i'⟩ | l) | z
      · have := hrank_s s' i'
        have := Nat.mul_le_mul_right k (show s'.val ≤ 2 by have := s'.isLt; omega); have := i'.isLt; omega
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)
    have c1 : (Finset.univ.image (Sum.inr : Fin k → HkVert k r ⊕ Fin k)).card ≤ k :=
      Finset.card_image_le.trans (by simp)
    have c2 : (Finset.univ.image fun l : Fin r => (Sum.inl (hkU l) : HkVert k r ⊕ Fin k)).card ≤ r :=
      Finset.card_image_le.trans (by simp)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega

/-- Hub lower bound for `H_k^{+r}` (`1 ≤ k, r ≥ 0`): explicit `K_{k + 1 + r}` minor (`A ∪ R ∪ {B ∪ Z}`). -/
theorem isMinor_complete_hubGraph_hk (k r : ℕ) (hk : 1 ≤ k) :
    IsMinor (⊤ : SimpleGraph (Fin (k + 1 + r))) (hubGraph (hkInstance k r)) := by
  let branch : Fin (k + 1 + r) → Set (HkVert k r ⊕ Fin k) := fun idx =>
    if h1 : idx.val < k then {Sum.inl (hkA ⟨idx.val, h1⟩)}
    else if h2 : idx.val < k + r then {Sum.inl (hkU ⟨idx.val - k, by omega⟩)}
    else {x | (∃ j : Fin k, x = Sum.inl (hkB j)) ∨ (∃ j : Fin k, x = Sum.inr j)}
  refine ⟨⟨branch⟩, ?_, ?_, ?_, ?_⟩
  · intro idx; dsimp only [branch]; split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨Sum.inl (hkB ⟨0, hk⟩), Or.inl ⟨⟨0, hk⟩, rfl⟩⟩
  · intro i₁ i₂ hne
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    dsimp only [branch] at hx₁ hx₂
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt
    split_ifs at hx₁ hx₂ <;> simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq,
      hkA, hkB, hkU] at hx₁ hx₂
    all_goals first
      | exact hne (Fin.ext (by omega))
      | (rcases hx₁ with rfl; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
           Fin.mk.injEq, reduceCtorEq, true_and] at hx₂; exact hne (Fin.ext (by omega)))
      | (rcases hx₁ with rfl; rcases hx₂ with ⟨j, h⟩ | ⟨j, h⟩ <;> simp [Fin.ext_iff] at h)
      | (rcases hx₂ with rfl; rcases hx₁ with ⟨j, h⟩ | ⟨j, h⟩ <;> simp [Fin.ext_iff] at h)
  · intro idx
    have hsing : ∀ v : HkVert k r ⊕ Fin k,
        ((hubGraph (hkInstance k r)).induce ({v} : Set _)).Connected := by
      intro v; have : Nonempty ({v} : Set (HkVert k r ⊕ Fin k)) := ⟨⟨v, rfl⟩⟩
      exact Connected.mk fun a b => by have : a = b := Subtype.ext (a.2.trans b.2.symm); rw [this]
    dsimp only
    by_cases h1 : idx.val < k
    · rw [show branch idx = {Sum.inl (hkA ⟨idx.val, h1⟩)} by dsimp only [branch]; rw [dite_eq_left h1]]
      exact hsing _
    · by_cases h2 : idx.val < k + r
      · rw [show branch idx = {Sum.inl (hkU ⟨idx.val - k, by omega⟩)} by
          dsimp only [branch]; rw [dite_eq_right h1, dite_eq_left h2]]
        exact hsing _
      · let S : Set (HkVert k r ⊕ Fin k) :=
          {x | (∃ j : Fin k, x = Sum.inl (hkB j)) ∨ (∃ j : Fin k, x = Sum.inr j)}
        rw [show branch idx = S by dsimp only [branch, S]; rw [dite_eq_right h1, dite_eq_right h2]]
        let j₀ : Fin k := ⟨0, hk⟩
        have hb0 : Sum.inl (hkB j₀) ∈ S := Or.inl ⟨j₀, rfl⟩
        have : Nonempty S := ⟨⟨Sum.inl (hkB j₀), hb0⟩⟩
        refine Connected.mk ?_
        have hto : ∀ (x : HkVert k r ⊕ Fin k) (hx : x ∈ S),
            ((hubGraph (hkInstance k r)).induce S).Reachable ⟨x, hx⟩ ⟨Sum.inl (hkB j₀), hb0⟩ := by
          intro x hx
          rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · by_cases hj : j = j₀
            · subst hj; exact Reachable.refl _
            · have hadj : ((hubGraph (hkInstance k r)).induce S).Adj
                  ⟨Sum.inl (hkB j), Or.inl ⟨j, rfl⟩⟩ ⟨Sum.inl (hkB j₀), hb0⟩ :=
                (hkCoreGraph_adj_iff _ _).mpr ⟨fun h => hj (Prod.mk.inj (Sum.inl.inj h)).2,
                  Or.inl (by simp [hkB, hkCoreRel])⟩
              exact hadj.reachable
          · have hbj : Sum.inl (hkB j) ∈ S := Or.inl ⟨j, rfl⟩
            have h1' : ((hubGraph (hkInstance k r)).induce S).Adj
                ⟨Sum.inr j, Or.inr ⟨j, rfl⟩⟩ ⟨Sum.inl (hkB j), hbj⟩ :=
              (varInConstraint_hk_iff j (hkB j)).mpr (Or.inr (Or.inl rfl))
            by_cases hj : j = j₀
            · subst hj; exact h1'.reachable
            · have h2' : ((hubGraph (hkInstance k r)).induce S).Adj
                  ⟨Sum.inl (hkB j), hbj⟩ ⟨Sum.inl (hkB j₀), hb0⟩ :=
                (hkCoreGraph_adj_iff _ _).mpr ⟨fun h => hj (Prod.mk.inj (Sum.inl.inj h)).2,
                  Or.inl (by simp [hkB, hkCoreRel])⟩
              exact h1'.reachable.trans h2'.reachable
        rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩; exact (hto x₁ hx₁).trans (hto x₂ hx₂).symm
  · intro i₁ i₂ hne
    have hsym : ∀ (u v : Fin (k + 1 + r)), u.val < v.val →
        ∃ x ∈ branch u, ∃ y ∈ branch v, (hubGraph (hkInstance k r)).Adj x y := by
      intro u v hlt; dsimp only [branch]
      have hu_lt := u.isLt; have hv_lt := v.isLt
      split_ifs with hu1 hv1 hv2 hv3 hv4 hv5
      all_goals try omega
      · exact ⟨_, rfl, _, rfl, (hkCoreGraph_adj_iff _ _).mpr
          ⟨fun h => by simp [hkA] at h; omega, Or.inl (by simp [hkA, hkCoreRel])⟩⟩
      · exact ⟨_, rfl, _, rfl, (hkCoreGraph_adj_iff _ _).mpr
          ⟨by simp [hkA, hkU], Or.inr (by simp [hkA, hkU, hkCoreRel])⟩⟩
      · exact ⟨Sum.inl (hkA ⟨u.val, hu1⟩), rfl, Sum.inr ⟨u.val, hu1⟩, Or.inr ⟨_, rfl⟩,
          (varInConstraint_hk_iff _ _).mpr (Or.inl rfl)⟩
      · exact ⟨_, rfl, _, rfl, (hkCoreGraph_adj_iff _ _).mpr
          ⟨fun h => by simp [hkU] at h; omega, Or.inl (by simp [hkU, hkCoreRel])⟩⟩
      · exact ⟨_, rfl, Sum.inl (hkB ⟨0, hk⟩), Or.inl ⟨⟨0, hk⟩, rfl⟩,
          (hkCoreGraph_adj_iff _ _).mpr ⟨by simp [hkU, hkB], Or.inl (by simp [hkU, hkB, hkCoreRel])⟩⟩
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hsym i₁ i₂ hlt
    · rcases hsym i₂ i₁ hgt with ⟨y, hy, x, hx, h⟩; exact ⟨x, hx, y, hy, h.symm⟩

theorem treewidthEq_hubGraph_hk (k r : ℕ) (hk : 1 ≤ k) :
    TreewidthEq (hubGraph (hkInstance k r)) (k + r) :=
  ⟨hasTreewidthLe_hubGraph_hk k r hk,
   fun w' hw' => not_hasTreewidthLe_of_complete_minor (isMinor_complete_hubGraph_hk k r hk) (by omega)⟩

/-- Median-bag lower bound on `G_Δ(H_k^{+r})`: `w + 1 ≥ 2k + r` for all `k, r`. -/
theorem not_hasTreewidthLe_hk_delta (k r w : ℕ) (hw : w + 1 < 2 * k + r) :
    ¬ HasTreewidthLe (triangleOverlayGraph (hkInstance k r) hkA hkB hkC) w := by
  intro htw
  rcases htw with ⟨m, _, td, hval, hcard⟩
  let G := triangleOverlayGraph (hkInstance k r) hkA hkB hkC
  have hcore_le : (hkInstance k r).coreGraph ≤ G := fun _ _ h => ⟨h.ne, Or.inl h⟩
  let clq : Fin 3 → Finset (HkVert k r) := fun s =>
    (Finset.univ.image fun j : Fin k => Sum.inl (s, j)) ∪ (Finset.univ.image hkU)
  have hclq_bag : ∀ s : Fin 3, ∃ t : Fin m, clq s ⊆ td.bag t := by
    intro s
    refine td.exists_bag_of_clique hval fun x hx y hy hxy => hcore_le ((hkCoreGraph_adj_iff x y).mpr ⟨hxy, ?_⟩)
    simp only [clq, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨j₁, rfl⟩ | ⟨u₁, rfl⟩ <;> rcases hy with ⟨j₂, rfl⟩ | ⟨u₂, rfl⟩
    · exact Or.inl (by simp [hkCoreRel])
    · exact Or.inr (by simp [hkU, hkCoreRel])
    · exact Or.inl (by simp [hkU, hkCoreRel])
    · exact Or.inl (by simp [hkU, hkCoreRel])
  rcases hclq_bag 0 with ⟨t₀, ht₀⟩
  rcases hclq_bag 1 with ⟨t₁, ht₁⟩
  rcases hclq_bag 2 with ⟨t₂, ht₂⟩
  rcases exists_tree_median hval.1 t₀ t₁ t₂ with ⟨t, hm₀₁, hm₁₂, hm₀₂⟩
  have hu_in : ∀ i : Fin r, hkU i ∈ td.bag t := fun i => by
    obtain ⟨p, hp⟩ := hval.1.connected.exists_isPath t₀ t₁
    exact td.mem_bag_of_mem_path hval (ht₀ (by simp [clq, hkU])) (ht₁ (by simp [clq, hkU])) hp (hm₀₁ p hp)
  have htri : ∀ j : Fin k, 2 ≤ (td.bag t ∩ {hkA j, hkB j, hkC j}).card := fun j =>
    td.median_bag_triangle hval hm₀₁ hm₁₂ hm₀₂
      (by simp [hkA, hkB]) (by simp [hkA, hkC]) (by simp [hkB, hkC])
      (ht₀ (by simp [clq, hkA])) (ht₁ (by simp [clq, hkB])) (ht₂ (by simp [clq, hkC]))
      ⟨by simp [hkA, hkB], Or.inr ⟨j, Or.inl rfl, Or.inr (Or.inl rfl)⟩⟩
      ⟨by simp [hkB, hkC], Or.inr ⟨j, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩⟩
      ⟨by simp [hkA, hkC], Or.inr ⟨j, Or.inl rfl, Or.inr (Or.inr rfl)⟩⟩
  let Rset : Finset (HkVert k r) := Finset.univ.image hkU
  let Tset : Finset (HkVert k r) := Finset.univ.biUnion fun j : Fin k => td.bag t ∩ {hkA j, hkB j, hkC j}
  have hsub : Rset ∪ Tset ⊆ td.bag t := by
    intro v hv
    simp only [Rset, Tset, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_inter] at hv
    rcases hv with ⟨i, rfl⟩ | ⟨j, hvt, _⟩
    · exact hu_in i
    · exact hvt
  have hd_RT : Disjoint Rset Tset := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Rset, Tset, hkU, hkA, hkB, hkC, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, _, h | h | h⟩ <;> simp at h
  have hd_T : Set.PairwiseDisjoint (Set.univ : Set (Fin k))
      (fun j : Fin k => td.bag t ∩ {hkA j, hkB j, hkC j}) := by
    intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro v h1 h2
    simp only [hkA, hkB, hkC, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1.2 with rfl | rfl | rfl <;> rcases h2.2 with h | h | h <;> simp at h
    all_goals exact hne h
  have hRcard : Rset.card = r := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by unfold hkU at h; exact Sum.inr.inj h)]; simp
  have hTcard : 2 * k ≤ Tset.card := by
    rw [Finset.card_biUnion (fun i _ j _ hne => hd_T (Set.mem_univ i) (Set.mem_univ j) hne)]
    calc 2 * k = ∑ _j : Fin k, 2 := by simp [mul_comm]
      _ ≤ ∑ j : Fin k, (td.bag t ∩ {hkA j, hkB j, hkC j}).card := Finset.sum_le_sum fun j _ => htri j
  have htot := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd_RT, hRcard] at htot
  have hbag_le := hcard t; omega

/-- Explicit `(k + 3)`-bag path tree decomposition of `G_Δ(H_{k + 2}^{+r})` of width `2k + 3 + r`. -/
theorem hasTreewidthLe_hk_delta (k r : ℕ) :
    HasTreewidthLe (triangleOverlayGraph (hkInstance (k + 2) r) hkA hkB hkC) (2 * k + 3 + r) := by
  let last : Fin (k + 2) := ⟨k + 1, by omega⟩
  let allA : Finset (HkVert (k + 2) r) := Finset.univ.image hkA
  let allB : Finset (HkVert (k + 2) r) := Finset.univ.image hkB
  let allR : Finset (HkVert (k + 2) r) := Finset.univ.image hkU
  let bag : Fin (k + 3) → Finset (HkVert (k + 2) r) := fun idx =>
    if idx.val ≤ k then
      ((Finset.univ.filter fun i : Fin (k + 2) => idx.val ≤ i.val).image hkC) ∪
      ((Finset.univ.filter fun i : Fin (k + 2) => i.val ≤ idx.val).image hkA) ∪
      ((Finset.univ.filter fun i : Fin (k + 2) => i.val ≤ idx.val).image hkB) ∪ allR
    else if idx.val = k + 1 then
      {hkC last} ∪ ((Finset.univ.filter fun i : Fin (k + 2) => i.val ≤ k).image hkA) ∪ allB ∪ allR
    else
      {hkC last} ∪ allA ∪ {hkB last} ∪ allR
  have hmem_A : ∀ (idx : Fin (k + 3)) (i : Fin (k + 2)),
      hkA i ∈ bag idx ↔ (if i.val ≤ k then i.val ≤ idx.val else idx.val = k + 2) := by
    intro idx i; have hi := i.isLt; have hidx := idx.isLt
    dsimp only [bag]; split_ifs with h1 h2 h3 h4 h5
    · simp only [allR, hkA, hkB, hkC, hkU, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (1 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 0 by omega, false_and, and_false, exists_false, or_false, false_or]
      exact ⟨fun ⟨a, ha, he⟩ => by omega, fun h => ⟨i, h, rfl⟩⟩
    · simp only [allR, hkA, hkB, hkC, hkU, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (1 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 0 by omega, false_and, and_false, exists_false, or_false, false_or]
      exact ⟨fun ⟨a, ha, he⟩ => by omega, fun h => by omega⟩
    · simp only [allB, allR, hkA, hkB, hkC, hkU, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inl.injEq,
        Prod.mk.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (1 : ℕ) ≠ 0 by omega, false_and, and_false,
        exists_false, or_false, false_or]
      exact ⟨fun _ => by omega, fun _ => ⟨i, h4, rfl⟩⟩
    · simp only [allB, allR, hkA, hkB, hkC, hkU, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inl.injEq,
        Prod.mk.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (1 : ℕ) ≠ 0 by omega, false_and, and_false,
        exists_false, or_false, false_or]
      exact ⟨fun ⟨a, ha, he⟩ => by omega, fun h => by omega⟩
    · constructor
      · intro _; omega
      · intro _; simp only [allA, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        left; left; right; exact ⟨i, rfl⟩
    · constructor
      · intro _; omega
      · intro _; simp only [allA, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        left; left; right; exact ⟨i, rfl⟩
  have hmem_B : ∀ (idx : Fin (k + 3)) (i : Fin (k + 2)),
      hkB i ∈ bag idx ↔ (if i.val ≤ k then i.val ≤ idx.val ∧ idx.val ≤ k + 1 else k + 1 ≤ idx.val) := by
    intro idx i; have hi := i.isLt; have hidx := idx.isLt
    dsimp only [bag]; split_ifs with h1 h2 h3 h4 h5
    · simp only [allR, hkA, hkB, hkC, hkU, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (0 : ℕ) ≠ 1 by omega,
        show (2 : ℕ) ≠ 1 by omega, false_and, and_false, exists_false, or_false, false_or]
      exact ⟨fun ⟨a, ha, he⟩ => by omega, fun h => ⟨i, h.1, rfl⟩⟩
    · simp only [allR, hkA, hkB, hkC, hkU, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (0 : ℕ) ≠ 1 by omega,
        show (2 : ℕ) ≠ 1 by omega, false_and, and_false, exists_false, or_false, false_or]
      exact ⟨fun ⟨a, ha, he⟩ => by omega, fun h => by omega⟩
    · constructor
      · intro _; omega
      · intro _; simp only [allB, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        left; right; exact ⟨i, rfl⟩
    · constructor
      · intro _; omega
      · intro _; simp only [allB, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        left; right; exact ⟨i, rfl⟩
    · simp only [allA, allR, hkA, hkB, hkC, hkU, last, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq,
        reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (0 : ℕ) ≠ 1 by omega, false_and, exists_false, or_false]
      exact ⟨fun he => by omega, fun h => by omega⟩
    · constructor
      · intro _; omega
      · intro _
        have hil : i = last := Fin.ext (by dsimp only [last]; omega)
        subst hil; simp [Finset.mem_union]
  have hmem_C : ∀ (idx : Fin (k + 3)) (i : Fin (k + 2)),
      hkC i ∈ bag idx ↔ (if i.val ≤ k then idx.val ≤ i.val else True) := by
    intro idx i; have hi := i.isLt; have hidx := idx.isLt
    dsimp only [bag]; split_ifs with h1 h2 h3 h4 h5
    · simp only [allR, hkA, hkB, hkC, hkU, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (0 : ℕ) ≠ 2 by omega,
        show (1 : ℕ) ≠ 2 by omega, false_and, and_false, exists_false, or_false]
      exact ⟨fun ⟨a, ha, he⟩ => by omega, fun h => ⟨i, h, rfl⟩⟩
    · simp only [allR, hkA, hkB, hkC, hkU, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (0 : ℕ) ≠ 2 by omega,
        show (1 : ℕ) ≠ 2 by omega, false_and, and_false, exists_false, or_false]
      exact ⟨fun _ => trivial, fun _ => ⟨i, by omega, rfl⟩⟩
    · simp only [allB, allR, hkA, hkB, hkC, hkU, last, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inl.injEq,
        Prod.mk.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 2 by omega, false_and, and_false,
        exists_false, or_false]
      exact ⟨fun he => by omega, fun h => by omega⟩
    · have hil : i = last := Fin.ext (by dsimp only [last]; omega)
      subst hil; simp [Finset.mem_union]
    · simp only [allA, allR, hkA, hkB, hkC, hkU, last, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq,
        reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (0 : ℕ) ≠ 2 by omega, false_and, exists_false, or_false]
      exact ⟨fun he => by omega, fun h => by omega⟩
    · have hil : i = last := Fin.ext (by dsimp only [last]; omega)
      subst hil; simp [Finset.mem_union]
  have hmem_R : ∀ (idx : Fin (k + 3)) (u : Fin r), hkU u ∈ bag idx := fun idx u => by
    dsimp only [bag]; split_ifs <;>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
  have hcov_v : ∀ x : HkVert (k + 2) r, ∃ t : Fin (k + 3), x ∈ bag t := fun x => by
    rcases x with ⟨s, j⟩ | u
    · fin_cases s <;> dsimp only
      · exact ⟨⟨k + 2, by omega⟩, (hmem_A _ j).mpr (by dsimp only; split_ifs <;> omega)⟩
      · exact ⟨⟨k + 1, by omega⟩, (hmem_B _ j).mpr (by dsimp only; split_ifs <;> omega)⟩
      · exact ⟨⟨0, by omega⟩, (hmem_C _ j).mpr (by dsimp only; split_ifs; omega)⟩
    · exact ⟨⟨0, by omega⟩, hmem_R _ u⟩
  refine hasTreewidthLe_of_pathTD (by omega) bag hcov_v ?_ ?_ ?_
  · intro x y ⟨_, hkind⟩
    rcases hkind with hcore | ⟨j, hx, hy⟩
    · have hrel : ∀ a b : HkVert (k + 2) r, hkCoreRel (k + 2) r a b →
          ∃ t : Fin (k + 3), a ∈ bag t ∧ b ∈ bag t := by
        intro a b hab
        rcases a with ⟨s₁, j₁⟩ | u₁ <;> rcases b with ⟨s₂, j₂⟩ | u₂ <;> simp only [hkCoreRel] at hab
        · subst hab; fin_cases s₁ <;> dsimp only
          · exact ⟨⟨k + 2, by omega⟩, (hmem_A _ j₁).mpr (by dsimp only; split_ifs <;> omega),
              (hmem_A _ j₂).mpr (by dsimp only; split_ifs <;> omega)⟩
          · exact ⟨⟨k + 1, by omega⟩, (hmem_B _ j₁).mpr (by dsimp only; split_ifs <;> omega),
              (hmem_B _ j₂).mpr (by dsimp only; split_ifs <;> omega)⟩
          · exact ⟨⟨0, by omega⟩, (hmem_C _ j₁).mpr (by dsimp only; split_ifs; omega),
              (hmem_C _ j₂).mpr (by dsimp only; split_ifs; omega)⟩
        · rcases hcov_v (Sum.inl (s₂, j₂)) with ⟨t, ht⟩; exact ⟨t, hmem_R t u₁, ht⟩
        · exact ⟨⟨0, by omega⟩, hmem_R _ u₁, hmem_R _ u₂⟩
      rcases (hkCoreGraph_adj_iff x y).mp hcore with ⟨_, hr | hr⟩
      · exact hrel x y hr
      · rcases hrel y x hr with ⟨t, hy, hx⟩; exact ⟨t, hx, hy⟩
    · let t : Fin (k + 3) := if h : j.val ≤ k then ⟨j.val, by omega⟩ else ⟨k + 2, by omega⟩
      have ht_in : ∀ v, (v = hkA j ∨ v = hkB j ∨ v = hkC j) → v ∈ bag t := by
        rintro v (rfl | rfl | rfl)
        · rw [hmem_A]; dsimp only [t]; by_cases hj : j.val ≤ k <;> simp [hj]
        · rw [hmem_B]; dsimp only [t]; by_cases hj : j.val ≤ k <;> simp [hj]; omega
        · rw [hmem_C]; dsimp only [t]; by_cases hj : j.val ≤ k <;> simp [hj]
      exact ⟨t, ht_in x hx, ht_in y hy⟩
  · intro x i₁ i₂ i₃ h₁₂ h₂₃ hx₁ hx₃
    rcases x with ⟨s, j⟩ | u
    · fin_cases s <;> dsimp only at hx₁ hx₃ ⊢
      · change hkA j ∈ bag i₁ at hx₁; change hkA j ∈ bag i₃ at hx₃; change hkA j ∈ bag i₂
        rw [hmem_A] at hx₁ hx₃ ⊢; split_ifs at hx₁ hx₃ ⊢ <;> omega
      · change hkB j ∈ bag i₁ at hx₁; change hkB j ∈ bag i₃ at hx₃; change hkB j ∈ bag i₂
        rw [hmem_B] at hx₁ hx₃ ⊢; split_ifs at hx₁ hx₃ ⊢ <;> omega
      · change hkC j ∈ bag i₁ at hx₁; change hkC j ∈ bag i₃ at hx₃; change hkC j ∈ bag i₂
        rw [hmem_C] at hx₁ hx₃ ⊢; split_ifs at hx₁ hx₃ ⊢; omega
    · exact hmem_R _ u
  · intro idx
    have hA : allA.card ≤ k + 2 := Finset.card_image_le.trans (by simp)
    have hB : allB.card ≤ k + 2 := Finset.card_image_le.trans (by simp)
    have hR : allR.card ≤ r := Finset.card_image_le.trans (by simp)
    dsimp only [bag]; split_ifs with h1 h2
    · let j : Fin (k + 2) := ⟨idx.val, by omega⟩
      have c1 : ((Finset.univ.filter fun i : Fin (k + 2) => idx.val ≤ i.val).image
          (hkC (k := k + 2) (r := r))).card ≤ k + 2 - idx.val :=
        Finset.card_image_le.trans (card_filter_ge_fin j)
      have c2 : ((Finset.univ.filter fun i : Fin (k + 2) => i.val ≤ idx.val).image
          (hkA (k := k + 2) (r := r))).card ≤ idx.val + 1 :=
        Finset.card_image_le.trans (card_filter_le_fin j)
      have c3 : ((Finset.univ.filter fun i : Fin (k + 2) => i.val ≤ idx.val).image
          (hkB (k := k + 2) (r := r))).card ≤ idx.val + 1 :=
        Finset.card_image_le.trans (card_filter_le_fin j)
      have u1 := Finset.card_union_le
        (((Finset.univ.filter fun i : Fin (k + 2) => idx.val ≤ i.val).image (hkC (k := k + 2) (r := r))) ∪
         ((Finset.univ.filter fun i : Fin (k + 2) => i.val ≤ idx.val).image (hkA (k := k + 2) (r := r))) ∪
         ((Finset.univ.filter fun i : Fin (k + 2) => i.val ≤ idx.val).image (hkB (k := k + 2) (r := r)))) allR
      have u2 := Finset.card_union_le
        (((Finset.univ.filter fun i : Fin (k + 2) => idx.val ≤ i.val).image (hkC (k := k + 2) (r := r))) ∪
         ((Finset.univ.filter fun i : Fin (k + 2) => i.val ≤ idx.val).image (hkA (k := k + 2) (r := r))))
        ((Finset.univ.filter fun i : Fin (k + 2) => i.val ≤ idx.val).image (hkB (k := k + 2) (r := r)))
      have u3 := Finset.card_union_le
        ((Finset.univ.filter fun i : Fin (k + 2) => idx.val ≤ i.val).image (hkC (k := k + 2) (r := r)))
        ((Finset.univ.filter fun i : Fin (k + 2) => i.val ≤ idx.val).image (hkA (k := k + 2) (r := r)))
      omega
    · have c1 : ({hkC last} : Finset (HkVert (k + 2) r)).card = 1 := Finset.card_singleton _
      have c2 : ((Finset.univ.filter fun i : Fin (k + 2) => i.val ≤ k).image
          (hkA (k := k + 2) (r := r))).card ≤ k + 1 :=
        Finset.card_image_le.trans (card_filter_le_fin (⟨k, by omega⟩ : Fin (k + 2)))
      have u1 := Finset.card_union_le
        (({hkC last} ∪ ((Finset.univ.filter fun i : Fin (k + 2) => i.val ≤ k).image (hkA (k := k + 2) (r := r)))) ∪ allB) allR
      have u2 := Finset.card_union_le
        ({hkC last} ∪ ((Finset.univ.filter fun i : Fin (k + 2) => i.val ≤ k).image (hkA (k := k + 2) (r := r)))) allB
      have u3 := Finset.card_union_le {hkC last}
        ((Finset.univ.filter fun i : Fin (k + 2) => i.val ≤ k).image (hkA (k := k + 2) (r := r)))
      omega
    · have c1 : ({hkC last} : Finset (HkVert (k + 2) r)).card = 1 := Finset.card_singleton _
      have c2 : ({hkB last} : Finset (HkVert (k + 2) r)).card = 1 := Finset.card_singleton _
      have u1 := Finset.card_union_le (({hkC last} ∪ allA) ∪ {hkB last}) allR
      have u2 := Finset.card_union_le ({hkC last} ∪ allA) {hkB last}
      have u3 := Finset.card_union_le {hkC last} allA
      omega

/-- Lifted upper bound for `H_{k + 2}^{+r}`: attach `k + 2` private leaf bags (`oneAuxTree`) to the
`G_Δ` path tree decomposition via `hasTreewidthLe_attach_private_leaves`. -/
theorem hasTreewidthLe_lifted_hk (k r : ℕ) :
    ∃ L : PartialSumLifting (hkInstance (k + 2) r),
      L.Valid ∧ HasTreewidthLe (liftedGraph (hkInstance (k + 2) r) L) (2 * k + 3 + r) := by
  classical
  let I := hkInstance (k + 2) r
  let L : PartialSumLifting I := ⟨fun j => oneAuxTree I j⟩
  refine ⟨L, fun j => oneAuxTree_valid I j rfl, ?_⟩
  rcases hasTreewidthLe_hk_delta k r with ⟨m, hm, td, hval, hcard⟩
  let e : HkVert (k + 2) r ⊕ AuxVar L ≃ HkVert (k + 2) r ⊕ Fin (k + 2) :=
    Equiv.sumCongr (Equiv.refl _) (oneAuxEquiv I)
  let G_ext : SimpleGraph (HkVert (k + 2) r ⊕ Fin (k + 2)) := (liftedGraph I L).comap e.symm
  let iso : G_ext ≃g liftedGraph I L :=
    { toEquiv := e.symm
      map_rel_iff' := Iff.rfl }
  refine hasTreewidthLe_of_iso iso ?_
  let leafNbrs : Fin (k + 2) → Finset (HkVert (k + 2) r) := fun j => {hkA j, hkB j, hkC j}
  have hbag_j : ∀ j : Fin (k + 2), ∃ t : Fin m, leafNbrs j ⊆ td.bag t := fun j =>
    td.exists_bag_of_clique hval fun u hu v hv huv => by
      simp only [leafNbrs, Finset.mem_insert, Finset.mem_singleton] at hu hv
      exact ⟨huv, Or.inr ⟨j, hu, hv⟩⟩
  let attach : Fin (k + 2) → Fin m := fun j => Classical.choose (hbag_j j)
  have hvar_in_cl : ∀ (j : Fin (k + 2)) (node : Fin (L.tree j).numNodes) (v : HkVert (k + 2) r),
      inNodeClique I L j node (Sum.inl v) → v = hkA j ∨ v = hkB j ∨ v = hkC j := by
    rintro j node v ⟨i, _, hv⟩
    exact (varInConstraint_hk_iff j v).mp ⟨((I.terms j).get i), List.get_mem _ _, hv⟩
  refine hasTreewidthLe_attach_private_leaves hm td.tree hval.1 td.bag hval.2.1 ?_ hval.2.2.2 hcard
    attach leafNbrs (fun j => Classical.choose_spec (hbag_j j)) ?_ ?_ ?_
  · intro u v huv
    have hlift : (liftedGraph I L).Adj (Sum.inl u) (Sum.inl v) := iso.map_rel_iff.mpr huv
    rcases hlift with ⟨hne, hcore | ⟨j, node, hu, hv⟩⟩
    · exact hval.2.2.1 u v ⟨fun h => hne (congrArg Sum.inl h), Or.inl hcore⟩
    · exact hval.2.2.1 u v ⟨fun h => hne (congrArg Sum.inl h),
        Or.inr ⟨j, hvar_in_cl j node u hu, hvar_in_cl j node v hv⟩⟩
  · intro j v hjv
    have hlift : (liftedGraph I L).Adj (Sum.inr ((oneAuxEquiv I).symm j)) (Sum.inl v) :=
      iso.map_rel_iff.mpr hjv
    rcases hlift with ⟨_, hcore | ⟨j', node, hj', hv⟩⟩
    · exact False.elim hcore
    · rcases hj' with ⟨rfl, _⟩
      simpa [leafNbrs] using hvar_in_cl j node v hv
  · intro j₁ j₂ hjj
    have hlift : (liftedGraph I L).Adj (Sum.inr ((oneAuxEquiv I).symm j₁))
        (Sum.inr ((oneAuxEquiv I).symm j₂)) := iso.map_rel_iff.mpr hjj
    rcases hlift with ⟨hne, hcore | ⟨j', _, hj₁, hj₂⟩⟩
    · exact False.elim hcore
    · rcases hj₁ with ⟨rfl, _⟩; rcases hj₂ with ⟨rfl, _⟩; exact hne rfl
  · intro j
    have h1 := Finset.card_insert_le (hkA j) ({hkB j, hkC j} : Finset (HkVert (k + 2) r))
    have h2 := Finset.card_insert_le (hkB j) ({hkC j} : Finset (HkVert (k + 2) r))
    have h3 : ({hkC j} : Finset (HkVert (k + 2) r)).card = 1 := Finset.card_singleton _
    dsimp only [leafNbrs]; omega

theorem optimalLiftedWidthEq_hk (k r : ℕ) :
    OptimalLiftedWidthEq (hkInstance (k + 2) r) (2 * k + 3 + r) := by
  refine ⟨hasTreewidthLe_lifted_hk k r, fun w' hw' L hL htw => ?_⟩
  have htriple : ∀ j : Fin (k + 2),
      hkA (r := r) j ≠ hkB j ∧ hkA (r := r) j ≠ hkC j ∧ hkB (r := r) j ≠ hkC j ∧
      varInConstraint (hkInstance (k + 2) r) j (hkA j) ∧
      varInConstraint (hkInstance (k + 2) r) j (hkB j) ∧
      varInConstraint (hkInstance (k + 2) r) j (hkC j) := fun j =>
    ⟨by simp [hkA, hkB], by simp [hkA, hkC], by simp [hkB, hkC],
     (varInConstraint_hk_iff j _).mpr (Or.inl rfl),
     (varInConstraint_hk_iff j _).mpr (Or.inr (Or.inl rfl)),
     (varInConstraint_hk_iff j _).mpr (Or.inr (Or.inr rfl))⟩
  exact not_hasTreewidthLe_hk_delta (k + 2) r w' (by omega)
    (hasTreewidthLe_triangleOverlay_of_liftedGraph (hkInstance (k + 2) r) hkA hkB hkC htriple L hL htw)

/-- Full proof of **Main Theorem 1** (`1a`–`1d`), closing `MainTheorem1Spec`. -/
theorem mainTheorem1_proof : MainTheorem1Spec := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V K I a b c _ htriple L hL
    exact ⟨isMinor_triangleOverlay_liftedGraph I a b c htriple L hL,
      fun w htw => hasTreewidthLe_triangleOverlay_of_liftedGraph I a b c htriple L hL htw⟩
  · intro k r hk
    exact ⟨gkrInstance_valid k r true, treewidthEq_hubGraph_gkr k r hk,
      optimalLiftedWidthEq_gkr k r hk⟩
  · intro k hk
    exact ⟨gkrInstance_valid k 0 false, treewidthEq_hubGraph_gkr_indep k hk,
      hasTreewidthLe_gkr_indep_delta k hk⟩
  · intro k
    refine ⟨hkInstance_valid (k + 2) 0,
      by simpa using treewidthEq_hubGraph_hk (k + 2) 0 (by omega),
      by simpa using optimalLiftedWidthEq_hk k 0,
      hkInstance_valid (k + 2) 1,
      by simpa using treewidthEq_hubGraph_hk (k + 2) 1 (by omega),
      by simpa using optimalLiftedWidthEq_hk k 1⟩

end

end LiftedTreewidth
