module

public import LiftedTreewidth.StarCarry
/-!
# Module 12: Inductive `EEGLDecomposition` Barrier, `CarryTrace` & `MainTheorem3Spec` (`LiftedTreewidth/Carry.lean`)

Proves:
- **Main Theorem 3b(ii) (inductive `EEGLDecomposition` `H_{k+2}^{+1}`-minor barrier):**
  for all `max (k + 4) (2 * k + 3) ≤ m`, every valid `EEGLDecomposition` of
  `hubGraph (starInstance m (k + 2))` with `MaxBoundaryLe (2 * k + 3)` and full root cover
  forces an `H_{k+2}^{+1}` triangle-overlay minor in `eeglFilledGraph`, hence treewidth `≥ 2 * k + 4`.
- **Main Theorem 3c (`CarryTrace` operational resolution of `Open Problem 2`):**
  (i) explicit 1-child leaf-to-leaf `CarryTrace` closing the star gap to `elimWidth = k + 2`;
  (ii) constructive `CarryTrace` realizability for causally compatible `(I, L, π')` (`IsCausalCarryOrder`).
- Assembles **`mainTheorem3_proof : MainTheorem3Spec`**.
-/

namespace LiftedTreewidth

@[expose] public section

open Finset SimpleGraph

/-! ### 1. Inductive `EEGLDecomposition` `H_{k+2}^{+1}`-Minor Barrier (`Main Theorem 3b(ii)`) -/

/-- Minimal hub-intersecting piece lemma on `starInstance m (k + 2)`: any valid `EEGLDecomposition`
covering all vertices with `MaxBoundaryLe (2 * k + 3)` and `max (k + 4) (2 * k + 3) ≤ m` has three
pairwise-disjoint singleton leaf pieces whose boundaries each equal `starHubSet m (k + 2)`. -/
theorem eegl_star_three_disjoint_leaf_pieces (k m : ℕ) (hm : max (k + 4) (2 * k + 3) ≤ m)
    (d : EEGLDecomposition (hubGraph (starInstance m (k + 2))))
    (hd : d.Valid) (hcov : ∀ u, u ∈ d.verts d.root) (hbd : d.MaxBoundaryLe (2 * k + 3)) :
    ∃ c₀ c₁ c₂ : Fin d.numPieces,
      Disjoint (d.verts c₀) (d.verts c₁) ∧
      Disjoint (d.verts c₁) (d.verts c₂) ∧
      Disjoint (d.verts c₀) (d.verts c₂) ∧
      (∀ p ∈ ({c₀, c₁, c₂} : Finset (Fin d.numPieces)),
        Sum.inl starCenter ∈ d.boundary p ∧
        ∀ h : Fin (k + 2), Sum.inr h ∈ d.boundary p) := by
  classical
  let K := k + 2
  have hm1 : k + 4 ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : 2 * k + 3 ≤ m := le_trans (le_max_right _ _) hm
  let S_hub : Finset (StarVert m ⊕ Fin K) := starHubSet m K
  let HubPieces : Finset (Fin d.numPieces) :=
    Finset.univ.filter (fun i => (d.verts i ∩ S_hub).Nonempty)
  have hroot_hub : d.root ∈ HubPieces := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sum.inl starCenter, Finset.mem_inter.mpr ?_⟩
    exact ⟨hcov _, (mem_starHubSet_iff _).mpr (Or.inl rfl)⟩
  rcases Finset.exists_min_image HubPieces (fun i => (d.verts i).card) ⟨d.root, hroot_hub⟩ with
    ⟨iStar, hiStar_mem, hiStar_min⟩
  have hiStar_inter : (d.verts iStar ∩ S_hub).Nonempty := (Finset.mem_filter.mp hiStar_mem).2
  let cs : Finset (Fin d.numPieces) :=
    Finset.univ.filter (fun c => c ≠ d.root ∧ d.parent c = iStar)
  obtain ⟨hv_not_c, hcs_disj, hverts_eq, _⟩ := hd.2.2 iStar
  -- Every child `c ∈ cs` has strictly fewer vertices than `iStar`, hence is disjoint from `S_hub`.
  have hchild_disj : ∀ c ∈ cs, Disjoint (d.verts c) S_hub := by
    intro c hc
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hnonempty : (d.verts c ∩ S_hub).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hc_hub : c ∈ HubPieces := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonempty⟩
    have hsub : d.verts c ⊆ d.verts iStar := by
      intro x hx
      rw [hverts_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩)
    have hssub : d.verts c ⊂ d.verts iStar :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
        have hv : d.vertex iStar ∈ d.verts iStar := hverts_eq ▸ Finset.mem_insert_self _ _
        rw [← heq] at hv
        exact hv_not_c c hc hv⟩
    have hlt := Finset.card_lt_card hssub
    have hle := hiStar_min c hc_hub
    omega
  -- Every child `c ∈ cs` is a singleton leaf `{Sum.inl (starLeaf j)}` with `d.boundary c = S_hub`.
  have hchild_leaf : ∀ c ∈ cs, ∃ j : Fin m,
      d.verts c = {Sum.inl (starLeaf j)} ∧
      Sum.inl starCenter ∈ d.boundary c ∧
      ∀ h : Fin K, Sum.inr h ∈ d.boundary c := by
    intro c hc
    have hdisj_c := hchild_disj c hc
    obtain ⟨_, _, hvc_eq, hconn_c⟩ := hd.2.2 c
    have hv_mem : d.vertex c ∈ d.verts c := hvc_eq ▸ Finset.mem_insert_self _ _
    have hall_leaf : ∀ x ∈ d.verts c, ∃ j : Fin m, x = Sum.inl (starLeaf j) := by
      intro x hx
      cases x with
      | inr h =>
        exfalso
        exact Finset.disjoint_left.mp hdisj_c hx ((mem_starHubSet_iff _).mpr (Or.inr ⟨h, rfl⟩))
      | inl v =>
        cases v with
        | inl u =>
          cases u; exfalso
          exact Finset.disjoint_left.mp hdisj_c hx ((mem_starHubSet_iff _).mpr (Or.inl rfl))
        | inr j => exact ⟨j, rfl⟩
    rcases hall_leaf (d.vertex c) hv_mem with ⟨jc, hjc⟩
    have hsing : d.verts c = {Sum.inl (starLeaf jc)} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hne
        rcases hconn_c.preconnected ⟨d.vertex c, hv_mem⟩ ⟨x, hx⟩ with ⟨w⟩
        cases w with
        | nil => exact hne hjc
        | @cons _ z _ hadj _ =>
          rcases hall_leaf z.1 z.2 with ⟨jz, hjz⟩
          change (hubGraph (starInstance m K)).Adj (d.vertex c) z.1 at hadj
          rw [hjc, hjz] at hadj
          exact starCoreGraph_not_adj_leaf_leaf (k := K) jc jz hadj
      · rintro rfl; exact hjc ▸ hv_mem
    refine ⟨jc, hsing, ?_, fun h => ?_⟩
    · simp only [EEGLDecomposition.boundary, Finset.mem_filter, Finset.mem_univ, true_and,
        hsing, Finset.mem_singleton]
      exact ⟨by simp [starCenter, starLeaf], Sum.inl (starLeaf jc), rfl,
        (starCoreGraph_adj_center_leaf (k := K) jc).symm⟩
    · simp only [EEGLDecomposition.boundary, Finset.mem_filter, Finset.mem_univ, true_and,
        hsing, Finset.mem_singleton]
      exact ⟨by simp, Sum.inl (starLeaf jc), rfl, varInConstraint_star h (starLeaf jc)⟩
  -- `d.vertex iStar ∈ S_hub` (since `iStar` intersects `S_hub` while all children are disjoint from `S_hub`).
  have hv_hub : d.vertex iStar ∈ S_hub := by
    rcases hiStar_inter with ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hxi, hxs⟩
    rw [hverts_eq] at hxi
    rcases Finset.mem_insert.mp hxi with rfl | hxbi
    · exact hxs
    · rcases Finset.mem_biUnion.mp hxbi with ⟨c, hc, hxc⟩
      exact False.elim (Finset.disjoint_left.mp (hchild_disj c hc) hxc hxs)
  -- Leaves inside `d.verts iStar` inject into `cs`, so `L_in.card ≤ cs.card`.
  let L_in : Finset (Fin m) := Finset.univ.filter (fun j => Sum.inl (starLeaf j) ∈ d.verts iStar)
  have hLin_le : L_in.card ≤ cs.card := by
    have hex : ∀ j ∈ L_in, ∃ c ∈ cs, d.verts c = {Sum.inl (starLeaf j)} := by
      intro j hj
      have hjv : Sum.inl (starLeaf j) ∈ d.verts iStar := (Finset.mem_filter.mp hj).2
      rw [hverts_eq] at hjv
      rcases Finset.mem_insert.mp hjv with heq | hbi
      · exfalso; exact starLeaf_notMem_starHubSet j (heq ▸ hv_hub)
      · rcases Finset.mem_biUnion.mp hbi with ⟨c, hc, hjc⟩
        rcases hchild_leaf c hc with ⟨jc, hsing, _⟩
        rw [hsing, Finset.mem_singleton] at hjc
        exact ⟨c, hc, by rw [hsing, hjc]⟩
    -- Map `c ∈ cs` to its leaf `jc` to show `L_in ⊆ cs.image ...`!
    let leafOf : Fin d.numPieces → Fin m := fun c =>
      if hc : c ∈ cs then (hchild_leaf c hc).choose else ⟨0, by omega⟩
    have hsub_img : L_in ⊆ cs.image leafOf := by
      intro j hj
      rcases hex j hj with ⟨c, hc, hsing⟩
      refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
      have hspec := (hchild_leaf c hc).choose_spec.1
      have hEq : ({Sum.inl (starLeaf (leafOf c))} : Finset (StarVert m ⊕ Fin K)) =
          {Sum.inl (starLeaf j)} := by
        simp only [leafOf, hc, ↓reduceDIte]
        exact hspec.symm.trans hsing
      have hmem : Sum.inl (starLeaf (leafOf c)) ∈ ({Sum.inl (starLeaf j)} : Finset (StarVert m ⊕ Fin K)) :=
        hEq ▸ Finset.mem_singleton_self _
      rw [Finset.mem_singleton] at hmem
      exact Sum.inr.inj (Sum.inl.inj hmem)
    exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
  -- Every leaf NOT in `L_in` lies in `d.boundary iStar` (adjacent to `d.vertex iStar ∈ S_hub`).
  let L_out : Finset (StarVert m ⊕ Fin K) :=
    (Finset.univ.filter (fun j : Fin m => Sum.inl (starLeaf j) ∉ d.verts iStar)).image
      (fun j => Sum.inl (starLeaf j))
  have hLout_card : L_out.card + L_in.card = m := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => Sum.inl (starLeaf j) ∉ d.verts iStar)) L_in := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      exact (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
    have hunion : Finset.univ.filter (fun j : Fin m => Sum.inl (starLeaf j) ∉ d.verts iStar) ∪ L_in =
        Finset.univ := by
      ext j; simp only [L_in, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em' _
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hLout_sub : L_out ⊆ d.boundary iStar := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
    have hnot : Sum.inl (starLeaf j) ∉ d.verts iStar := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, d.vertex iStar,
      hverts_eq ▸ Finset.mem_insert_self _ _, ?_⟩
    rcases (mem_starHubSet_iff _).mp hv_hub with hc | ⟨h₀, hh₀⟩
    · rw [hc]; exact starCoreGraph_adj_center_leaf (k := K) j
    · rw [hh₀]; exact varInConstraint_star h₀ (starLeaf j)
  -- Show `3 ≤ cs.card` in both cases of `d.vertex iStar ∈ S_hub`.
  have hcs_ge3 : 3 ≤ cs.card := by
    have hbd_i := hbd iStar
    rcases (mem_starHubSet_iff _).mp hv_hub with hc_eq | ⟨h₀, hh₀⟩
    · -- `d.vertex iStar = Sum.inl starCenter`: all `K` hubs lie in `d.boundary iStar`!
      let H_set : Finset (StarVert m ⊕ Fin K) := Finset.univ.image Sum.inr
      have hH_sub : H_set ⊆ d.boundary iStar := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨h, _, rfl⟩
        have hnot : Sum.inr h ∉ d.verts iStar := by
          rw [hverts_eq, hc_eq]
          simp only [Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion]
          rintro ⟨c, hc, hxc⟩
          exact Finset.disjoint_left.mp (hchild_disj c hc) hxc ((mem_starHubSet_iff _).mpr (Or.inr ⟨h, rfl⟩))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, Sum.inl starCenter,
          hc_eq ▸ (hverts_eq ▸ Finset.mem_insert_self _ _), varInConstraint_star h starCenter⟩
      have hdisj_LH : Disjoint L_out H_set := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h2⟩; cases h2
      have hle : (L_out ∪ H_set).card ≤ (d.boundary iStar).card :=
        Finset.card_le_card (Finset.union_subset hLout_sub hH_sub)
      rw [Finset.card_union_of_disjoint hdisj_LH] at hle
      have hHcard : H_set.card = K := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      omega
    · -- `d.vertex iStar = Sum.inr h₀`: first rule out `cs = ∅`, then pick `c₁ ∈ cs` to see all `K` hub-set neighbors!
      have hc_not : Sum.inl starCenter ∉ d.verts iStar := by
        rw [hverts_eq, hh₀]
        simp only [Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion]
        rintro ⟨c, hc, hxc⟩
        exact Finset.disjoint_left.mp (hchild_disj c hc) hxc ((mem_starHubSet_iff _).mpr (Or.inl rfl))
      have hc_bd : Sum.inl starCenter ∈ d.boundary iStar :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_not, Sum.inr h₀,
          hh₀ ▸ (hverts_eq ▸ Finset.mem_insert_self _ _), varInConstraint_star h₀ starCenter⟩
      by_cases hcs0 : cs.card = 0
      · have hLin0 : L_in.card = 0 := by omega
        have hsub' : insert (Sum.inl starCenter) L_out ⊆ d.boundary iStar :=
          Finset.insert_subset hc_bd hLout_sub
        have hle := Finset.card_le_card hsub'
        rw [Finset.card_insert_of_notMem (by simp [L_out, starCenter, starLeaf])] at hle
        omega
      · rcases Finset.card_pos.mp (by omega : 0 < cs.card) with ⟨c₁, hc₁⟩
        rcases hchild_leaf c₁ hc₁ with ⟨j₁, hj₁_sing, _⟩
        have hj₁_mem : Sum.inl (starLeaf j₁) ∈ d.verts iStar := by
          rw [hverts_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨c₁, hc₁, hj₁_sing ▸ Finset.mem_singleton_self _⟩)
        let H_set : Finset (StarVert m ⊕ Fin K) :=
          insert (Sum.inl starCenter) ((Finset.univ.erase h₀).image Sum.inr)
        have hH_sub : H_set ⊆ d.boundary iStar := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hc_bd
          · rcases Finset.mem_image.mp hu' with ⟨h, hh, rfl⟩
            have hh_ne : h ≠ h₀ := (Finset.mem_erase.mp hh).1
            have hnot : Sum.inr h ∉ d.verts iStar := by
              rw [hverts_eq, hh₀]
              simp only [Finset.mem_insert, Sum.inr.injEq, hh_ne, false_or, Finset.mem_biUnion]
              rintro ⟨c, hc, hxc⟩
              exact Finset.disjoint_left.mp (hchild_disj c hc) hxc ((mem_starHubSet_iff _).mpr (Or.inr ⟨h, rfl⟩))
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, Sum.inl (starLeaf j₁),
              hj₁_mem, varInConstraint_star h (starLeaf j₁)⟩
        have hdisj_LH : Disjoint L_out H_set := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
          rcases Finset.mem_insert.mp hx2 with h1 | h2
          · simp [starCenter, starLeaf] at h1
          · rcases Finset.mem_image.mp h2 with ⟨_, _, h3⟩; cases h3
        have hle : (L_out ∪ H_set).card ≤ (d.boundary iStar).card :=
          Finset.card_le_card (Finset.union_subset hLout_sub hH_sub)
        rw [Finset.card_union_of_disjoint hdisj_LH] at hle
        have hHcard : H_set.card = K := by
          rw [Finset.card_insert_of_notMem (by simp),
              Finset.card_image_of_injective _ Sum.inr_injective,
              Finset.card_erase_of_mem (Finset.mem_univ h₀), Finset.card_univ, Fintype.card_fin]
          omega
        omega
  -- Pick 3 distinct children `c₀, c₁, c₂ ∈ cs`.
  rcases Finset.card_pos.mp (by omega : 0 < cs.card) with ⟨c₀, hc₀⟩
  have hcs1_pos : 0 < (cs.erase c₀).card := by rw [Finset.card_erase_of_mem hc₀]; omega
  rcases Finset.card_pos.mp hcs1_pos with ⟨c₁, hc₁'⟩
  have hc₁_ne : c₁ ≠ c₀ := (Finset.mem_erase.mp hc₁').1
  have hc₁ : c₁ ∈ cs := (Finset.mem_erase.mp hc₁').2
  have hcs2_pos : 0 < ((cs.erase c₀).erase c₁).card := by
    rw [Finset.card_erase_of_mem hc₁', Finset.card_erase_of_mem hc₀]; omega
  rcases Finset.card_pos.mp hcs2_pos with ⟨c₂, hc₂'⟩
  have hc₂_ne1 : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂').1
  have hc₂_ne0 : c₂ ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc₂').2).1
  have hc₂ : c₂ ∈ cs := (Finset.mem_erase.mp (Finset.mem_erase.mp hc₂').2).2
  refine ⟨c₀, c₁, c₂, hcs_disj c₀ hc₀ c₁ hc₁ hc₁_ne.symm,
    hcs_disj c₁ hc₁ c₂ hc₂ hc₂_ne1.symm, hcs_disj c₀ hc₀ c₂ hc₂ hc₂_ne0.symm, fun p hp => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · rw [hp]; exact ⟨(hchild_leaf c₀ hc₀).choose_spec.2.1, (hchild_leaf c₀ hc₀).choose_spec.2.2⟩
  · rw [hp]; exact ⟨(hchild_leaf c₁ hc₁).choose_spec.2.1, (hchild_leaf c₁ hc₁).choose_spec.2.2⟩
  · rw [hp]; exact ⟨(hchild_leaf c₂ hc₂).choose_spec.2.1, (hchild_leaf c₂ hc₂).choose_spec.2.2⟩

/-- Walk from any node `u` up `d ≤ nodeDepth u` parent steps inside `(L.tree h).treeGraph`,
with every vertex on the walk an ancestor of `u`. -/
theorem summationTree_upWalk_exists {V K : Type*} {I : CouplingInstance V K} {h : K}
    (T : SummationTree I h) (hT : T.Valid) (u : Fin T.numNodes) :
    ∀ d : ℕ, d ≤ nodeDepth T hT u →
      ∃ w : T.treeGraph.Walk u (T.parent^[d] u),
        ∀ z ∈ w.support, IsTreeAncestor T u z := by
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨Walk.nil, fun z hz => by
      rcases List.mem_singleton.mp hz with rfl
      exact ⟨0, rfl⟩⟩
  | succ d ih =>
    intro hd
    obtain ⟨w, hw⟩ := ih (Nat.le_of_succ_le hd)
    let x := T.parent^[d] u
    have hx_ne : x ≠ T.root := by
      intro hrt
      have hle : nodeDepth T hT u ≤ d := Nat.find_le hrt
      omega
    have hpar_ne : T.parent x ≠ x := parent_ne_self_of_reaches hT.2.2.1 hx_ne
    have hadj : T.treeGraph.Adj x (T.parent x) := ⟨hpar_ne.symm, Or.inl ⟨hx_ne, rfl⟩⟩
    have heq : T.parent^[d + 1] u = T.parent x := by
      rw [Function.iterate_succ_apply']
    refine ⟨(w.append (Walk.cons hadj Walk.nil)).copy rfl heq.symm, fun z hz => ?_⟩
    rw [Walk.support_copy, Walk.support_append] at hz
    rcases List.mem_append.mp hz with h1 | h2
    · exact hw z h1
    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
      exact ⟨d + 1, by rw [Function.iterate_succ_apply', h2]⟩

/-- Every vertex on the unique path between `x` and `y` in a valid `SummationTree` is an ancestor
of `x` or of `y`. -/
theorem summationTree_mem_path_ancestor {V K : Type*} {I : CouplingInstance V K} {h : K}
    (T : SummationTree I h) (hT : T.Valid) {x y z : Fin T.numNodes}
    {p : T.treeGraph.Walk x y} (hp : p.IsPath) (hz : z ∈ p.support) :
    IsTreeAncestor T x z ∨ IsTreeAncestor T y z := by
  obtain ⟨wx, hwx⟩ := summationTree_upWalk_exists T hT x (nodeDepth T hT x) le_rfl
  obtain ⟨wy, hwy⟩ := summationTree_upWalk_exists T hT y (nodeDepth T hT y) le_rfl
  have hx_rt : T.parent^[nodeDepth T hT x] x = T.root := Nat.find_spec (hT.2.2.1 x)
  have hy_rt : T.parent^[nodeDepth T hT y] y = T.root := Nat.find_spec (hT.2.2.1 y)
  let wx' : T.treeGraph.Walk x T.root := wx.copy rfl hx_rt
  let wy' : T.treeGraph.Walk y T.root := wy.copy rfl hy_rt
  let q : T.treeGraph.Walk x y := wx'.append wy'.reverse
  have hzq : z ∈ q.support := mem_support_of_isPath_mem_walk (T.isTree hT) hp q hz
  rw [Walk.support_append] at hzq
  rcases List.mem_append.mp hzq with h1 | h2
  · left; exact hwx z (by simpa [wx', Walk.support_copy] using h1)
  · right
    have h2' := List.mem_of_mem_tail h2
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at h2'
    exact hwy z h2'

/-- Three pairwise-incomparable non-root nodes `t₀, t₁, t₂` in any valid `SummationTree` yield
three pairwise-disjoint connected sets of aux vertices of constraint `h` in `liftedGraph I L`,
containing `t₀, t₁, t₂` respectively and pairwise adjacent in `liftedGraph I L`. -/
theorem summationTree_three_incomparable_branches {V K : Type*} {I : CouplingInstance V K}
    {L : PartialSumLifting I} (hL : L.Valid) (h : K)
    (t₀ t₁ t₂ : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root})
    (h01 : ¬ IsTreeAncestor (L.tree h) t₀.1 t₁.1 ∧ ¬ IsTreeAncestor (L.tree h) t₁.1 t₀.1)
    (h12 : ¬ IsTreeAncestor (L.tree h) t₁.1 t₂.1 ∧ ¬ IsTreeAncestor (L.tree h) t₂.1 t₁.1)
    (h02 : ¬ IsTreeAncestor (L.tree h) t₀.1 t₂.1 ∧ ¬ IsTreeAncestor (L.tree h) t₂.1 t₀.1) :
    ∃ B₀ B₁ B₂ : Set (V ⊕ AuxVar L),
      (∀ x ∈ B₀, ∃ c, x = Sum.inr ⟨h, c⟩) ∧
      (∀ x ∈ B₁, ∃ c, x = Sum.inr ⟨h, c⟩) ∧
      (∀ x ∈ B₂, ∃ c, x = Sum.inr ⟨h, c⟩) ∧
      Sum.inr ⟨h, t₀⟩ ∈ B₀ ∧ Sum.inr ⟨h, t₁⟩ ∈ B₁ ∧ Sum.inr ⟨h, t₂⟩ ∈ B₂ ∧
      Disjoint B₀ B₁ ∧ Disjoint B₁ B₂ ∧ Disjoint B₀ B₂ ∧
      ((liftedGraph I L).induce B₀).Connected ∧
      ((liftedGraph I L).induce B₁).Connected ∧
      ((liftedGraph I L).induce B₂).Connected ∧
      (∃ x ∈ B₀, ∃ y ∈ B₁, (liftedGraph I L).Adj x y) ∧
      (∃ x ∈ B₁, ∃ y ∈ B₂, (liftedGraph I L).Adj x y) ∧
      (∃ x ∈ B₀, ∃ y ∈ B₂, (liftedGraph I L).Adj x y) := by
  classical
  have hT := (L.tree h).isTree (hL h)
  let med := (exists_tree_median hT t₀.1 t₁.1 t₂.1).choose
  have hmed := (exists_tree_median hT t₀.1 t₁.1 t₂.1).choose_spec
  let p₀ : (L.tree h).treeGraph.Path t₀.1 med :=
    ⟨(hT.connected.exists_isPath t₀.1 med).choose, (hT.connected.exists_isPath t₀.1 med).choose_spec⟩
  let p₁ : (L.tree h).treeGraph.Path t₁.1 med :=
    ⟨(hT.connected.exists_isPath t₁.1 med).choose, (hT.connected.exists_isPath t₁.1 med).choose_spec⟩
  let p₂ : (L.tree h).treeGraph.Path t₂.1 med :=
    ⟨(hT.connected.exists_isPath t₂.1 med).choose, (hT.connected.exists_isPath t₂.1 med).choose_spec⟩
  let B₀ : Set (V ⊕ AuxVar L) :=
    {x | x = Sum.inr ⟨h, t₀⟩ ∨ ∃ c, x = Sum.inr ⟨h, c⟩ ∧ s(c.1, (L.tree h).parent c.1) ∈ p₀.1.edges}
  let B₁ : Set (V ⊕ AuxVar L) :=
    {x | x = Sum.inr ⟨h, t₁⟩ ∨ ∃ c, x = Sum.inr ⟨h, c⟩ ∧ s(c.1, (L.tree h).parent c.1) ∈ p₁.1.edges}
  let B₂ : Set (V ⊕ AuxVar L) :=
    {x | x = Sum.inr ⟨h, t₂⟩ ∨ ∃ c, x = Sum.inr ⟨h, c⟩ ∧ s(c.1, (L.tree h).parent c.1) ∈ p₂.1.edges}
  have hne01 : t₀ ≠ t₁ := fun he => h01.1 ⟨0, by simp [he]⟩
  have hne12 : t₁ ≠ t₂ := fun he => h12.1 ⟨0, by simp [he]⟩
  have hne02 : t₀ ≠ t₂ := fun he => h02.1 ⟨0, by simp [he]⟩
  -- Key helper: `s(a.1, parent a.1) ∉ p_b.edges` whenever `a` is incomparable with `b` and `c`
  -- and `med` lies on the path between `b` and `c`.
  have hnot_edge : ∀ (a b c : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root})
      (pb : (L.tree h).treeGraph.Path b.1 med),
      (∀ q : (L.tree h).treeGraph.Walk b.1 c.1, q.IsPath → med ∈ q.support) →
      ¬ IsTreeAncestor (L.tree h) b.1 a.1 → ¬ IsTreeAncestor (L.tree h) c.1 a.1 →
      s(a.1, (L.tree h).parent a.1) ∉ pb.1.edges := by
    intro a b c pb hm hba hca hedge
    have ha_supp : a.1 ∈ pb.1.support := Walk.fst_mem_support_of_mem_edges pb.1 hedge
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath b.1 c.1
    have hmq : med ∈ q.support := hm q hq
    have hpb_eq : pb.1 = q.takeUntil med hmq :=
      (hT.existsUnique_path b.1 med).unique pb.2 (hq.takeUntil hmq)
    have ha_q : a.1 ∈ q.support := Walk.support_takeUntil_subset_support q hmq (hpb_eq ▸ ha_supp)
    rcases summationTree_mem_path_ancestor (L.tree h) (hL h) hq ha_q with h1 | h2
    · exact hba h1
    · exact hca h2
  have hdisj_pair : ∀ (a b : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root})
      (pa : (L.tree h).treeGraph.Path a.1 med) (pb : (L.tree h).treeGraph.Path b.1 med),
      a ≠ b →
      (∀ e, e ∈ pa.1.edges → e ∉ pb.1.edges) →
      s(a.1, (L.tree h).parent a.1) ∉ pb.1.edges →
      s(b.1, (L.tree h).parent b.1) ∉ pa.1.edges →
      Disjoint
        ({x : V ⊕ AuxVar L | x = Sum.inr ⟨h, a⟩ ∨ ∃ c, x = Sum.inr ⟨h, c⟩ ∧ s(c.1, (L.tree h).parent c.1) ∈ pa.1.edges})
        ({x : V ⊕ AuxVar L | x = Sum.inr ⟨h, b⟩ ∨ ∃ c, x = Sum.inr ⟨h, c⟩ ∧ s(c.1, (L.tree h).parent c.1) ∈ pb.1.edges}) := by
    intro a b pa pb hab hedg hna hnb
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx1 with rfl | ⟨c₁, rfl, hc₁⟩
    · rcases hx2 with hEq | ⟨c₂, hEq, hc₂⟩
      · exact hab (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hEq)).2)
      · have hca : c₂ = a := (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hEq)).2).symm
        exact hna (hca ▸ hc₂)
    · rcases hx2 with hEq | ⟨c₂, hEq, hc₂⟩
      · have hcb : c₁ = b := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hEq)).2
        exact hnb (hcb ▸ hc₁)
      · have hc12 : c₁ = c₂ := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hEq)).2
        exact hedg _ hc₁ (hc12 ▸ hc₂)
  have he01 := tree_median_paths_edges_disjoint hT hmed.1 p₀.2 p₁.2
  have he12 := tree_median_paths_edges_disjoint hT hmed.2.1 p₁.2 p₂.2
  have he02 := tree_median_paths_edges_disjoint hT hmed.2.2 p₀.2 p₂.2
  have hmed_sym : ∀ {x y : Fin (L.tree h).numNodes},
      (∀ q : (L.tree h).treeGraph.Walk x y, q.IsPath → med ∈ q.support) →
      (∀ q : (L.tree h).treeGraph.Walk y x, q.IsPath → med ∈ q.support) := by
    intro x y hxy q hq
    have := hxy q.reverse hq.reverse
    simpa [Walk.support_reverse] using this
  have hD01 : Disjoint B₀ B₁ := hdisj_pair t₀ t₁ p₀ p₁ hne01 he01
    (hnot_edge t₀ t₁ t₂ p₁ hmed.2.1 h01.2 h02.2)
    (hnot_edge t₁ t₀ t₂ p₀ hmed.2.2 h01.1 h12.2)
  have hD12 : Disjoint B₁ B₂ := hdisj_pair t₁ t₂ p₁ p₂ hne12 he12
    (hnot_edge t₁ t₂ t₀ p₂ (hmed_sym hmed.2.2) h12.2 h01.1)
    (hnot_edge t₂ t₁ t₀ p₁ (hmed_sym hmed.1) h12.1 h02.1)
  have hD02 : Disjoint B₀ B₂ := hdisj_pair t₀ t₂ p₀ p₂ hne02 he02
    (hnot_edge t₀ t₂ t₁ p₂ (hmed_sym hmed.2.1) h02.2 h01.2)
    (hnot_edge t₂ t₀ t₁ p₀ hmed.1 h02.1 h12.1)
  have hwalk_B : ∀ (a : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root})
      (pa : (L.tree h).treeGraph.Path a.1 med),
      let B : Set (V ⊕ AuxVar L) :=
        {x | x = Sum.inr ⟨h, a⟩ ∨ ∃ c, x = Sum.inr ⟨h, c⟩ ∧ s(c.1, (L.tree h).parent c.1) ∈ pa.1.edges}
      ((liftedGraph I L).induce B).Connected ∧ ∃ y ∈ B, inNodeClique I L h med y := by
    intro a pa B
    have hw := walk_edgeAux_connected hL h pa.1 (S := B) (x₀ := Sum.inr ⟨h, a⟩)
      (fun c hc => Or.inr ⟨c, rfl, hc⟩) (Or.inl rfl) ⟨rfl, Or.inl rfl⟩
    refine ⟨?_, hw.2⟩
    have : Nonempty B := ⟨⟨Sum.inr ⟨h, a⟩, Or.inl rfl⟩⟩
    refine Connected.mk fun x y => ?_
    have hto : ∀ z : B, ((liftedGraph I L).induce B).Reachable z ⟨Sum.inr ⟨h, a⟩, Or.inl rfl⟩ := by
      rintro ⟨v, rfl | ⟨c, rfl, hc⟩⟩
      · exact Reachable.refl _
      · exact hw.1 c hc
    exact (hto x).trans (hto y).symm
  obtain ⟨hC0, y₀, hy₀, hcl₀⟩ := hwalk_B t₀ p₀
  obtain ⟨hC1, y₁, hy₁, hcl₁⟩ := hwalk_B t₁ p₁
  obtain ⟨hC2, y₂, hy₂, hcl₂⟩ := hwalk_B t₂ p₂
  refine ⟨B₀, B₁, B₂,
    fun x hx => hx.elim (fun e => ⟨t₀, e⟩) (fun ⟨c, e, _⟩ => ⟨c, e⟩),
    fun x hx => hx.elim (fun e => ⟨t₁, e⟩) (fun ⟨c, e, _⟩ => ⟨c, e⟩),
    fun x hx => hx.elim (fun e => ⟨t₂, e⟩) (fun ⟨c, e, _⟩ => ⟨c, e⟩),
    Or.inl rfl, Or.inl rfl, Or.inl rfl, hD01, hD12, hD02, hC0, hC1, hC2,
    ⟨y₀, hy₀, y₁, hy₁, liftedGraph_adj_of_inNodeClique
      (fun he => Set.disjoint_left.mp hD01 hy₀ (he ▸ hy₁)) hcl₀ hcl₁⟩,
    ⟨y₁, hy₁, y₂, hy₂, liftedGraph_adj_of_inNodeClique
      (fun he => Set.disjoint_left.mp hD12 hy₁ (he ▸ hy₂)) hcl₁ hcl₂⟩,
    ⟨y₀, hy₀, y₂, hy₂, liftedGraph_adj_of_inNodeClique
      (fun he => Set.disjoint_left.mp hD02 hy₀ (he ▸ hy₂)) hcl₀ hcl₂⟩⟩

/-- **Main Theorem 3b(ii):** Every valid `EEGLDecomposition` of `hubGraph (starInstance m (k + 2))`
with `max (k + 4) (2 * k + 3) ≤ m`, full root cover, and `MaxBoundaryLe (2 * k + 3)` forces an
`H_{k+2}^{+1}` triangle-overlay minor in `eeglFilledGraph`, hence `¬ HasTreewidthLe _ (2 * k + 3)`. -/
theorem mainTheorem3b_eegl (k m : ℕ) (hm : max (k + 4) (2 * k + 3) ≤ m)
    (d : EEGLDecomposition (hubGraph (starInstance m (k + 2))))
    (L : PartialSumLifting (starInstance m (k + 2)))
    (rep : Fin d.numPieces → (h : Fin (k + 2)) →
      Option {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root})
    (hL : L.Valid) (hd : d.Valid) (hcov : ∀ u, u ∈ d.verts d.root)
    (hbd : d.MaxBoundaryLe (2 * k + 3))
    (hadh : AdheresToEEGL (starInstance m (k + 2)) L d rep) :
    IsMinor (triangleOverlayGraph (hkInstance (k + 2) 1) hkA hkB hkC)
      (eeglFilledGraph (starInstance m (k + 2)) L d rep) ∧
    ¬ HasTreewidthLe (eeglFilledGraph (starInstance m (k + 2)) L d rep) (2 * k + 3) := by
  classical
  let K := k + 2
  have hminor : IsMinor (triangleOverlayGraph (hkInstance K 1) hkA hkB hkC)
      (eeglFilledGraph (starInstance m K) L d rep) := by
    obtain ⟨c₀, c₁, c₂, hD01, hD12, hD02, hbd_c⟩ :=
      eegl_star_three_disjoint_leaf_pieces k m hm d hd hcov hbd
    have hc₀_bd := hbd_c c₀ (by simp)
    have hc₁_bd := hbd_c c₁ (by simp)
    have hc₂_bd := hbd_c c₂ (by simp)
    -- Extract representatives `t₀ h, t₁ h, t₂ h` for each `h : Fin K`.
    have hrep_ex : ∀ (p : Fin d.numPieces), (∀ h : Fin K, Sum.inr h ∈ d.boundary p) →
        ∀ h : Fin K, ∃ t, rep p h = some t := fun p hp h =>
      Option.isSome_iff_exists.mp (hadh.1 p h (hp h))
    let t₀ : ∀ h : Fin K, {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root} :=
      fun h => (hrep_ex c₀ hc₀_bd.2 h).choose
    let t₁ : ∀ h : Fin K, {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root} :=
      fun h => (hrep_ex c₁ hc₁_bd.2 h).choose
    let t₂ : ∀ h : Fin K, {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root} :=
      fun h => (hrep_ex c₂ hc₂_bd.2 h).choose
    have ht₀_eq : ∀ h, rep c₀ h = some (t₀ h) := fun h => (hrep_ex c₀ hc₀_bd.2 h).choose_spec
    have ht₁_eq : ∀ h, rep c₁ h = some (t₁ h) := fun h => (hrep_ex c₁ hc₁_bd.2 h).choose_spec
    have ht₂_eq : ∀ h, rep c₂ h = some (t₂ h) := fun h => (hrep_ex c₂ hc₂_bd.2 h).choose_spec
    have hbr_ex : ∀ h : Fin K,
        ∃ B₀ B₁ B₂ : Set (StarVert m ⊕ AuxVar L),
          (∀ x ∈ B₀, ∃ c, x = Sum.inr ⟨h, c⟩) ∧
          (∀ x ∈ B₁, ∃ c, x = Sum.inr ⟨h, c⟩) ∧
          (∀ x ∈ B₂, ∃ c, x = Sum.inr ⟨h, c⟩) ∧
          Sum.inr ⟨h, t₀ h⟩ ∈ B₀ ∧ Sum.inr ⟨h, t₁ h⟩ ∈ B₁ ∧ Sum.inr ⟨h, t₂ h⟩ ∈ B₂ ∧
          Disjoint B₀ B₁ ∧ Disjoint B₁ B₂ ∧ Disjoint B₀ B₂ ∧
          ((liftedGraph (starInstance m K) L).induce B₀).Connected ∧
          ((liftedGraph (starInstance m K) L).induce B₁).Connected ∧
          ((liftedGraph (starInstance m K) L).induce B₂).Connected ∧
          (∃ x ∈ B₀, ∃ y ∈ B₁, (liftedGraph (starInstance m K) L).Adj x y) ∧
          (∃ x ∈ B₁, ∃ y ∈ B₂, (liftedGraph (starInstance m K) L).Adj x y) ∧
          (∃ x ∈ B₀, ∃ y ∈ B₂, (liftedGraph (starInstance m K) L).Adj x y) := fun h =>
      summationTree_three_incomparable_branches hL h (t₀ h) (t₁ h) (t₂ h)
        (hadh.2 c₀ c₁ hD01 h (t₀ h) (t₁ h) (ht₀_eq h) (ht₁_eq h))
        (hadh.2 c₁ c₂ hD12 h (t₁ h) (t₂ h) (ht₁_eq h) (ht₂_eq h))
        (hadh.2 c₀ c₂ hD02 h (t₀ h) (t₂ h) (ht₀_eq h) (ht₂_eq h))
    let B : Fin 3 → Fin K → Set (StarVert m ⊕ AuxVar L) := fun s h =>
      match s.val with
      | 0 => (hbr_ex h).choose
      | 1 => (hbr_ex h).choose_spec.choose
      | _ => (hbr_ex h).choose_spec.choose_spec.choose
    have hB_spec : ∀ h : Fin K,
        (∀ s : Fin 3, ∀ x ∈ B s h, ∃ c, x = Sum.inr ⟨h, c⟩) ∧
        Sum.inr ⟨h, t₀ h⟩ ∈ B 0 h ∧ Sum.inr ⟨h, t₁ h⟩ ∈ B 1 h ∧ Sum.inr ⟨h, t₂ h⟩ ∈ B 2 h ∧
        Disjoint (B 0 h) (B 1 h) ∧ Disjoint (B 1 h) (B 2 h) ∧ Disjoint (B 0 h) (B 2 h) ∧
        ((liftedGraph (starInstance m K) L).induce (B 0 h)).Connected ∧
        ((liftedGraph (starInstance m K) L).induce (B 1 h)).Connected ∧
        ((liftedGraph (starInstance m K) L).induce (B 2 h)).Connected ∧
        (∃ x ∈ B 0 h, ∃ y ∈ B 1 h, (liftedGraph (starInstance m K) L).Adj x y) ∧
        (∃ x ∈ B 1 h, ∃ y ∈ B 2 h, (liftedGraph (starInstance m K) L).Adj x y) ∧
        (∃ x ∈ B 0 h, ∃ y ∈ B 2 h, (liftedGraph (starInstance m K) L).Adj x y) := by
      intro h
      have hs := (hbr_ex h).choose_spec.choose_spec.choose_spec
      refine ⟨fun s x hx => ?_, hs.2.2.2⟩
      fin_cases s
      · exact hs.1 x hx
      · exact hs.2.1 x hx
      · exact hs.2.2.1 x hx
    let Gf := eeglFilledGraph (starInstance m K) L d rep
    have hlift_le : ∀ x y, (liftedGraph (starInstance m K) L).Adj x y → Gf.Adj x y :=
      fun _ _ h => ⟨h.ne, Or.inl h⟩
    let branch : HkVert K 1 → Set (StarVert m ⊕ AuxVar L)
      | Sum.inl (s, h) => B s h
      | Sum.inr _ => {Sum.inl starCenter}
    refine ⟨⟨branch⟩, ?_, ?_, ?_, ?_⟩
    · intro u
      cases u with
      | inr _ => exact ⟨Sum.inl starCenter, rfl⟩
      | inl sh =>
        rcases sh with ⟨s, h⟩
        fin_cases s
        · exact ⟨_, (hB_spec h).2.1⟩
        · exact ⟨_, (hB_spec h).2.2.1⟩
        · exact ⟨_, (hB_spec h).2.2.2.1⟩
    · intro u₁ u₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      cases u₁ with
      | inr i₁ =>
        cases u₂ with
        | inr i₂ => exact hne (congrArg Sum.inr (Subsingleton.elim i₁ i₂))
        | inl sh₂ =>
          rcases (hB_spec sh₂.2).1 sh₂.1 x hx₂ with ⟨_, h2⟩
          rw [Set.mem_singleton_iff] at hx₁; rw [hx₁] at h2; cases h2
      | inl sh₁ =>
        cases u₂ with
        | inr _ =>
          rcases (hB_spec sh₁.2).1 sh₁.1 x hx₁ with ⟨_, h1⟩
          rw [Set.mem_singleton_iff] at hx₂; rw [hx₂] at h1; cases h1
        | inl sh₂ =>
          rcases sh₁ with ⟨s₁, h₁⟩; rcases sh₂ with ⟨s₂, h₂⟩
          by_cases hh : h₁ = h₂
          · subst hh
            have hsne : s₁ ≠ s₂ := fun he => hne (by rw [he])
            fin_cases s₁ <;> fin_cases s₂
            · exact hsne rfl
            · exact Set.disjoint_left.mp (hB_spec h₁).2.2.2.2.1 hx₁ hx₂
            · exact Set.disjoint_left.mp (hB_spec h₁).2.2.2.2.2.2.1 hx₁ hx₂
            · exact Set.disjoint_left.mp (hB_spec h₁).2.2.2.2.1 hx₂ hx₁
            · exact hsne rfl
            · exact Set.disjoint_left.mp (hB_spec h₁).2.2.2.2.2.1 hx₁ hx₂
            · exact Set.disjoint_left.mp (hB_spec h₁).2.2.2.2.2.2.1 hx₂ hx₁
            · exact Set.disjoint_left.mp (hB_spec h₁).2.2.2.2.2.1 hx₂ hx₁
            · exact hsne rfl
          · rcases (hB_spec h₁).1 s₁ x hx₁ with ⟨_, h1⟩
            rcases (hB_spec h₂).1 s₂ x hx₂ with ⟨_, h2⟩
            exact hh (congrArg Sigma.fst (Sum.inr.inj (h1.symm.trans h2)))
    · intro u
      cases u with
      | inr _ =>
        have : Nonempty ({Sum.inl starCenter} : Set (StarVert m ⊕ AuxVar L)) := ⟨⟨_, rfl⟩⟩
        exact Connected.mk fun a b => by
          have : a = b := Subtype.ext (a.2.trans b.2.symm); rw [this]
      | inl sh =>
        rcases sh with ⟨s, h⟩
        have hC_lift : ((liftedGraph (starInstance m K) L).induce (B s h)).Connected := by
          fin_cases s
          · exact (hB_spec h).2.2.2.2.2.2.2.1
          · exact (hB_spec h).2.2.2.2.2.2.2.2.1
          · exact (hB_spec h).2.2.2.2.2.2.2.2.2.1
        have : Nonempty (B s h) := hC_lift.nonempty
        refine Connected.mk fun a b => ?_
        rcases hC_lift.preconnected a b with ⟨w⟩
        let f : ((liftedGraph (starInstance m K) L).induce (B s h)) →g (Gf.induce (B s h)) :=
          ⟨id, fun hadj => hlift_le _ _ hadj⟩
        exact ⟨w.map f⟩
    · intro u₁ u₂ hadj
      have hne : u₁ ≠ u₂ := hadj.1
      have hfilled_pair : ∀ (s : Fin 3) (h₁ h₂ : Fin K), h₁ ≠ h₂ →
          ∃ x ∈ B s h₁, ∃ y ∈ B s h₂, Gf.Adj x y := by
        intro s h₁ h₂ hhne
        fin_cases s
        · exact ⟨Sum.inr ⟨h₁, t₀ h₁⟩, (hB_spec h₁).2.1, Sum.inr ⟨h₂, t₀ h₂⟩, (hB_spec h₂).2.1,
            ⟨fun he => hhne (congrArg Sigma.fst (Sum.inr.inj he)),
             Or.inr ⟨c₀, ⟨hc₀_bd.2 h₁, ht₀_eq h₁⟩, ⟨hc₀_bd.2 h₂, ht₀_eq h₂⟩⟩⟩⟩
        · exact ⟨Sum.inr ⟨h₁, t₁ h₁⟩, (hB_spec h₁).2.2.1, Sum.inr ⟨h₂, t₁ h₂⟩, (hB_spec h₂).2.2.1,
            ⟨fun he => hhne (congrArg Sigma.fst (Sum.inr.inj he)),
             Or.inr ⟨c₁, ⟨hc₁_bd.2 h₁, ht₁_eq h₁⟩, ⟨hc₁_bd.2 h₂, ht₁_eq h₂⟩⟩⟩⟩
        · exact ⟨Sum.inr ⟨h₁, t₂ h₁⟩, (hB_spec h₁).2.2.2.1, Sum.inr ⟨h₂, t₂ h₂⟩, (hB_spec h₂).2.2.2.1,
            ⟨fun he => hhne (congrArg Sigma.fst (Sum.inr.inj he)),
             Or.inr ⟨c₂, ⟨hc₂_bd.2 h₁, ht₂_eq h₁⟩, ⟨hc₂_bd.2 h₂, ht₂_eq h₂⟩⟩⟩⟩
      have hfilled_apex : ∀ (s : Fin 3) (h : Fin K),
          ∃ x ∈ B s h, Gf.Adj x (Sum.inl starCenter) := by
        intro s h
        fin_cases s
        · exact ⟨Sum.inr ⟨h, t₀ h⟩, (hB_spec h).2.1,
            ⟨by simp, Or.inr ⟨c₀, ⟨hc₀_bd.2 h, ht₀_eq h⟩, hc₀_bd.1⟩⟩⟩
        · exact ⟨Sum.inr ⟨h, t₁ h⟩, (hB_spec h).2.2.1,
            ⟨by simp, Or.inr ⟨c₁, ⟨hc₁_bd.2 h, ht₁_eq h⟩, hc₁_bd.1⟩⟩⟩
        · exact ⟨Sum.inr ⟨h, t₂ h⟩, (hB_spec h).2.2.2.1,
            ⟨by simp, Or.inr ⟨c₂, ⟨hc₂_bd.2 h, ht₂_eq h⟩, hc₂_bd.1⟩⟩⟩
      cases u₁ with
      | inr i₁ =>
        cases u₂ with
        | inr i₂ => exact absurd (congrArg Sum.inr (Subsingleton.elim i₁ i₂)) hne
        | inl sh₂ =>
          rcases hfilled_apex sh₂.1 sh₂.2 with ⟨x, hx, hgf⟩
          exact ⟨Sum.inl starCenter, rfl, x, hx, hgf.symm⟩
      | inl sh₁ =>
        cases u₂ with
        | inr _ =>
          rcases hfilled_apex sh₁.1 sh₁.2 with ⟨x, hx, hgf⟩
          exact ⟨x, hx, Sum.inl starCenter, rfl, hgf⟩
        | inl sh₂ =>
          rcases sh₁ with ⟨s₁, h₁⟩; rcases sh₂ with ⟨s₂, h₂⟩
          rcases hadj.2 with hcore | ⟨h, hu1, hu2⟩
          · have hrel : hkCoreRel K 1 (Sum.inl (s₁, h₁)) (Sum.inl (s₂, h₂)) ∨
                hkCoreRel K 1 (Sum.inl (s₂, h₂)) (Sum.inl (s₁, h₁)) :=
              (SimpleGraph.fromRel_adj _ _ _).mp hcore |>.2
            have hs_eq : s₁ = s₂ := by
              rcases hrel with h1 | h2
              · exact h1
              · exact h2.symm
            subst hs_eq
            have hhne : h₁ ≠ h₂ := fun he => hne (by rw [he])
            exact hfilled_pair s₁ h₁ h₂ hhne
          · -- Triangle edge for constraint `h`: both `u₁, u₂` lie in `{hkA h, hkB h, hkC h}`, so `h₁ = h = h₂` and `s₁ ≠ s₂`!
            have hh1 : h₁ = h := by
              rcases hu1 with e | e | e <;>
                simp only [hkA, hkB, hkC, Sum.inl.injEq, Prod.mk.injEq] at e <;> exact e.2
            have hh2 : h₂ = h := by
              rcases hu2 with e | e | e <;>
                simp only [hkA, hkB, hkC, Sum.inl.injEq, Prod.mk.injEq] at e <;> exact e.2
            subst hh1; subst hh2
            have hsne : s₁ ≠ s₂ := fun he => hne (by rw [he])
            fin_cases s₁ <;> fin_cases s₂
            · exact absurd rfl hsne
            · rcases (hB_spec h₂).2.2.2.2.2.2.2.2.2.2.1 with ⟨x, hx, y, hy, hxy⟩
              exact ⟨x, hx, y, hy, hlift_le _ _ hxy⟩
            · rcases (hB_spec h₂).2.2.2.2.2.2.2.2.2.2.2.2 with ⟨x, hx, y, hy, hxy⟩
              exact ⟨x, hx, y, hy, hlift_le _ _ hxy⟩
            · rcases (hB_spec h₂).2.2.2.2.2.2.2.2.2.2.1 with ⟨x, hx, y, hy, hxy⟩
              exact ⟨y, hy, x, hx, (hlift_le _ _ hxy).symm⟩
            · exact absurd rfl hsne
            · rcases (hB_spec h₂).2.2.2.2.2.2.2.2.2.2.2.1 with ⟨x, hx, y, hy, hxy⟩
              exact ⟨x, hx, y, hy, hlift_le _ _ hxy⟩
            · rcases (hB_spec h₂).2.2.2.2.2.2.2.2.2.2.2.2 with ⟨x, hx, y, hy, hxy⟩
              exact ⟨y, hy, x, hx, (hlift_le _ _ hxy).symm⟩
            · rcases (hB_spec h₂).2.2.2.2.2.2.2.2.2.2.2.1 with ⟨x, hx, y, hy, hxy⟩
              exact ⟨y, hy, x, hx, (hlift_le _ _ hxy).symm⟩
            · exact absurd rfl hsne
  refine ⟨hminor, fun htw => ?_⟩
  exact not_hasTreewidthLe_hk_delta (k + 2) 1 (2 * k + 3) (by omega)
    (hasTreewidthLe_of_isMinor hminor htw)

/-! ### 2. Operational `CarryTrace` Closure & Universal Realizability (`Main Theorem 3c`) -/

/-- Prefix precedence lemma: if `a ∈ l₁` and `b ∉ l₁`, then in any decomposition
`l₁ ++ l₂ = pref ++ b :: suf`, necessarily `a ∈ pref`. -/
theorem mem_pref_of_append_eq {α : Type*} {l₁ l₂ pref suf : List α} {a b : α}
    (ha : a ∈ l₁) (hb : b ∉ l₁) (heq : l₁ ++ l₂ = pref ++ b :: suf) : a ∈ pref := by
  induction l₁ generalizing pref with
  | nil => cases ha
  | cons x xs ih =>
    cases pref with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ List.mem_cons_self) hb
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases List.mem_cons.mp ha with rfl | hax
      · exact heq.1 ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hax (fun h => hb (List.mem_cons_of_mem _ h)) heq.2)

/-- Split a nodup list at any member `x`, placing `x` strictly after the prefix. -/
theorem list_split_at_mem {α : Type*} {l : List α} {x : α} (hx : x ∈ l) (hnd : l.Nodup) :
    ∃ pre post : List α, l = pre ++ x :: post ∧ x ∉ pre := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.nodup_cons.mp hnd with ⟨hyn, hnd_ys⟩
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact ⟨[], ys, rfl, List.not_mem_nil⟩
    · obtain ⟨pre, post, heq, hnot⟩ := ih hxs hnd_ys
      exact ⟨y :: pre, post, by rw [heq]; rfl,
        fun h => (List.mem_cons.mp h).elim (fun hxy => hyn (hxy ▸ hxs)) hnot⟩

/-- Split `(List.range (N + 1)).reverse` at any `d ≤ N`: the prefix consists exactly of `{d + 1, ..., N}`. -/
theorem range_reverse_split {N d : ℕ} (hd : d ≤ N) :
    ∃ pre post : List ℕ, (List.range (N + 1)).reverse = pre ++ d :: post ∧
      (∀ x ∈ pre, d < x) ∧ (∀ x, d < x → x ≤ N → x ∈ pre) := by
  induction N with
  | zero =>
    have hd0 : d = 0 := by omega
    subst hd0
    exact ⟨[], [], rfl, fun _ h => (by cases h), fun _ h1 h2 => (by omega)⟩
  | succ N ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    by_cases hdeq : d = N + 1
    · subst hdeq
      exact ⟨[], (List.range (N + 1)).reverse, rfl, fun _ h => (by cases h), fun _ h1 h2 => (by omega)⟩
    · obtain ⟨pre, post, heq, hgt, hmem⟩ := ih (by omega)
      refine ⟨(N + 1) :: pre, post, by rw [heq]; rfl, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hgt x hx'
      · intro x h1 h2
        by_cases hx : x = N + 1
        · exact hx ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem x h1 (by omega))

theorem carryRun_append {V K : Type*} {I : CouplingInstance V K} {L : PartialSumLifting I}
    {st₁ st₂ st₃ : CarryState I L} {l₁ l₂ : List (CarryAction I L)}
    (h1 : CarryRun I L st₁ l₁ st₂) (h2 : CarryRun I L st₂ l₂ st₃) :
    CarryRun I L st₁ (l₁ ++ l₂) st₃ := by
  induction l₁ generalizing st₁ with
  | nil => exact h1 ▸ h2
  | cons act rest ih =>
    rcases h1 with ⟨st', hstep, hrest⟩
    exact ⟨st', hstep, ih hrest⟩

theorem carryRun_created_mem_actions {V K : Type*} {I : CouplingInstance V K} {L : PartialSumLifting I}
    {st stF : CarryState I L} {actions : List (CarryAction I L)}
    (hrun : CarryRun I L st actions stF) (h : K) (t : Fin (L.tree h).numNodes)
    (hnot : ⟨h, t⟩ ∉ st.created) (hmem : ⟨h, t⟩ ∈ stF.created) :
    ∃ (tIdxs : List (Fin (I.terms h).length)) (cs : List _) (loc : V ⊕ K),
      CarryAction.createNode h t tIdxs cs loc ∈ actions ∧
      tIdxs.Nodup ∧ (∀ i, i ∈ tIdxs ↔ (L.tree h).assign i = t) ∧
      cs.Nodup ∧ (∀ c, c ∈ cs ↔ (L.tree h).parent c.1 = t) := by
  induction actions generalizing st with
  | nil => exact absurd (hrun ▸ hmem) hnot
  | cons act rest ih =>
    rcases hrun with ⟨st₁, hstep, hrest⟩
    cases act with
    | createNode h' t' tIdxs cs loc =>
      rcases hstep with ⟨_, hndT, hTiff, hndC, hCiff, _, _, _, _, hcr, _⟩
      by_cases hnew : (⟨h, t⟩ : Σ k : K, Fin (L.tree k).numNodes) = ⟨h', t'⟩
      · cases hnew
        exact ⟨tIdxs, cs, loc, List.mem_cons_self, hndT, hTiff, hndC, hCiff⟩
      · have hnot₁ : ⟨h, t⟩ ∉ st₁.created := by
          rw [hcr, Set.mem_insert_iff]; rintro (heq | hm); exact hnew heq; exact hnot hm
        obtain ⟨tI, cL, lc, hm, h1, h2, h3, h4⟩ := ih hrest hnot₁
        exact ⟨tI, cL, lc, List.mem_cons_of_mem _ hm, h1, h2, h3, h4⟩
    | carry _ _ _ =>
      have hnot₁ : ⟨h, t⟩ ∉ st₁.created := hstep.2.2.2.1.symm ▸ hnot
      obtain ⟨tI, cL, lc, hm, h1, h2, h3, h4⟩ := ih hrest hnot₁
      exact ⟨tI, cL, lc, List.mem_cons_of_mem _ hm, h1, h2, h3, h4⟩
    | emitAux _ =>
      have hnot₁ : ⟨h, t⟩ ∉ st₁.created := hstep.2.2.2.1.symm ▸ hnot
      obtain ⟨tI, cL, lc, hm, h1, h2, h3, h4⟩ := ih hrest hnot₁
      exact ⟨tI, cL, lc, List.mem_cons_of_mem _ hm, h1, h2, h3, h4⟩
    | emitVar _ =>
      have hnot₁ : ⟨h, t⟩ ∉ st₁.created := hstep.2.2.2.2.1.symm ▸ hnot
      obtain ⟨tI, cL, lc, hm, h1, h2, h3, h4⟩ := ih hrest hnot₁
      exact ⟨tI, cL, lc, List.mem_cons_of_mem _ hm, h1, h2, h3, h4⟩

theorem carryRun_createNode_spec {V K : Type*} {I : CouplingInstance V K} {L : PartialSumLifting I}
    {st stF : CarryState I L} {actions : List (CarryAction I L)}
    (hrun : CarryRun I L st actions stF)
    {h : K} {t : Fin (L.tree h).numNodes} {tIdxs : List (Fin (I.terms h).length)}
    {cs : List _} {loc : V ⊕ K}
    (hmem : CarryAction.createNode h t tIdxs cs loc ∈ actions) :
    (∀ i, i ∈ tIdxs ↔ (L.tree h).assign i = t) ∧
    (∀ c, c ∈ cs ↔ (L.tree h).parent c.1 = t) := by
  induction actions generalizing st with
  | nil => cases hmem
  | cons act rest ih =>
    rcases hrun with ⟨st₁, hstep, hrest⟩
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact ⟨hstep.2.2.1, hstep.2.2.2.2.1⟩
    · exact ih hrest htail

/-- Every valid stateful `CarryTrace` generates `liftedGraph I L` identically from its actions alone. -/
theorem carryTraceGraph_eq_liftedGraph_of_valid {V K : Type*} [Fintype V] [Fintype K]
    (I : CouplingInstance V K) (L : PartialSumLifting I)
    (π' : EliminationOrdering (V ⊕ AuxVar L)) (actions : List (CarryAction I L))
    (hvalid : ValidCarryTrace I L π' actions) :
    carryTraceGraph I L actions = liftedGraph I L := by
  rcases hvalid with ⟨stF, hrun, hcrF, _⟩
  ext x y
  simp only [carryTraceGraph, liftedGraph]
  constructor
  · rintro ⟨hne, hcore | ⟨h, t, tIdxs, cs, loc, hmem, hx, hy⟩⟩
    · exact ⟨hne, Or.inl hcore⟩
    · obtain ⟨hTiff, hCiff⟩ := carryRun_createNode_spec hrun hmem
      refine ⟨hne, Or.inr ⟨h, t, ?_, ?_⟩⟩
      · cases x with
        | inl v => rcases hx with ⟨i, hi, hv⟩; exact ⟨i, (hTiff i).mp hi, hv⟩
        | inr a =>
          rcases a with ⟨h', ⟨t', ht'⟩⟩
          rcases hx with ⟨rfl, h1 | h2⟩
          · exact ⟨rfl, Or.inl h1⟩
          · exact ⟨rfl, Or.inr ((hCiff ⟨t', ht'⟩).mp h2)⟩
      · cases y with
        | inl v => rcases hy with ⟨i, hi, hv⟩; exact ⟨i, (hTiff i).mp hi, hv⟩
        | inr a =>
          rcases a with ⟨h', ⟨t', ht'⟩⟩
          rcases hy with ⟨rfl, h1 | h2⟩
          · exact ⟨rfl, Or.inl h1⟩
          · exact ⟨rfl, Or.inr ((hCiff ⟨t', ht'⟩).mp h2)⟩
  · rintro ⟨hne, hcore | ⟨h, t, hx, hy⟩⟩
    · exact ⟨hne, Or.inl hcore⟩
    · obtain ⟨tIdxs, cs, loc, hmem, _, hTiff, _, hCiff⟩ :=
        carryRun_created_mem_actions hrun h t (Set.notMem_empty _) (hcrF h t)
      refine ⟨hne, Or.inr ⟨h, t, tIdxs, cs, loc, hmem, ?_, ?_⟩⟩
      · cases x with
        | inl v => rcases hx with ⟨i, hi, hv⟩; exact ⟨i, (hTiff i).mpr hi, hv⟩
        | inr a =>
          rcases a with ⟨h', ⟨t', ht'⟩⟩
          rcases hx with ⟨rfl, h1 | h2⟩
          · exact ⟨rfl, Or.inl h1⟩
          · exact ⟨rfl, Or.inr ((hCiff ⟨t', ht'⟩).mpr h2)⟩
      · cases y with
        | inl v => rcases hy with ⟨i, hi, hv⟩; exact ⟨i, (hTiff i).mpr hi, hv⟩
        | inr a =>
          rcases a with ⟨h', ⟨t', ht'⟩⟩
          rcases hy with ⟨rfl, h1 | h2⟩
          · exact ⟨rfl, Or.inl h1⟩
          · exact ⟨rfl, Or.inr ((hCiff ⟨t', ht'⟩).mpr h2)⟩

theorem carryTraceEmitted_append {V K : Type*} {I : CouplingInstance V K}
    {L : PartialSumLifting I} (l₁ l₂ : List (CarryAction I L)) :
    carryTraceEmitted (l₁ ++ l₂) = carryTraceEmitted l₁ ++ carryTraceEmitted l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a rest ih => cases a <;> simp [carryTraceEmitted, ih]

theorem carryTraceEmitted_eq_nil_of_no_emit {V K : Type*} {I : CouplingInstance V K}
    {L : PartialSumLifting I} (l : List (CarryAction I L))
    (hno : ∀ a ∈ l, (∀ v, a ≠ .emitVar v) ∧ (∀ u, a ≠ .emitAux u)) :
    carryTraceEmitted l = [] := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha := hno a List.mem_cons_self
    have hr := ih (fun x hx => hno x (List.mem_cons_of_mem _ hx))
    cases a with
    | createNode _ _ _ _ _ => exact hr
    | carry _ _ _ => exact hr
    | emitVar v => exact absurd rfl (ha.1 v)
    | emitAux u => exact absurd rfl (ha.2 u)

theorem carryTraceEmitted_flatMap {α V K : Type*} {I : CouplingInstance V K}
    {L : PartialSumLifting I} (l : List α) (f : α → List (CarryAction I L)) :
    carryTraceEmitted (l.flatMap f) = l.flatMap (fun x => carryTraceEmitted (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, carryTraceEmitted_append, ih]

/-! ### 2a. `varWindow` Partition Helpers -/

theorem varWindow_mono {V K : Type*} [Fintype V] [Fintype K]
    {I : CouplingInstance V K} {L : PartialSumLifting I}
    (π' : EliminationOrdering (V ⊕ AuxVar L)) {i j : ℕ} (hij : i ≤ j) :
    varWindow π' i ≤ varWindow π' j :=
  Finset.card_le_card fun _ hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hv).2 hij⟩

theorem varWindow_le_card {V K : Type*} [Fintype V] [Fintype K]
    {I : CouplingInstance V K} {L : PartialSumLifting I}
    (π' : EliminationOrdering (V ⊕ AuxVar L)) (idx : ℕ) :
    varWindow π' idx ≤ Fintype.card V :=
  (Finset.card_le_card (Finset.filter_subset _ Finset.univ)).trans (le_of_eq Finset.card_univ)

theorem varWindow_var_lt {V K : Type*} [Fintype V] [Fintype K]
    {I : CouplingInstance V K} {L : PartialSumLifting I}
    (π' : EliminationOrdering (V ⊕ AuxVar L)) (v : V) :
    varWindow π' (π'.symm (Sum.inl v)).val < Fintype.card V := by
  have hss : (Finset.univ.filter fun u : V => (π'.symm (Sum.inl u)).val < (π'.symm (Sum.inl v)).val) ⊂
      (Finset.univ : Finset V) :=
    Finset.ssubset_univ_iff.mpr fun h => by
      have hv : v ∈ Finset.univ.filter fun u : V =>
          (π'.symm (Sum.inl u)).val < (π'.symm (Sum.inl v)).val := h.symm ▸ Finset.mem_univ v
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp hv).2
  exact (Finset.card_lt_card hss).trans_eq Finset.card_univ

theorem varWindow_var_lt_of_pos_lt {V K : Type*} [Fintype V] [Fintype K]
    {I : CouplingInstance V K} {L : PartialSumLifting I}
    (π' : EliminationOrdering (V ⊕ AuxVar L)) {u v : V}
    (hlt : (π'.symm (Sum.inl u)).val < (π'.symm (Sum.inl v)).val) :
    varWindow π' (π'.symm (Sum.inl u)).val < varWindow π' (π'.symm (Sum.inl v)).val := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩, fun hu =>
      Nat.lt_irrefl _ (Finset.mem_filter.mp hu).2⟩
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, lt_trans (Finset.mem_filter.mp hw).2 hlt⟩

theorem varWindow_var_inj {V K : Type*} [Fintype V] [Fintype K]
    {I : CouplingInstance V K} {L : PartialSumLifting I}
    (π' : EliminationOrdering (V ⊕ AuxVar L)) {u v : V}
    (heq : varWindow π' (π'.symm (Sum.inl u)).val = varWindow π' (π'.symm (Sum.inl v)).val) :
    u = v := by
  by_contra hne
  have hne_pos : (π'.symm (Sum.inl u)).val ≠ (π'.symm (Sum.inl v)).val := fun h =>
    hne (Sum.inl.inj (π'.symm.injective (Fin.ext h)))
  rcases Nat.lt_or_gt_of_ne hne_pos with h | h
  · exact Nat.ne_of_lt (varWindow_var_lt_of_pos_lt π' h) heq
  · exact Nat.ne_of_gt (varWindow_var_lt_of_pos_lt π' h) heq

theorem varWindow_step_inl {V K : Type*} [Fintype V] [Fintype K]
    {I : CouplingInstance V K} {L : PartialSumLifting I}
    (π' : EliminationOrdering (V ⊕ AuxVar L)) (j : Fin (Fintype.card (V ⊕ AuxVar L)))
    (v : V) (hv : π' j = Sum.inl v) :
    varWindow π' (j.val + 1) = varWindow π' j.val + 1 := by
  classical
  have hpos : (π'.symm (Sum.inl v)).val = j.val := by rw [← hv, π'.symm_apply_apply]
  have hset : (Finset.univ.filter fun u : V => (π'.symm (Sum.inl u)).val < j.val + 1) =
      insert v (Finset.univ.filter fun u : V => (π'.symm (Sum.inl u)).val < j.val) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hlt
      by_cases he : (π'.symm (Sum.inl u)).val = j.val
      · left; exact Sum.inl.inj (π'.symm.injective (Fin.ext (he.trans hpos.symm)))
      · right; omega
    · rintro (rfl | hlt) <;> omega
  have hnot : v ∉ Finset.univ.filter fun u : V => (π'.symm (Sum.inl u)).val < j.val := fun hm => by
    have := (Finset.mem_filter.mp hm).2; omega
  rw [varWindow, hset, Finset.card_insert_of_notMem hnot]; rfl

theorem exists_unique_var_with_varWindow {V K : Type*} [Fintype V] [Fintype K]
    {I : CouplingInstance V K} {L : PartialSumLifting I}
    (π' : EliminationOrdering (V ⊕ AuxVar L)) (r : ℕ) (hr : r < Fintype.card V) :
    ∃! v : V, varWindow π' (π'.symm (Sum.inl v)).val = r := by
  let f : V → Fin (Fintype.card V) := fun v => ⟨varWindow π' (π'.symm (Sum.inl v)).val, varWindow_var_lt π' v⟩
  have hinj : Function.Injective f := fun u v h => varWindow_var_inj π' (congrArg Fin.val h)
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩).2
  obtain ⟨v, hv⟩ := hsurj ⟨r, hr⟩
  exact ⟨v, congrArg Fin.val hv, fun u hu => varWindow_var_inj π' (hu.trans (congrArg Fin.val hv).symm)⟩

theorem list_partition_by_mono_nat {α : Type*} (f : α → ℕ) (M : ℕ) (l : List α)
    (hmono : l.Pairwise fun a b => f a ≤ f b) (hbound : ∀ a ∈ l, f a ≤ M) :
    (List.range (M + 1)).flatMap (fun r => l.filter fun a => decide (f a = r)) = l := by
  induction M generalizing l with
  | zero =>
    rw [show List.range (0 + 1) = [0] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.filter_eq_self.mpr fun a ha => decide_eq_true (Nat.le_zero.mp (hbound a ha))
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hsplit : ∀ l' : List α, l'.Pairwise (fun a b => f a ≤ f b) → (∀ a ∈ l', f a ≤ M + 1) →
        l'.filter (fun a => decide (f a ≤ M)) ++ l'.filter (fun a => decide (f a = M + 1)) = l' := by
      intro l' hm hb
      induction l' with
      | nil => rfl
      | cons x xs ihx =>
        rcases List.pairwise_cons.mp hm with ⟨hx_le, hxs⟩
        have hbx := hb x List.mem_cons_self
        have hbxs := fun a ha => hb a (List.mem_cons_of_mem _ ha)
        by_cases hxm : f x ≤ M
        · have hne : f x ≠ M + 1 := by omega
          simp only [List.filter_cons, decide_eq_true hxm, ↓reduceIte, decide_eq_false hne,
            Bool.false_eq_true, List.cons_append]
          exact congrArg (List.cons x) (ihx hxs hbxs)
        · have hxeq : f x = M + 1 := by omega
          have hnil : xs.filter (fun a => decide (f a ≤ M)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro a ha
            have := hx_le a ha
            simp only [decide_eq_true_eq]; omega
          have hall : xs.filter (fun a => decide (f a = M + 1)) = xs := by
            refine List.filter_eq_self.mpr fun a ha => decide_eq_true ?_
            have h1 := hx_le a ha; have h2 := hbxs a ha; omega
          simp [hxeq, hnil, hall]
    have hfilt_eq : ∀ r ∈ List.range (M + 1),
        l.filter (fun a => decide (f a = r)) =
        (l.filter (fun a => decide (f a ≤ M))).filter (fun a => decide (f a = r)) := by
      intro r hr
      have hrM : r ≤ M := Nat.lt_succ_iff.mp (List.mem_range.mp hr)
      rw [List.filter_filter]
      refine List.filter_congr fun a _ => ?_
      by_cases har : f a = r <;> simp [har]
      omega
    rw [List.flatMap_congr hfilt_eq, ih (l.filter fun a => decide (f a ≤ M))
      (hmono.filter _) (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2)]
    exact hsplit l hmono hbound

theorem winIndices_split_last {V K : Type*} [Fintype V] [Fintype K]
    {I : CouplingInstance V K} {L : PartialSumLifting I}
    (π' : EliminationOrdering (V ⊕ AuxVar L)) (r : ℕ) :
    let winIdx := (List.finRange (Fintype.card (V ⊕ AuxVar L))).filter fun j =>
      decide (varWindow π' j.val = r)
    let winAux := winIdx.filter fun j => match π' j with | Sum.inr _ => true | Sum.inl _ => false
    if hr : r < Fintype.card V then
      let v := (exists_unique_var_with_varWindow π' r hr).choose
      winIdx = winAux ++ [π'.symm (Sum.inl v)]
    else winIdx = winAux := by
  intro winIdx winAux
  have hmono_idx : winIdx.Pairwise fun a b => a.val < b.val :=
    (List.pairwise_lt_finRange _).filter _
  split_ifs with hr
  · let v := (exists_unique_var_with_varWindow π' r hr).choose
    have hv_win : varWindow π' (π'.symm (Sum.inl v)).val = r :=
      (exists_unique_var_with_varWindow π' r hr).choose_spec.1
    have huniq := (exists_unique_var_with_varWindow π' r hr).choose_spec.2
    have hmem_v : π'.symm (Sum.inl v) ∈ winIdx :=
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hv_win⟩
    have hlast : ∀ j ∈ winIdx, j.val ≤ (π'.symm (Sum.inl v)).val := by
      intro j hj
      have hjr : varWindow π' j.val = r := of_decide_eq_true (List.mem_filter.mp hj).2
      by_contra hgt
      have hstep : varWindow π' ((π'.symm (Sum.inl v)).val + 1) = r + 1 := by
        rw [varWindow_step_inl π' (π'.symm (Sum.inl v)) v (π'.apply_symm_apply _), hv_win]
      have hge := varWindow_mono π' (show (π'.symm (Sum.inl v)).val + 1 ≤ j.val by omega)
      omega
    have honly_var : ∀ j ∈ winIdx, (match π' j with | Sum.inr _ => true | Sum.inl _ => false) = false ↔
        j = π'.symm (Sum.inl v) := by
      intro j hj
      cases hjv : π' j with
      | inr a =>
        simp only [Bool.true_eq_false, false_iff]
        intro heq; rw [heq, π'.apply_symm_apply] at hjv; cases hjv
      | inl u =>
        simp only [true_iff]
        have hu_pos : π'.symm (Sum.inl u) = j := by rw [← hjv, π'.symm_apply_apply]
        have hu_win : varWindow π' (π'.symm (Sum.inl u)).val = r := by
          rw [hu_pos]; exact of_decide_eq_true (List.mem_filter.mp hj).2
        rw [← hu_pos, huniq u hu_win]
    suffices ∀ l : List (Fin (Fintype.card (V ⊕ AuxVar L))),
        l.Pairwise (fun a b => a.val < b.val) →
        π'.symm (Sum.inl v) ∈ l →
        (∀ j ∈ l, j.val ≤ (π'.symm (Sum.inl v)).val) →
        (∀ j ∈ l, (match π' j with | Sum.inr _ => true | Sum.inl _ => false) = false ↔
          j = π'.symm (Sum.inl v)) →
        l = l.filter (fun j => match π' j with | Sum.inr _ => true | Sum.inl _ => false) ++
          [π'.symm (Sum.inl v)] from this winIdx hmono_idx hmem_v hlast honly_var
    intro l hpw hm hl ho
    induction l with
    | nil => cases hm
    | cons x xs ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hx_lt, hxs_pw⟩
      by_cases hxv : x = π'.symm (Sum.inl v)
      · subst hxv
        have hxs_nil : xs = [] := by
          cases xs with
          | nil => rfl
          | cons y _ =>
            have h1 := hx_lt y List.mem_cons_self
            have h2 := hl y (List.mem_cons_of_mem _ List.mem_cons_self)
            omega
        subst hxs_nil
        have hf : (match π' (π'.symm (Sum.inl v)) with | Sum.inr _ => true | Sum.inl _ => false) = false :=
          (ho _ List.mem_cons_self).mpr rfl
        simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.nil_append]
      · have hxt : (match π' x with | Sum.inr _ => true | Sum.inl _ => false) = true := by
          cases hb : (match π' x with | Sum.inr _ => true | Sum.inl _ => false)
          · exact absurd ((ho x List.mem_cons_self).mp hb) hxv
          · rfl
        have hmem_xs : π'.symm (Sum.inl v) ∈ xs :=
          (List.mem_cons.mp hm).elim (fun h => absurd h.symm hxv) id
        simp only [List.filter_cons, hxt, ↓reduceIte, List.cons_append]
        exact congrArg (List.cons x) (ih hxs_pw hmem_xs
          (fun j hj => hl j (List.mem_cons_of_mem _ hj))
          (fun j hj => ho j (List.mem_cons_of_mem _ hj)))
  · symm
    refine List.filter_eq_self.mpr fun j hj => ?_
    cases hjv : π' j with
    | inr _ => rfl
    | inl u =>
      have hu_pos : π'.symm (Sum.inl u) = j := by rw [← hjv, π'.symm_apply_apply]
      have hlt := varWindow_var_lt π' u
      rw [hu_pos, of_decide_eq_true (List.mem_filter.mp hj).2] at hlt
      exact absurd hlt hr

/-! ### 2b. Constructive Online Stateful Carry-Trace Engine (`Main Theorem 3c`) -/

private structure NodeStateInv {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I)
    (loc : (h : K) → Fin (L.tree h).numNodes → V ⊕ K)
    (st : CarryState I L) (C : Set (Σ h : K, Fin (L.tree h).numNodes))
    (eV : Set V) (eA : Set (AuxVar L)) (ov : Option V) : Prop where
  hcr : st.created = C
  hal_some : ∀ a : AuxVar L, ⟨a.1, a.2.1⟩ ∈ C → ⟨a.1, (L.tree a.1).parent a.2.1⟩ ∉ C →
    st.activeLoc a = some (loc a.1 ((L.tree a.1).parent a.2.1))
  hal_none : ∀ a : AuxVar L, (⟨a.1, a.2.1⟩ ∉ C ∨ ⟨a.1, (L.tree a.1).parent a.2.1⟩ ∈ C) →
    st.activeLoc a = none
  heV : st.emittedV = eV
  heA : st.emittedA = eA
  hov : st.openVar = ov

private noncomputable def causalNodeBlock {V K : Type*}
    (I : CouplingInstance V K) (L : PartialSumLifting I)
    (loc : (h : K) → Fin (L.tree h).numNodes → V ⊕ K)
    (h : K) (t : Fin (L.tree h).numNodes) : List (CarryAction I L) := by
  classical
  let tIdxs := (Finset.univ.filter fun i : Fin (I.terms h).length => (L.tree h).assign i = t).toList
  let cs := (Finset.univ.filter fun c : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root} =>
    (L.tree h).parent c.1 = t).toList
  let cAct := CarryAction.createNode h t tIdxs cs (loc h t)
  exact if ht : t = (L.tree h).root then [cAct]
    else if loc h ((L.tree h).parent t) = loc h t then [cAct]
    else [cAct, CarryAction.carry h ⟨t, ht⟩ (loc h ((L.tree h).parent t))]

private theorem carryRun_causalNodeBlock {V K : Type*}
    (I : CouplingInstance V K) (L : PartialSumLifting I) (hL : L.Valid)
    (loc : (h : K) → Fin (L.tree h).numNodes → V ⊕ K)
    (h : K) (t : Fin (L.tree h).numNodes)
    (st : CarryState I L) (C : Set (Σ k : K, Fin (L.tree k).numNodes))
    (eV : Set V) (eA : Set (AuxVar L)) (ov : Option V)
    (hinv : NodeStateInv I L loc st C eV eA ov)
    (hnotC : ⟨h, t⟩ ∉ C)
    (hanc : IsAnchoredLoc I L h t (loc h t))
    (hch : ∀ c : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root},
      (L.tree h).parent c.1 = t → ⟨h, c.1⟩ ∈ C ∧ ⟨h, c⟩ ∉ eA)
    (hpar : ∀ ht : t ≠ (L.tree h).root,
      ⟨h, (L.tree h).parent t⟩ ∉ C ∧ ⟨h, ⟨t, ht⟩⟩ ∉ eA ∧
      ∀ v, loc h ((L.tree h).parent t) = Sum.inl v → v ∉ eV)
    (hov_inl : ∀ v, loc h t = Sum.inl v → v ∉ eV ∧ (ov = none ∨ ov = some v))
    (hov_inr : ∀ h', loc h t = Sum.inr h' → ov = none) :
    ∃ st' : CarryState I L,
      CarryRun I L st (causalNodeBlock I L loc h t) st' ∧
      NodeStateInv I L loc st' (insert ⟨h, t⟩ C) eV eA
        (match loc h t with | Sum.inl v => some v | Sum.inr _ => ov) := by
  classical
  let tIdxs := (Finset.univ.filter fun i : Fin (I.terms h).length => (L.tree h).assign i = t).toList
  let cs := (Finset.univ.filter fun c : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root} =>
    (L.tree h).parent c.1 = t).toList
  have hTiff : ∀ i, i ∈ tIdxs ↔ (L.tree h).assign i = t := fun i => by simp [tIdxs]
  have hCiff : ∀ c, c ∈ cs ↔ (L.tree h).parent c.1 = t := fun c => by simp [cs]
  have hpar_ne_self : ∀ ht : t ≠ (L.tree h).root, (L.tree h).parent t ≠ t := fun ht heq => by
    have hlt := nodeDepth_parent_lt (L.tree h) (hL h) ht; rw [heq] at hlt; omega
  let ov' : Option V := match loc h t with | Sum.inl v => some v | Sum.inr _ => ov
  let al₁ : AuxVar L → Option (V ⊕ K) := fun a =>
    if ∃ c ∈ cs, a = ⟨h, c⟩ then none
    else if ∃ ht : t ≠ (L.tree h).root, a = ⟨h, ⟨t, ht⟩⟩ then some (loc h t)
    else st.activeLoc a
  let st₁ : CarryState I L := ⟨insert ⟨h, t⟩ C, al₁, eV, eA, ov'⟩
  have hstep1 : CarryStep I L st (CarryAction.createNode h t tIdxs cs (loc h t)) st₁ := by
    refine ⟨hinv.hcr ▸ hnotC, Finset.nodup_toList _, hTiff, Finset.nodup_toList _, hCiff, hanc,
      fun v hv => by rw [hinv.heV, hinv.hov]; exact hov_inl v hv,
      fun h' hh' => by rw [hinv.hov]; exact hov_inr h' hh',
      fun c hc => ?_, by rw [hinv.hcr], fun c hc => ?_, fun ht => ?_, fun a hnc hnt => ?_,
      hinv.heV.symm, hinv.heA.symm, by dsimp only [st₁, ov']; rw [hinv.hov]; rfl⟩
    · have hpc : (L.tree h).parent c.1 = t := (hCiff c).mp hc
      refine ⟨hinv.hcr ▸ (hch c hpc).1, ?_, hinv.heA ▸ (hch c hpc).2⟩
      have halc := hinv.hal_some ⟨h, c⟩ (hch c hpc).1 (hpc.symm ▸ hnotC)
      simpa only [hpc] using halc
    · simp only [st₁, al₁]
      have h1 : ∃ c' ∈ cs, (⟨h, c⟩ : AuxVar L) = ⟨h, c'⟩ := ⟨c, hc, rfl⟩
      simp only [h1, ↓reduceIte]
    · simp only [st₁, al₁]
      have hnc : ¬ ∃ c ∈ cs, (⟨h, ⟨t, ht⟩⟩ : AuxVar L) = ⟨h, c⟩ := by
        rintro ⟨c, hc, heq⟩
        have hct : c.1 = t := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj heq).2).symm
        exact hpar_ne_self ht (hct ▸ (hCiff c).mp hc)
      simp only [hnc, ↓reduceIte]
      split_ifs with h2
      · rfl
      · exact absurd ⟨ht, trivial⟩ h2
    · simp only [st₁, al₁]
      have h1 : ¬ ∃ c ∈ cs, a = ⟨h, c⟩ := by rintro ⟨c, hc, rfl⟩; exact hnc c hc rfl
      have h2 : ¬ ∃ ht : t ≠ (L.tree h).root, a = ⟨h, ⟨t, ht⟩⟩ := by rintro ⟨ht, rfl⟩; exact hnt ht rfl
      simp only [h1, h2, ↓reduceIte]
  have hal₁_other : ∀ a : AuxVar L, (∀ ht : t ≠ (L.tree h).root, a ≠ ⟨h, ⟨t, ht⟩⟩) →
      (⟨a.1, a.2.1⟩ ∈ insert ⟨h, t⟩ C → ⟨a.1, (L.tree a.1).parent a.2.1⟩ ∉ insert ⟨h, t⟩ C →
        al₁ a = some (loc a.1 ((L.tree a.1).parent a.2.1))) ∧
      ((⟨a.1, a.2.1⟩ ∉ insert ⟨h, t⟩ C ∨ ⟨a.1, (L.tree a.1).parent a.2.1⟩ ∈ insert ⟨h, t⟩ C) →
        al₁ a = none) := by
    intro a hnt
    have ha_ne_ht : (⟨a.1, a.2.1⟩ : Σ k : K, Fin (L.tree k).numNodes) ≠ ⟨h, t⟩ := by
      intro heq; rcases a with ⟨h', u⟩; cases heq; exact hnt u.2 rfl
    by_cases hcs : ∃ c ∈ cs, a = ⟨h, c⟩
    · rcases hcs with ⟨c, hc, rfl⟩
      have hnone : al₁ ⟨h, c⟩ = none := by
        simp only [al₁]
        have h1 : ∃ c' ∈ cs, (⟨h, c⟩ : AuxVar L) = ⟨h, c'⟩ := ⟨c, hc, rfl⟩
        simp only [h1, ↓reduceIte]
      refine ⟨fun _ hnp => absurd (by rw [(hCiff c).mp hc]; exact Set.mem_insert _ _) hnp,
        fun _ => hnone⟩
    · have hpar_ne_ht : (⟨a.1, (L.tree a.1).parent a.2.1⟩ : Σ k : K, Fin (L.tree k).numNodes) ≠ ⟨h, t⟩ := by
        intro heq; rcases a with ⟨h', u⟩
        have hh' : h' = h := congrArg Sigma.fst heq; subst hh'
        have hp : (L.tree h').parent u.1 = t := eq_of_heq (Sigma.mk.inj heq).2
        exact hcs ⟨u, (hCiff u).mpr hp, rfl⟩
      have h1 : al₁ a = st.activeLoc a := by
        simp only [al₁]
        have h2 : ¬ ∃ ht : t ≠ (L.tree h).root, a = ⟨h, ⟨t, ht⟩⟩ := by rintro ⟨ht, rfl⟩; exact hnt ht rfl
        simp only [hcs, h2, ↓reduceIte]
      rw [h1]
      refine ⟨fun hmem hnp => hinv.hal_some a
          ((Set.mem_insert_iff.mp hmem).resolve_left ha_ne_ht)
          (fun hpC => hnp (Set.mem_insert_of_mem _ hpC)),
        fun hdisj => hinv.hal_none a (hdisj.elim
          (fun hnm => Or.inl fun hmC => hnm (Set.mem_insert_of_mem _ hmC))
          (fun hpm => Or.inr ((Set.mem_insert_iff.mp hpm).resolve_left hpar_ne_ht)))⟩
  dsimp only [causalNodeBlock]
  split_ifs with ht hloceq
  · refine ⟨st₁, ⟨st₁, hstep1, rfl⟩,
      ⟨rfl, fun a => (hal₁_other a (fun ht' => absurd ht ht')).1,
        fun a => (hal₁_other a (fun ht' => absurd ht ht')).2, rfl, rfl, rfl⟩⟩
  · refine ⟨st₁, ⟨st₁, hstep1, rfl⟩, ⟨rfl, fun a h1 h2 => ?_, fun a hd => ?_, rfl, rfl, rfl⟩⟩
    · by_cases ha : a = ⟨h, ⟨t, ht⟩⟩
      · subst ha; rw [hstep1.2.2.2.2.2.2.2.2.2.2.2.1 ht, hloceq]
      · exact (hal₁_other a (fun _ => ha)).1 h1 h2
    · by_cases ha : a = ⟨h, ⟨t, ht⟩⟩
      · subst ha
        rcases hd with hnm | hpm
        · exact absurd (Set.mem_insert _ _) hnm
        · exact (Set.mem_insert_iff.mp hpm).elim
            (fun heq => absurd (eq_of_heq (Sigma.mk.inj heq).2) (hpar_ne_self ht))
            (fun hm => absurd hm (hpar ht).1)
      · exact (hal₁_other a (fun _ => ha)).2 hd
  · let al₂ : AuxVar L → Option (V ⊕ K) := fun b =>
      if b = ⟨h, ⟨t, ht⟩⟩ then some (loc h ((L.tree h).parent t)) else al₁ b
    let st₂ : CarryState I L := ⟨insert ⟨h, t⟩ C, al₂, eV, eA, ov'⟩
    have hstep2 : CarryStep I L st₁ (CarryAction.carry h ⟨t, ht⟩ (loc h ((L.tree h).parent t))) st₂ := by
      refine ⟨(hpar ht).2.1, ⟨loc h t, hstep1.2.2.2.2.2.2.2.2.2.2.2.1 ht, Ne.symm hloceq⟩,
        (hpar ht).2.2, rfl, by simp [st₂, al₂],
        fun b hb => by dsimp only [st₂, al₂]; split_ifs with h'; exact absurd h' hb; rfl, rfl, rfl, rfl⟩
    refine ⟨st₂, ⟨st₁, hstep1, st₂, hstep2, rfl⟩, ⟨rfl, fun a h1 h2 => ?_, fun a hd => ?_, rfl, rfl, rfl⟩⟩
    · by_cases ha : a = ⟨h, ⟨t, ht⟩⟩
      · subst ha; simp [st₂, al₂]
      · simp only [st₂, al₂, ha, ↓reduceIte]; exact (hal₁_other a (fun _ => ha)).1 h1 h2
    · by_cases ha : a = ⟨h, ⟨t, ht⟩⟩
      · subst ha
        rcases hd with hnm | hpm
        · exact absurd (Set.mem_insert _ _) hnm
        · exact (Set.mem_insert_iff.mp hpm).elim
            (fun heq => absurd (eq_of_heq (Sigma.mk.inj heq).2) (hpar_ne_self ht))
            (fun hm => absurd hm (hpar ht).1)
      · simp only [st₂, al₂, ha, ↓reduceIte]; exact (hal₁_other a (fun _ => ha)).2 hd

private theorem carryRun_nodeList {V K : Type*}
    (I : CouplingInstance V K) (L : PartialSumLifting I) (hL : L.Valid)
    (loc : (h : K) → Fin (L.tree h).numNodes → V ⊕ K)
    (d : ℕ) (nodes : List (Σ h : K, Fin (L.tree h).numNodes)) (hnd : nodes.Nodup)
    (st : CarryState I L) (C : Set (Σ h : K, Fin (L.tree h).numNodes))
    (eV : Set V) (eA : Set (AuxVar L)) (ov : Option V) (targetOv : Option V)
    (hinv : NodeStateInv I L loc st C eV eA ov)
    (hov_ok : ov = none ∨ ov = targetOv)
    (hdisj : ∀ p ∈ nodes, p ∉ C)
    (hdepth : ∀ p ∈ nodes, nodeDepth (L.tree p.1) (hL p.1) p.2 = d)
    (hanc : ∀ p ∈ nodes, IsAnchoredLoc I L p.1 p.2 (loc p.1 p.2))
    (hch : ∀ p ∈ nodes, ∀ c : {u : Fin (L.tree p.1).numNodes // u ≠ (L.tree p.1).root},
      (L.tree p.1).parent c.1 = p.2 → ⟨p.1, c.1⟩ ∈ C ∧ ⟨p.1, c⟩ ∉ eA)
    (hpar : ∀ p ∈ nodes, ∀ ht : p.2 ≠ (L.tree p.1).root,
      ⟨p.1, (L.tree p.1).parent p.2⟩ ∉ C ∧ ⟨p.1, ⟨p.2, ht⟩⟩ ∉ eA ∧
      ∀ v, loc p.1 ((L.tree p.1).parent p.2) = Sum.inl v → v ∉ eV)
    (hloc_ov : ∀ p ∈ nodes,
      (∀ v, loc p.1 p.2 = Sum.inl v → v ∉ eV ∧ targetOv = some v) ∧
      (∀ h', loc p.1 p.2 = Sum.inr h' → targetOv = none)) :
    ∃ (st' : CarryState I L) (ov' : Option V),
      CarryRun I L st (nodes.flatMap fun p => causalNodeBlock I L loc p.1 p.2) st' ∧
      NodeStateInv I L loc st' (C ∪ {p | p ∈ nodes}) eV eA ov' ∧
      (ov' = none ∨ ov' = targetOv) := by
  induction nodes generalizing st C ov with
  | nil =>
    exact ⟨st, ov, rfl, by simpa using hinv, hov_ok⟩
  | cons p rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hp_not_rest, hnd_rest⟩
    have hp_mem : p ∈ p :: rest := List.mem_cons_self
    have hov_inl : ∀ v, loc p.1 p.2 = Sum.inl v → v ∉ eV ∧ (ov = none ∨ ov = some v) := fun v hv =>
      ⟨((hloc_ov p hp_mem).1 v hv).1, ((hloc_ov p hp_mem).1 v hv).2 ▸ hov_ok⟩
    have hov_inr : ∀ h', loc p.1 p.2 = Sum.inr h' → ov = none := fun h' hh' => by
      have ht := (hloc_ov p hp_mem).2 h' hh'; rcases hov_ok with rfl | rfl <;> [rfl; exact ht]
    obtain ⟨st₁, hrun₁, hinv₁⟩ := carryRun_causalNodeBlock I L hL loc p.1 p.2 st C eV eA ov
      hinv (hdisj p hp_mem) (hanc p hp_mem) (hch p hp_mem) (hpar p hp_mem) hov_inl hov_inr
    let ov₁ : Option V := match loc p.1 p.2 with | Sum.inl v => some v | Sum.inr _ => ov
    have hov₁_ok : ov₁ = none ∨ ov₁ = targetOv := by
      dsimp only [ov₁]
      cases hlp : loc p.1 p.2 with
      | inl v => exact Or.inr ((hloc_ov p hp_mem).1 v hlp).2.symm
      | inr h' => exact hov_ok
    have hpar_ne_p : ∀ q ∈ rest, ∀ hq : q.2 ≠ (L.tree q.1).root,
        (⟨q.1, (L.tree q.1).parent q.2⟩ : Σ k, Fin (L.tree k).numNodes) ≠ p := by
      intro q hq hqne heq
      have hdp := hdepth p hp_mem
      have hdq := hdepth q (List.mem_cons_of_mem _ hq)
      rcases p with ⟨hp', tp⟩; rcases q with ⟨hq', tq⟩
      have hqp : hq' = hp' := congrArg Sigma.fst heq; subst hqp
      have hpar_eq : (L.tree hq').parent tq = tp := eq_of_heq (Sigma.mk.inj heq).2
      have hlt := nodeDepth_parent_lt (L.tree hq') (hL hq') hqne
      dsimp only at hdp hdq; rw [hpar_eq, hdp, hdq] at hlt; omega
    obtain ⟨st₂, ov₂, hrun₂, hinv₂, hov₂⟩ := ih hnd_rest st₁ (insert p C) ov₁ hinv₁ hov₁_ok
      (fun q hq hm => (Set.mem_insert_iff.mp hm).elim (fun h => hp_not_rest (h ▸ hq))
        (hdisj q (List.mem_cons_of_mem _ hq)))
      (fun q hq => hdepth q (List.mem_cons_of_mem _ hq))
      (fun q hq => hanc q (List.mem_cons_of_mem _ hq))
      (fun q hq c hc => ⟨Set.mem_insert_of_mem _ (hch q (List.mem_cons_of_mem _ hq) c hc).1,
        (hch q (List.mem_cons_of_mem _ hq) c hc).2⟩)
      (fun q hq hqne => ⟨fun hm => (Set.mem_insert_iff.mp hm).elim (hpar_ne_p q hq hqne)
          (hpar q (List.mem_cons_of_mem _ hq) hqne).1,
        (hpar q (List.mem_cons_of_mem _ hq) hqne).2.1,
        (hpar q (List.mem_cons_of_mem _ hq) hqne).2.2⟩)
      (fun q hq => hloc_ov q (List.mem_cons_of_mem _ hq))
    have hset_eq : insert p C ∪ {q | q ∈ rest} = C ∪ {q | q ∈ p :: rest} := by
      ext q; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]; tauto
    exact ⟨st₂, ov₂, carryRun_append hrun₁ hrun₂, hset_eq ▸ hinv₂, hov₂⟩

private noncomputable def causalTraceBuilder {V K : Type*} [Fintype V] [Fintype K]
    (I : CouplingInstance V K) (L : PartialSumLifting I) (hL : L.Valid)
    (π' : EliminationOrdering (V ⊕ AuxVar L))
    (loc : (h : K) → Fin (L.tree h).numNodes → V ⊕ K)
    (win : (h : K) → Fin (L.tree h).numNodes → ℕ) : List (CarryAction I L) := by
  classical
  let maxD : ℕ := Finset.univ.sup fun p : Σ h : K, Fin (L.tree h).numNodes =>
    nodeDepth (L.tree p.1) (hL p.1) p.2
  let hubLevel (r d : ℕ) : List (CarryAction I L) :=
    ((Finset.univ.filter fun p : Σ h : K, Fin (L.tree h).numNodes =>
      win p.1 p.2 = r ∧ (match loc p.1 p.2 with | Sum.inr _ => True | Sum.inl _ => False) ∧
      nodeDepth (L.tree p.1) (hL p.1) p.2 = d).toList).flatMap fun p =>
      causalNodeBlock I L loc p.1 p.2
  let varLevel (r d : ℕ) : List (CarryAction I L) :=
    ((Finset.univ.filter fun p : Σ h : K, Fin (L.tree h).numNodes =>
      win p.1 p.2 = r ∧ (match loc p.1 p.2 with | Sum.inl _ => True | Sum.inr _ => False) ∧
      nodeDepth (L.tree p.1) (hL p.1) p.2 = d).toList).flatMap fun p =>
      causalNodeBlock I L loc p.1 p.2
  let winAux (r : ℕ) : List (CarryAction I L) :=
    ((List.finRange (Fintype.card (V ⊕ AuxVar L))).filter fun j =>
      decide (varWindow π' j.val = r)).filterMap fun j =>
      match π' j with | Sum.inr a => some (CarryAction.emitAux a) | Sum.inl _ => none
  let winBlock (r : ℕ) : List (CarryAction I L) :=
    let hubActs := ((List.range (maxD + 1)).reverse).flatMap (hubLevel r)
    if hr : r < Fintype.card V then
      let v := (exists_unique_var_with_varWindow π' r hr).choose
      let varActs := ((List.range (maxD + 1)).reverse).flatMap (varLevel r)
      hubActs ++ varActs ++ winAux r ++ [CarryAction.emitVar v]
    else hubActs ++ winAux r
  exact (List.range (Fintype.card V + 1)).flatMap winBlock

private theorem causalTraceBuilder_spec {V K : Type*} [Fintype V] [Fintype K]
    (I : CouplingInstance V K) (L : PartialSumLifting I) (hL : L.Valid)
    (π' : EliminationOrdering (V ⊕ AuxVar L))
    (loc : (h : K) → Fin (L.tree h).numNodes → V ⊕ K)
    (win : (h : K) → Fin (L.tree h).numNodes → ℕ)
    (hanc : ∀ h t, IsAnchoredLoc I L h t (loc h t) ∧ win h t ≤ Fintype.card V)
    (hloc_win : ∀ h t v, loc h t = Sum.inl v → win h t = varWindow π' (π'.symm (Sum.inl v)).val)
    (hterm : ∀ h i u, u ∈ ((I.terms h).get i).supp →
      win h ((L.tree h).assign i) ≤ varWindow π' (π'.symm (Sum.inl u)).val)
    (hmono : ∀ h (c : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root}),
      win h c.1 ≤ win h ((L.tree h).parent c.1) ∧
      (∀ v h', loc h c.1 = Sum.inl v → loc h ((L.tree h).parent c.1) = Sum.inr h' →
        win h c.1 < win h ((L.tree h).parent c.1)))
    (haux : ∀ a : AuxVar L, win a.1 ((L.tree a.1).parent a.2.1) ≤ varWindow π' (π'.symm (Sum.inr a)).val) :
    let actions := causalTraceBuilder I L hL π' loc win
    ValidCarryTrace I L π' actions ∧
    (∀ h t tIdxs cs l, CarryAction.createNode h t tIdxs cs l ∈ actions →
      cs.Nodup ∧ (∀ c, c ∈ cs ↔ (L.tree h).parent c.1 = t)) ∧
    (∀ h a target, CarryAction.carry h a target ∈ actions →
      target = loc h ((L.tree h).parent a.1)) := by
  classical
  let maxD : ℕ := Finset.univ.sup fun p : Σ h : K, Fin (L.tree h).numNodes =>
    nodeDepth (L.tree p.1) (hL p.1) p.2
  have hdepth_le : ∀ p : Σ h : K, Fin (L.tree h).numNodes,
      nodeDepth (L.tree p.1) (hL p.1) p.2 ≤ maxD := fun p =>
    Finset.le_sup (f := fun q : Σ h : K, Fin (L.tree h).numNodes =>
      nodeDepth (L.tree q.1) (hL q.1) q.2) (Finset.mem_univ p)
  let hubNodes (r d : ℕ) := (Finset.univ.filter fun p : Σ h : K, Fin (L.tree h).numNodes =>
    win p.1 p.2 = r ∧ (match loc p.1 p.2 with | Sum.inr _ => True | Sum.inl _ => False) ∧
    nodeDepth (L.tree p.1) (hL p.1) p.2 = d).toList
  let varNodes (r d : ℕ) := (Finset.univ.filter fun p : Σ h : K, Fin (L.tree h).numNodes =>
    win p.1 p.2 = r ∧ (match loc p.1 p.2 with | Sum.inl _ => True | Sum.inr _ => False) ∧
    nodeDepth (L.tree p.1) (hL p.1) p.2 = d).toList
  let hubLevel (r d : ℕ) := (hubNodes r d).flatMap fun p => causalNodeBlock I L loc p.1 p.2
  let varLevel (r d : ℕ) := (varNodes r d).flatMap fun p => causalNodeBlock I L loc p.1 p.2
  let winIdx (r : ℕ) := (List.finRange (Fintype.card (V ⊕ AuxVar L))).filter fun j =>
    decide (varWindow π' j.val = r)
  let winAux (r : ℕ) := (winIdx r).filterMap fun j =>
    match π' j with | Sum.inr a => some (CarryAction.emitAux a) | Sum.inl _ => none
  let winBlock (r : ℕ) : List (CarryAction I L) :=
    let hubActs := ((List.range (maxD + 1)).reverse).flatMap (hubLevel r)
    if hr : r < Fintype.card V then
      let v := (exists_unique_var_with_varWindow π' r hr).choose
      let varActs := ((List.range (maxD + 1)).reverse).flatMap (varLevel r)
      hubActs ++ varActs ++ winAux r ++ [CarryAction.emitVar v]
    else hubActs ++ winAux r
  let Cwin (r : ℕ) : Set (Σ h : K, Fin (L.tree h).numNodes) := {p | win p.1 p.2 < r}
  let eVwin (r : ℕ) : Set V := {v | varWindow π' (π'.symm (Sum.inl v)).val < r}
  let eAwin (r : ℕ) : Set (AuxVar L) := {a | varWindow π' (π'.symm (Sum.inr a)).val < r}
  have hnb_no_emit : ∀ h t a, a ∈ causalNodeBlock I L loc h t →
      (∀ v, a ≠ .emitVar v) ∧ (∀ u, a ≠ .emitAux u) := by
    intro h t a ha; dsimp only [causalNodeBlock] at ha
    split_ifs at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    · rcases ha with rfl; exact ⟨(fun _ he => by cases he), (fun _ he => by cases he)⟩
    · rcases ha with rfl; exact ⟨(fun _ he => by cases he), (fun _ he => by cases he)⟩
    · rcases ha with rfl | rfl <;> exact ⟨(fun _ he => by cases he), (fun _ he => by cases he)⟩
  have hnb_carry : ∀ h t a, a ∈ causalNodeBlock I L loc h t →
      ∀ h' u tgt, a = CarryAction.carry h' u tgt → tgt = loc h' ((L.tree h').parent u.1) := by
    intro h t a ha h' u tgt heq; dsimp only [causalNodeBlock] at ha
    split_ifs at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    · rw [ha] at heq; cases heq
    · rw [ha] at heq; cases heq
    · rcases ha with rfl | rfl
      · cases heq
      · cases heq; rfl
  have hrun_window : ∀ (r : ℕ) (st : CarryState I L),
      r ≤ Fintype.card V →
      NodeStateInv I L loc st (Cwin r) (eVwin r) (eAwin r) none →
      ∃ st' : CarryState I L,
        CarryRun I L st (winBlock r) st' ∧
        NodeStateInv I L loc st' (Cwin (r + 1)) (eVwin (r + 1)) (eAwin (r + 1)) none := by
    intro r st hrle hinv0
    have hhub_loop : ∀ (k : ℕ) (stH : CarryState I L), k ≤ maxD + 1 →
        NodeStateInv I L loc stH
          (Cwin r ∪ {p | win p.1 p.2 = r ∧ (match loc p.1 p.2 with | Sum.inr _ => True | Sum.inl _ => False) ∧
            k ≤ nodeDepth (L.tree p.1) (hL p.1) p.2})
          (eVwin r) (eAwin r) none →
        ∃ stH' : CarryState I L,
          CarryRun I L stH ((List.range k).reverse.flatMap (hubLevel r)) stH' ∧
          NodeStateInv I L loc stH'
            (Cwin r ∪ {p | win p.1 p.2 = r ∧ (match loc p.1 p.2 with | Sum.inr _ => True | Sum.inl _ => False)})
            (eVwin r) (eAwin r) none := by
      intro k
      induction k with
      | zero =>
        intro stH _ hinvH
        refine ⟨stH, rfl, ?_⟩
        convert hinvH using 2; ext p; simp
      | succ k ih =>
        intro stH hk hinvH
        rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.flatMap_cons]
        obtain ⟨st₁, ov₁, hrun₁, hinv₁, hov₁⟩ := carryRun_nodeList I L hL loc k (hubNodes r k)
          (Finset.nodup_toList _) stH _ (eVwin r) (eAwin r) none none hinvH (Or.inl rfl)
          (fun p hp hm => by
            rcases (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2 with ⟨hw, _, hd⟩
            rcases hm with hlt | ⟨_, _, hge⟩
            · simp only [Cwin, Set.mem_ofPred_eq] at hlt; omega
            · omega)
          (fun p hp => (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2.2.2)
          (fun p hp => (hanc p.1 p.2).1)
          (fun p hp c hc => by
            rcases (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2 with ⟨hw, hloc_r, hd⟩
            have hm_c := hmono p.1 c
            rw [hc] at hm_c
            have hdepth_lt := nodeDepth_parent_lt (L.tree p.1) (hL p.1) c.2
            rw [hc, hd] at hdepth_lt
            refine ⟨?_, fun ha => ?_⟩
            · by_cases hlt : win p.1 c.1 < r
              · exact Or.inl hlt
              · have hweq : win p.1 c.1 = r := by have := hm_c.1; omega
                cases hlc : loc p.1 c.1 with
                | inl v =>
                  cases hlp : loc p.1 p.2 with
                  | inl _ => simp [hlp] at hloc_r
                  | inr h' => have := hm_c.2 v h' hlc hlp; omega
                | inr h' => exact Or.inr ⟨hweq, by simp [hlc], by dsimp only; omega⟩
            · have ha' := haux ⟨p.1, c⟩; dsimp only at ha'; rw [hc] at ha'
              simp only [eAwin, Set.mem_ofPred_eq] at ha; omega)
          (fun p hp ht => by
            rcases (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2 with ⟨hw, _, hd⟩
            have hle : win p.1 p.2 ≤ win p.1 ((L.tree p.1).parent p.2) := (hmono p.1 ⟨p.2, ht⟩).1
            have hdepth_lt := nodeDepth_parent_lt (L.tree p.1) (hL p.1) ht
            refine ⟨fun hm => ?_, fun ha => ?_, fun v hv => ?_⟩
            · rcases hm with hlt | ⟨_, _, hge⟩
              · simp only [Cwin, Set.mem_ofPred_eq] at hlt; omega
              · have hge' : k + 1 ≤ nodeDepth (L.tree p.1) (hL p.1) ((L.tree p.1).parent p.2) := hge
                omega
            · have ha' := haux ⟨p.1, ⟨p.2, ht⟩⟩; dsimp only at ha'
              simp only [eAwin, Set.mem_ofPred_eq] at ha; omega
            · have hvw := hloc_win p.1 ((L.tree p.1).parent p.2) v hv
              simp only [eVwin, Set.mem_ofPred_eq]; omega)
          (fun p hp => by
            have hloc_r := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2.2.1
            exact ⟨fun v hv => by simp [hv] at hloc_r, fun _ _ => rfl⟩)
        have hov₁_none : ov₁ = none := by rcases hov₁ with h | h <;> exact h
        have hC_step : (Cwin r ∪ {p | win p.1 p.2 = r ∧
            (match loc p.1 p.2 with | Sum.inr _ => True | Sum.inl _ => False) ∧
            k + 1 ≤ nodeDepth (L.tree p.1) (hL p.1) p.2}) ∪ {p | p ∈ hubNodes r k} =
            Cwin r ∪ {p | win p.1 p.2 = r ∧
              (match loc p.1 p.2 with | Sum.inr _ => True | Sum.inl _ => False) ∧
              k ≤ nodeDepth (L.tree p.1) (hL p.1) p.2} := by
          ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, hubNodes, Finset.mem_toList,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ((h1 | ⟨hw, hl, hge⟩) | ⟨hw, hl, heq⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨hw, hl, by omega⟩
            · exact Or.inr ⟨hw, hl, by omega⟩
          · rintro (h1 | ⟨hw, hl, hge⟩)
            · exact Or.inl (Or.inl h1)
            · by_cases heq : nodeDepth (L.tree p.1) (hL p.1) p.2 = k
              · exact Or.inr ⟨hw, hl, heq⟩
              · exact Or.inl (Or.inr ⟨hw, hl, by omega⟩)
        obtain ⟨st₂, hrun₂, hinv₂⟩ := ih st₁ (by omega) (hov₁_none ▸ hC_step ▸ hinv₁)
        exact ⟨st₂, carryRun_append hrun₁ hrun₂, hinv₂⟩
    have hhub_init : Cwin r ∪ {p | win p.1 p.2 = r ∧
        (match loc p.1 p.2 with | Sum.inr _ => True | Sum.inl _ => False) ∧
        maxD + 1 ≤ nodeDepth (L.tree p.1) (hL p.1) p.2} = Cwin r := by
      ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, or_iff_left_iff_imp]
      rintro ⟨_, _, hge⟩; have := hdepth_le p; omega
    obtain ⟨stH, hrunH, hinvH⟩ := hhub_loop (maxD + 1) st le_rfl (hhub_init.symm ▸ hinv0)
    have hrun_aux : ∀ (stA : CarryState I L) (ovA : Option V),
        NodeStateInv I L loc stA (Cwin (r + 1)) (eVwin r) (eAwin r) ovA →
        ∃ stA' : CarryState I L,
          CarryRun I L stA (winAux r) stA' ∧
          NodeStateInv I L loc stA' (Cwin (r + 1)) (eVwin r) (eAwin (r + 1)) ovA := by
      intro stA ovA hinvA
      suffices ∀ (l : List (Fin (Fintype.card (V ⊕ AuxVar L)))),
          l.Nodup → (∀ j ∈ l, varWindow π' j.val = r) →
          ∀ (st₀ : CarryState I L) (eA₀ : Set (AuxVar L)),
          NodeStateInv I L loc st₀ (Cwin (r + 1)) (eVwin r) eA₀ ovA →
          (∀ j ∈ l, ∀ a, π' j = Sum.inr a → a ∉ eA₀) →
          ∃ st₁ : CarryState I L,
            CarryRun I L st₀ (l.filterMap fun j =>
              match π' j with | Sum.inr a => some (CarryAction.emitAux a) | Sum.inl _ => none) st₁ ∧
            NodeStateInv I L loc st₁ (Cwin (r + 1)) (eVwin r)
              (eA₀ ∪ {a | ∃ j ∈ l, π' j = Sum.inr a}) ovA by
        obtain ⟨st₁, hrun₁, hinv₁⟩ := this (winIdx r) ((List.nodup_finRange _).filter _)
          (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2) stA (eAwin r) hinvA
          (fun j hj a hja ha => by
            have hpos : (π'.symm (Sum.inr a)).val = j.val := by rw [← hja, π'.symm_apply_apply]
            have hjr := of_decide_eq_true (List.mem_filter.mp hj).2
            simp only [eAwin, Set.mem_ofPred_eq, hpos] at ha; omega)
        have heA_eq : eAwin r ∪ {a | ∃ j ∈ winIdx r, π' j = Sum.inr a} = eAwin (r + 1) := by
          ext a; simp only [Set.mem_union, Set.mem_ofPred_eq, eAwin, winIdx, List.mem_filter,
            List.mem_finRange, true_and, decide_eq_true_eq]
          constructor
          · rintro (hlt | ⟨j, hjr, hja⟩)
            · omega
            · have hpos : (π'.symm (Sum.inr a)).val = j.val := by rw [← hja, π'.symm_apply_apply]
              rw [hpos]; omega
          · intro hlt
            by_cases hlt' : varWindow π' (π'.symm (Sum.inr a)).val < r
            · exact Or.inl hlt'
            · exact Or.inr ⟨π'.symm (Sum.inr a), by omega, π'.apply_symm_apply _⟩
        exact ⟨st₁, hrun₁, heA_eq ▸ hinv₁⟩
      intro l hnd_l hl
      induction l with
      | nil => intro st₀ eA₀ hinv₀ _; exact ⟨st₀, rfl, by simpa using hinv₀⟩
      | cons j js ih =>
        intro st₀ eA₀ hinv₀ hnot
        rcases List.nodup_cons.mp hnd_l with ⟨hj_not_js, hnd_js⟩
        cases hj : π' j with
        | inl v =>
          simp only [List.filterMap_cons, hj]
          obtain ⟨st₁, hrun₁, hinv₁⟩ := ih hnd_js (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            st₀ eA₀ hinv₀ (fun x hx => hnot x (List.mem_cons_of_mem _ hx))
          have hset : eA₀ ∪ {a | ∃ x ∈ js, π' x = Sum.inr a} =
              eA₀ ∪ {a | ∃ x ∈ j :: js, π' x = Sum.inr a} := by
            ext a; simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
            constructor
            · rintro (h | ⟨x, hx, hxa⟩); exact Or.inl h; exact Or.inr ⟨x, Or.inr hx, hxa⟩
            · rintro (h | ⟨x, rfl | hx, hxa⟩)
              · exact Or.inl h
              · rw [hj] at hxa; cases hxa
              · exact Or.inr ⟨x, hx, hxa⟩
          exact ⟨st₁, hrun₁, hset ▸ hinv₁⟩
        | inr a =>
          simp only [List.filterMap_cons, hj]
          have hpos : (π'.symm (Sum.inr a)).val = j.val := by rw [← hj, π'.symm_apply_apply]
          have hpa : win a.1 ((L.tree a.1).parent a.2.1) ≤ r := by
            have := haux a; rw [hpos, hl j List.mem_cons_self] at this; exact this
          have hca : win a.1 a.2.1 ≤ r := le_trans (hmono a.1 a.2).1 hpa
          have ha_in_C : ⟨a.1, a.2.1⟩ ∈ Cwin (r + 1) := by simp [Cwin]; omega
          have hpa_in_C : ⟨a.1, (L.tree a.1).parent a.2.1⟩ ∈ Cwin (r + 1) := by simp [Cwin]; omega
          let st₁ : CarryState I L := ⟨st₀.created, st₀.activeLoc, st₀.emittedV, insert a eA₀, st₀.openVar⟩
          have hstep : CarryStep I L st₀ (CarryAction.emitAux a) st₁ :=
            ⟨hinv₀.hcr.symm ▸ ha_in_C,
              hinv₀.hal_none a (Or.inr hpa_in_C),
              hinv₀.heA.symm ▸ hnot j List.mem_cons_self a hj, rfl, rfl, rfl,
              by rw [hinv₀.heA], rfl⟩
          have hinv₁ : NodeStateInv I L loc st₁ (Cwin (r + 1)) (eVwin r) (insert a eA₀) ovA :=
            ⟨hinv₀.hcr, hinv₀.hal_some, hinv₀.hal_none, hinv₀.heV, rfl, hinv₀.hov⟩
          obtain ⟨st₂, hrun₂, hinv₂⟩ := ih hnd_js (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            st₁ (insert a eA₀) hinv₁ (fun x hx b hxb hm => (Set.mem_insert_iff.mp hm).elim
              (fun hba => hj_not_js (π'.injective (hj.trans (hba ▸ hxb).symm) ▸ hx))
              (hnot x (List.mem_cons_of_mem _ hx) b hxb))
          have hset : insert a eA₀ ∪ {b | ∃ x ∈ js, π' x = Sum.inr b} =
              eA₀ ∪ {b | ∃ x ∈ j :: js, π' x = Sum.inr b} := by
            ext b; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
            constructor
            · rintro ((rfl | h) | ⟨x, hx, hxb⟩)
              · exact Or.inr ⟨j, Or.inl rfl, hj⟩
              · exact Or.inl h
              · exact Or.inr ⟨x, Or.inr hx, hxb⟩
            · rintro (h | ⟨x, rfl | hx, hxb⟩)
              · exact Or.inl (Or.inr h)
              · rw [hj] at hxb; exact Or.inl (Or.inl (Sum.inr.inj hxb.symm))
              · exact Or.inr ⟨x, hx, hxb⟩
          exact ⟨st₂, ⟨st₁, hstep, hrun₂⟩, hset ▸ hinv₂⟩
    dsimp only [winBlock]
    split_ifs with hr
    · let v := (exists_unique_var_with_varWindow π' r hr).choose
      have hv_win : varWindow π' (π'.symm (Sum.inl v)).val = r :=
        (exists_unique_var_with_varWindow π' r hr).choose_spec.1
      have hv_uniq := (exists_unique_var_with_varWindow π' r hr).choose_spec.2
      have hvar_loop : ∀ (k : ℕ) (stV : CarryState I L) (ovV : Option V), k ≤ maxD + 1 →
          (ovV = none ∨ ovV = some v) →
          NodeStateInv I L loc stV
            (Cwin r ∪ {p | win p.1 p.2 = r ∧ (match loc p.1 p.2 with | Sum.inr _ => True | Sum.inl _ => False)} ∪
              {p | win p.1 p.2 = r ∧ (match loc p.1 p.2 with | Sum.inl _ => True | Sum.inr _ => False) ∧
                k ≤ nodeDepth (L.tree p.1) (hL p.1) p.2})
            (eVwin r) (eAwin r) ovV →
          ∃ (stV' : CarryState I L) (ovV' : Option V),
            CarryRun I L stV ((List.range k).reverse.flatMap (varLevel r)) stV' ∧
            NodeStateInv I L loc stV' (Cwin (r + 1)) (eVwin r) (eAwin r) ovV' ∧
            (ovV' = none ∨ ovV' = some v) := by
        intro k
        induction k with
        | zero =>
          intro stV ovV _ hovV hinvV
          have hCeq : Cwin r ∪ {p | win p.1 p.2 = r ∧
              (match loc p.1 p.2 with | Sum.inr _ => True | Sum.inl _ => False)} ∪
              {p | win p.1 p.2 = r ∧ (match loc p.1 p.2 with | Sum.inl _ => True | Sum.inr _ => False) ∧
                0 ≤ nodeDepth (L.tree p.1) (hL p.1) p.2} = Cwin (r + 1) := by
            ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, Cwin, Nat.zero_le, and_true]
            cases loc p.1 p.2 <;> simp <;> omega
          exact ⟨stV, ovV, rfl, hCeq ▸ hinvV, hovV⟩
        | succ k ih =>
          intro stV ovV hk hovV hinvV
          rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.flatMap_cons]
          obtain ⟨st₁, ov₁, hrun₁, hinv₁, hov₁⟩ := carryRun_nodeList I L hL loc k (varNodes r k)
            (Finset.nodup_toList _) stV _ (eVwin r) (eAwin r) ovV (some v) hinvV hovV
            (fun p hp hm => by
              rcases (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2 with ⟨hw, hl, hd⟩
              rcases hm with (hlt | ⟨_, hl'⟩) | ⟨_, _, hge⟩
              · simp only [Cwin, Set.mem_ofPred_eq] at hlt; omega
              · cases hlp : loc p.1 p.2 <;> simp [hlp] at hl hl'
              · omega)
            (fun p hp => (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2.2.2)
            (fun p hp => (hanc p.1 p.2).1)
            (fun p hp c hc => by
              rcases (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2 with ⟨hw, _, hd⟩
              have hm_c := hmono p.1 c; rw [hc] at hm_c
              have hdepth_lt := nodeDepth_parent_lt (L.tree p.1) (hL p.1) c.2
              rw [hc, hd] at hdepth_lt
              refine ⟨?_, fun ha => ?_⟩
              · by_cases hlt : win p.1 c.1 < r
                · exact Or.inl (Or.inl hlt)
                · have hweq : win p.1 c.1 = r := by have := hm_c.1; omega
                  cases hlc : loc p.1 c.1 with
                  | inr h' => exact Or.inl (Or.inr ⟨hweq, by simp [hlc]⟩)
                  | inl u => exact Or.inr ⟨hweq, by simp [hlc], by dsimp only; omega⟩
              · have ha' := haux ⟨p.1, c⟩; dsimp only at ha'; rw [hc] at ha'
                simp only [eAwin, Set.mem_ofPred_eq] at ha; omega)
            (fun p hp ht => by
              rcases (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2 with ⟨hw, hl, hd⟩
              have hm_p := hmono p.1 ⟨p.2, ht⟩
              have hle : win p.1 p.2 ≤ win p.1 ((L.tree p.1).parent p.2) := hm_p.1
              have hdepth_lt := nodeDepth_parent_lt (L.tree p.1) (hL p.1) ht
              refine ⟨fun hm => ?_, fun ha => ?_, fun u hu => ?_⟩
              · rcases hm with (hlt | ⟨hweq, hlr⟩) | ⟨_, _, hge⟩
                · simp only [Cwin, Set.mem_ofPred_eq] at hlt; omega
                · cases hlp : loc p.1 p.2 with
                  | inr _ => simp [hlp] at hl
                  | inl w =>
                    cases hlp' : loc p.1 ((L.tree p.1).parent p.2) with
                    | inl _ => simp [hlp'] at hlr
                    | inr h' =>
                      have hlt' : win p.1 p.2 < win p.1 ((L.tree p.1).parent p.2) := hm_p.2 w h' hlp hlp'
                      dsimp only at hweq; omega
                · have hge' : k + 1 ≤ nodeDepth (L.tree p.1) (hL p.1) ((L.tree p.1).parent p.2) := hge
                  omega
              · have ha' := haux ⟨p.1, ⟨p.2, ht⟩⟩; dsimp only at ha'
                simp only [eAwin, Set.mem_ofPred_eq] at ha; omega
              · have hvw := hloc_win p.1 ((L.tree p.1).parent p.2) u hu
                simp only [eVwin, Set.mem_ofPred_eq]; omega)
            (fun p hp => by
              rcases (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2 with ⟨hw, hl, _⟩
              refine ⟨fun u hu => ⟨?_, ?_⟩, fun h' hh' => by simp [hh'] at hl⟩
              · have := hloc_win p.1 p.2 u hu; simp only [eVwin, Set.mem_ofPred_eq]; omega
              · have := hloc_win p.1 p.2 u hu; exact congrArg some (hv_uniq u (by omega)).symm)
          have hC_step : (Cwin r ∪ {p | win p.1 p.2 = r ∧
              (match loc p.1 p.2 with | Sum.inr _ => True | Sum.inl _ => False)} ∪
              {p | win p.1 p.2 = r ∧ (match loc p.1 p.2 with | Sum.inl _ => True | Sum.inr _ => False) ∧
                k + 1 ≤ nodeDepth (L.tree p.1) (hL p.1) p.2}) ∪ {p | p ∈ varNodes r k} =
              Cwin r ∪ {p | win p.1 p.2 = r ∧
                (match loc p.1 p.2 with | Sum.inr _ => True | Sum.inl _ => False)} ∪
                {p | win p.1 p.2 = r ∧ (match loc p.1 p.2 with | Sum.inl _ => True | Sum.inr _ => False) ∧
                  k ≤ nodeDepth (L.tree p.1) (hL p.1) p.2} := by
            ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, varNodes, Finset.mem_toList,
              Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ((h1 | ⟨hw, hl, hge⟩) | ⟨hw, hl, heq⟩)
              · exact Or.inl h1
              · exact Or.inr ⟨hw, hl, by omega⟩
              · exact Or.inr ⟨hw, hl, by omega⟩
            · rintro (h1 | ⟨hw, hl, hge⟩)
              · exact Or.inl (Or.inl h1)
              · by_cases heq : nodeDepth (L.tree p.1) (hL p.1) p.2 = k
                · exact Or.inr ⟨hw, hl, heq⟩
                · exact Or.inl (Or.inr ⟨hw, hl, by omega⟩)
          obtain ⟨st₂, ov₂, hrun₂, hinv₂, hov₂⟩ := ih st₁ ov₁ (by omega) hov₁ (hC_step ▸ hinv₁)
          exact ⟨st₂, ov₂, carryRun_append hrun₁ hrun₂, hinv₂, hov₂⟩
      have hvar_init : Cwin r ∪ {p | win p.1 p.2 = r ∧
          (match loc p.1 p.2 with | Sum.inr _ => True | Sum.inl _ => False)} ∪
          {p | win p.1 p.2 = r ∧ (match loc p.1 p.2 with | Sum.inl _ => True | Sum.inr _ => False) ∧
            maxD + 1 ≤ nodeDepth (L.tree p.1) (hL p.1) p.2} =
          Cwin r ∪ {p | win p.1 p.2 = r ∧
            (match loc p.1 p.2 with | Sum.inr _ => True | Sum.inl _ => False)} := by
        ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, or_iff_left_iff_imp]
        rintro ⟨_, _, hge⟩; have := hdepth_le p; omega
      obtain ⟨stV, ovV, hrunV, hinvV, hovV⟩ := hvar_loop (maxD + 1) stH none le_rfl (Or.inl rfl)
        (hvar_init.symm ▸ hinvH)
      obtain ⟨stA, hrunA, hinvA⟩ := hrun_aux stV ovV hinvV
      let stE : CarryState I L := ⟨stA.created, stA.activeLoc, insert v (eVwin r), stA.emittedA, none⟩
      have hstepE : CarryStep I L stA (CarryAction.emitVar v) stE := by
        refine ⟨by rw [hinvA.heV]; simp [eVwin, hv_win], hinvA.hov.symm ▸ hovV,
          fun h i hv_supp => by
            rw [hinvA.hcr]; have := hterm h i v hv_supp; simp [Cwin]; omega,
          fun a heq => ?_, rfl, rfl, by rw [hinvA.heV], rfl, rfl⟩
        by_cases h1 : ⟨a.1, a.2.1⟩ ∈ Cwin (r + 1)
        · by_cases h2 : ⟨a.1, (L.tree a.1).parent a.2.1⟩ ∈ Cwin (r + 1)
          · rw [hinvA.hal_none a (Or.inr h2)] at heq; cases heq
          · rw [hinvA.hal_some a h1 h2] at heq
            have hloc_v := Option.some.inj heq
            have hw_p := hloc_win a.1 ((L.tree a.1).parent a.2.1) v hloc_v
            exact h2 (by simp [Cwin]; omega)
        · rw [hinvA.hal_none a (Or.inl h1)] at heq; cases heq
      have heV_eq : insert v (eVwin r) = eVwin (r + 1) := by
        ext u; simp only [Set.mem_insert_iff, eVwin, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | hlt) <;> omega
        · intro hlt
          by_cases hlt' : varWindow π' (π'.symm (Sum.inl u)).val < r
          · exact Or.inr hlt'
          · exact Or.inl (hv_uniq u (by omega))
      have hinvE : NodeStateInv I L loc stE (Cwin (r + 1)) (eVwin (r + 1)) (eAwin (r + 1)) none :=
        ⟨hinvA.hcr, hinvA.hal_some, hinvA.hal_none, heV_eq, hinvA.heA, rfl⟩
      exact ⟨stE, carryRun_append (carryRun_append (carryRun_append hrunH hrunV) hrunA)
        ⟨stE, hstepE, rfl⟩, hinvE⟩
    · have hCeq : Cwin r ∪ {p | win p.1 p.2 = r ∧
          (match loc p.1 p.2 with | Sum.inr _ => True | Sum.inl _ => False)} = Cwin (r + 1) := by
        ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, Cwin]
        constructor
        · rintro (h | ⟨hw, _⟩) <;> omega
        · intro hlt
          by_cases hlt' : win p.1 p.2 < r
          · exact Or.inl hlt'
          · refine Or.inr ⟨by omega, ?_⟩
            cases hlp : loc p.1 p.2 with
            | inr _ => trivial
            | inl u =>
              have h1 := hloc_win p.1 p.2 u hlp
              have h2 := varWindow_var_lt π' u; omega
      obtain ⟨stA, hrunA, hinvA⟩ := hrun_aux stH none (hCeq ▸ hinvH)
      have heV_eq : eVwin r = eVwin (r + 1) := by
        ext u; simp only [eVwin, Set.mem_ofPred_eq]
        have hlt := varWindow_var_lt π' u; omega
      exact ⟨stA, carryRun_append hrunH hrunA, heV_eq ▸ hinvA⟩
  have hrun_all : ∀ k ≤ Fintype.card V + 1, ∃ stF : CarryState I L,
      CarryRun I L (CarryState.init I L) ((List.range k).flatMap winBlock) stF ∧
      NodeStateInv I L loc stF (Cwin k) (eVwin k) (eAwin k) none := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨CarryState.init I L, rfl, ⟨by ext p; simp [CarryState.init, Cwin],
        fun a h _ => by simp [Cwin] at h, fun _ _ => rfl,
        by ext v; simp [CarryState.init, eVwin], by ext a; simp [CarryState.init, eAwin], rfl⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨st₁, hrun₁, hinv₁⟩ := ih (by omega)
      obtain ⟨st₂, hrun₂, hinv₂⟩ := hrun_window k st₁ (by omega) hinv₁
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact ⟨st₂, carryRun_append hrun₁ hrun₂, hinv₂⟩
  obtain ⟨stF, hrunF, hinvF⟩ := hrun_all (Fintype.card V + 1) le_rfl
  have hem_win : ∀ r : ℕ, carryTraceEmitted (winBlock r) = (winIdx r).map π' := by
    intro r
    have hhub_nil : carryTraceEmitted (((List.range (maxD + 1)).reverse).flatMap (hubLevel r)) = [] := by
      refine carryTraceEmitted_eq_nil_of_no_emit _ fun a ha => ?_
      rcases List.mem_flatMap.mp ha with ⟨d, _, hd⟩
      rcases List.mem_flatMap.mp hd with ⟨p, _, hp⟩
      exact hnb_no_emit p.1 p.2 a hp
    have hvar_nil : carryTraceEmitted (((List.range (maxD + 1)).reverse).flatMap (varLevel r)) = [] := by
      refine carryTraceEmitted_eq_nil_of_no_emit _ fun a ha => ?_
      rcases List.mem_flatMap.mp ha with ⟨d, _, hd⟩
      rcases List.mem_flatMap.mp hd with ⟨p, _, hp⟩
      exact hnb_no_emit p.1 p.2 a hp
    have haux_em : carryTraceEmitted (winAux r) =
        ((winIdx r).filter fun j => match π' j with | Sum.inr _ => true | Sum.inl _ => false).map π' := by
      suffices ∀ l : List (Fin (Fintype.card (V ⊕ AuxVar L))),
          carryTraceEmitted (l.filterMap fun j => match π' j with
            | Sum.inr a => some (CarryAction.emitAux a) | Sum.inl _ => none) =
          (l.filter fun j => match π' j with | Sum.inr _ => true | Sum.inl _ => false).map π' from this _
      intro l
      induction l with
      | nil => rfl
      | cons j js ih =>
        cases hj : π' j with
        | inl v => simpa [List.filterMap_cons, List.filter_cons, hj] using ih
        | inr a => simpa [List.filterMap_cons, List.filter_cons, hj, carryTraceEmitted] using ih
    have hsplit := winIndices_split_last π' r
    dsimp only [winBlock]
    split_ifs with hr
    · rw [carryTraceEmitted_append, carryTraceEmitted_append, carryTraceEmitted_append,
        hhub_nil, hvar_nil, haux_em]
      simp only [List.nil_append, carryTraceEmitted]
      simp only [hr, ↓reduceDIte] at hsplit
      change ((winIdx r).filter fun j => match π' j with | Sum.inr _ => true | Sum.inl _ => false).map π' ++
          [Sum.inl (exists_unique_var_with_varWindow π' r hr).choose] = (winIdx r).map π'
      have hsplit' : winIdx r =
          (winIdx r).filter (fun j => match π' j with | Sum.inr _ => true | Sum.inl _ => false) ++
          [π'.symm (Sum.inl (exists_unique_var_with_varWindow π' r hr).choose)] := hsplit
      conv_rhs => rw [hsplit', List.map_append, List.map_singleton, π'.apply_symm_apply]
    · rw [carryTraceEmitted_append, hhub_nil, List.nil_append, haux_em]
      simp only [hr, ↓reduceDIte] at hsplit
      have hsplit' : winIdx r =
          (winIdx r).filter (fun j => match π' j with | Sum.inr _ => true | Sum.inl _ => false) := hsplit
      rw [← hsplit']
  have hem_all : carryTraceEmitted (causalTraceBuilder I L hL π' loc win) =
      (List.finRange (Fintype.card (V ⊕ AuxVar L))).map π' := by
    change carryTraceEmitted ((List.range (Fintype.card V + 1)).flatMap winBlock) = _
    rw [carryTraceEmitted_flatMap, List.flatMap_congr (fun r _ => hem_win r),
      ← List.map_flatMap, list_partition_by_mono_nat (fun j => varWindow π' j.val) (Fintype.card V)
        (List.finRange _) ((List.pairwise_lt_finRange _).imp fun h => varWindow_mono π' (Nat.le_of_lt h))
        (fun j _ => varWindow_le_card π' j.val)]
  have hvalid : ValidCarryTrace I L π' (causalTraceBuilder I L hL π' loc win) := by
    refine ⟨stF, hrunF, fun h t => ?_, fun a => ?_, fun v => ?_, fun a => ?_, hinvF.hov, hem_all⟩
    · rw [hinvF.hcr]; have := (hanc h t).2; simp [Cwin]; omega
    · exact hinvF.hal_none a (Or.inr (by have := (hanc a.1 ((L.tree a.1).parent a.2.1)).2; simp [Cwin]; omega))
    · rw [hinvF.heV]; have := varWindow_var_lt π' v; simp [eVwin]; omega
    · rw [hinvF.heA]; have := varWindow_le_card π' (π'.symm (Sum.inr a)).val; simp [eAwin]; omega
  refine ⟨hvalid, fun h t tIdxs cs l hmem => ?_, fun h a tgt hmem => ?_⟩
  · obtain ⟨hT, hC⟩ := carryRun_createNode_spec hrunF hmem
    have hndC : cs.Nodup := by
      have hrun_nd : ∀ {st st' : CarryState I L} {acts : List (CarryAction I L)},
          CarryRun I L st acts st' → CarryAction.createNode h t tIdxs cs l ∈ acts → cs.Nodup := by
        intro st st' acts hr hm
        induction acts generalizing st with
        | nil => cases hm
        | cons x xs ih =>
          rcases hr with ⟨st₁, hs, hrest⟩
          rcases List.mem_cons.mp hm with rfl | ht'
          · exact hs.2.2.2.1
          · exact ih hrest ht'
      exact hrun_nd hrunF hmem
    exact ⟨hndC, hC⟩
  · change CarryAction.carry h a tgt ∈ (List.range (Fintype.card V + 1)).flatMap winBlock at hmem
    rcases List.mem_flatMap.mp hmem with ⟨r, _, hr_mem⟩
    dsimp only [winBlock] at hr_mem
    split_ifs at hr_mem with hr
    · rcases List.mem_append.mp hr_mem with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · rcases List.mem_flatMap.mp h1 with ⟨d, _, hd⟩
            rcases List.mem_flatMap.mp hd with ⟨p, _, hp⟩
            exact hnb_carry p.1 p.2 _ hp h a tgt rfl
          · rcases List.mem_flatMap.mp h2 with ⟨d, _, hd⟩
            rcases List.mem_flatMap.mp hd with ⟨p, _, hp⟩
            exact hnb_carry p.1 p.2 _ hp h a tgt rfl
        · rcases List.mem_filterMap.mp h3 with ⟨j, _, hj⟩
          cases hπ : π' j with
          | inl _ => simp [hπ] at hj
          | inr _ => simp [hπ] at hj
      · rcases List.mem_singleton.mp h4 with h4'; cases h4'
    · rcases List.mem_append.mp hr_mem with h1 | h2
      · rcases List.mem_flatMap.mp h1 with ⟨d, _, hd⟩
        rcases List.mem_flatMap.mp hd with ⟨p, _, hp⟩
        exact hnb_carry p.1 p.2 _ hp h a tgt rfl
      · rcases List.mem_filterMap.mp h2 with ⟨j, _, hj⟩
        cases hπ : π' j with
        | inl _ => simp [hπ] at hj
        | inr _ => simp [hπ] at hj

/-- **Main Theorem 3c(ii):** Constructive strictly online stateful `CarryTrace` realizability for
every valid `(I, L)` and every causally compatible elimination ordering `π'`. -/
theorem mainTheorem3c_universal (V K : Type) [Fintype V] [Fintype K]
    (I : CouplingInstance V K) (L : PartialSumLifting I)
    (π' : EliminationOrdering (V ⊕ AuxVar L))
    (_hI : I.Valid) (hL : L.Valid) (hcausal : IsCausalCarryOrder I L π') :
    ∃ actions : List (CarryAction I L),
      ValidCarryTrace I L π' actions ∧
      carryTraceGraph I L actions = liftedGraph I L ∧
      elimWidth (carryTraceGraph I L actions) π' = elimWidth (liftedGraph I L) π' := by
  rcases hcausal with ⟨loc, win, hanc, hloc_win, hterm, hmono, haux⟩
  have hspec := causalTraceBuilder_spec I L hL π' loc win hanc hloc_win hterm hmono haux
  have hgeq := carryTraceGraph_eq_liftedGraph_of_valid I L π' _ hspec.1
  exact ⟨causalTraceBuilder I L hL π' loc win, hspec.1, hgeq, by rw [hgeq]⟩

/-- **Main Theorem 3c(i):** Constructive strictly online 1-child leaf-to-leaf `CarryTrace` closing
the star gap to optimal lifted width `k + 2` for all `1 ≤ k`, `max 3 (k + 1) ≤ m`. -/
theorem mainTheorem3c_star (k m : ℕ) (hk : 1 ≤ k) (hm : max 3 (k + 1) ≤ m) :
    ∃ (L : PartialSumLifting (starInstance m k))
      (π' : EliminationOrdering (StarVert m ⊕ AuxVar L))
      (actions : List (CarryAction (starInstance m k) L)),
      L.Valid ∧ ValidCarryTrace (starInstance m k) L π' actions ∧
      IsOneChildLeafCarry actions ∧
      carryTraceGraph (starInstance m k) L actions = liftedGraph (starInstance m k) L ∧
      elimWidth (liftedGraph (starInstance m k) L) π' = k + 2 := by
  have hm2 : 2 ≤ m := by have := le_trans (le_max_left 3 (k + 1)) hm; omega
  let L := starRunningLifting m k hm2
  let π' := starRunningOrdering m k hm2
  have hL : L.Valid := starRunningLifting_valid m k hm2
  let loc : (h : Fin k) → Fin (L.tree h).numNodes → StarVert m ⊕ Fin k :=
    fun _ t => Sum.inl (starLeaf t)
  let win : (h : Fin k) → Fin (L.tree h).numNodes → ℕ := fun _ t => t.val
  have hleaf_inj : Function.Injective (starLeaf : Fin m → StarVert m) := fun _ _ h => Sum.inr.inj h
  have hvw_leaf : ∀ j : Fin m, varWindow π' (π'.symm (Sum.inl (starLeaf j))).val = j.val := by
    intro j
    have hj_lt : j.val < m := j.isLt
    rw [starRunningOrdering_symm_val]
    have hset : (Finset.univ.filter fun v : StarVert m =>
        (π'.symm (Sum.inl v)).val < starRunningPos m k hm2 (Sum.inl (starLeaf j))) =
        (Finset.univ.filter fun i : Fin m => i.val < j.val).image starLeaf := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [starRunningOrdering_symm_val]
      cases v with
      | inl u =>
        cases u; simp only [starRunningPos, starLeaf, reduceCtorEq, and_false, exists_false, iff_false, not_lt]
        have := Nat.mul_le_mul_right (k + 1) (show j.val ≤ m - 1 by omega); omega
      | inr i =>
        simp only [starRunningPos, starLeaf, Sum.inr.injEq, exists_eq_right]
        exact ⟨fun h => Nat.lt_of_mul_lt_mul_right h, fun h => Nat.mul_lt_mul_of_pos_right h (by omega)⟩
    rw [varWindow, hset, Finset.card_image_of_injective _ hleaf_inj]
    have hcard : (Finset.univ.filter fun i : Fin m => i.val < j.val).card = j.val := by
      have : (Finset.univ.filter fun i : Fin m => i.val < j.val) =
          (Finset.range j.val).attach.image fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) j.isLt⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun hi => ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨a, ha, heq⟩ => heq ▸ ha⟩
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    exact hcard
  have hvw_center : varWindow π' (π'.symm (Sum.inl (starCenter : StarVert m))).val = m := by
    rw [starRunningOrdering_symm_val]
    have hset : (Finset.univ.filter fun v : StarVert m =>
        (π'.symm (Sum.inl v)).val < starRunningPos m k hm2 (Sum.inl starCenter)) =
        Finset.univ.image (starLeaf : Fin m → StarVert m) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [starRunningOrdering_symm_val]
      cases v with
      | inl u =>
        cases u; simp only [starRunningPos, starCenter, starLeaf, reduceCtorEq, exists_false, iff_false, not_lt]
        exact le_rfl
      | inr i =>
        have hi_lt : i.val < m := i.isLt
        simp only [starRunningPos, starCenter, starLeaf, Sum.inr.injEq, exists_eq, iff_true]
        have := Nat.mul_le_mul_right (k + 1) (show i.val ≤ m - 1 by omega); omega
    rw [varWindow, hset, Finset.card_image_of_injective _ hleaf_inj,
      Finset.card_univ, Fintype.card_fin]
  have hvw_aux : ∀ a : AuxVar L,
      varWindow π' (π'.symm (Sum.inr a)).val = a.2.1.val + 1 := by
    rintro ⟨h, ⟨t, ht⟩⟩
    rw [starRunningOrdering_symm_val]
    have hh_lt : h.val < k := h.isLt
    have ht_lt : t.val < m := t.isLt
    have ht_ne : t.val ≠ m - 1 := fun he => ht (Fin.ext he)
    have hset : (Finset.univ.filter fun v : StarVert m =>
        (π'.symm (Sum.inl v)).val < starRunningPos m k hm2 (Sum.inr ⟨h, ⟨t, ht⟩⟩)) =
        (Finset.univ.filter fun i : Fin m => i.val < t.val + 1).image starLeaf := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [starRunningOrdering_symm_val]
      cases v with
      | inl u =>
        cases u; simp only [starRunningPos, starLeaf, reduceCtorEq, and_false, exists_false, iff_false, not_lt]
        have hmul := Nat.mul_le_mul_right (k + 1) (show t.val + 1 ≤ m - 1 by omega)
        rw [Nat.add_mul, one_mul] at hmul; omega
      | inr i =>
        simp only [starRunningPos, starLeaf, Sum.inr.injEq, exists_eq_right]
        constructor
        · intro hlt; by_contra hge
          have hmul := Nat.mul_le_mul_right (k + 1) (show t.val + 1 ≤ i.val by omega)
          rw [Nat.add_mul, one_mul] at hmul; omega
        · intro hlt
          have hmul := Nat.mul_le_mul_right (k + 1) (show i.val ≤ t.val by omega); omega
    rw [varWindow, hset, Finset.card_image_of_injective _ hleaf_inj]
    have hcard : (Finset.univ.filter fun i : Fin m => i.val < t.val + 1).card = t.val + 1 := by
      have : (Finset.univ.filter fun i : Fin m => i.val < t.val + 1) =
          (Finset.range (t.val + 1)).attach.image fun x =>
            ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) (by omega)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun hi => ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨a, ha, heq⟩ => heq ▸ ha⟩
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    exact hcard
  have hspec := causalTraceBuilder_spec (starInstance m k) L hL π' loc win
    (fun h t => by
      have ht_lt : t.val < m := t.isLt
      have hcardV : Fintype.card (StarVert m) = 1 + m := by simp [StarVert]
      refine ⟨Or.inl ⟨starLeaf t, ⟨t.val + 1, by rw [star_terms_length]; omega⟩,
        by apply Fin.ext; simp [L, starRunningLifting, starRunningTree],
        ?_, rfl⟩, by dsimp only [win]; omega⟩
      rw [List.get_eq_getElem]
      simp [starInstance, linearTerm, starLeaf]; rfl)
    (fun h t v hv => by cases hv; exact (hvw_leaf t).symm)
    (fun h i u hu => by
      by_cases hi0 : i.val = 0
      · have hget : ((starInstance m k).terms h).get i = linearTerm starCenter := by
          rw [List.get_eq_getElem]; simp [starInstance, hi0]
        rw [hget] at hu; have hu_eq : u = starCenter := by simpa [linearTerm] using hu
        subst hu_eq; rw [hvw_center]
        have : ((L.tree h).assign i).val = m - 1 := by simp [L, starRunningLifting, starRunningTree, hi0]
        dsimp only [win]; omega
      · have hi_lt : i.val - 1 < m := by have := lt_of_lt_of_eq i.isLt (star_terms_length m k h); omega
        have hget : ((starInstance m k).terms h).get i = linearTerm (starLeaf ⟨i.val - 1, hi_lt⟩) := by
          rw [List.get_eq_getElem]
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          have hjm : j < m := by omega
          have hidx : (⟨i.val - 1, hi_lt⟩ : Fin m) = ⟨j, hjm⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]; simp [starInstance, hj]
        rw [hget] at hu
        have hu_eq : u = starLeaf ⟨i.val - 1, hi_lt⟩ := by simpa [linearTerm] using hu
        subst hu_eq; rw [hvw_leaf]
        have : ((L.tree h).assign i).val = i.val - 1 := by simp [L, starRunningLifting, starRunningTree, hi0]
        dsimp only [win]; omega)
    (fun h c => by
      have hc_lt : c.1.val < m := c.1.isLt
      have hc_ne : c.1.val ≠ m - 1 := fun he => c.2 (Fin.ext he)
      have hpar : ((L.tree h).parent c.1).val = c.1.val + 1 := by
        simp [L, starRunningLifting, starRunningTree, show c.1.val + 1 < m by omega]
      exact ⟨by dsimp only [win]; omega, fun _ _ _ h2 => by cases h2⟩)
    (fun a => by
      rcases a with ⟨h, c⟩
      rw [hvw_aux ⟨h, c⟩]
      have hc_lt : c.1.val < m := c.1.isLt
      have hc_ne : c.1.val ≠ m - 1 := fun he => c.2 (Fin.ext he)
      have hpar : ((L.tree h).parent c.1).val = c.1.val + 1 := by
        simp [L, starRunningLifting, starRunningTree, show c.1.val + 1 < m by omega]
      dsimp only [win]; omega)
  have h1c : IsOneChildLeafCarry (causalTraceBuilder (starInstance m k) L hL π' loc win) := by
    refine ⟨fun h t tIdxs cs l hmem => ?_, fun h a tgt hmem => ?_⟩
    · obtain ⟨hnd, hiff⟩ := hspec.2.1 h t tIdxs cs l hmem
      by_contra hgt
      have hlen2 : 2 ≤ cs.length := by omega
      cases hcs : cs with
      | nil => rw [hcs] at hlen2; simp at hlen2
      | cons c₁ rest =>
        cases rest with
        | nil => rw [hcs] at hlen2; simp at hlen2
        | cons c₂ _ =>
          rw [hcs] at hnd
          have hne : c₁ ≠ c₂ := fun he => (List.nodup_cons.mp hnd).1 (he ▸ List.mem_cons_self)
          have hp1 := (hiff c₁).mp (hcs ▸ List.mem_cons_self)
          have hp2 := (hiff c₂).mp (hcs ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have h1_lt : c₁.1.val + 1 < m := by
            have hlt1 : c₁.1.val < m := c₁.1.isLt
            have hne1 : c₁.1.val ≠ m - 1 := fun he => c₁.2 (Fin.ext he)
            omega
          have h2_lt : c₂.1.val + 1 < m := by
            have hlt2 : c₂.1.val < m := c₂.1.isLt
            have hne2 : c₂.1.val ≠ m - 1 := fun he => c₂.2 (Fin.ext he)
            omega
          have hv1 : c₁.1.val + 1 = t.val := by
            have := congrArg Fin.val hp1; simpa [L, starRunningLifting, starRunningTree, h1_lt] using this
          have hv2 : c₂.1.val + 1 = t.val := by
            have := congrArg Fin.val hp2; simpa [L, starRunningLifting, starRunningTree, h2_lt] using this
          exact hne (Subtype.ext (Fin.ext (by omega)))
    · exact ⟨(L.tree h).parent a.1, hspec.2.2 h a tgt hmem⟩
  have hgeq := carryTraceGraph_eq_liftedGraph_of_valid (starInstance m k) L π' _ hspec.1
  exact ⟨L, π', causalTraceBuilder (starInstance m k) L hL π' loc win, hL, hspec.1, h1c, hgeq,
    elimWidth_starRunning_eq k m hk hm⟩

/-! ### 3. Assembly of `MainTheorem3Spec` -/

/-- Complete machine-checked proof of **`MainTheorem3Spec`** (`Open Problem 2`). -/
theorem mainTheorem3_proof : MainTheorem3Spec :=
  ⟨mainTheorem3a, mainTheorem3b_alg1_gcl, mainTheorem3b_eegl,
   mainTheorem3c_star, mainTheorem3c_universal⟩

end

end LiftedTreewidth
