module

public import LiftedTreewidth.Star
/-!
# Module 11: `Alg. 1` Star Barrier, Inductive `EEGLDecomposition` & `CarryTrace` (`LiftedTreewidth/StarCarry.lean`)

Proves:
- **Main Theorem 3b(i) (universal `Alg. 1` lower bound & `GCL` equality):**
  for all `2 ≤ k` and `k + 1 ≤ m`, every `Alg1Execution` on `starInstance m k` has
  `elimWidth ≥ min (m + 1) (2 * k)`, and `GCLExecution` attains `min (m + 1) (2 * k)`.
- **Main Theorem 3b(ii) (inductive `EEGLDecomposition` `H_k^{+1}`-minor barrier):**
  for all `max (k + 4) (2 * k + 3) ≤ m`, every valid `EEGLDecomposition` of
  `hubGraph (starInstance m (k + 2))` with `MaxBoundaryLe (2 * k + 3)` forces an
  `H_{k+2}^{+1}`-triangle-overlay minor in `eeglFilledGraph`, hence treewidth `≥ 2 * k + 4`.
- **Main Theorem 3c (`CarryTrace` resolution):**
  (i) 1-child leaf-to-leaf carry closure on `starInstance m k` attaining `elimWidth = k + 2`;
  (ii) constructive `CarryTrace` realizability for causally compatible `(I, L, π')` (`IsCausalCarryOrder`).
- Assembles **`mainTheorem3_proof : MainTheorem3Spec`**.
-/

namespace LiftedTreewidth

@[expose] public section

open Finset SimpleGraph

/-! ### 1. Helper: Prefix-Leaf Evolution in `Alg1Execution` on `starInstance m k` -/

/-- Canonical hub-plus-center separator `S_hub := {c} ∪ {z_0, ..., z_{k-1}}` of `hubGraph (starInstance m k)`. -/
def starHubSet (m k : ℕ) : Finset (StarVert m ⊕ Fin k) :=
  insert (Sum.inl starCenter) (Finset.univ.image Sum.inr)

theorem mem_starHubSet_iff {m k : ℕ} (x : StarVert m ⊕ Fin k) :
    x ∈ starHubSet m k ↔ x = Sum.inl starCenter ∨ ∃ h : Fin k, x = Sum.inr h := by
  simp [starHubSet, eq_comm]

theorem starLeaf_notMem_starHubSet {m k : ℕ} (i : Fin m) :
    Sum.inl (starLeaf i) ∉ starHubSet m k := by
  simp [starHubSet, starCenter, starLeaf]

/-- Explicit 2-step / 3-step / 4-step fill-in helper via `elimGraph_adj_iff_walk`. -/
theorem elimGraph_adj_of_walk2 {W : Type*} {N : ℕ} {G : SimpleGraph W} {π : Fin N ≃ W}
    {T : ℕ} (hT : T ≤ N) {x y z : W}
    (hxT : T ≤ (π.symm x).val) (hyT : T ≤ (π.symm y).val) (hxy : x ≠ y)
    (hzT : (π.symm z).val < T) (hxz : G.Adj x z) (hzy : G.Adj z y) :
    (elimGraph G π T).Adj x y := by
  rw [elimGraph_adj_iff_walk G π hT]
  refine ⟨hxT, hyT, hxy, Walk.cons hxz (Walk.cons hzy Walk.nil), fun w hw => ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr hzT)
  · exact Or.inr (Or.inl rfl)

theorem elimGraph_adj_of_walk3 {W : Type*} {N : ℕ} {G : SimpleGraph W} {π : Fin N ≃ W}
    {T : ℕ} (hT : T ≤ N) {x y z₁ z₂ : W}
    (hxT : T ≤ (π.symm x).val) (hyT : T ≤ (π.symm y).val) (hxy : x ≠ y)
    (hz₁ : (π.symm z₁).val < T) (hz₂ : (π.symm z₂).val < T)
    (h1 : G.Adj x z₁) (h2 : G.Adj z₁ z₂) (h3 : G.Adj z₂ y) :
    (elimGraph G π T).Adj x y := by
  rw [elimGraph_adj_iff_walk G π hT]
  refine ⟨hxT, hyT, hxy, Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)), fun w hw => ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr hz₁)
  · exact Or.inr (Or.inr hz₂)
  · exact Or.inr (Or.inl rfl)

theorem elimGraph_adj_of_walk4 {W : Type*} {N : ℕ} {G : SimpleGraph W} {π : Fin N ≃ W}
    {T : ℕ} (hT : T ≤ N) {x y z₁ z₂ z₃ : W}
    (hxT : T ≤ (π.symm x).val) (hyT : T ≤ (π.symm y).val) (hxy : x ≠ y)
    (hz₁ : (π.symm z₁).val < T) (hz₂ : (π.symm z₂).val < T) (hz₃ : (π.symm z₃).val < T)
    (h1 : G.Adj x z₁) (h2 : G.Adj z₁ z₂) (h3 : G.Adj z₂ z₃) (h4 : G.Adj z₃ y) :
    (elimGraph G π T).Adj x y := by
  rw [elimGraph_adj_iff_walk G π hT]
  refine ⟨hxT, hyT, hxy,
    Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil))), fun w hw => ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr hz₁)
  · exact Or.inr (Or.inr hz₂)
  · exact Or.inr (Or.inr hz₃)
  · exact Or.inr (Or.inl rfl)

theorem elimGraph_adj_of_direct {W : Type*} {N : ℕ} {G : SimpleGraph W} {π : Fin N ≃ W}
    {T : ℕ} (hT : T ≤ N) {x y : W}
    (hxT : T ≤ (π.symm x).val) (hyT : T ≤ (π.symm y).val) (hxy : G.Adj x y) :
    (elimGraph G π T).Adj x y := by
  rw [elimGraph_adj_iff_walk G π hT]
  refine ⟨hxT, hyT, hxy.ne, Walk.cons hxy Walk.nil, fun w hw => ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- Any `MergeReduce` on a singleton list `[p]` forces `merged = p` and `emitted = []`. -/
theorem mergeReduce_singleton_eq {V K : Type*} [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {L : PartialSumLifting I} {closeH : Option K}
    {p merged : PieceState I L} {emitted : List (AuxVar L)}
    (h : MergeReduce I L closeH [p] merged emitted) :
    merged = p ∧ emitted = [] := by
  rcases h with ⟨steps, state, em, hs0, hsend, hst, hem_eq⟩
  have hlen : ∀ j : ℕ, (hj : j ≤ steps) → (state ⟨j, Nat.lt_succ_of_le hj⟩).length + j = 1 := by
    intro j
    induction j with
    | zero => intro _; rw [hs0]; rfl
    | succ j ih =>
      intro hj
      have hprev := ih (Nat.le_of_succ_le hj)
      rcases hst ⟨j, by omega⟩ with ⟨p₁, p₂, mg, rest, hp1, hp2, _⟩
      have hl1 := hp1.length_eq
      have hl2 := hp2.length_eq
      have h1 : (state ⟨j, by omega⟩).length = rest.length + 2 := by simpa using hl1
      have h2 : (state ⟨j + 1, Nat.lt_succ_of_le hj⟩).length = rest.length + 1 := by simpa using hl2
      omega
  have hst0 : steps = 0 := by
    have := hlen steps le_rfl
    rw [hsend] at this; simp at this; omega
  subst hst0
  have hEq : [p] = [merged] := hs0.symm.trans hsend
  exact ⟨(List.cons.inj hEq).1.symm, by simp [hem_eq]⟩

/-- Length invariant of `MergeReduce`: `steps + 1 = ps.length`. -/
theorem mergeReduce_steps_eq {V K : Type*} [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {L : PartialSumLifting I} {closeH : Option K}
    {ps : List (PieceState I L)} {merged : PieceState I L}
    {steps : ℕ} {state : Fin (steps + 1) → List (PieceState I L)}
    {em : Fin steps → List (AuxVar L)}
    (hs0 : state ⟨0, Nat.zero_lt_succ steps⟩ = ps)
    (hsend : state ⟨steps, Nat.lt_succ_self steps⟩ = [merged])
    (hst : ∀ j : Fin steps,
      ∃ (p₁ p₂ m : PieceState I L) (rest : List (PieceState I L)),
        (state j.castSucc).Perm (p₁ :: p₂ :: rest) ∧
        (state j.succ).Perm (m :: rest) ∧
        ValidMergeStep I L (if j.val + 1 = steps then closeH else none) p₁ p₂ m (em j)) :
    steps + 1 = ps.length := by
  have hlen : ∀ j : ℕ, (hj : j ≤ steps) →
      (state ⟨j, Nat.lt_succ_of_le hj⟩).length + j = ps.length := by
    intro j
    induction j with
    | zero => intro _; rw [hs0]; simp
    | succ j ih =>
      intro hj
      have hprev := ih (Nat.le_of_succ_le hj)
      rcases hst ⟨j, by omega⟩ with ⟨p₁, p₂, mg, rest, hp1, hp2, _⟩
      have hl1 := hp1.length_eq
      have hl2 := hp2.length_eq
      have h1 : (state ⟨j, by omega⟩).length = rest.length + 2 := by simpa using hl1
      have h2 : (state ⟨j + 1, Nat.lt_succ_of_le hj⟩).length = rest.length + 1 := by simpa using hl2
      omega
  have := hlen steps le_rfl
  rw [hsend] at this; simp at this; omega

/-- Leaf-prefix invariant for any `Alg1Execution` on `starInstance m k`: if the first `r` steps of
`π` are all leaves `starLeaf (lf t)` (`t : Fin r`) and step `r` is in `starHubSet m k`, then:
- for every `t < r`, `stepEmit t = [Sum.inl (starLeaf (lf t))]`,
- `pieces r` is a list of `r` pieces `[P (r-1), ..., P 0]` (i.e. `Perm ((List.finRange r).map P)`),
- each `P t` has `boundary = starHubSet m k` and for every `h : Fin k`, `P t` carries a node `n t h`
  adjacent to `Sum.inl (starLeaf (lf t))` in `liftedGraph`. -/
theorem star_alg1_leaf_prefix {m k : ℕ}
    (π : EliminationOrdering (StarVert m ⊕ Fin k))
    (L : PartialSumLifting (starInstance m k))
    (pieces : Fin (Fintype.card (StarVert m ⊕ Fin k) + 1) →
      List (PieceState (starInstance m k) L))
    (stepEmit : Fin (Fintype.card (StarVert m ⊕ Fin k)) → List (StarVert m ⊕ AuxVar L))
    (h0 : pieces ⟨0, Nat.zero_lt_succ _⟩ = [])
    (hleaf_step : ∀ (s : Fin (Fintype.card (StarVert m ⊕ Fin k))) (x : StarVert m),
      π s = Sum.inl x →
      (pieces s.castSucc).filter (fun p => π s ∈ p.boundary) = [] →
      ∃ acc' : PieceState (starInstance m k) L,
        stepEmit s = [Sum.inl x] ∧
        (∀ h : Fin k,
          (∃ i : Fin ((starInstance m k).terms h).length,
            x ∈ (((starInstance m k).terms h).get i).supp ∧
            s.val < (π.symm (Sum.inr h)).val ∧
            ∀ u ∈ (((starInstance m k).terms h).get i).supp, s.val ≤ (π.symm (Sum.inl u)).val) →
          ∃ nd : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root},
            acc'.sums h = some nd ∧
            ∀ i : Fin ((starInstance m k).terms h).length,
              x ∈ (((starInstance m k).terms h).get i).supp →
              (∀ u ∈ (((starInstance m k).terms h).get i).supp, s.val ≤ (π.symm (Sum.inl u)).val) →
              (L.tree h).assign i = nd.1) ∧
        (∀ u : StarVert m ⊕ Fin k, u ∈ acc'.boundary ↔
          u ≠ Sum.inl x ∧ s.val < (π.symm u).val ∧ (hubGraph (starInstance m k)).Adj (Sum.inl x) u) ∧
        (acc'.boundary.Nonempty →
          pieces s.succ = acc' :: (pieces s.castSucc).filter (fun p => π s ∉ p.boundary)))
    (r : ℕ) (hr : r ≤ Fintype.card (StarVert m ⊕ Fin k))
    (hleaf : ∀ t : Fin r, ∃ i : Fin m, π ⟨t.val, by omega⟩ = Sum.inl (starLeaf i))
    (hhub_ge : ∀ x ∈ starHubSet m k, r ≤ (π.symm x).val) :
    ∃ (lf : Fin r → Fin m) (P : Fin r → PieceState (starInstance m k) L),
      (∀ t : Fin r, π ⟨t.val, by omega⟩ = Sum.inl (starLeaf (lf t))) ∧
      (∀ t : Fin r, stepEmit ⟨t.val, by omega⟩ = [Sum.inl (starLeaf (lf t))]) ∧
      (pieces ⟨r, Nat.lt_succ_of_le hr⟩).Perm ((List.finRange r).map P) ∧
      (∀ t : Fin r, (P t).boundary = starHubSet m k) ∧
      (∀ (t : Fin r) (h : Fin k),
        ∃ n : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root},
          (P t).sums h = some n ∧
          (liftedGraph (starInstance m k) L).Adj (Sum.inl (starLeaf (lf t))) (Sum.inr ⟨h, n⟩)) := by
  classical
  let n := Fintype.card (StarVert m ⊕ Fin k)
  let lf : Fin r → Fin m := fun t => (hleaf t).choose
  have hlf : ∀ t : Fin r, π ⟨t.val, by omega⟩ = Sum.inl (starLeaf (lf t)) :=
    fun t => (hleaf t).choose_spec
  have hind : ∀ t : ℕ, (ht : t ≤ r) →
      ∃ P : Fin t → PieceState (starInstance m k) L,
        (∀ j : Fin t, stepEmit ⟨j.val, by omega⟩ = [Sum.inl (starLeaf (lf ⟨j.val, by omega⟩))]) ∧
        (pieces ⟨t, by omega⟩).Perm ((List.finRange t).map P) ∧
        (∀ j : Fin t, (P j).boundary = starHubSet m k) ∧
        (∀ (j : Fin t) (h : Fin k),
          ∃ nd : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root},
            (P j).sums h = some nd ∧
            (liftedGraph (starInstance m k) L).Adj
              (Sum.inl (starLeaf (lf ⟨j.val, by omega⟩))) (Sum.inr ⟨h, nd⟩)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, by rw [h0]; simp,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ t ih =>
      intro ht
      obtain ⟨Pprev, hemit_p, hperm_p, hbd_p, hsum_p⟩ := ih (Nat.le_of_succ_le ht)
      let st : Fin n := ⟨t, by omega⟩
      have hst_succ : (⟨t + 1, by omega⟩ : Fin (n + 1)) = st.succ := Fin.ext rfl
      have hpi_st : π st = Sum.inl (starLeaf (lf ⟨t, ht⟩)) := hlf ⟨t, ht⟩
      have hall_bd : ∀ p ∈ pieces st.castSucc, p.boundary = starHubSet m k := by
        intro p hp
        have hp' := hperm_p.subset hp
        rcases List.mem_map.mp hp' with ⟨j, _, rfl⟩
        exact hbd_p j
      have hadj_nil : (pieces st.castSucc).filter (fun p => π st ∈ p.boundary) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp; simp only [decide_eq_true_eq, hall_bd p hp, hpi_st]
        exact starLeaf_notMem_starHubSet _
      have hstay_eq : (pieces st.castSucc).filter (fun p => π st ∉ p.boundary) = pieces st.castSucc := by
        rw [List.filter_eq_self]
        intro p hp; simp only [decide_eq_true_eq, hall_bd p hp, hpi_st]
        exact starLeaf_notMem_starHubSet _
      rcases hleaf_step st (starLeaf (lf ⟨t, ht⟩)) hpi_st hadj_nil with
        ⟨acc', hstep_t, hact, hbd, hnext⟩
      have hacc'_bd : acc'.boundary = starHubSet m k := by
        ext u
        rw [hbd u, mem_starHubSet_iff]
        cases u with
        | inr h =>
          have hlt : st.val < (π.symm (Sum.inr h)).val := by
            have := hhub_ge (Sum.inr h) ((mem_starHubSet_iff _).mpr (Or.inr ⟨h, rfl⟩))
            simp only [st]; omega
          simp only [reduceCtorEq, false_or, Sum.inr.injEq, exists_eq', iff_true]
          exact ⟨by simp, hlt, varInConstraint_star h _⟩
        | inl v =>
          cases v with
          | inl u =>
            cases u
            have hlt : st.val < (π.symm (Sum.inl starCenter)).val := by
              have := hhub_ge (Sum.inl starCenter) ((mem_starHubSet_iff _).mpr (Or.inl rfl))
              simp only [st]; omega
            simp only [starCenter, reduceCtorEq, exists_false, or_false, iff_true]
            exact ⟨by simp [starLeaf], hlt, (starCoreGraph_adj_center_leaf (k := k) _).symm⟩
          | inr j =>
            simp only [starCenter, starLeaf, Sum.inl.injEq, reduceCtorEq, exists_false, or_false, iff_false]
            rintro ⟨_, _, hadj⟩; exact starCoreGraph_not_adj_leaf_leaf (k := k) _ j hadj
      have hacc'_sums : ∀ h : Fin k,
          ∃ nd : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root},
            acc'.sums h = some nd ∧
            (liftedGraph (starInstance m k) L).Adj
              (Sum.inl (starLeaf (lf ⟨t, ht⟩))) (Sum.inr ⟨h, nd⟩) := by
        intro h
        let idx : Fin ((starInstance m k).terms h).length :=
          ⟨(lf ⟨t, ht⟩).val + 1, by rw [star_terms_length]; omega⟩
        have hterm : ((starInstance m k).terms h).get idx = linearTerm (starLeaf (lf ⟨t, ht⟩)) :=
          star_terms_get_succ h (lf ⟨t, ht⟩) _
        have hsupp : ∀ u, u ∈ (((starInstance m k).terms h).get idx).supp ↔ u = starLeaf (lf ⟨t, ht⟩) := by
          intro u; rw [hterm]; simp [linearTerm]
        have hactive : ∃ i : Fin ((starInstance m k).terms h).length,
            starLeaf (lf ⟨t, ht⟩) ∈ (((starInstance m k).terms h).get i).supp ∧
            st.val < (π.symm (Sum.inr h)).val ∧
            ∀ u ∈ (((starInstance m k).terms h).get i).supp, st.val ≤ (π.symm (Sum.inl u)).val := by
          refine ⟨idx, (hsupp _).mpr rfl, ?_, fun u hu => ?_⟩
          · have := hhub_ge (Sum.inr h) ((mem_starHubSet_iff _).mpr (Or.inr ⟨h, rfl⟩))
            simp only [st]; omega
          · rw [(hsupp u).mp hu, ← hpi_st, Equiv.symm_apply_apply]
        rcases hact h hactive with ⟨nd, hnd_eq, hassign⟩
        have ha_eq : (L.tree h).assign idx = nd.1 :=
          hassign idx ((hsupp _).mpr rfl) fun u hu => by
            rw [(hsupp u).mp hu, ← hpi_st, Equiv.symm_apply_apply]
        refine ⟨nd, hnd_eq, liftedGraph_adj_of_inNodeClique (by simp) (t := nd.1)
          ⟨idx, ha_eq, (hsupp _).mpr rfl⟩ ⟨rfl, Or.inl rfl⟩⟩
      have hne_bd : acc'.boundary.Nonempty :=
        ⟨Sum.inl starCenter, hacc'_bd ▸ (mem_starHubSet_iff _).mpr (Or.inl rfl)⟩
      have hnext_eq : pieces ⟨t + 1, by omega⟩ = acc' :: pieces st.castSucc := by
        rw [hst_succ, hnext hne_bd, hstay_eq]
      let Pnext : Fin (t + 1) → PieceState (starInstance m k) L := fun j =>
        if hj : j.val < t then Pprev ⟨j.val, hj⟩ else acc'
      refine ⟨Pnext, fun j => ?_, ?_, fun j => ?_, fun j h => ?_⟩
      · by_cases hj : j.val < t
        · exact hemit_p ⟨j.val, hj⟩
        · have hjeq : j.val = t := by omega
          simpa [st, hjeq] using hstep_t
      · rw [hnext_eq]
        have hfin : List.finRange (t + 1) =
            (List.finRange t).map Fin.castSucc ++ [⟨t, Nat.lt_succ_self t⟩] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            have hi_lt : i < t + 1 := by simpa using hi1
            simp only [List.getElem_finRange, Fin.cast_mk]
            by_cases hit : i < t
            · rw [List.getElem_append_left (by simp; exact hit)]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              have hlen_m : ((List.finRange t).map Fin.castSucc).length = t := by simp
              have hsub0 : i - ((List.finRange t).map Fin.castSucc).length = 0 := by omega
              simp only [hsub0, List.getElem_singleton]
              exact Fin.ext (by dsimp only; omega)
        have hmap_eq : (List.finRange (t + 1)).map Pnext =
            (List.finRange t).map Pprev ++ [acc'] := by
          rw [hfin, List.map_append, List.map_map, List.map_singleton]
          congr 1
          · apply List.map_congr_left
            intro j _
            simp only [Function.comp_apply, Pnext, Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
          · simp [Pnext]
        rw [hmap_eq]
        exact (hperm_p.cons acc').trans (List.perm_append_singleton acc' ((List.finRange t).map Pprev)).symm
      · dsimp only [Pnext]
        split_ifs with hj
        · exact hbd_p ⟨j.val, hj⟩
        · exact hacc'_bd
      · dsimp only [Pnext]
        split_ifs with hj
        · exact hsum_p ⟨j.val, hj⟩ h
        · have hjeq : j.val = t := by omega
          simpa [hjeq] using hacc'_sums h
  obtain ⟨P, hemit, hperm, hbd, hsum⟩ := hind r le_rfl
  exact ⟨lf, P, hlf, hemit, hperm, hbd, hsum⟩

/-! ### 2. Universal `Alg1Execution ≥ min (m + 1) (2 * k)` (`r = 0` and `r = 1` Cases) -/

/-- Case `r = 0` of the universal `Alg1Execution` lower bound on `starInstance m k`:
if `π 0 ∈ starHubSet m k`, then `elimDegree _ π' 0 ≥ m + 1`. -/
theorem star_alg1_lower_r0 {m k : ℕ} (hk : 2 ≤ k)
    {π : EliminationOrdering (StarVert m ⊕ Fin k)}
    {L : PartialSumLifting (starInstance m k)}
    {π' : EliminationOrdering (StarVert m ⊕ AuxVar L)}
    (hAlg : Alg1Execution (starInstance m k) π L π')
    (h0_hub : π ⟨0, by simp [StarVert]⟩ ∈ starHubSet m k) :
    m + 1 ≤ elimWidth (liftedGraph (starInstance m k) L) π' := by
  classical
  rcases hAlg with ⟨pieces, stepEmit, hp0, hsteps, hflat⟩
  let n := Fintype.card (StarVert m ⊕ Fin k)
  have hn : n = m + 1 + k := by simp [n, StarVert]; omega
  let s0 : Fin n := ⟨0, by omega⟩
  have hs0_cast : s0.castSucc = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext rfl
  rcases hsteps s0 with ⟨acc, acc', emMerge, emNode, hmerge, hnode, _, _⟩
  have hadj_nil : (pieces s0.castSucc).filter (fun p => π s0 ∈ p.boundary) = [] := by
    rw [hs0_cast, hp0]; rfl
  rw [hadj_nil] at hmerge
  rcases hmerge with ⟨hacc_eq, rfl⟩
  have hN_pos : 0 < Fintype.card (StarVert m ⊕ AuxVar L) := by simp [StarVert]
  have hfirst_eq : ∀ w : StarVert m ⊕ AuxVar L, stepEmit s0 = [w] → π' ⟨0, hN_pos⟩ = w := by
    intro w hw
    have hsplit := finRange_split s0
    have hl : [] ++ [w] ++ ((List.finRange (n - 1)).map
        (fun j => (⟨1 + j.val, by omega⟩ : Fin n))).flatMap stepEmit =
        (List.finRange (Fintype.card (StarVert m ⊕ AuxVar L))).map π' := by
      have hflat' := hflat
      rw [hsplit] at hflat'
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hw] at hflat'
      simpa [s0] using hflat'
    have hord := list_order_of_eq_map_equiv hl
    have hpos := hord.2.2.1 w List.mem_cons_self
    simp only [List.length_nil, List.length_singleton, zero_add] at hpos
    have : π'.symm w = ⟨0, hN_pos⟩ := Fin.ext (by dsimp only; omega)
    simpa using (congrArg π' this).symm
  rcases (mem_starHubSet_iff _).mp h0_hub with hcenter | ⟨h₀, hhub⟩
  · -- `π 0 = Sum.inl starCenter`: `starCenter` is emitted at index 0 and has `m + k` direct neighbors.
    have hcenter' : π s0 = Sum.inl starCenter := hcenter
    rw [hcenter'] at hnode
    rcases hnode with ⟨hstep_eq, hact, hemNode_sub, _⟩
    have hemNode_nil : emNode = [] := by
      cases hemn : emNode with
      | nil => rfl
      | cons a as =>
        rcases hemNode_sub a (hemn ▸ List.mem_cons_self) with ⟨na, hna, _⟩
        rw [hacc_eq] at hna; cases hna
    have hpi'0 : π' ⟨0, hN_pos⟩ = Sum.inl starCenter :=
      hfirst_eq _ (by rw [hstep_eq, hemNode_nil]; rfl)
    have hdeg_le : elimDegree (liftedGraph (starInstance m k) L) π' ⟨0, hN_pos⟩ ≤
        elimWidth (liftedGraph (starInstance m k) L) π' :=
      Finset.le_sup (f := elimDegree (liftedGraph (starInstance m k) L) π') (Finset.mem_univ _)
    let h0 : Fin k := ⟨0, by omega⟩
    let i0 : Fin ((starInstance m k).terms h0).length := ⟨0, by rw [star_terms_length]; omega⟩
    have hterm0 : ((starInstance m k).terms h0).get i0 = linearTerm starCenter :=
      star_terms_get_zero h0 _
    have hsupp0 : ∀ u, u ∈ (((starInstance m k).terms h0).get i0).supp ↔ u = starCenter := by
      intro u; rw [hterm0]; simp [linearTerm]
    have hact0 : ∃ i : Fin ((starInstance m k).terms h0).length,
        starCenter ∈ (((starInstance m k).terms h0).get i).supp ∧
        s0.val < (π.symm (Sum.inr h0)).val ∧
        ∀ u ∈ (((starInstance m k).terms h0).get i).supp, s0.val ≤ (π.symm (Sum.inl u)).val := by
      refine ⟨i0, (hsupp0 _).mpr rfl, ?_, fun _ _ => Nat.zero_le _⟩
      have hne : π.symm (Sum.inr h0) ≠ s0 := fun heq => by
        have := congrArg π heq; rw [Equiv.apply_symm_apply, hcenter'] at this; cases this
      have hval : (π.symm (Sum.inr h0)).val ≠ 0 := fun h => hne (Fin.ext h)
      simp only [s0]; omega
    have hres0 := (hact h0).1 hact0
    rw [hacc_eq] at hres0
    rcases hres0 with ⟨nd0, _, hassign0⟩
    have ha0 : (L.tree h0).assign i0 = nd0.1 :=
      hassign0 i0 ((hsupp0 _).mpr rfl) (fun _ _ => Nat.zero_le _)
    let S : Finset (StarVert m ⊕ AuxVar L) :=
      insert (Sum.inr ⟨h0, nd0⟩) (Finset.univ.image (fun j : Fin m => Sum.inl (starLeaf j)))
    have hScard : S.card = m + 1 := by
      rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
      simp
    have hsub : S ⊆ Finset.univ.filter
        (fun u => (elimGraph (liftedGraph (starInstance m k) L) π' 0).Adj (π' ⟨0, hN_pos⟩) u) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, elimGraph, hpi'0]
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hu
      rcases hu with rfl | ⟨j, rfl⟩
      · exact liftedGraph_adj_of_inNodeClique (by simp) (t := nd0.1)
          ⟨i0, ha0, (hsupp0 _).mpr rfl⟩ ⟨rfl, Or.inl rfl⟩
      · exact ⟨by simp [starCenter, starLeaf], Or.inl (starCoreGraph_adj_center_leaf (k := k) j)⟩
    have hle_deg : S.card ≤ elimDegree (liftedGraph (starInstance m k) L) π' ⟨0, hN_pos⟩ := by
      dsimp only [elimDegree]; exact Finset.card_le_card hsub
    omega
  · -- `π 0 = Sum.inr h₀`: leaf `lf` of `L.tree h₀` is emitted at index 0 and adjacent to all `m + 1` vars!
    have hhub' : π s0 = Sum.inr h₀ := hhub
    have hadj_nil' : (pieces s0.castSucc).filter (fun p => Sum.inr h₀ ∈ p.boundary) = [] := by
      simpa [hhub'] using hadj_nil
    rw [hhub'] at hnode
    rcases hnode with ⟨hstep_eq, _, _, hbr, hroot_assign⟩
    rcases hbr with ⟨hlen, _, _⟩ | ⟨na, hna, _, _⟩ | ⟨_, lf, hpar_lf, hemn, _⟩
    · rw [hadj_nil'] at hlen; simp at hlen
    · rw [hacc_eq] at hna; cases hna
    · have hpi'0 : π' ⟨0, hN_pos⟩ = Sum.inr ⟨h₀, lf⟩ :=
        hfirst_eq _ (by rw [hstep_eq, List.nil_append, hemn]; rfl)
      let S : Finset (StarVert m ⊕ AuxVar L) := Finset.univ.image Sum.inl
      have hScard : S.card = m + 1 := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
        simp [StarVert]; omega
      have hsub : S ⊆ Finset.univ.filter
          (fun u => (elimGraph (liftedGraph (starInstance m k) L) π' 0).Adj (π' ⟨0, hN_pos⟩) u) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, elimGraph, hpi'0]
        rcases Finset.mem_image.mp hu with ⟨v, _, rfl⟩
        rcases varInConstraint_star h₀ v with ⟨t, ht_mem, hv_supp⟩
        rcases List.mem_iff_get.mp ht_mem with ⟨i, rfl⟩
        have hgt : ∀ w ∈ (((starInstance m k).terms h₀).get i).supp,
            s0.val < (π.symm (Sum.inl w)).val := by
          intro w _
          have hne : π.symm (Sum.inl w) ≠ s0 := fun heq => by
            have := congrArg π heq; rw [Equiv.apply_symm_apply, hhub'] at this; cases this
          have hval : (π.symm (Sum.inl w)).val ≠ 0 := fun h => hne (Fin.ext h)
          simp only [s0]; omega
        rcases hroot_assign i hgt with hassign_rt | ⟨_, lf', hemn', hassign_lf⟩
        · exact liftedGraph_adj_of_inNodeClique (by simp) (t := (L.tree h₀).root)
            ⟨rfl, Or.inr hpar_lf⟩ ⟨i, hassign_rt, hv_supp⟩
        · rw [hemn] at hemn'
          have hlf_eq : lf' = lf :=
            eq_of_heq (Sigma.mk.inj (List.cons.inj hemn').1).2.symm
          rw [hlf_eq] at hassign_lf
          exact liftedGraph_adj_of_inNodeClique (by simp) (t := lf.1)
            ⟨rfl, Or.inl rfl⟩ ⟨i, hassign_lf, hv_supp⟩
      have hle_deg : S.card ≤ elimDegree (liftedGraph (starInstance m k) L) π' ⟨0, hN_pos⟩ := by
        dsimp only [elimDegree]; exact Finset.card_le_card hsub
      have hdeg_le : elimDegree (liftedGraph (starInstance m k) L) π' ⟨0, hN_pos⟩ ≤
          elimWidth (liftedGraph (starInstance m k) L) π' :=
        Finset.le_sup (f := elimDegree (liftedGraph (starInstance m k) L) π') (Finset.mem_univ _)
      omega

/-- Case `r = 1` of the universal `Alg1Execution` lower bound on `starInstance m k`:
if `π 0` is a leaf and `π 1 ∈ starHubSet m k`, then `elimWidth ≥ m + 1`. -/
theorem star_alg1_lower_r1 {m k : ℕ} (hk : 2 ≤ k) (hm : k + 1 ≤ m)
    {π : EliminationOrdering (StarVert m ⊕ Fin k)}
    {L : PartialSumLifting (starInstance m k)} (hL : L.Valid)
    {π' : EliminationOrdering (StarVert m ⊕ AuxVar L)}
    (hAlg : Alg1Execution (starInstance m k) π L π')
    (h0_leaf : ∃ i₀ : Fin m, π ⟨0, by simp [StarVert]⟩ = Sum.inl (starLeaf i₀))
    (h1_hub : π ⟨1, by simp [StarVert]; omega⟩ ∈ starHubSet m k) :
    m + 1 ≤ elimWidth (liftedGraph (starInstance m k) L) π' := by
  classical
  rcases hAlg with ⟨pieces, stepEmit, hp0, hsteps, hflat⟩
  let n := Fintype.card (StarVert m ⊕ Fin k)
  have hn : n = m + 1 + k := by simp [n, StarVert]; omega
  have hhub_ge : ∀ x ∈ starHubSet m k, 1 ≤ (π.symm x).val := by
    intro x hx
    rcases h0_leaf with ⟨i₀, hi₀⟩
    have hne : π.symm x ≠ ⟨0, by simp [StarVert]⟩ := fun heq => by
      have := congrArg π heq; rw [Equiv.apply_symm_apply, hi₀] at this
      exact starLeaf_notMem_starHubSet i₀ (this ▸ hx)
    have hval : (π.symm x).val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  obtain ⟨lf, P, hlf, hemit0, hperm1, hbd1, hsum1⟩ :=
    star_alg1_leaf_prefix π L pieces stepEmit hp0
      (fun s x hv hadj_nil => by
        rcases hsteps s with ⟨acc, acc', emMerge, emNode, hmerge, hnode, hbd, hnext⟩
        rw [hadj_nil] at hmerge; rcases hmerge with ⟨hacc_eq, rfl⟩
        rw [hv] at hnode; rcases hnode with ⟨hstep_eq, hact, hem_sub, _⟩
        have hemn_nil : emNode = [] := by
          cases hemn : emNode with
          | nil => rfl
          | cons a as => rcases hem_sub a (hemn ▸ List.mem_cons_self) with ⟨na, hna, _⟩; rw [hacc_eq] at hna; cases hna
        refine ⟨acc', by rw [hstep_eq, hemn_nil]; rfl, fun h hact_h => ?_, fun u => ?_, fun hne_bd => ?_⟩
        · have := (hact h).1 hact_h; rw [hacc_eq] at this; exact this
        · rw [hbd, hacc_eq, Finset.empty_union, hv]
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        · rw [hnext]; simp only [hne_bd, true_or, ↓reduceIte])
      1 (by omega)
      (fun t => by
        have ht0 : t.val = 0 := by omega
        have hEq : (⟨t.val, by omega⟩ : Fin (Fintype.card (StarVert m ⊕ Fin k))) =
            ⟨0, by simp [StarVert]⟩ := Fin.ext (by dsimp only; exact ht0)
        rw [hEq]; exact h0_leaf) hhub_ge
  let i₀ := lf ⟨0, Nat.zero_lt_one⟩
  let p₀ := P ⟨0, Nat.zero_lt_one⟩
  let s0 : Fin n := ⟨0, by omega⟩
  let s1 : Fin n := ⟨1, by omega⟩
  have hp1_eq : pieces s1.castSucc = [p₀] := by
    have : (List.finRange 1).map P = [p₀] := rfl
    rw [this] at hperm1
    exact hperm1.symm.singleton_eq.symm
  have hemit_s0 : stepEmit s0 = [Sum.inl (starLeaf i₀)] := hemit0 ⟨0, Nat.zero_lt_one⟩
  rcases hsteps s1 with ⟨acc, acc', emMerge, emNode, hmerge, hnode, _, _⟩
  have hpi1_mem : π s1 ∈ p₀.boundary := by
    rw [hbd1 ⟨0, Nat.zero_lt_one⟩]; exact h1_hub
  have hadj_eq : (pieces s1.castSucc).filter (fun p => π s1 ∈ p.boundary) = [p₀] := by
    rw [hp1_eq]; simp [hpi1_mem]
  rw [hadj_eq] at hmerge
  rcases hmerge with ⟨cH, _, hmr⟩
  obtain ⟨hacc_eq, hemMerge_nil⟩ := mergeReduce_singleton_eq hmr
  subst hemMerge_nil
  -- Split `flatMap` at `s1 = 1`: `l₁ = [starLeaf i₀]`, `l₂ = stepEmit s1`.
  have hsplit := finRange_split s1
  have hflat_split : [Sum.inl (starLeaf i₀)] ++ stepEmit s1 ++
      ((List.finRange (n - 2)).map (fun j => (⟨2 + j.val, by omega⟩ : Fin n))).flatMap stepEmit =
      (List.finRange (Fintype.card (StarVert m ⊕ AuxVar L))).map π' := by
    have hflat' := hflat
    rw [hsplit] at hflat'
    have h1 : ((List.finRange 1).map (fun j => Fin.castLE (Nat.le_of_lt s1.isLt) j)).flatMap stepEmit =
        [Sum.inl (starLeaf i₀)] := by
      have hfr1 : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := rfl
      rw [hfr1, List.map_singleton, List.flatMap_singleton]
      exact hemit_s0
    simp only [s1, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hflat'
    simpa [s1, h1] using hflat'
  have hord := list_order_of_eq_map_equiv hflat_split
  have hleaf0_idx : (π'.symm (Sum.inl (starLeaf i₀))).val = 0 := by
    have := hord.2.1 (Sum.inl (starLeaf i₀)) List.mem_cons_self
    simp only [List.length_singleton] at this; omega
  rcases (mem_starHubSet_iff _).mp h1_hub with hcenter | ⟨h₀, hhub⟩
  · -- `π 1 = Sum.inl starCenter`: `starCenter` is emitted right after `[starLeaf i₀]` and `emNode`.
    have hcenter' : π s1 = Sum.inl starCenter := hcenter
    rw [hcenter'] at hnode
    rcases hnode with ⟨hstep_eq, hact, hemNode_sub, _⟩
    have hmem_c : Sum.inl starCenter ∈ stepEmit s1 := by
      rw [hstep_eq]; simp
    have hc_pos := hord.2.2.1 (Sum.inl starCenter) hmem_c
    let T := (π'.symm (Sum.inl starCenter)).val
    have hT_lt : T < Fintype.card (StarVert m ⊕ AuxVar L) := (π'.symm _).isLt
    -- Every `emNode` item has `a.2 = n_h` (old aux of `p₀`); every `m_h` (new aux) has `m_h ≠ n_h`,
    -- hence `m_h ∉ emNode`, hence `T < π'.symm (Sum.inr ⟨h, m_h⟩)`!
    -- Also every leaf `j ≠ i₀` is not in `[starLeaf i₀]` and not in `stepEmit s1`, so `T < π'.symm (inl (starLeaf j))`!
    have hnew_aux : ∀ h : Fin k,
        ∃ mh : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root},
          (liftedGraph (starInstance m k) L).Adj (Sum.inl starCenter) (Sum.inr ⟨h, mh⟩) ∧
          Sum.inr ⟨h, mh⟩ ∉ stepEmit s1 := by
      intro h
      rcases hsum1 ⟨0, Nat.zero_lt_one⟩ h with ⟨nh, hnh_eq, _⟩
      let idx0 : Fin ((starInstance m k).terms h).length := ⟨0, by rw [star_terms_length]; omega⟩
      have hterm0 : ((starInstance m k).terms h).get idx0 = linearTerm starCenter :=
        star_terms_get_zero h _
      have hsupp0 : ∀ u, u ∈ (((starInstance m k).terms h).get idx0).supp ↔ u = starCenter := by
        intro u; rw [hterm0]; simp [linearTerm]
      have hact_h : ∃ i : Fin ((starInstance m k).terms h).length,
          starCenter ∈ (((starInstance m k).terms h).get i).supp ∧
          s1.val < (π.symm (Sum.inr h)).val ∧
          ∀ u ∈ (((starInstance m k).terms h).get i).supp, s1.val ≤ (π.symm (Sum.inl u)).val := by
        refine ⟨idx0, (hsupp0 _).mpr rfl, ?_, fun u hu => ?_⟩
        · have hge := hhub_ge (Sum.inr h) ((mem_starHubSet_iff _).mpr (Or.inr ⟨h, rfl⟩))
          have hne : π.symm (Sum.inr h) ≠ s1 := fun heq => by
            have := congrArg π heq; rw [Equiv.apply_symm_apply, hcenter'] at this; cases this
          have hval : (π.symm (Sum.inr h)).val ≠ 1 := fun h1 => hne (Fin.ext h1)
          simp only [s1]; omega
        · rw [(hsupp0 u).mp hu, ← hcenter', Equiv.symm_apply_apply]
      have hres := (hact h).1 hact_h
      rw [hacc_eq, hnh_eq] at hres
      rcases hres with ⟨mh, _, hpar_nh, _, hassign⟩
      have ha0 : (L.tree h).assign idx0 = mh.1 :=
        hassign idx0 ((hsupp0 _).mpr rfl) fun u hu => by
          rw [(hsupp0 u).mp hu, ← hcenter', Equiv.symm_apply_apply]
      have hne_nm : mh ≠ nh := fun heq =>
        parent_ne_self_of_reaches (hL h).2.2.1 nh.2 (hpar_nh.trans (congrArg Subtype.val heq))
      refine ⟨mh, liftedGraph_adj_of_inNodeClique (by simp) (t := mh.1)
        ⟨idx0, ha0, (hsupp0 _).mpr rfl⟩ ⟨rfl, Or.inl rfl⟩, ?_⟩
      intro hmem
      rw [hstep_eq, List.nil_append] at hmem
      simp only [List.mem_append, List.mem_map, List.mem_singleton, Sum.inr.injEq,
        reduceCtorEq, or_false] at hmem
      rcases hmem with ⟨a, ha_em, ha_eq⟩
      rcases hemNode_sub a ha_em with ⟨na, hna_eq, ha2⟩
      rw [hacc_eq] at hna_eq
      have hfst : a.1 = h := congrArg Sigma.fst ha_eq
      subst hfst
      rw [hnh_eq] at hna_eq
      have hna_nh : na = nh := Option.some.inj hna_eq.symm
      have ha2_eq : a.2 = mh := eq_of_heq (Sigma.mk.inj ha_eq).2
      exact hne_nm (ha2_eq.symm.trans (ha2.trans hna_nh))
    let mAux : ∀ h : Fin k, {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root} :=
      fun h => (hnew_aux h).choose
    let S_leaves : Finset (StarVert m ⊕ AuxVar L) :=
      (Finset.univ.erase i₀).image (fun j => Sum.inl (starLeaf j))
    let S_aux : Finset (StarVert m ⊕ AuxVar L) :=
      Finset.univ.image (fun h : Fin k => Sum.inr ⟨h, mAux h⟩)
    let S := S_leaves ∪ S_aux
    have hdisj : Disjoint S_leaves S_aux := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, h2⟩
      cases h2
    have hScard : S.card = (m - 1) + k := by
      rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
          Finset.card_image_of_injective _ (fun _ _ h => (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1),
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Finset.card_univ]
      simp
    have hsub : S ⊆ Finset.univ.filter
        (fun u => (elimGraph (liftedGraph (starInstance m k) L) π' T).Adj
          (π' ⟨T, hT_lt⟩) u) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpi'T : π' ⟨T, hT_lt⟩ = Sum.inl starCenter := by
        dsimp only [T]; exact π'.apply_symm_apply _
      rw [hpi'T]
      have hT_ge : T ≤ (π'.symm (Sum.inl starCenter)).val := le_rfl
      rcases Finset.mem_union.mp hu with hlf_u | haux_u
      · rcases Finset.mem_image.mp hlf_u with ⟨j, hj, rfl⟩
        have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        have hnot1 : (Sum.inl (starLeaf j) : StarVert m ⊕ AuxVar L) ∉ [Sum.inl (starLeaf i₀)] := by
          simp [starLeaf, hj_ne]
        have hnot2 : Sum.inl (starLeaf j) ∉ stepEmit s1 := by
          rw [hstep_eq, List.nil_append]
          simp [starCenter, starLeaf]
        have hj_ge := hord.2.2.2 (Sum.inl (starLeaf j)) hnot1 hnot2
        exact elimGraph_adj_of_direct (Nat.le_of_lt hT_lt) hT_ge (by omega)
          (show (liftedGraph (starInstance m k) L).Adj (Sum.inl starCenter) (Sum.inl (starLeaf j)) from
            ⟨by simp [starCenter, starLeaf], Or.inl (starCoreGraph_adj_center_leaf (k := k) j)⟩)
      · rcases Finset.mem_image.mp haux_u with ⟨h, _, rfl⟩
        have hspec := (hnew_aux h).choose_spec
        have hnot1 : (Sum.inr ⟨h, mAux h⟩ : StarVert m ⊕ AuxVar L) ∉ [Sum.inl (starLeaf i₀)] := by simp
        have hge := hord.2.2.2 (Sum.inr ⟨h, mAux h⟩) hnot1 hspec.2
        exact elimGraph_adj_of_direct (Nat.le_of_lt hT_lt) hT_ge (by omega) hspec.1
    have hle_deg : S.card ≤ elimDegree (liftedGraph (starInstance m k) L) π' ⟨T, hT_lt⟩ := by
      dsimp only [elimDegree]; exact Finset.card_le_card hsub
    have hdeg_le : elimDegree (liftedGraph (starInstance m k) L) π' ⟨T, hT_lt⟩ ≤
        elimWidth (liftedGraph (starInstance m k) L) π' :=
      Finset.le_sup (f := elimDegree (liftedGraph (starInstance m k) L) π') (Finset.mem_univ _)
    omega
  · -- `π 1 = Sum.inr h₀`: `⟨h₀, n_{h₀}⟩` is emitted at index 1 and has `starCenter`, `m-1` leaves,
    -- and `k-1` other aux vars `⟨h, n_h⟩` (`h ≠ h₀`) as neighbors at step 1 (total `m + k - 1 ≥ m + 1`)!
    have hhub' : π s1 = Sum.inr h₀ := hhub
    have hadj_eq' : (pieces s1.castSucc).filter (fun p => Sum.inr h₀ ∈ p.boundary) = [p₀] := by
      simpa [hhub'] using hadj_eq
    rw [hhub'] at hnode
    rcases hnode with ⟨hstep_eq, _, _, hbr, hroot_assign⟩
    rcases hsum1 ⟨0, Nat.zero_lt_one⟩ h₀ with ⟨n0, hn0_eq, hn0_adj⟩
    rcases hbr with ⟨hlen, _, _⟩ | ⟨na, hna_eq, hpar_na, hemn⟩ | ⟨hnil, _⟩
    · rw [hadj_eq'] at hlen; simp at hlen
    · rw [hacc_eq, hn0_eq] at hna_eq
      have hna0 : na = n0 := Option.some.inj hna_eq.symm
      rw [hna0] at hpar_na hemn
      have hstep1 : stepEmit s1 = [Sum.inr ⟨h₀, n0⟩] := by rw [hstep_eq, List.nil_append, hemn]; rfl
      have hpos1 := hord.2.2.1 (Sum.inr ⟨h₀, n0⟩) (hstep1 ▸ List.mem_cons_self)
      simp only [List.length_singleton, hstep1] at hpos1
      have hidx1 : (π'.symm (Sum.inr ⟨h₀, n0⟩)).val = 1 := by omega
      have h1_lt : 1 < Fintype.card (StarVert m ⊕ AuxVar L) := by
        have := (π'.symm (Sum.inr ⟨h₀, n0⟩)).isLt; omega
      have hpi'1 : π' ⟨1, h1_lt⟩ = Sum.inr ⟨h₀, n0⟩ := by
        have : π'.symm (Sum.inr ⟨h₀, n0⟩) = ⟨1, h1_lt⟩ := Fin.ext hidx1
        simpa using (congrArg π' this).symm
      -- Build neighbor set: `{starCenter} ∪ {starLeaf j | j ≠ i₀} ∪ {⟨h, n_h⟩ | h ≠ h₀}` (`card = m + k - 1`)!
      let nAux : ∀ h : Fin k, {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root} :=
        fun h => (hsum1 ⟨0, Nat.zero_lt_one⟩ h).choose
      let S_vars : Finset (StarVert m ⊕ AuxVar L) :=
        insert (Sum.inl starCenter) ((Finset.univ.erase i₀).image (fun j => Sum.inl (starLeaf j)))
      let S_aux : Finset (StarVert m ⊕ AuxVar L) :=
        (Finset.univ.erase h₀).image (fun h : Fin k => Sum.inr ⟨h, nAux h⟩)
      let S := S_vars ∪ S_aux
      have hdisj : Disjoint S_vars S_aux := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨_, _, rfl⟩
        simp only [S_vars, Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or] at hx1
        rcases hx1 with ⟨_, _, h1⟩; cases h1
      have hScard : S.card = m + (k - 1) := by
        have hvc : S_vars.card = m := by
          rw [Finset.card_insert_of_notMem (by simp [starCenter, starLeaf]),
              Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
              Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
          simp; omega
        have hac : S_aux.card = k - 1 := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1),
              Finset.card_erase_of_mem (Finset.mem_univ h₀), Finset.card_univ]
          simp
        rw [Finset.card_union_of_disjoint hdisj, hvc, hac]
      have hsub : S ⊆ Finset.univ.filter
          (fun u => (elimGraph (liftedGraph (starInstance m k) L) π' 1).Adj (π' ⟨1, h1_lt⟩) u) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpi'1]
        rcases Finset.mem_union.mp hu with hvu | hau
        · -- `u = Sum.inl v` (`v = starCenter` or `starLeaf j` with `j ≠ i₀`): directly adjacent via `root` of `h₀`!
          have hv_ex : ∃ v : StarVert m, u = Sum.inl v ∧ v ≠ starLeaf i₀ := by
            simp only [S_vars, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
              Finset.mem_univ, and_true] at hvu
            rcases hvu with rfl | ⟨j, hj, rfl⟩
            · exact ⟨starCenter, rfl, by simp [starCenter, starLeaf]⟩
            · exact ⟨starLeaf j, rfl, fun h => hj (Sum.inr.inj h)⟩
          rcases hv_ex with ⟨v, rfl, hv_ne⟩
          have hnot1 : (Sum.inl v : StarVert m ⊕ AuxVar L) ∉ [Sum.inl (starLeaf i₀)] := by simp [hv_ne]
          have hnot2 : Sum.inl v ∉ stepEmit s1 := by rw [hstep1]; simp
          have hv_ge := hord.2.2.2 (Sum.inl v) hnot1 hnot2
          simp only [List.length_singleton, hstep1] at hv_ge
          rcases varInConstraint_star h₀ v with ⟨t, ht_mem, hv_supp⟩
          rcases List.mem_iff_get.mp ht_mem with ⟨i, rfl⟩
          have hgt : ∀ w ∈ (((starInstance m k).terms h₀).get i).supp,
              s1.val < (π.symm (Sum.inl w)).val := by
            intro w hw
            have hweq : w = v := by
              have hmem_t : ((starInstance m k).terms h₀).get i ∈ (starInstance m k).terms h₀ :=
                List.get_mem _ _
              simp only [starInstance, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hmem_t
              rcases hmem_t with ht_eq | ⟨j', ht_eq⟩
              · change ((starInstance m k).terms h₀).get i = linearTerm starCenter at ht_eq
                rw [ht_eq] at hv_supp hw
                simp only [linearTerm, Finset.mem_singleton] at hv_supp hw
                exact hw.trans hv_supp.symm
              · change linearTerm (starLeaf j') = ((starInstance m k).terms h₀).get i at ht_eq
                rw [← ht_eq] at hv_supp hw
                simp only [linearTerm, Finset.mem_singleton] at hv_supp hw
                exact hw.trans hv_supp.symm
            rw [hweq]
            have hne0 : π.symm (Sum.inl v) ≠ s0 := fun heq => by
              have := congrArg π heq; rw [Equiv.apply_symm_apply, hlf ⟨0, Nat.zero_lt_one⟩] at this
              exact hv_ne (Sum.inl.inj this)
            have hne1 : π.symm (Sum.inl v) ≠ s1 := fun heq => by
              have := congrArg π heq; rw [Equiv.apply_symm_apply, hhub'] at this; cases this
            have hv0 : (π.symm (Sum.inl v)).val ≠ 0 := fun h => hne0 (Fin.ext h)
            have hv1 : (π.symm (Sum.inl v)).val ≠ 1 := fun h => hne1 (Fin.ext h)
            simp only [s1]; omega
          rcases hroot_assign i hgt with hassign_rt | ⟨hnil, _⟩
          · exact elimGraph_adj_of_direct (Nat.le_of_lt h1_lt) (by omega) (by omega)
              (liftedGraph_adj_of_inNodeClique (by simp) (t := (L.tree h₀).root)
                ⟨rfl, Or.inr hpar_na⟩ ⟨i, hassign_rt, hv_supp⟩)
          · rw [hadj_eq'] at hnil; cases hnil
        · -- `u = Sum.inr ⟨h, nAux h⟩` (`h ≠ h₀`): 2-step fill walk via `starLeaf i₀` (at index 0 < 1)!
          rcases Finset.mem_image.mp hau with ⟨h, hh, rfl⟩
          have hh_ne : h ≠ h₀ := (Finset.mem_erase.mp hh).1
          have hnot1 : (Sum.inr ⟨h, nAux h⟩ : StarVert m ⊕ AuxVar L) ∉ [Sum.inl (starLeaf i₀)] := by simp
          have hnot2 : Sum.inr ⟨h, nAux h⟩ ∉ stepEmit s1 := by
            rw [hstep1]; simp only [List.mem_singleton, Sum.inr.injEq]
            intro heq; exact hh_ne (congrArg Sigma.fst heq)
          have ha_ge := hord.2.2.2 (Sum.inr ⟨h, nAux h⟩) hnot1 hnot2
          simp only [List.length_singleton, hstep1] at ha_ge
          have hspec := (hsum1 ⟨0, Nat.zero_lt_one⟩ h).choose_spec
          exact elimGraph_adj_of_walk2 (Nat.le_of_lt h1_lt)
            (by omega : 1 ≤ (π'.symm (Sum.inr ⟨h₀, n0⟩)).val)
            (by omega : 1 ≤ (π'.symm (Sum.inr ⟨h, nAux h⟩)).val)
            (fun heq => hh_ne (congrArg Sigma.fst (Sum.inr.inj heq)).symm)
            (by omega : (π'.symm (Sum.inl (starLeaf i₀))).val < 1)
            hn0_adj.symm hspec.2
      have hle_deg : S.card ≤ elimDegree (liftedGraph (starInstance m k) L) π' ⟨1, h1_lt⟩ := by
        dsimp only [elimDegree]; exact Finset.card_le_card hsub
      have hdeg_le : elimDegree (liftedGraph (starInstance m k) L) π' ⟨1, h1_lt⟩ ≤
          elimWidth (liftedGraph (starInstance m k) L) π' :=
        Finset.le_sup (f := elimDegree (liftedGraph (starInstance m k) L) π') (Finset.mem_univ _)
      omega
    · rw [hadj_eq'] at hnil; cases hnil

/-! ### 3. Case `r ≥ 2` & Complete `Main Theorem 3b(i)` (`Alg. 1` / `GCL` Exact Closed Form) -/

/-- Oriented first-merge lower bound: given two distinct leaves `l₁, l₂` eliminated before `r`,
two distinct open-sum families `a, b` merged in `em0` starting at index `r`, an auxiliary or
remaining-leaf witness `w h` adjacent to both `a h` and `b h` and eliminated after `em0`, and
`h*` minimizing `max (idx a h) (idx b h)` oriented with `idx (a h*) < idx (b h*)`, we get
`elimWidth ≥ 2 * k`. -/
theorem star_first_merge_lower {m k : ℕ} (hk : 2 ≤ k)
    {L : PartialSumLifting (starInstance m k)}
    {π' : EliminationOrdering (StarVert m ⊕ AuxVar L)}
    (r : ℕ) (i₁ i₂ : Fin m)
    (a b : ∀ h : Fin k, {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root})
    (w : Fin k → StarVert m ⊕ AuxVar L)
    (hstar : Fin k)
    (hab_ne : ∀ h, a h ≠ b h)
    (hl1_lt : (π'.symm (Sum.inl (starLeaf i₁))).val < r)
    (hl2_lt : (π'.symm (Sum.inl (starLeaf i₂))).val < r)
    (_ha_ge : ∀ h, r ≤ (π'.symm (Sum.inr ⟨h, a h⟩)).val)
    (hb_ge : ∀ h, r ≤ (π'.symm (Sum.inr ⟨h, b h⟩)).val)
    (hc_gt : (π'.symm (Sum.inr ⟨hstar, b hstar⟩)).val < (π'.symm (Sum.inl starCenter)).val)
    (hw_gt : ∀ h, (π'.symm (Sum.inr ⟨hstar, b hstar⟩)).val < (π'.symm (w h)).val)
    (hw_ne_c : ∀ h, w h ≠ Sum.inl starCenter)
    (hw_disj : ∀ h₁ h₂, h₁ ≠ h₂ → w h₁ ≠ w h₂)
    (hw_not_ab : ∀ h₁ h₂, w h₁ ≠ Sum.inr ⟨h₂, a h₂⟩ ∧ w h₁ ≠ Sum.inr ⟨h₂, b h₂⟩)
    (hmin : ∀ h, (π'.symm (Sum.inr ⟨hstar, b hstar⟩)).val ≤
      max (π'.symm (Sum.inr ⟨h, a h⟩)).val (π'.symm (Sum.inr ⟨h, b h⟩)).val)
    (horient : (π'.symm (Sum.inr ⟨hstar, a hstar⟩)).val <
      (π'.symm (Sum.inr ⟨hstar, b hstar⟩)).val)
    (hadj_l1 : ∀ h, (liftedGraph (starInstance m k) L).Adj (Sum.inl (starLeaf i₁)) (Sum.inr ⟨h, a h⟩))
    (hadj_l2 : ∀ h, (liftedGraph (starInstance m k) L).Adj (Sum.inl (starLeaf i₂)) (Sum.inr ⟨h, b h⟩))
    (hadj_ab : ∀ h, (liftedGraph (starInstance m k) L).Adj (Sum.inr ⟨h, a h⟩) (Sum.inr ⟨h, b h⟩))
    (hadj_aw : ∀ h, (liftedGraph (starInstance m k) L).Adj (Sum.inr ⟨h, a h⟩) (w h))
    (hadj_bw : ∀ h, (liftedGraph (starInstance m k) L).Adj (Sum.inr ⟨h, b h⟩) (w h)) :
    2 * k ≤ elimWidth (liftedGraph (starInstance m k) L) π' := by
  classical
  let P_idx := (π'.symm (Sum.inr ⟨hstar, b hstar⟩)).val
  have hP_lt : P_idx < Fintype.card (StarVert m ⊕ AuxVar L) := (π'.symm _).isLt
  have hP_ge_r : r ≤ P_idx := hb_ge hstar
  let idxA : Fin k → ℕ := fun h => (π'.symm (Sum.inr ⟨h, a h⟩)).val
  let idxB : Fin k → ℕ := fun h => (π'.symm (Sum.inr ⟨h, b h⟩)).val
  let fAux : Fin k → Finset (StarVert m ⊕ AuxVar L) := fun h =>
    if h = hstar then {w hstar}
    else if idxA h < P_idx then {Sum.inr ⟨h, b h⟩, w h}
    else if idxB h < P_idx then {Sum.inr ⟨h, a h⟩, w h}
    else {Sum.inr ⟨h, a h⟩, Sum.inr ⟨h, b h⟩}
  have hf_card : ∀ h : Fin k, (fAux h).card = if h = hstar then 1 else 2 := by
    intro h
    dsimp only [fAux]
    split_ifs with heq hA hB
    · simp
    · rw [Finset.card_pair]; exact (hw_not_ab h h).2.symm
    · rw [Finset.card_pair]; exact (hw_not_ab h h).1.symm
    · rw [Finset.card_pair]; intro he; exact hab_ne h (eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2)
  have hf_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) fAux := by
    intro h₁ _ h₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hmem_f : ∀ h, x ∈ fAux h → x = w h ∨ x = Sum.inr ⟨h, a h⟩ ∨ x = Sum.inr ⟨h, b h⟩ := by
      intro h hx; dsimp only [fAux] at hx
      split_ifs at hx with heq
      · rw [heq]; exact Or.inl (Finset.mem_singleton.mp hx)
      · simp only [Finset.mem_singleton, Finset.mem_insert] at hx; tauto
      · simp only [Finset.mem_singleton, Finset.mem_insert] at hx; tauto
      · simp only [Finset.mem_singleton, Finset.mem_insert] at hx; tauto
    rcases hmem_f h₁ hx1 with rfl | rfl | rfl <;> rcases hmem_f h₂ hx2 with he | he | he
    · exact hw_disj h₁ h₂ hne he
    · exact (hw_not_ab h₁ h₂).1 he
    · exact (hw_not_ab h₁ h₂).2 he
    · exact (hw_not_ab h₂ h₁).1 he.symm
    · exact hne (congrArg Sigma.fst (Sum.inr.inj he))
    · exact hne (congrArg Sigma.fst (Sum.inr.inj he))
    · exact (hw_not_ab h₂ h₁).2 he.symm
    · exact hne (congrArg Sigma.fst (Sum.inr.inj he))
    · exact hne (congrArg Sigma.fst (Sum.inr.inj he))
  let U := (Finset.univ : Finset (Fin k)).biUnion fAux
  let S := insert (Sum.inl starCenter) U
  have hc_notU : Sum.inl starCenter ∉ U := by
    intro hc
    rcases Finset.mem_biUnion.mp hc with ⟨h, _, hx⟩
    dsimp only [fAux] at hx
    split_ifs at hx <;> simp only [Finset.mem_singleton, Finset.mem_insert] at hx
    · exact hw_ne_c hstar hx.symm
    · rcases hx with h1 | h2
      · cases h1
      · exact hw_ne_c h h2.symm
    · rcases hx with h1 | h2
      · cases h1
      · exact hw_ne_c h h2.symm
    · rcases hx with h1 | h2
      · cases h1
      · cases h2
  have hScard : S.card = 2 * k := by
    rw [Finset.card_insert_of_notMem hc_notU, Finset.card_biUnion hf_disj]
    have hsum : ∑ h : Fin k, (fAux h).card = 2 * k - 1 := by
      have : ∑ h : Fin k, (fAux h).card = ∑ h : Fin k, (if h = hstar then 1 else 2) :=
        Finset.sum_congr rfl fun h _ => hf_card h
      rw [this, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      have h1_set : Finset.univ.filter (fun h : Fin k => h = hstar) = {hstar} := by
        ext x; simp
      have h2_set : Finset.univ.filter (fun h : Fin k => ¬ h = hstar) = Finset.univ.erase hstar := by
        ext x; simp
      rw [h1_set, h2_set, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ hstar),
          Finset.card_univ, Fintype.card_fin]
      simp; omega
    omega
  have hsub : S ⊆ Finset.univ.filter
      (fun u => (elimGraph (liftedGraph (starInstance m k) L) π' P_idx).Adj
        (π' ⟨P_idx, hP_lt⟩) u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hpi'P : π' ⟨P_idx, hP_lt⟩ = Sum.inr ⟨hstar, b hstar⟩ := π'.apply_symm_apply _
    rw [hpi'P]
    have hPe : P_idx ≤ (π'.symm (Sum.inr ⟨hstar, b hstar⟩)).val := le_rfl
    have hl1_P : (π'.symm (Sum.inl (starLeaf i₁))).val < P_idx := by omega
    have hl2_P : (π'.symm (Sum.inl (starLeaf i₂))).val < P_idx := by omega
    rcases Finset.mem_insert.mp hu with rfl | huU
    · exact elimGraph_adj_of_walk2 (Nat.le_of_lt hP_lt) hPe (Nat.le_of_lt hc_gt)
        (by simp) hl2_P (hadj_l2 hstar).symm
        ⟨by simp [starCenter, starLeaf], Or.inl (starCoreGraph_adj_center_leaf (k := k) i₂).symm⟩
    · rcases Finset.mem_biUnion.mp huU with ⟨h, _, hu_f⟩
      dsimp only [fAux] at hu_f
      split_ifs at hu_f with heq hA hB
      · subst heq
        rw [Finset.mem_singleton] at hu_f; subst hu_f
        exact elimGraph_adj_of_direct (Nat.le_of_lt hP_lt) hPe (Nat.le_of_lt (hw_gt h)) (hadj_bw h)
      · have hB_ge : P_idx ≤ (π'.symm (Sum.inr ⟨h, b h⟩)).val := by
          have := hmin h; dsimp only [P_idx, idxA] at hA ⊢; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_f
        rcases hu_f with rfl | rfl
        · exact elimGraph_adj_of_walk2 (Nat.le_of_lt hP_lt) hPe hB_ge
            (fun he => heq (congrArg Sigma.fst (Sum.inr.inj he)).symm) hl2_P
            (hadj_l2 hstar).symm (hadj_l2 h)
        · exact elimGraph_adj_of_walk4 (Nat.le_of_lt hP_lt) hPe (Nat.le_of_lt (hw_gt h))
            (hw_not_ab h hstar).2.symm horient hl1_P hA
            (hadj_ab hstar).symm (hadj_l1 hstar).symm (hadj_l1 h) (hadj_aw h)
      · have hA_ge : P_idx ≤ (π'.symm (Sum.inr ⟨h, a h⟩)).val := by
          have := hmin h; dsimp only [P_idx, idxB] at hB ⊢; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_f
        rcases hu_f with rfl | rfl
        · exact elimGraph_adj_of_walk3 (Nat.le_of_lt hP_lt) hPe hA_ge
            (fun he => heq (congrArg Sigma.fst (Sum.inr.inj he)).symm) horient hl1_P
            (hadj_ab hstar).symm (hadj_l1 hstar).symm (hadj_l1 h)
        · exact elimGraph_adj_of_walk3 (Nat.le_of_lt hP_lt) hPe (Nat.le_of_lt (hw_gt h))
            (hw_not_ab h hstar).2.symm hl2_P hB
            (hadj_l2 hstar).symm (hadj_l2 h) (hadj_bw h)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu_f
        have hA_ge : P_idx ≤ (π'.symm (Sum.inr ⟨h, a h⟩)).val := by
          dsimp only [P_idx, idxA] at hA ⊢; omega
        have hB_ge : P_idx ≤ (π'.symm (Sum.inr ⟨h, b h⟩)).val := by
          dsimp only [P_idx, idxB] at hB ⊢; omega
        rcases hu_f with rfl | rfl
        · exact elimGraph_adj_of_walk3 (Nat.le_of_lt hP_lt) hPe hA_ge
            (fun he => heq (congrArg Sigma.fst (Sum.inr.inj he)).symm) horient hl1_P
            (hadj_ab hstar).symm (hadj_l1 hstar).symm (hadj_l1 h)
        · exact elimGraph_adj_of_walk2 (Nat.le_of_lt hP_lt) hPe hB_ge
            (fun he => heq (congrArg Sigma.fst (Sum.inr.inj he)).symm) hl2_P
            (hadj_l2 hstar).symm (hadj_l2 h)
  have hle_deg : S.card ≤ elimDegree (liftedGraph (starInstance m k) L) π' ⟨P_idx, hP_lt⟩ := by
    dsimp only [elimDegree]; exact Finset.card_le_card hsub
  have hdeg_le : elimDegree (liftedGraph (starInstance m k) L) π' ⟨P_idx, hP_lt⟩ ≤
      elimWidth (liftedGraph (starInstance m k) L) π' :=
    Finset.le_sup (f := elimDegree (liftedGraph (starInstance m k) L) π') (Finset.mem_univ _)
  omega

/-- Case `r ≥ 2` of the universal `Alg1Execution` lower bound on `starInstance m k`:
if `r ≥ 2` leaves precede the first hub/center step `r`, then `elimWidth ≥ 2 * k`. -/
theorem star_alg1_lower_rge2 {m k : ℕ} (hk : 2 ≤ k) (hm : k + 1 ≤ m)
    {π : EliminationOrdering (StarVert m ⊕ Fin k)}
    {L : PartialSumLifting (starInstance m k)} (hL : L.Valid)
    {π' : EliminationOrdering (StarVert m ⊕ AuxVar L)}
    (hAlg : Alg1Execution (starInstance m k) π L π')
    (r : ℕ) (hr2 : 2 ≤ r) (hr_lt : r < Fintype.card (StarVert m ⊕ Fin k))
    (hleaf : ∀ t : Fin r, ∃ i : Fin m, π ⟨t.val, by omega⟩ = Sum.inl (starLeaf i))
    (hr_hub : π ⟨r, hr_lt⟩ ∈ starHubSet m k) :
    2 * k ≤ elimWidth (liftedGraph (starInstance m k) L) π' := by
  classical
  rcases hAlg with ⟨pieces, stepEmit, hp0, hsteps, hflat⟩
  let n := Fintype.card (StarVert m ⊕ Fin k)
  have hn : n = m + 1 + k := by simp [n, StarVert]; omega
  have hhub_ge : ∀ x ∈ starHubSet m k, r ≤ (π.symm x).val := by
    intro x hx
    by_contra hlt
    rcases hleaf ⟨(π.symm x).val, by omega⟩ with ⟨i, hi⟩
    have hEq : (⟨(π.symm x).val, by omega⟩ : Fin n) = π.symm x := Fin.ext rfl
    rw [hEq, Equiv.apply_symm_apply] at hi
    exact starLeaf_notMem_starHubSet i (hi ▸ hx)
  obtain ⟨lf, P, hlf, hemit_r, hperm_r, hbd_r, hsum_r⟩ :=
    star_alg1_leaf_prefix π L pieces stepEmit hp0
      (fun s x hv hadj_nil => by
        rcases hsteps s with ⟨acc, acc', emMerge, emNode, hmerge, hnode, hbd, hnext⟩
        rw [hadj_nil] at hmerge; rcases hmerge with ⟨hacc_eq, rfl⟩
        rw [hv] at hnode; rcases hnode with ⟨hstep_eq, hact, hem_sub, _⟩
        have hemn_nil : emNode = [] := by
          cases hemn : emNode with
          | nil => rfl
          | cons a as => rcases hem_sub a (hemn ▸ List.mem_cons_self) with ⟨na, hna, _⟩; rw [hacc_eq] at hna; cases hna
        refine ⟨acc', by rw [hstep_eq, hemn_nil]; rfl, fun h hact_h => ?_, fun u => ?_, fun hne_bd => ?_⟩
        · have := (hact h).1 hact_h; rw [hacc_eq] at this; exact this
        · rw [hbd, hacc_eq, Finset.empty_union, hv]
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        · rw [hnext]; simp only [hne_bd, true_or, ↓reduceIte])
      r (Nat.le_of_lt hr_lt) hleaf hhub_ge
  let sr : Fin n := ⟨r, hr_lt⟩
  have hsr_cast : sr.castSucc = ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr_lt)⟩ := Fin.ext rfl
  rcases hsteps sr with ⟨acc, acc', emMerge, emNode, hmerge, hnode, _, _⟩
  have hall_bd : ∀ p ∈ pieces sr.castSucc, p.boundary = starHubSet m k := by
    intro p hp
    rw [hsr_cast] at hp
    rcases List.mem_map.mp (hperm_r.subset hp) with ⟨t, _, rfl⟩
    exact hbd_r t
  have hadj_eq : (pieces sr.castSucc).filter (fun p => π sr ∈ p.boundary) = pieces sr.castSucc := by
    rw [List.filter_eq_self]
    intro p hp; simp only [decide_eq_true_eq, hall_bd p hp]; exact hr_hub
  have hadj_len : ((pieces sr.castSucc).filter (fun p => π sr ∈ p.boundary)).length = r := by
    rw [hadj_eq, hsr_cast, hperm_r.length_eq]; simp
  have hadj_ne : (pieces sr.castSucc).filter (fun p => π sr ∈ p.boundary) ≠ [] := by
    intro hnil; rw [hnil] at hadj_len; simp at hadj_len; omega
  cases hadj_c : (pieces sr.castSucc).filter (fun p => π sr ∈ p.boundary) with
  | nil => exact absurd hadj_c hadj_ne
  | cons ph pt =>
    rw [hadj_c] at hmerge
    rcases hmerge with ⟨cH, hcH_spec, steps, state, em, hs0, hsend, hst, hem_eq⟩
    have hsteps_eq : steps + 1 = r := by
      have := mergeReduce_steps_eq hs0 hsend hst
      rw [← hadj_c, hadj_len] at this; exact this
    have hsteps_pos : 0 < steps := by omega
    let j0 : Fin steps := ⟨0, hsteps_pos⟩
    rcases hst j0 with ⟨p₁, p₂, mg, rest, hp1, _, hvm⟩
    have hperm_map : ((List.finRange r).map P).Perm (p₁ :: p₂ :: rest) := by
      have h1 : state j0.castSucc = pieces sr.castSucc := by
        have : j0.castSucc = ⟨0, Nat.zero_lt_succ steps⟩ := Fin.ext rfl
        rw [this, hs0, ← hadj_c, hadj_eq]
      rw [h1] at hp1
      exact hperm_r.symm.trans hp1
    rcases exists_perm_of_map_perm P hperm_map with ⟨zs, hzs_perm, hzs_map⟩
    have hzs_nodup : zs.Nodup := (List.nodup_finRange r).perm hzs_perm
    rcases zs with _ | ⟨t₁, _ | ⟨t₂, zrest⟩⟩
    · simp at hzs_map
    · simp at hzs_map
    · simp only [List.map_cons, List.cons.injEq] at hzs_map
      rcases hzs_map with ⟨hp1_eq, hp2_eq, _⟩
      have htne : t₁ ≠ t₂ := fun he => by
        subst he; exact (List.nodup_cons.mp hzs_nodup).1 List.mem_cons_self
      let cH0 : Option (Fin k) := if j0.val + 1 = steps then cH else none
      -- Split `flatMap stepEmit` into `l₁` (first `r` leaves), `l₂ = (em j0).map Sum.inr`, `l₃`.
      let l₁ := (List.finRange r).map (fun t => (Sum.inl (starLeaf (lf t)) : StarVert m ⊕ AuxVar L))
      let l₂ : List (StarVert m ⊕ AuxVar L) := (em j0).map Sum.inr
      have hflat_l2 : ∃ l₃, l₁ ++ l₂ ++ l₃ =
          (List.finRange (Fintype.card (StarVert m ⊕ AuxVar L))).map π' := by
        have hsplit := finRange_split sr
        have hl1_eq : ((List.finRange r).map (fun j => Fin.castLE (Nat.le_of_lt sr.isLt) j)).flatMap stepEmit = l₁ := by
          rw [List.flatMap_map]
          have : (List.finRange r).flatMap (fun j => stepEmit (Fin.castLE (Nat.le_of_lt sr.isLt) j)) =
              (List.finRange r).flatMap (fun j => [Sum.inl (starLeaf (lf j))]) := by
            apply List.flatMap_congr; intro j _; exact hemit_r j
          rw [this]
          dsimp only [l₁]
          induction (List.finRange r) with
          | nil => rfl
          | cons hd tl ih => simp [ih]
        have hem_split : ∃ emRest, emMerge = em j0 ++ emRest := by
          have hfr : List.finRange steps = j0 :: (List.finRange (steps - 1)).map
              (fun q => (⟨q.val + 1, by omega⟩ : Fin steps)) := by
            apply List.ext_getElem
            · simp; omega
            · intro i hi1 hi2
              simp only [List.getElem_finRange, Fin.cast_mk]
              cases i with
              | zero => rfl
              | succ i' => simp
          refine ⟨((List.finRange (steps - 1)).map (fun q => (⟨q.val + 1, by omega⟩ : Fin steps))).flatMap em, ?_⟩
          rw [hem_eq, hfr, List.flatMap_cons]
        rcases hem_split with ⟨emRest, hemRest_eq⟩
        have hstep_split : ∃ tail, stepEmit sr = l₂ ++ tail := by
          cases hv : π sr with
          | inr hc =>
            rw [hv] at hnode
            refine ⟨(emRest ++ emNode).map Sum.inr, ?_⟩
            rw [hnode.1, hemRest_eq, List.append_assoc, List.map_append]
          | inl x =>
            rw [hv] at hnode
            refine ⟨(emRest ++ emNode).map Sum.inr ++ [Sum.inl x], ?_⟩
            rw [hnode.1, hemRest_eq, List.append_assoc, List.map_append, List.append_assoc]
        rcases hstep_split with ⟨tail, htail_eq⟩
        refine ⟨tail ++ ((List.finRange (n - (r + 1))).map
            (fun j => (⟨r + 1 + j.val, by omega⟩ : Fin n))).flatMap stepEmit, ?_⟩
        rw [← hflat]
        conv_rhs => rw [hsplit]
        simp only [sr, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hl1_eq, htail_eq, List.append_assoc]
      rcases hflat_l2 with ⟨l₃, hflat_eq⟩
      have hord := list_order_of_eq_map_equiv hflat_eq
      have hl1_len : l₁.length = r := by simp [l₁]
      let a : ∀ h : Fin k, {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root} :=
        fun h => (hsum_r t₁ h).choose
      let b : ∀ h : Fin k, {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root} :=
        fun h => (hsum_r t₂ h).choose
      have ha_eq : ∀ h, p₁.sums h = some (a h) := fun h => hp1_eq.symm ▸ (hsum_r t₁ h).choose_spec.1
      have hb_eq : ∀ h, p₂.sums h = some (b h) := fun h => hp2_eq.symm ▸ (hsum_r t₂ h).choose_spec.1
      have hadj_l1 : ∀ h, (liftedGraph (starInstance m k) L).Adj (Sum.inl (starLeaf (lf t₁))) (Sum.inr ⟨h, a h⟩) :=
        fun h => (hsum_r t₁ h).choose_spec.2
      have hadj_l2 : ∀ h, (liftedGraph (starInstance m k) L).Adj (Sum.inl (starLeaf (lf t₂))) (Sum.inr ⟨h, b h⟩) :=
        fun h => (hsum_r t₂ h).choose_spec.2
      have hab_ne : ∀ h, a h ≠ b h := fun h => by
        have := hvm.2.1 h; rw [ha_eq h, hb_eq h] at this; exact this.1
      have ha_em : ∀ h, ⟨h, a h⟩ ∈ em j0 := fun h =>
        (hvm.2.2.1 ⟨h, a h⟩).mpr ⟨a h, b h, ha_eq h, hb_eq h, Or.inl rfl⟩
      have hb_em : ∀ h, ⟨h, b h⟩ ∈ em j0 := fun h =>
        (hvm.2.2.1 ⟨h, b h⟩).mpr ⟨a h, b h, ha_eq h, hb_eq h, Or.inr rfl⟩
      -- Build uniform witness `w h` for every `h : Fin k`!
      have hw_ex : ∀ h : Fin k,
          ∃ wh : StarVert m ⊕ AuxVar L,
            wh ∉ l₁ ∧ wh ∉ l₂ ∧ wh ≠ Sum.inl starCenter ∧
            (∀ h', wh ≠ Sum.inr ⟨h', a h'⟩ ∧ wh ≠ Sum.inr ⟨h', b h'⟩) ∧
            (cH0 ≠ some h → ∃ mh, wh = Sum.inr ⟨h, mh⟩) ∧
            (cH0 = some h → ∃ j : Fin m, wh = Sum.inl (starLeaf j)) ∧
            (liftedGraph (starInstance m k) L).Adj (Sum.inr ⟨h, a h⟩) (Sum.inr ⟨h, b h⟩) ∧
            (liftedGraph (starInstance m k) L).Adj (Sum.inr ⟨h, a h⟩) wh ∧
            (liftedGraph (starInstance m k) L).Adj (Sum.inr ⟨h, b h⟩) wh := by
        intro h
        have hvh := hvm.2.1 h
        rw [ha_eq h, hb_eq h] at hvh
        rcases hvh with ⟨hne_ab, hrest⟩
        by_cases hclose : cH0 = some h
        · simp only [cH0, hclose, ↓reduceIte] at hrest
          rcases hrest with ⟨_, hparA, hparB⟩
          -- `cH0 = some h` forces `steps = 1`, `r = 2`, and `π sr = Sum.inr h`!
          have hsteps1 : j0.val + 1 = steps := by
            by_contra hne; simp only [cH0, hne, ↓reduceIte] at hclose; cases hclose
          have hr_eq2 : r = 2 := by dsimp only [j0] at hsteps1; omega
          have hcH_eq : cH = some h := by
            simp only [cH0, hsteps1, ↓reduceIte] at hclose; exact hclose
          have hpi_sr : π sr = Sum.inr h := hcH_spec h hcH_eq
          -- Pick a remaining leaf `j_rem` distinct from `lf 0` and `lf 1` (`m ≥ k + 1 ≥ 3`)!
          have hex_j : ∃ j : Fin m, ∀ t : Fin r, j ≠ lf t := by
            have hcard_img : ((Finset.univ : Finset (Fin r)).image lf).card ≤ 2 := by
              calc ((Finset.univ : Finset (Fin r)).image lf).card
                  ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
                _ = r := by simp
                _ = 2 := hr_eq2
            have hlt_m : ((Finset.univ : Finset (Fin r)).image lf).card < (Finset.univ : Finset (Fin m)).card := by
              simp; omega
            rcases Finset.exists_mem_notMem_of_card_lt_card hlt_m with ⟨j, _, hj⟩
            exact ⟨j, fun t heq => hj (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, heq.symm⟩)⟩
          rcases hex_j with ⟨j_rem, hj_rem⟩
          have hroot_assign := (by rw [hpi_sr] at hnode; exact hnode.2.2.2.2 :
            ∀ i : Fin ((starInstance m k).terms h).length,
              (∀ u ∈ (((starInstance m k).terms h).get i).supp, sr.val < (π.symm (Sum.inl u)).val) →
              (L.tree h).assign i = (L.tree h).root ∨
              ((pieces sr.castSucc).filter (fun p => Sum.inr h ∈ p.boundary) = [] ∧
                ∃ lf', emNode = [⟨h, lf'⟩] ∧ (L.tree h).assign i = lf'.1))
          let idxJ : Fin ((starInstance m k).terms h).length := ⟨j_rem.val + 1, by rw [star_terms_length]; omega⟩
          have htermJ : ((starInstance m k).terms h).get idxJ = linearTerm (starLeaf j_rem) :=
            star_terms_get_succ h j_rem _
          have hsuppJ : ∀ u, u ∈ (((starInstance m k).terms h).get idxJ).supp ↔ u = starLeaf j_rem := by
            intro u; rw [htermJ]; simp [linearTerm]
          have hgtJ : ∀ u ∈ (((starInstance m k).terms h).get idxJ).supp, sr.val < (π.symm (Sum.inl u)).val := by
            intro u hu; rw [(hsuppJ u).mp hu]
            have hne_sr : π.symm (Sum.inl (starLeaf j_rem)) ≠ sr := fun he => by
              have := congrArg π he; rw [Equiv.apply_symm_apply, hpi_sr] at this; cases this
            have hge_r : r ≤ (π.symm (Sum.inl (starLeaf j_rem))).val := by
              by_contra hlt
              have hEq : (⟨(π.symm (Sum.inl (starLeaf j_rem))).val, by omega⟩ : Fin n) =
                  π.symm (Sum.inl (starLeaf j_rem)) := Fin.ext rfl
              have := hlf ⟨(π.symm (Sum.inl (starLeaf j_rem))).val, by omega⟩
              rw [hEq, Equiv.apply_symm_apply] at this
              exact hj_rem ⟨(π.symm (Sum.inl (starLeaf j_rem))).val, by omega⟩
                (Sum.inr.inj (Sum.inl.inj this))
            have hval_ne : (π.symm (Sum.inl (starLeaf j_rem))).val ≠ r := fun he => hne_sr (Fin.ext he)
            simp only [sr]; omega
          have hassign_rt : (L.tree h).assign idxJ = (L.tree h).root := by
            rcases hroot_assign idxJ hgtJ with hrt | ⟨hnil, _⟩
            · exact hrt
            · exfalso; rw [← hpi_sr] at hnil; exact hadj_ne hnil
          refine ⟨Sum.inl (starLeaf j_rem), ?_, ?_, by simp [starCenter, starLeaf],
            fun _ => ⟨by simp, by simp⟩, fun hne => absurd hclose hne, fun _ => ⟨j_rem, rfl⟩,
            liftedGraph_adj_of_inNodeClique (fun he => hne_ab (eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2))
              (t := (L.tree h).root) ⟨rfl, Or.inr hparA⟩ ⟨rfl, Or.inr hparB⟩,
            liftedGraph_adj_of_inNodeClique (by simp) (t := (L.tree h).root)
              ⟨rfl, Or.inr hparA⟩ ⟨idxJ, hassign_rt, (hsuppJ _).mpr rfl⟩,
            liftedGraph_adj_of_inNodeClique (by simp) (t := (L.tree h).root)
              ⟨rfl, Or.inr hparB⟩ ⟨idxJ, hassign_rt, (hsuppJ _).mpr rfl⟩⟩
          · simp only [l₁, List.mem_map, List.mem_finRange, true_and, Sum.inl.injEq]
            rintro ⟨t, ht⟩; exact hj_rem t (Sum.inr.inj ht).symm
          · simp [l₂]
        · simp only [cH0, hclose, ↓reduceIte] at hrest
          rcases hrest with ⟨mh, _, hparA, hparB⟩
          have hne_am : a h ≠ mh := fun he =>
            parent_ne_self_of_reaches (hL h).2.2.1 (a h).2 (hparA.trans (congrArg Subtype.val he.symm))
          have hne_bm : b h ≠ mh := fun he =>
            parent_ne_self_of_reaches (hL h).2.2.1 (b h).2 (hparB.trans (congrArg Subtype.val he.symm))
          refine ⟨Sum.inr ⟨h, mh⟩, by simp [l₁], ?_, by simp, fun h' => ⟨?_, ?_⟩,
            fun _ => ⟨mh, rfl⟩, fun he => absurd he hclose,
            liftedGraph_adj_of_inNodeClique (fun he => hne_ab (eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2))
              (t := mh.1) ⟨rfl, Or.inr hparA⟩ ⟨rfl, Or.inr hparB⟩,
            liftedGraph_adj_of_inNodeClique (fun he => hne_am (eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2))
              (t := mh.1) ⟨rfl, Or.inr hparA⟩ ⟨rfl, Or.inl rfl⟩,
            liftedGraph_adj_of_inNodeClique (fun he => hne_bm (eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2))
              (t := mh.1) ⟨rfl, Or.inr hparB⟩ ⟨rfl, Or.inl rfl⟩⟩
          · intro hmem
            rcases List.mem_map.mp hmem with ⟨x, hx_em, hx_eq⟩
            rcases (hvm.2.2.1 x).mp hx_em with ⟨n₁, n₂, hn₁, hn₂, hor⟩
            have hxfst : x.1 = h := congrArg Sigma.fst (Sum.inr.inj hx_eq)
            subst hxfst
            rw [ha_eq x.1] at hn₁; rw [hb_eq x.1] at hn₂
            have hn1 : n₁ = a x.1 := Option.some.inj hn₁.symm
            have hn2 : n₂ = b x.1 := Option.some.inj hn₂.symm
            have hx2 : x.2 = mh := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hx_eq)).2
            rcases hor with rfl | rfl
            · exact hne_am (hn1.symm.trans hx2)
            · exact hne_bm (hn2.symm.trans hx2)
          · intro he; rcases Sigma.mk.inj_iff.mp (Sum.inr.inj he) with ⟨rfl, h2⟩
            exact hne_am (eq_of_heq h2).symm
          · intro he; rcases Sigma.mk.inj_iff.mp (Sum.inr.inj he) with ⟨rfl, h2⟩
            exact hne_bm (eq_of_heq h2).symm
      let w : Fin k → StarVert m ⊕ AuxVar L := fun h => (hw_ex h).choose
      have hw_spec : ∀ h, w h ∉ l₁ ∧ w h ∉ l₂ ∧ w h ≠ Sum.inl starCenter ∧
          (∀ h', w h ≠ Sum.inr ⟨h', a h'⟩ ∧ w h ≠ Sum.inr ⟨h', b h'⟩) ∧
          (cH0 ≠ some h → ∃ mh, w h = Sum.inr ⟨h, mh⟩) ∧
          (cH0 = some h → ∃ j : Fin m, w h = Sum.inl (starLeaf j)) ∧
          (liftedGraph (starInstance m k) L).Adj (Sum.inr ⟨h, a h⟩) (Sum.inr ⟨h, b h⟩) ∧
          (liftedGraph (starInstance m k) L).Adj (Sum.inr ⟨h, a h⟩) (w h) ∧
          (liftedGraph (starInstance m k) L).Adj (Sum.inr ⟨h, b h⟩) (w h) :=
        fun h => (hw_ex h).choose_spec
      have hw_disj : ∀ h₁ h₂, h₁ ≠ h₂ → w h₁ ≠ w h₂ := by
        intro h₁ h₂ hne heq
        by_cases h1 : cH0 = some h₁
        · have h2 : cH0 ≠ some h₂ := fun h2' => hne (Option.some.inj (h1.symm.trans h2'))
          rcases (hw_spec h₁).2.2.2.2.2.1 h1 with ⟨j, hj⟩
          rcases (hw_spec h₂).2.2.2.2.1 h2 with ⟨mh, hmh⟩
          rw [hj, hmh] at heq; cases heq
        · by_cases h2 : cH0 = some h₂
          · rcases (hw_spec h₁).2.2.2.2.1 h1 with ⟨mh, hmh⟩
            rcases (hw_spec h₂).2.2.2.2.2.1 h2 with ⟨j, hj⟩
            rw [hmh, hj] at heq; cases heq
          · rcases (hw_spec h₁).2.2.2.2.1 h1 with ⟨m1, hm1⟩
            rcases (hw_spec h₂).2.2.2.2.1 h2 with ⟨m2, hm2⟩
            rw [hm1, hm2] at heq
            exact hne (congrArg Sigma.fst (Sum.inr.inj heq))
      -- Choose `h*` minimizing `sec h = max (idx a h) (idx b h)`.
      let sec : Fin k → ℕ := fun h =>
        max (π'.symm (Sum.inr ⟨h, a h⟩)).val (π'.symm (Sum.inr ⟨h, b h⟩)).val
      rcases Finset.exists_min_image (Finset.univ : Finset (Fin k)) sec
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ with ⟨hstar, _, hmin⟩
      have hl1_lt : (π'.symm (Sum.inl (starLeaf (lf t₁)))).val < r := by
        simpa [hl1_len] using hord.2.1 (Sum.inl (starLeaf (lf t₁)))
          (List.mem_map.mpr ⟨t₁, List.mem_finRange t₁, rfl⟩)
      have hl2_lt : (π'.symm (Sum.inl (starLeaf (lf t₂)))).val < r := by
        simpa [hl1_len] using hord.2.1 (Sum.inl (starLeaf (lf t₂)))
          (List.mem_map.mpr ⟨t₂, List.mem_finRange t₂, rfl⟩)
      have ha_pos : ∀ h, r ≤ (π'.symm (Sum.inr ⟨h, a h⟩)).val ∧
          (π'.symm (Sum.inr ⟨h, a h⟩)).val < r + l₂.length := fun h => by
        simpa [hl1_len] using hord.2.2.1 (Sum.inr ⟨h, a h⟩) (List.mem_map.mpr ⟨_, ha_em h, rfl⟩)
      have hb_pos : ∀ h, r ≤ (π'.symm (Sum.inr ⟨h, b h⟩)).val ∧
          (π'.symm (Sum.inr ⟨h, b h⟩)).val < r + l₂.length := fun h => by
        simpa [hl1_len] using hord.2.2.1 (Sum.inr ⟨h, b h⟩) (List.mem_map.mpr ⟨_, hb_em h, rfl⟩)
      have hc_ge : r + l₂.length ≤ (π'.symm (Sum.inl starCenter)).val := by
        simpa [hl1_len] using hord.2.2.2 (Sum.inl starCenter) (by simp [l₁, starCenter, starLeaf]) (by simp [l₂])
      have hw_ge : ∀ h, r + l₂.length ≤ (π'.symm (w h)).val := fun h => by
        simpa [hl1_len] using hord.2.2.2 (w h) (hw_spec h).1 (hw_spec h).2.1
      have hne_idx : (π'.symm (Sum.inr ⟨hstar, a hstar⟩)).val ≠ (π'.symm (Sum.inr ⟨hstar, b hstar⟩)).val := by
        intro heq
        have := π'.symm.injective (Fin.ext heq)
        exact hab_ne hstar (eq_of_heq (Sigma.mk.inj (Sum.inr.inj this)).2)
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact star_first_merge_lower hk r (lf t₁) (lf t₂) a b w hstar hab_ne hl1_lt hl2_lt
          (fun h => (ha_pos h).1) (fun h => (hb_pos h).1)
          (by have := (hb_pos hstar).2; omega)
          (fun h => by have := (hb_pos hstar).2; have := hw_ge h; omega)
          (fun h => (hw_spec h).2.2.1) hw_disj (fun h₁ h₂ => (hw_spec h₁).2.2.2.1 h₂)
          (fun h => by
            have := hmin h (Finset.mem_univ h)
            dsimp only [sec] at this
            rw [max_eq_right (Nat.le_of_lt hlt)] at this; exact this)
          hlt hadj_l1 hadj_l2 (fun h => (hw_spec h).2.2.2.2.2.2.1)
          (fun h => (hw_spec h).2.2.2.2.2.2.2.1) (fun h => (hw_spec h).2.2.2.2.2.2.2.2)
      · exact star_first_merge_lower hk r (lf t₂) (lf t₁) b a w hstar (fun h => (hab_ne h).symm)
          hl2_lt hl1_lt (fun h => (hb_pos h).1) (fun h => (ha_pos h).1)
          (by have := (ha_pos hstar).2; omega)
          (fun h => by have := (ha_pos hstar).2; have := hw_ge h; omega)
          (fun h => (hw_spec h).2.2.1) hw_disj (fun h₁ h₂ => ((hw_spec h₁).2.2.2.1 h₂).symm)
          (fun h => by
            have := hmin h (Finset.mem_univ h)
            dsimp only [sec] at this
            rw [max_eq_left (Nat.le_of_lt hgt), max_comm] at this; exact this)
          hgt hadj_l2 hadj_l1 (fun h => (hw_spec h).2.2.2.2.2.2.1.symm)
          (fun h => (hw_spec h).2.2.2.2.2.2.2.2) (fun h => (hw_spec h).2.2.2.2.2.2.2.1)

/-- **Universal `Alg. 1` Lower Bound on `K_{1, m}`:** for all `2 ≤ k, k + 1 ≤ m`, EVERY
`Alg1Execution` has `elimWidth ≥ min (m + 1) (2 * k)`. -/
theorem alg1_star_elimWidth_ge (k m : ℕ) (hk : 2 ≤ k) (hm : k + 1 ≤ m)
    (π : EliminationOrdering (StarVert m ⊕ Fin k))
    (L : PartialSumLifting (starInstance m k))
    (π' : EliminationOrdering (StarVert m ⊕ AuxVar L))
    (hL : L.Valid) (hAlg : Alg1Execution (starInstance m k) π L π') :
    min (m + 1) (2 * k) ≤ elimWidth (liftedGraph (starInstance m k) L) π' := by
  classical
  let S_idx : Finset (Fin (Fintype.card (StarVert m ⊕ Fin k))) :=
    Finset.univ.filter (fun s => π s ∈ starHubSet m k)
  have hS_ne : S_idx.Nonempty := by
    refine ⟨π.symm (Sum.inl starCenter), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Equiv.apply_symm_apply]; exact (mem_starHubSet_iff _).mpr (Or.inl rfl)
  rcases Finset.exists_min_image S_idx (fun s => s.val) hS_ne with ⟨s_min, hs_min, hmin⟩
  have hs_hub : π s_min ∈ starHubSet m k := (Finset.mem_filter.mp hs_min).2
  have hleaf : ∀ t : Fin s_min.val, ∃ i : Fin m, π ⟨t.val, by omega⟩ = Sum.inl (starLeaf i) := by
    intro t
    cases hv : π ⟨t.val, by omega⟩ with
    | inr h =>
      exfalso
      have hmem : (⟨t.val, by omega⟩ : Fin _) ∈ S_idx :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv ▸ (mem_starHubSet_iff _).mpr (Or.inr ⟨h, rfl⟩)⟩
      have := hmin _ hmem; dsimp only at this; omega
    | inl v =>
      cases v with
      | inl u =>
        cases u; exfalso
        have hmem : (⟨t.val, by omega⟩ : Fin _) ∈ S_idx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv ▸ (mem_starHubSet_iff _).mpr (Or.inl rfl)⟩
        have := hmin _ hmem; dsimp only at this; omega
      | inr i => exact ⟨i, rfl⟩
  by_cases hr0 : s_min.val = 0
  · have h0 : π ⟨0, by simp [StarVert]⟩ ∈ starHubSet m k := by
      have : (⟨0, by simp [StarVert]⟩ : Fin _) = s_min := Fin.ext hr0.symm
      rw [this]; exact hs_hub
    exact le_trans (min_le_left _ _) (star_alg1_lower_r0 hk hAlg h0)
  · by_cases hr1 : s_min.val = 1
    · have h1 : π ⟨1, by simp [StarVert]; omega⟩ ∈ starHubSet m k := by
        have : (⟨1, by simp [StarVert]; omega⟩ : Fin _) = s_min := Fin.ext hr1.symm
        rw [this]; exact hs_hub
      have h0_lf := hleaf ⟨0, by omega⟩
      exact le_trans (min_le_left _ _) (star_alg1_lower_r1 hk hm hL hAlg h0_lf h1)
    · have hr2 : 2 ≤ s_min.val := by omega
      exact le_trans (min_le_right _ _)
        (star_alg1_lower_rge2 hk hm hL hAlg s_min.val hr2 s_min.isLt hleaf
          (by simpa [Fin.eta] using hs_hub))

/-- **Main Theorem 3b(i):** universal `Alg. 1` lower bound and exact `GCL` attainment of
`min (m + 1) (2 * k)` on `starInstance m k`. -/
theorem mainTheorem3b_alg1_gcl (k m : ℕ) (hk : 2 ≤ k) (hm : k + 1 ≤ m) :
    (∀ (π : EliminationOrdering (StarVert m ⊕ Fin k))
       (L : PartialSumLifting (starInstance m k))
       (π' : EliminationOrdering (StarVert m ⊕ AuxVar L)),
      L.Valid → Alg1Execution (starInstance m k) π L π' →
      min (m + 1) (2 * k) ≤ elimWidth (liftedGraph (starInstance m k) L) π') ∧
    (∃ (π : EliminationOrdering (StarVert m ⊕ Fin k))
       (L : PartialSumLifting (starInstance m k))
       (π' : EliminationOrdering (StarVert m ⊕ AuxVar L)),
      L.Valid ∧ GCLExecution (starInstance m k) π L π' ∧
      elimWidth (liftedGraph (starInstance m k) L) π' = min (m + 1) (2 * k)) := by
  refine ⟨alg1_star_elimWidth_ge k m hk hm, ?_⟩
  by_cases hcmp : m + 1 ≤ 2 * k
  · rcases gcl_star_hubsFirst_le m k with ⟨π, L, π', hL, hGCL, hle⟩
    have hge := alg1_star_elimWidth_ge k m hk hm π L π' hL (gclExecution_to_alg1Execution hGCL)
    exact ⟨π, L, π', hL, hGCL, by omega⟩
  · rcases gcl_star_leavesFirst_le m k hk with ⟨π, L, π', hL, hGCL, hle⟩
    have hge := alg1_star_elimWidth_ge k m hk hm π L π' hL (gclExecution_to_alg1Execution hGCL)
    exact ⟨π, L, π', hL, hGCL, by omega⟩

end

end LiftedTreewidth
