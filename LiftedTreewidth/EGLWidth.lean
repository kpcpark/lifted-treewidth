module

public import LiftedTreewidth.EGLBounds
/-!
# Module 3A-4: Separator Boundary Closure (`PieceClosed`), Universal Degree Reduction & Main Theorem 2a
(`LiftedTreewidth/EGLWidth.lean`)

Builds on verified `LiftedTreewidth/EGLBounds.lean` (`finalizeLifting`, `finalizeOrdering`,
`buildEGL_alg1`, `buildEGL_gcl`) to establish:
1. Ordering-position utilities (`symm_lt_of_mem_append`, `symm_lt_of_flatMap_finRange`) and
   monotonic parent-interval / term-assignment locality for `evalMergeTree` and `rawMacroStep`.
2. Separator-based lifted boundary closure (`pieceClosed_subtree`) for any evaluated merge subtree.
3. The **Universal Degree Reduction Theorem** (`buildEGL_elimWidth_le`): reducing
   `elimWidth (liftedGraph I L) π' ≤ B` cleanly to pure `Finset`-level `MergeTreeCostLe`.
4. **Main Theorem 2a** (`mainTheorem2a_alg1` & `mainTheorem2a_treewidth`): global
   `min (w + Fintype.card K) (2 * w)` upper bound for `Algorithm 1` and `HasTreewidthLe` for all `w ≥ 0`.
-/

namespace LiftedTreewidth

@[expose] public section

open Finset SimpleGraph

/-! ### 1. Ordering Position Utilities & Monotonicity Helpers -/

/-- If `(List.finRange |W|).map π = l₁ ++ l₂` with `x ∈ l₁` and `y ∈ l₂`, then `π.symm x < π.symm y`. -/
theorem symm_lt_of_mem_append {W : Type*} [Fintype W] {π : EliminationOrdering W}
    {l₁ l₂ : List W} (hmap : (List.finRange (Fintype.card W)).map π = l₁ ++ l₂)
    {x y : W} (hx : x ∈ l₁) (hy : y ∈ l₂) :
    (π.symm x).val < (π.symm y).val := by
  have hlen : Fintype.card W = l₁.length + l₂.length := by
    have := congrArg List.length hmap
    simp only [List.length_map, List.length_finRange, List.length_append] at this
    exact this
  obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, hyj⟩ := List.getElem_of_mem hy
  have hpi : π ⟨i, by omega⟩ = x := by
    have hget := congrArg (fun l : List W => l[i]?) hmap
    have hL : ((List.finRange (Fintype.card W)).map π)[i]? = some (π ⟨i, by omega⟩) := by
      simp [show i < Fintype.card W by omega]
    have hR : (l₁ ++ l₂)[i]? = some x := by
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hxi]
    rw [hL, hR] at hget
    exact Option.some.inj hget
  have hpj : π ⟨l₁.length + j, by omega⟩ = y := by
    have hget := congrArg (fun l : List W => l[l₁.length + j]?) hmap
    have hL : ((List.finRange (Fintype.card W)).map π)[l₁.length + j]? =
        some (π ⟨l₁.length + j, by omega⟩) := by
      simp [show l₁.length + j < Fintype.card W by omega]
    have hR : (l₁ ++ l₂)[l₁.length + j]? = some y := by
      rw [List.getElem?_append_right (Nat.le_add_right _ _)]
      simp [List.getElem?_eq_getElem hj, hyj]
    rw [hL, hR] at hget
    exact Option.some.inj hget
  have hix : (π.symm x).val = i := by
    rw [← hpi, π.symm_apply_apply]
  have hjy : (π.symm y).val = l₁.length + j := by
    rw [← hpj, π.symm_apply_apply]
  omega

/-- Split `List.finRange n` around index `s : Fin n`. -/
theorem finRange_split {n : ℕ} (s : Fin n) :
    List.finRange n =
      ((List.finRange s.val).map (fun j => Fin.castLE (Nat.le_of_lt s.isLt) j)) ++
      [s] ++
      ((List.finRange (n - (s.val + 1))).map
        (fun j => ⟨s.val + 1 + j.val, by omega⟩)) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem_finRange]
    rw [List.append_assoc]
    by_cases h1 : i < s.val
    · rw [List.getElem?_append_left (by simp [h1]), List.getElem?_eq_getElem (by simp [h1])]
      simp
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange]
      by_cases h2 : i = s.val
      · subst h2; simp
      · have hgt : i - s.val = (i - s.val - 1) + 1 := by omega
        rw [List.singleton_append, hgt, List.getElem?_cons_succ, List.getElem?_eq_getElem (by simp; omega)]
        simp only [List.getElem_map, List.getElem_finRange, Option.some.injEq]
        apply Fin.ext; simp only [Fin.val_cast]; omega
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- If `(List.finRange |W|).map π = (List.finRange n).flatMap f`, items from earlier steps
precede items from later steps. -/
theorem symm_lt_of_flatMap_finRange {W : Type*} [Fintype W] {n : ℕ} {π : EliminationOrdering W}
    {f : Fin n → List W}
    (hmap : (List.finRange (Fintype.card W)).map π = (List.finRange n).flatMap f)
    {s₁ s₂ : Fin n} (hlt : s₁.val < s₂.val) {x y : W} (hx : x ∈ f s₁) (hy : y ∈ f s₂) :
    (π.symm x).val < (π.symm y).val := by
  have hsp := finRange_split s₂
  rw [hsp, List.flatMap_append, List.flatMap_append, List.append_assoc] at hmap
  refine symm_lt_of_mem_append hmap ?_ ?_
  · rw [List.mem_flatMap]
    refine ⟨s₁, ?_, hx⟩
    rw [List.mem_map]
    exact ⟨⟨s₁.val, hlt⟩, List.mem_finRange _, Fin.ext rfl⟩
  · exact List.mem_append_left _ (by simp [hy])

/-- Symmetry of `ReachableUpTo`. -/
theorem ReachableUpTo.symm {V K : Type*} {n : ℕ} {I : CouplingInstance V K}
    {π : Fin n ≃ (V ⊕ K)} {e : ℕ} {a b : V ⊕ K}
    (h : ReachableUpTo I π e a b) : ReachableUpTo I π e b a := by
  rcases h with ⟨p, hp⟩
  exact ⟨p.reverse, fun z hz => hp z (by simpa [Walk.support_reverse] using hz)⟩

/-- Boundary of `evalMergeTree` equals the pure `Finset` `MergeTree.boundary`. -/
theorem evalMergeTree_boundary_eq {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} (s : ℕ) (closeH : Option K) (t : MergeTree (RawPiece V K))
    (st : RawEGLState I) :
    (evalMergeTree s closeH t st).1.boundary = t.boundary := by
  induction t generalizing closeH st with
  | leaf p => rfl
  | node l r ihl ihr =>
    dsimp only [evalMergeTree, mergeTwoRaw, MergeTree.boundary]
    rw [ihl none st, ihr none _]

/-- Vertices of `evalMergeTree` equal the union of leaf `verts`. -/
theorem evalMergeTree_verts_mem {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} (s : ℕ) (closeH : Option K) (t : MergeTree (RawPiece V K))
    (st : RawEGLState I) (x : V ⊕ K) :
    x ∈ (evalMergeTree s closeH t st).1.verts ↔ ∃ p ∈ t.leaves, x ∈ p.verts := by
  induction t generalizing closeH st with
  | leaf p => simp [evalMergeTree, MergeTree.leaves]
  | node l r ihl ihr =>
    simp only [evalMergeTree, mergeTwoRaw, MergeTree.leaves, Finset.mem_union, List.mem_append,
      ihl none st, ihr none _]
    constructor
    · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
      · exact ⟨p, Or.inl hp, hx⟩
      · exact ⟨p, Or.inr hp, hx⟩
    · rintro ⟨p, hp | hp, hx⟩
      · exact Or.inl ⟨p, hp, hx⟩
      · exact Or.inr ⟨p, hp, hx⟩

/-- Every aux emitted inside `mergeTwoRaw` gets a parent `≥ st.nextId h`. -/
theorem mergeTwoRaw_em_parent_ge {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} (s : ℕ) (closeH : Option K) (p₁ p₂ : RawPiece V K)
    (st : RawEGLState I)
    (hdisj : ∀ h n₁ n₂, p₁.sums h = some n₁ → p₂.sums h = some n₂ → n₁ ≠ n₂)
    (hbounds : ∀ p ∈ [p₁, p₂], ∀ h n, p.sums h = some n →
      n < st.nextId h ∧ st.emittedAt h n = none) :
    let res := mergeTwoRaw s closeH p₁ p₂ st
    ∀ h t, (h, t) ∈ res.2.1 →
      st.nextId h ≤ res.2.2.parentOf h t ∧ res.2.2.parentOf h t < res.2.2.nextId h := by
  dsimp only [mergeTwoRaw]
  have hspec := foldl_mergeOneKey_spec s closeH p₁.sums p₂.sums (orderedKeys closeH)
    (orderedKeys_nodup closeH) (mergeBaseSums p₁ p₂) [] st
    (fun h _ => hdisj h)
    (fun h _ n₁ n₂ h1 h2 => ⟨(hbounds p₁ (by simp) h n₁ h1).1, (hbounds p₂ (by simp) h n₂ h2).1⟩)
  intro h t ht
  rw [hspec.1, List.nil_append, List.mem_flatMap] at ht
  rcases ht with ⟨k, _, hk⟩
  cases h1 : p₁.sums k with
  | none => simp [h1] at hk
  | some n₁ =>
    cases h2 : p₂.sums k with
    | none => simp [h1, h2] at hk
    | some n₂ =>
      simp only [h1, h2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
      have hmh := hspec.2.2.2 k (mem_orderedKeys closeH k)
      rw [h1, h2] at hmh
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hmh.2.2.2.2.1, hmh.1]; exact ⟨le_rfl, Nat.lt_succ_self _⟩
      · rw [hmh.2.2.2.1, hmh.1]; exact ⟨le_rfl, Nat.lt_succ_self _⟩

/-- Every aux emitted inside `evalMergeTree` gets a parent inside `[st.nextId h, res.2.2.nextId h)`. -/
theorem evalMergeTree_em_parent_ge {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} (s : ℕ) (closeH : Option K) (t : MergeTree (RawPiece V K))
    (st : RawEGLState I)
    (hdisj : t.leaves.Pairwise (fun p₁ p₂ =>
      ∀ h n₁ n₂, p₁.sums h = some n₁ → p₂.sums h = some n₂ → n₁ ≠ n₂))
    (hbounds : ∀ p ∈ t.leaves, ∀ h n, p.sums h = some n →
      n < st.nextId h ∧ st.emittedAt h n = none)
    (hfresh : ∀ h t', st.nextId h ≤ t' → st.emittedAt h t' = none)
    (hclose : ∀ hc, closeH = some hc → ∀ p ∈ t.leaves, (p.sums hc).isSome) :
    let res := evalMergeTree s closeH t st
    ∀ h c, (h, c) ∈ res.2.1 →
      st.nextId h ≤ res.2.2.parentOf h c ∧ res.2.2.parentOf h c < res.2.2.nextId h := by
  induction t generalizing closeH st with
  | leaf p => dsimp only [evalMergeTree]; intro h c hc; cases hc
  | node l r ihl ihr =>
    dsimp only [evalMergeTree]
    have hdlr := List.pairwise_append.mp hdisj
    let res₁ := evalMergeTree s none l st
    have hs₁ := evalMergeTree_summary s none l st hdlr.1
      (fun p hp => hbounds p (List.mem_append_left _ hp)) hfresh (fun _ h => by cases h)
    have hbr₁ : ∀ p ∈ r.leaves, ∀ h n, p.sums h = some n →
        n < res₁.2.2.nextId h ∧ res₁.2.2.emittedAt h n = none := by
      intro p hp h n hn
      have hb := hbounds p (List.mem_append_right _ hp) h n hn
      have hout : ∀ q ∈ l.leaves, q.sums h ≠ some n := fun q hq hqn =>
        hdlr.2.2 q hq p hp h n n hqn hn rfl
      exact ⟨lt_of_lt_of_le hb.1 (hs₁.nextId_le h), (hs₁.unemitted_outside h n hb.1 hb.2 hout).1⟩
    let res₂ := evalMergeTree s none r res₁.2.2
    have hs₂ := evalMergeTree_summary s none r res₁.2.2 hdlr.2.1 hbr₁ hs₁.fresh_after
      (fun _ h => by cases h)
    have hdisj₁₂ : ∀ h n₁ n₂, res₁.1.sums h = some n₁ → res₂.1.sums h = some n₂ → n₁ ≠ n₂ := by
      intro h n₁ n₂ h1 h2 heq; subst heq
      have op₁ := hs₁.out_sum_prop h n₁ h1; have op₂ := hs₂.out_sum_prop h n₁ h2
      rcases op₂.2.2 with hge2 | ⟨q, hq, hq2⟩
      · exact absurd op₁.1 (not_lt_of_ge hge2)
      · rcases op₁.2.2 with hge1 | ⟨p, hp, hp1⟩
        · exact absurd (hbounds q (List.mem_append_right _ hq) h n₁ hq2).1 (not_lt_of_ge hge1)
        · exact hdlr.2.2 p hp q hq h n₁ n₁ hp1 hq2 rfl
    have hbounds₁₂ : ∀ p ∈ [res₁.1, res₂.1], ∀ h n, p.sums h = some n →
        n < res₂.2.2.nextId h ∧ res₂.2.2.emittedAt h n = none := by
      intro p hp h n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · have op₁ := hs₁.out_sum_prop h n hn
        have hout : ∀ q ∈ r.leaves, q.sums h ≠ some n := by
          intro q hq hqn
          rcases op₁.2.2 with hge1 | ⟨p₀, hp₀, hp₀n⟩
          · exact absurd (hbounds q (List.mem_append_right _ hq) h n hqn).1 (not_lt_of_ge hge1)
          · exact hdlr.2.2 p₀ hp₀ q hq h n n hp₀n hqn rfl
        exact ⟨lt_of_lt_of_le op₁.1 (hs₂.nextId_le h), (hs₂.unemitted_outside h n op₁.1 op₁.2.1 hout).1⟩
      · have op₂ := hs₂.out_sum_prop h n hn
        exact ⟨op₂.1, op₂.2.1⟩
    have hclose₁₂ : ∀ hc, closeH = some hc → (res₁.1.sums hc).isSome ∧ (res₂.1.sums hc).isSome := by
      intro hc hcl
      obtain ⟨pl, hpl⟩ := l.leaves_nonempty; obtain ⟨pr, hpr⟩ := r.leaves_nonempty
      exact ⟨(hs₁.sums_open hc (Or.inl (by simp))).mpr
          ⟨pl, hpl, hclose hc hcl pl (List.mem_append_left _ hpl)⟩,
        (hs₂.sums_open hc (Or.inl (by simp))).mpr
          ⟨pr, hpr, hclose hc hcl pr (List.mem_append_right _ hpr)⟩⟩
    let res₃ := mergeTwoRaw s closeH res₁.1 res₂.1 res₂.2.2
    have hs₃ := mergeTwoRaw_summary s closeH res₁.1 res₂.1 res₂.2.2 hdisj₁₂ hbounds₁₂ hs₂.fresh_after hclose₁₂
    have hih₁ := ihl none st hdlr.1 (fun p hp => hbounds p (List.mem_append_left _ hp))
      hfresh (fun _ h => by cases h)
    have hih₂ := ihr none res₁.2.2 hdlr.2.1 hbr₁ hs₁.fresh_after (fun _ h => by cases h)
    have h3 := mergeTwoRaw_em_parent_ge s closeH res₁.1 res₂.1 res₂.2.2 hdisj₁₂ hbounds₁₂
    intro h c hc
    simp only [List.mem_append] at hc
    rcases hc with (hc1 | hc2) | hc3
    · have hp1 := hs₁.em_parent h c hc1
      have hc1_lt : c < res₁.2.2.nextId h := lt_trans hp1.1 hp1.2.1
      have hem1 := ((hs₁.newly_emitted h c hc1_lt).mpr hc1).1
      have p2 := hs₂.emitted_pres h c hc1_lt (by rw [hem1]; rfl)
      have p3 := hs₃.emitted_pres h c (lt_of_lt_of_le hc1_lt (hs₂.nextId_le h))
        (by rw [p2.2, hem1]; rfl)
      rw [show res₃.2.2.parentOf h c = res₁.2.2.parentOf h c from p3.1.trans p2.1]
      have ⟨hle, hlt⟩ := hih₁ h c hc1
      exact ⟨hle, lt_of_lt_of_le hlt ((hs₂.nextId_le h).trans (hs₃.nextId_le h))⟩
    · have hp2 := hs₂.em_parent h c hc2
      have hc2_lt : c < res₂.2.2.nextId h := lt_trans hp2.1 hp2.2.1
      have hem2 := ((hs₂.newly_emitted h c hc2_lt).mpr hc2).1
      have p3 := hs₃.emitted_pres h c hc2_lt (by rw [hem2]; rfl)
      rw [p3.1]
      have ⟨hle, hlt⟩ := hih₂ h c hc2
      exact ⟨(hs₁.nextId_le h).trans hle, lt_of_lt_of_le hlt (hs₃.nextId_le h)⟩
    · have ⟨hle, hlt⟩ := h3 h c hc3
      exact ⟨((hs₁.nextId_le h).trans (hs₂.nextId_le h)).trans hle, hlt⟩

/-- `out.acc'.boundary.card ≤ elimWidth (hubGraph I) π` at every macro-step `s`. -/
theorem rawMacroStep_acc'_boundary_card_le {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K))) :
    let prev := runRawEGLState I π policy s.val
    (rawMacroStep I π policy s prev.1 prev.2).acc'.boundary.card ≤ elimWidth (hubGraph I) π := by
  dsimp only
  let prev := runRawEGLState I π policy s.val
  let out := rawMacroStep I π policy s prev.1 prev.2
  have hinv1 := runRawEGLState_inv I hI π policy (s.val + 1) s.isLt
  have hnext : (runRawEGLState I π policy (s.val + 1)).1 = out.nextPieces := by
    dsimp only [runRawEGLState]; simp only [s.isLt, ↓reduceDIte]; rfl
  by_cases hne : out.acc'.boundary.Nonempty
  · have hmem : out.acc' ∈ (runRawEGLState I π policy (s.val + 1)).1 := by
      rw [hnext]
      cases hv : π s with
      | inl x =>
        have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
        dsimp only [out] at hne ⊢; rw [hout] at hne ⊢
        simp only [Or.inl hne, ↓reduceIte]
        exact List.mem_cons_self
      | inr hc =>
        have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
        dsimp only [out] at hne ⊢; rw [hout] at hne ⊢
        simp only [Or.inl hne, ↓reduceIte]
        exact List.mem_cons_self
    exact hinv1.hub.boundary_card_le s.isLt hmem
  · change out.acc'.boundary.card ≤ elimWidth (hubGraph I) π
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]; exact Nat.zero_le _

/-- Every vertex in `mres.1.boundary ∪ rawUnelimNbrs I π s` is either `π s` or in `out.acc'.boundary`. -/
theorem rawMacroStep_acc'_boundary_eq {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K))) :
    let prev := runRawEGLState I π policy s.val
    (rawMacroStep I π policy s prev.1 prev.2).acc'.boundary =
      ((rawMergeRes I π policy s prev.1 prev.2).1.boundary ∪ rawUnelimNbrs I π s).erase (π s) := by
  dsimp only
  let prev := runRawEGLState I π policy s.val
  cases hv : π s with
  | inl x =>
    have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
    change (rawMacroStep I π policy s prev.1 prev.2).acc'.boundary = _
    rw [hout, hv]
  | inr hc =>
    have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
    change (rawMacroStep I π policy s prev.1 prev.2).acc'.boundary = _
    rw [hout, hv]

/-- At a hub step `π s = Sum.inr hc`, `rawUnelimNbrs I π s` has no hub vertices. -/
theorem rawUnelimNbrs_hub_only_vars {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (s : Fin (Fintype.card (V ⊕ K))) (hc : K) (hv : π s = Sum.inr hc)
    {u : V ⊕ K} (hu : u ∈ rawUnelimNbrs I π s) :
    ∃ v : V, u = Sum.inl v ∧ v ∈ varPart (rawUnelimNbrs I π s) := by
  have hadj : (hubGraph I).Adj (π s) u := by
    simp only [rawUnelimNbrs, Finset.mem_filter] at hu
    exact hu.2.2
  rw [hv] at hadj
  cases u with
  | inl v => exact ⟨v, rfl, mem_varPart_iff.mpr hu⟩
  | inr _ => exact False.elim hadj

/-- Every node assigned a term at macro-step `s` is allocated AFTER `rawMergeRes` (or is `rootOf hc`). -/
theorem term_assign_not_in_merge_nonroot {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (h : K) (i : Fin (I.terms h).length)
    (t : ℕ) (ht_ge : (runRawEGLState I π policy s.val).2.nextId h ≤ t)
    (ht_lt : t < (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
      (runRawEGLState I π policy s.val).2).2.2.nextId h)
    (ht_ne_rt : t ≠ (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf h) :
    (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.assignOf h i ≠ t := by
  let prev := runRawEGLState I π policy s.val
  let mres := rawMergeRes I π policy s prev.1 prev.2
  let out := rawMacroStep I π policy s prev.1 prev.2
  let stF := (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2
  have ht_ge' : prev.2.nextId h ≤ t := ht_ge
  have ht_lt' : t < mres.2.2.nextId h := ht_lt
  have ht_ne_rt' : t ≠ stF.rootOf h := ht_ne_rt
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
  have hmono1F := runRawEGLState_mono I hI π policy s.isLt le_rfl
  have hnext_st : (runRawEGLState I π policy (s.val + 1)).2 = out.st' := by
    dsimp only [runRawEGLState]; simp only [s.isLt, ↓reduceDIte]; rfl
  have hms := rawMacroStep_mergeSummary I π policy s hinv
  have hcr_t : stF.createdAt h t = s.val := by
    have hcr_m : mres.2.2.createdAt h t = s.val := hms.createdAt_new h t ht_ge' ht_lt'
    have hcr_out : out.st'.createdAt h t = s.val ∧ t < out.st'.nextId h := by
      cases hv : π s with
      | inl x =>
        have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
        have hvspec := foldl_varNodeStep_spec I π s x mres.1.sums (Finset.univ : Finset K).toList
          (Finset.nodup_toList _) mres.1.sums [] mres.2.2
        have hvh := hvspec.2.2.2 h (Finset.mem_toList.mpr (Finset.mem_univ h))
        dsimp only [out]; rw [hout]; dsimp only [varNodeStep]
        by_cases hact : ∃ j, isActiveTermAt I π s x h j
        · have h1 := hvh.1 hact
          exact ⟨(h1.2.2.2.1 t (Nat.ne_of_lt ht_lt')).trans hcr_m,
            by rw [h1.2.1]; exact Nat.lt_succ_of_lt ht_lt'⟩
        · have h2 := hvh.2 hact
          exact ⟨(congrFun h2.2.2.2.2.1 t).trans hcr_m, by rw [h2.2.1]; exact ht_lt'⟩
      | inr hc =>
        have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
        dsimp only [out]; rw [hout]; dsimp only
        have hmres_id : rawMergeRes I π policy s prev.1 prev.2 = mres := rfl
        rw [hmres_id]
        cases hm0 : mres.1.sums hc with
        | none =>
          by_cases h2 : 2 ≤ (prev.1.filter (fun p => π s ∈ p.boundary)).length
          · simp only [h2, ↓reduceIte, RawEGLState.assignWhere]; exact ⟨hcr_m, ht_lt'⟩
          · simp only [h2, ↓reduceIte, RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
            by_cases hhh : h = hc
            · subst hhh
              have hne1 : t ≠ mres.2.2.nextId h + 1 := by omega
              have hne0 : t ≠ mres.2.2.nextId h := Nat.ne_of_lt ht_lt'
              simp [hne1, hne0, hcr_m]; omega
            · simp [hhh, hcr_m, ht_lt']
        | some na =>
          simp only [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
          by_cases hhh : h = hc
          · subst hhh
            have hne0 : t ≠ mres.2.2.nextId h := Nat.ne_of_lt ht_lt'
            simp [hne0, hcr_m]; omega
          · simp [hhh, hcr_m, ht_lt']
    exact (hmono1F.createdAt_eq h t (hnext_st.symm ▸ hcr_out.2)).trans
      (by rw [hnext_st]; exact hcr_out.1)
  intro heq
  have htd := hinvF.term_done h i (termStep_lt I π h i)
  have hts_eq : termStep I π h i = s.val := by
    have := htd.2; rw [heq, hcr_t] at this; exact this.symm
  have hasgF : stF.assignOf h i = out.st'.assignOf h i := by
    have := hmono1F.assignOf_eq h i (by omega); rw [hnext_st] at this; exact this
  have heq' : out.st'.assignOf h i = t := hasgF.symm.trans heq
  cases hv : π s with
  | inl x =>
    have hact_i : isActiveTermAt I π s x h i := (isActiveTermAt_iff_termStep I π s x h i hv).mpr hts_eq
    have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
    have hvspec := foldl_varNodeStep_spec I π s x mres.1.sums (Finset.univ : Finset K).toList
      (Finset.nodup_toList _) mres.1.sums [] mres.2.2
    have hvh := (hvspec.2.2.2 h (Finset.mem_toList.mpr (Finset.mem_univ h))).1 ⟨i, hact_i⟩
    have hasg : out.st'.assignOf h i = mres.2.2.nextId h := by
      dsimp only [out]; rw [hout]; exact (hvh.2.2.2.2.1 i).1 hact_i
    rw [hasg] at heq'; omega
  | inr hc =>
    have hhh : h = hc := by
      have hpos : (π.symm (Sum.inr hc)).val = s.val := by rw [← hv, π.symm_apply_apply]
      by_contra hne
      have hne_s : (π.symm (Sum.inr h)).val ≠ s.val := fun heq'' =>
        hne (Sum.inr.inj (π.symm.injective (Fin.ext (heq''.trans hpos.symm))))
      dsimp only [termStep] at hts_eq
      split_ifs at hts_eq with hne_supp
      · have hinf : ((I.terms h).get i).supp.inf' hne_supp (fun u => (π.symm (Sum.inl u)).val) = s.val := by
          omega
        obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' hne_supp (fun u => (π.symm (Sum.inl u)).val)
        have : π.symm (Sum.inl u₀) = s := Fin.ext (hu₀.symm.trans hinf)
        have hEq : Sum.inl u₀ = π s := π.symm_apply_eq.mp this
        rw [hv] at hEq; exact Sum.inl_ne_inr hEq
      · exact hne_s hts_eq
    subst hhh
    have hrt_i : isRootTermAt I π s h i := (isRootTermAt_iff_termStep I π s h i hv).mpr hts_eq
    have hrtF : stF.rootOf h = out.st'.rootOf h := by
      have hpos : (π.symm (Sum.inr h)).val = s.val := by rw [← hv, π.symm_apply_apply]
      have := (hmono1F.rootOf_eq h (by omega)).1; rw [hnext_st] at this; exact this
    have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 h hv
    have hmres_id : rawMergeRes I π policy s prev.1 prev.2 = mres := rfl
    dsimp only [out] at heq' hrtF; rw [hout] at heq' hrtF; dsimp only at heq' hrtF
    rw [hmres_id] at heq' hrtF
    cases hm0 : mres.1.sums h with
    | none =>
      rw [hm0] at heq' hrtF
      by_cases h2 : 2 ≤ (prev.1.filter (fun p => π s ∈ p.boundary)).length
      · simp only [h2, ↓reduceIte, RawEGLState.assignWhere, ↓reduceDIte, hrt_i] at heq' hrtF
        exact ht_ne_rt' (heq'.symm.trans hrtF.symm)
      · simp only [h2, ↓reduceIte, RawEGLState.alloc, RawEGLState.setParent,
          RawEGLState.assignWhere, ↓reduceDIte] at heq' hrtF
        by_cases hi0 : i.val = 0
        · simp [hi0] at heq'; omega
        · simp [hi0, hrt_i] at heq'; omega
    | some na =>
      rw [hm0] at heq' hrtF
      simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hrt_i] at heq'
      omega

/-! ### 2. Separator-Based Lifted Boundary Closure (`PieceClosed`) -/

/-- Any node allocated at or after macro-step `s` has `createdAt ≥ s`. -/
theorem createdAt_ge_of_ge_nextId {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) (hs₂ : s₂ ≤ Fintype.card (V ⊕ K))
    (h : K) (t : ℕ)
    (ht_ge : (runRawEGLState I π policy s₁).2.nextId h ≤ t)
    (ht_lt : t < (runRawEGLState I π policy s₂).2.nextId h) :
    s₁ ≤ (runRawEGLState I π policy s₂).2.createdAt h t := by
  induction s₂ with
  | zero =>
    have h0 : s₁ = 0 := Nat.eq_zero_of_le_zero hle
    omega
  | succ k ih =>
    by_cases hlt_k : t < (runRawEGLState I π policy k).2.nextId h
    · have hle' : s₁ ≤ k := by
        by_contra hgt
        have heq : s₁ = k + 1 := by omega
        subst heq
        have hmono := runRawEGLState_mono I hI π policy (Nat.le_succ k) hs₂
        have := hmono.nextId_le h
        -- If `s₁ = k + 1`, `ht_ge` contradicts `ht_lt`
        omega
      have hmono := runRawEGLState_mono I hI π policy (Nat.le_succ k) hs₂
      rw [hmono.createdAt_eq h t hlt_k]
      exact ih hle' (Nat.le_of_lt hs₂) hlt_k
    · have hinv := runRawEGLState_inv I hI π policy k (Nat.le_of_lt hs₂)
      have hpost : PostStepProp I π policy ⟨k, hs₂⟩ := by
        cases hv : π ⟨k, hs₂⟩ with
        | inl x => exact rawMacroStep_post_inl I π policy ⟨k, hs₂⟩ hinv x hv
        | inr hc => exact rawMacroStep_post_inr I hI π policy ⟨k, hs₂⟩ hinv hc hv
      have hnext : (runRawEGLState I π policy (k + 1)).2 =
          (rawMacroStep I π policy ⟨k, hs₂⟩ (runRawEGLState I π policy k).1
            (runRawEGLState I π policy k).2).st' := by
        dsimp only [runRawEGLState]; simp only [show k < Fintype.card (V ⊕ K) from hs₂, ↓reduceDIte]
      rw [hnext] at ht_lt ⊢
      have hge_k : (runRawEGLState I π policy k).2.nextId h ≤ t := by omega
      rw [hpost.created_new h t hge_k ht_lt]
      by_cases hle' : s₁ ≤ k
      · exact hle'
      · have heq : s₁ = k + 1 := by omega
        subst heq; rw [hnext] at ht_ge; omega

/-- Context packaging an evaluated `closeH = none` merge subtree inside macro-step `s`. -/
structure SubtreeCtx {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (sub : MergeTree (RawPiece V K)) (st₀ : RawEGLState I) : Prop where
  leaves_mem : ∀ p ∈ sub.leaves, p ∈ (runRawEGLState I π policy s.val).1
  leaves_disj_verts : sub.leaves.Pairwise (fun p₁ p₂ => Disjoint p₁.verts p₂.verts)
  leaves_disj_sums : sub.leaves.Pairwise (fun p₁ p₂ =>
    ∀ h n₁ n₂, p₁.sums h = some n₁ → p₂.sums h = some n₂ → n₁ ≠ n₂)
  prev_le_st₀ : ∀ h, (runRawEGLState I π policy s.val).2.nextId h ≤ st₀.nextId h
  prev_em_st₀ : ∀ h t, t < (runRawEGLState I π policy s.val).2.nextId h →
    ((runRawEGLState I π policy s.val).2.emittedAt h t).isSome → (st₀.emittedAt h t).isSome
  bounds : ∀ p ∈ sub.leaves, ∀ h n, p.sums h = some n →
    n < st₀.nextId h ∧ st₀.emittedAt h n = none
  fresh : ∀ h t, st₀.nextId h ≤ t → st₀.emittedAt h t = none
  res_le_mres : ∀ h, (evalMergeTree s.val none sub st₀).2.2.nextId h ≤
    (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
      (runRawEGLState I π policy s.val).2).2.2.nextId h
  res_le_F : ∀ h, (evalMergeTree s.val none sub st₀).2.2.nextId h ≤
    (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.nextId h
  em_F : ∀ h t, t < (evalMergeTree s.val none sub st₀).2.2.nextId h →
    ((evalMergeTree s.val none sub st₀).2.2.emittedAt h t).isSome →
    (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.parentOf h t =
      (evalMergeTree s.val none sub st₀).2.2.parentOf h t ∧
    (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.emittedAt h t =
      (evalMergeTree s.val none sub st₀).2.2.emittedAt h t
  cr_F : ∀ h t, t < (evalMergeTree s.val none sub st₀).2.2.nextId h →
    (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.createdAt h t =
      (evalMergeTree s.val none sub st₀).2.2.createdAt h t
  new_ne_root : ∀ h t, st₀.nextId h ≤ t → t < (evalMergeTree s.val none sub st₀).2.2.nextId h →
    t ≠ (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf h
  out_ne_root : ∀ h t, (evalMergeTree s.val none sub st₀).1.sums h = some t →
    t ≠ (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf h
  child_of_new : ∀ h t c, st₀.nextId h ≤ t → t < (evalMergeTree s.val none sub st₀).2.2.nextId h →
    c < (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.nextId h →
    ((runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.emittedAt h c).isSome →
    (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.parentOf h c = t →
    (h, c) ∈ (evalMergeTree s.val none sub st₀).2.1

/-- Full lifted vertex region of an evaluated merge subtree `sub` (including its open carried sums). -/
noncomputable def subtreeRegion {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (sub : MergeTree (RawPiece V K)) (st₀ : RawEGLState I) :
    Set (V ⊕ AuxVar (finalizeLifting I hI π policy)) :=
  let res := evalMergeTree s.val none sub st₀
  let stF := (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2
  { z | match z with
    | Sum.inl v => Sum.inl v ∈ res.1.verts
    | Sum.inr ⟨h, ⟨t, _⟩⟩ =>
        (∃ hc : stF.createdAt h t.val < Fintype.card (V ⊕ K),
          stF.createdAt h t.val < s.val ∧ π ⟨stF.createdAt h t.val, hc⟩ ∈ res.1.verts) ∨
        (st₀.nextId h ≤ t.val ∧ t.val < res.2.2.nextId h) }

/-- Finset of open (still-carried) auxiliary variables exiting an evaluated merge subtree `sub`. -/
noncomputable def subtreeOpenAux {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (sub : MergeTree (RawPiece V K)) (st₀ : RawEGLState I) :
    Finset (V ⊕ AuxVar (finalizeLifting I hI π policy)) :=
  let res := evalMergeTree s.val none sub st₀
  letI := Classical.decPred (fun z : V ⊕ AuxVar (finalizeLifting I hI π policy) =>
    match z with | Sum.inl _ => False | Sum.inr a => res.1.sums a.1 = some a.2.1.val)
  Finset.univ.filter (fun z => match z with
    | Sum.inl _ => False
    | Sum.inr a => res.1.sums a.1 = some a.2.1.val)

/-- Lifted interior of an evaluated merge subtree `sub`: `subtreeRegion \ subtreeOpenAux`. -/
noncomputable def subtreeInterior {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (sub : MergeTree (RawPiece V K)) (st₀ : RawEGLState I) :
    Set (V ⊕ AuxVar (finalizeLifting I hI π policy)) :=
  subtreeRegion I hI π policy s sub st₀ \ (subtreeOpenAux I hI π policy s sub st₀ : Set _)

theorem mem_subtreeOpenAux_iff {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (sub : MergeTree (RawPiece V K)) (st₀ : RawEGLState I)
    (z : V ⊕ AuxVar (finalizeLifting I hI π policy)) :
    z ∈ subtreeOpenAux I hI π policy s sub st₀ ↔
      ∃ a : AuxVar (finalizeLifting I hI π policy),
        z = Sum.inr a ∧ (evalMergeTree s.val none sub st₀).1.sums a.1 = some a.2.1.val := by
  dsimp only [subtreeOpenAux]
  cases z with
  | inl _ => simp
  | inr a => simp

theorem subtreeOpenAux_card {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {hI : I.Valid} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {s : Fin (Fintype.card (V ⊕ K))}
    {sub : MergeTree (RawPiece V K)} {st₀ : RawEGLState I}
    (hctx : SubtreeCtx I hI π policy s sub st₀) :
    (subtreeOpenAux I hI π policy s sub st₀).card = (hubPart sub.boundary).card := by
  let L := finalizeLifting I hI π policy
  let res := evalMergeTree s.val none sub st₀
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hsum := evalMergeTree_summary s.val none sub st₀ hctx.leaves_disj_sums hctx.bounds hctx.fresh
    (fun _ h => by cases h)
  have hopen_iff : ∀ h : K, h ∈ hubPart sub.boundary ↔ (res.1.sums h).isSome := by
    intro h
    rw [mem_hubPart_iff, ← evalMergeTree_boundary_eq s.val none sub st₀, hsum.boundary_iff,
      hsum.sums_open h (Or.inl (by simp))]
    exact exists_congr fun p => and_congr_right fun hp =>
      hinv.carry_iff p (hctx.leaves_mem p hp) h
  symm
  refine Finset.card_bij
    (fun (h : K) (hh : h ∈ hubPart sub.boundary) =>
      let ht_ex := Option.isSome_iff_exists.mp ((hopen_iff h).mp hh)
      let t := ht_ex.choose
      let ht_eq : res.1.sums h = some t := ht_ex.choose_spec
      let ht_lt : t < (L.tree h).numNodes :=
        lt_of_lt_of_le (hsum.out_sum_prop h t ht_eq).1 (hctx.res_le_F h)
      let ht_ne : (⟨t, ht_lt⟩ : Fin (L.tree h).numNodes) ≠ (L.tree h).root :=
        fun heq => hctx.out_ne_root h t ht_eq (congrArg Fin.val heq)
      Sum.inr ⟨h, ⟨⟨t, ht_lt⟩, ht_ne⟩⟩) ?_ ?_ ?_
  · intro h hh
    rw [mem_subtreeOpenAux_iff]
    exact ⟨_, rfl, (Option.isSome_iff_exists.mp ((hopen_iff h).mp hh)).choose_spec⟩
  · intro h₁ hh₁ h₂ hh₂ heq
    have hsig := Sum.inr.inj heq
    exact congrArg Sigma.fst hsig
  · intro z hz
    rw [mem_subtreeOpenAux_iff] at hz
    rcases hz with ⟨⟨h, ⟨t, hne⟩⟩, rfl, hsum_h⟩
    have hh : h ∈ hubPart sub.boundary := (hopen_iff h).mpr (by rw [hsum_h]; rfl)
    refine ⟨h, hh, ?_⟩
    have ht_eq := (Option.isSome_iff_exists.mp ((hopen_iff h).mp hh)).choose_spec
    have hval : (Option.isSome_iff_exists.mp ((hopen_iff h).mp hh)).choose = t.val :=
      Option.some.inj (ht_eq.symm.trans hsum_h)
    dsimp only
    congr 1
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext hval)))

/-- Every open aux in `subtreeOpenAux` lies inside `subtreeRegion`. -/
theorem subtreeOpenAux_subset_region {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {hI : I.Valid} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {s : Fin (Fintype.card (V ⊕ K))}
    {sub : MergeTree (RawPiece V K)} {st₀ : RawEGLState I}
    (hctx : SubtreeCtx I hI π policy s sub st₀)
    {z : V ⊕ AuxVar (finalizeLifting I hI π policy)}
    (hz : z ∈ subtreeOpenAux I hI π policy s sub st₀) :
    z ∈ subtreeRegion I hI π policy s sub st₀ := by
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hmono0F := runRawEGLState_mono I hI π policy (Nat.le_of_lt s.isLt) le_rfl
  have hsum := evalMergeTree_summary s.val none sub st₀ hctx.leaves_disj_sums hctx.bounds hctx.fresh
    (fun _ h => by cases h)
  rw [mem_subtreeOpenAux_iff] at hz
  rcases hz with ⟨⟨h, ⟨t, hne⟩⟩, rfl, hsum_h⟩
  have hop := hsum.out_sum_prop h t.val hsum_h
  rcases hop.2.2 with hge | ⟨p, hp, hpt⟩
  · exact Or.inr ⟨hge, hop.1⟩
  · left
    have hsp := hinv.sums_prop p (hctx.leaves_mem p hp) h t.val hpt
    have hcrF := hmono0F.createdAt_eq h t.val hsp.1
    have hlt_s := hinv.created_lt h t.val hsp.1
    rcases hsp.2.2 with ⟨hc, hmem_p⟩
    have hc' : (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.createdAt h t.val <
        Fintype.card (V ⊕ K) := hcrF.symm ▸ hc
    refine ⟨hc', hcrF.symm ▸ hlt_s, (hsum.verts_iff _).mpr ⟨p, hp, ?_⟩⟩
    have hfin : (⟨(runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.createdAt h t.val, hc'⟩ :
        Fin (Fintype.card (V ⊕ K))) =
        ⟨(runRawEGLState I π policy s.val).2.createdAt h t.val, hc⟩ := Fin.ext hcrF
    rw [hfin]; exact hmem_p

/-- Any emission recorded by `evalMergeTree` is either old or tagged with macro-step `s`. -/
theorem evalMergeTree_emitted_eq_or_old' {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} (s : ℕ) (closeH : Option K)
    (t : MergeTree (RawPiece V K)) (st : RawEGLState I) :
    ∀ h x e, (evalMergeTree s closeH t st).2.2.emittedAt h x = some e →
      st.emittedAt h x = some e ∨ e = s := by
  induction t generalizing closeH st with
  | leaf p => intro h x e he; exact Or.inl he
  | node l r ihl ihr =>
    have hm1 : ∀ (s₁ s₂ : K → Option ℕ) (k : K) (sums : K → Option ℕ) (em : List (K × ℕ))
        (st' : RawEGLState I) (h : K) (x e : ℕ),
        (mergeOneKey s closeH s₁ s₂ k sums em st').2.2.emittedAt h x = some e →
        st'.emittedAt h x = some e ∨ e = s := by
      intro s₁ s₂ k sums em st' h x e he
      dsimp only [mergeOneKey] at he
      cases hs1 : s₁ k with
      | none => rw [hs1] at he; exact Or.inl he
      | some n₁ =>
        cases hs2 : s₂ k with
        | none => rw [hs1, hs2] at he; exact Or.inl he
        | some n₂ =>
          rw [hs1, hs2] at he
          by_cases hcl : closeH = some k
          · simp only [hcl, ↓reduceIte, RawEGLState.alloc, RawEGLState.setParent] at he
            split_ifs at he
            · exact Or.inr (Option.some.inj he).symm
            · exact Or.inr (Option.some.inj he).symm
            · exact Or.inl he
          · simp only [hcl, ↓reduceIte, RawEGLState.alloc, RawEGLState.setParent] at he
            split_ifs at he
            · exact Or.inr (Option.some.inj he).symm
            · exact Or.inr (Option.some.inj he).symm
            · exact Or.inl he
    intro h x e he
    dsimp only [evalMergeTree, mergeTwoRaw] at he
    have hfold : ∀ (ks : List K) (acc : (K → Option ℕ) × List (K × ℕ) × RawEGLState I),
        (ks.foldl (fun a k => mergeOneKey s closeH (evalMergeTree s none l st).1.sums
          (evalMergeTree s none r (evalMergeTree s none l st).2.2).1.sums k a.1 a.2.1 a.2.2)
          acc).2.2.emittedAt h x = some e →
        acc.2.2.emittedAt h x = some e ∨ e = s := by
      intro ks
      induction ks with
      | nil => intro acc h0; exact Or.inl h0
      | cons k ks ihk =>
        intro acc h0
        rcases ihk _ h0 with h1 | rfl
        · exact hm1 _ _ k acc.1 acc.2.1 acc.2.2 h x e h1
        · exact Or.inr rfl
    rcases hfold (orderedKeys closeH) _ he with h2 | rfl
    · rcases ihr none _ h x e h2 with h1 | rfl
      · exact ihl none st h x e h1
      · exact Or.inr rfl
    · exact Or.inr rfl

/-- Every vertex in `subtreeInterior` was already emitted either before macro-step `s`
or inside `evalMergeTree s.val none sub st₀`. -/
theorem subtreeInterior_mem_emitted {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {hI : I.Valid} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {s : Fin (Fintype.card (V ⊕ K))}
    {sub : MergeTree (RawPiece V K)} {st₀ : RawEGLState I}
    (hctx : SubtreeCtx I hI π policy s sub st₀)
    {z : V ⊕ AuxVar (finalizeLifting I hI π policy)}
    (hz : z ∈ subtreeInterior I hI π policy s sub st₀) :
    match z with
    | Sum.inl v => (π.symm (Sum.inl v)).val < s.val
    | Sum.inr ⟨h, ⟨t, _⟩⟩ =>
        (t.val < (runRawEGLState I π policy s.val).2.nextId h ∧
          ((runRawEGLState I π policy s.val).2.emittedAt h t.val).isSome) ∨
        (h, t.val) ∈ (evalMergeTree s.val none sub st₀).2.1 := by
  let prev := runRawEGLState I π policy s.val
  let res := evalMergeTree s.val none sub st₀
  let stF := (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hmono0F := runRawEGLState_mono I hI π policy (Nat.le_of_lt s.isLt) le_rfl
  have hsum := evalMergeTree_summary s.val none sub st₀ hctx.leaves_disj_sums hctx.bounds hctx.fresh
    (fun _ h => by cases h)
  rcases hz with ⟨hreg, hnot_open⟩
  cases z with
  | inl v =>
    rcases (hsum.verts_iff (Sum.inl v)).mp hreg with ⟨p, hp, hv⟩
    exact hinv.hub.verts_lt p (hctx.leaves_mem p hp) (Sum.inl v) hv
  | inr a =>
    rcases a with ⟨h, ⟨t, hne⟩⟩
    have hnot_sum : res.1.sums h ≠ some t.val := fun hs =>
      hnot_open ((mem_subtreeOpenAux_iff I hI π policy s sub st₀ _).mpr ⟨⟨h, ⟨t, hne⟩⟩, rfl, hs⟩)
    rcases hreg with ⟨hc, hcr_lt, hmem_v⟩ | ⟨hge0, hlt_res⟩
    · have ht_prev : t.val < prev.2.nextId h := by
        by_contra hge
        have := createdAt_ge_of_ge_nextId I hI π policy (Nat.le_of_lt s.isLt) le_rfl h t.val
          (by dsimp only [prev] at hge; omega) t.isLt
        omega
      cases hem0 : prev.2.emittedAt h t.val with
      | some e => exact Or.inl ⟨ht_prev, by rw [hem0]; rfl⟩
      | none =>
        right
        rcases (hinv.unemitted_iff h t.val ht_prev).mp hem0 with ⟨hh_lt, hrt0⟩ | ⟨p, hp_prev, hpt⟩
        · exfalso
          have hrtF := (hmono0F.rootOf_eq h hh_lt).1
          exact hne (Fin.ext (hrt0.trans hrtF.symm))
        · have hsp := hinv.sums_prop p hp_prev h t.val hpt
          rcases hsp.2.2 with ⟨hc0, hv_p⟩
          have hcr0 := hmono0F.createdAt_eq h t.val ht_prev
          have hfin : (⟨stF.createdAt h t.val, hc⟩ : Fin (Fintype.card (V ⊕ K))) =
              ⟨prev.2.createdAt h t.val, hc0⟩ := Fin.ext hcr0
          rw [hfin] at hmem_v
          rcases (hsum.verts_iff _).mp hmem_v with ⟨q, hq_sub, hv_q⟩
          have hpq : p = q := by
            by_contra hne_pq
            have hdisj : Disjoint p.verts q.verts := by
              have hpw := hinv.hub.verts_disjoint
              have hq_prev := hctx.leaves_mem q hq_sub
              have : ∀ l : List (RawPiece V K), l.Pairwise (fun a b => Disjoint a.verts b.verts) →
                  ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Disjoint a.verts b.verts := by
                intro l hl
                induction hl with
                | nil => intro a ha; cases ha
                | @cons x xs hx _ ih =>
                  intro a ha b hb hab
                  rcases List.mem_cons.mp ha with rfl | ha' <;>
                    rcases List.mem_cons.mp hb with rfl | hb'
                  · exact absurd rfl hab
                  · exact hx b hb'
                  · exact (hx a ha').symm
                  · exact ih a ha' b hb' hab
              exact this prev.1 hpw p hp_prev q hq_prev hne_pq
            exact Finset.disjoint_left.mp hdisj hv_p hv_q
          subst hpq
          rcases hsum.old_leaf_consumed p hq_sub h t.val hpt with hem_res | hsum_res
          · exact (hsum.newly_emitted h t.val (lt_of_lt_of_le (hctx.bounds p hq_sub h t.val hpt).1
              (hsum.nextId_le h))).mp ⟨hem_res, fun _ => (hctx.bounds p hq_sub h t.val hpt).2⟩
          · exact absurd hsum_res hnot_sum
    · right
      cases hem_res : res.2.2.emittedAt h t.val with
      | none =>
        rcases hsum.new_unemitted_is_out_or_root h t.val hge0 hlt_res hem_res with hsum_h | ⟨hc', _, _⟩
        · exact absurd hsum_h hnot_sum
        · cases hc'
      | some e =>
        have he_eq : e = s.val := by
          rcases evalMergeTree_emitted_eq_or_old' s.val none sub st₀ h t.val e hem_res with hold | rfl
          · rw [hctx.fresh h t.val hge0] at hold; cases hold
          · rfl
        subst he_eq
        exact (hsum.newly_emitted h t.val hlt_res).mp ⟨hem_res, fun hlt0 => by omega⟩

/-- **Generalized Separator Boundary Closure (`PieceClosed`):** every `liftedGraph I L` edge
leaving `subtreeRegion` either stays in `subtreeRegion`, hits a boundary variable in
`varPart sub.boundary`, or exits an open carried aux `z ∈ subtreeOpenAux` via its parent node. -/
theorem pieceClosed_region {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {hI : I.Valid} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {s : Fin (Fintype.card (V ⊕ K))}
    {sub : MergeTree (RawPiece V K)} {st₀ : RawEGLState I}
    (hctx : SubtreeCtx I hI π policy s sub st₀)
    {z w : V ⊕ AuxVar (finalizeLifting I hI π policy)}
    (hz : z ∈ subtreeRegion I hI π policy s sub st₀)
    (hadj : (liftedGraph I (finalizeLifting I hI π policy)).Adj z w) :
    w ∈ subtreeRegion I hI π policy s sub st₀ ∨
    (∃ v ∈ varPart sub.boundary, w = Sum.inl v) ∨
    (∃ (h : K) (t_z : Fin ((finalizeLifting I hI π policy).tree h).numNodes)
       (hne_z : t_z ≠ ((finalizeLifting I hI π policy).tree h).root),
      z = Sum.inr ⟨h, ⟨t_z, hne_z⟩⟩ ∧
      (evalMergeTree s.val none sub st₀).1.sums h = some t_z.val ∧
      inNodeClique I (finalizeLifting I hI π policy) h
        (((finalizeLifting I hI π policy).tree h).parent t_z) w) := by
  let L := finalizeLifting I hI π policy
  let prev := runRawEGLState I π policy s.val
  let res := evalMergeTree s.val none sub st₀
  let stF := (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
  have hmono0F := runRawEGLState_mono I hI π policy (Nat.le_of_lt s.isLt) le_rfl
  have hsum := evalMergeTree_summary s.val none sub st₀ hctx.leaves_disj_sums hctx.bounds hctx.fresh
    (fun _ h => by cases h)
  have hverts_step : ∀ a ∈ res.1.verts, ∀ b : V ⊕ K, (hubGraph I).Adj a b →
      b ∈ res.1.verts ∨ b ∈ sub.boundary := by
    intro a ha b hab
    rcases (hsum.verts_iff a).mp ha with ⟨p, hp, hap⟩
    by_cases hlt : (π.symm b).val < s.val
    · exact Or.inl ((hsum.verts_iff b).mpr ⟨p, hp, hinv.hub.verts_closed p (hctx.leaves_mem p hp) a hap b hlt hab⟩)
    · right
      rw [← evalMergeTree_boundary_eq s.val none sub st₀]
      exact (hsum.boundary_iff b).mpr ⟨p, hp, (hinv.hub.boundary_iff p (hctx.leaves_mem p hp) b).mpr
        ⟨by omega, a, hap, hab⟩⟩
  have hverts_reach : ∀ {e : ℕ} {a b : V ⊕ K}, e < s.val → a ∈ res.1.verts →
      ReachableUpTo I π e a b → b ∈ res.1.verts := by
    intro e a b he ha hr
    rcases (hsum.verts_iff a).mp ha with ⟨p, hp, hap⟩
    exact (hsum.verts_iff b).mpr ⟨p, hp, hinv.hub.mem_verts_of_reachable he (hctx.leaves_mem p hp) hap hr⟩
  rcases hadj with ⟨_, hcore | ⟨h, t_node, hcl_z, hcl_w⟩⟩
  · cases z with
    | inr _ => exact False.elim hcore
    | inl u =>
      cases w with
      | inr _ => exact False.elim hcore
      | inl v =>
        rcases hverts_step (Sum.inl u) hz (Sum.inl v) hcore with hv_in | hv_bd
        · exact Or.inl hv_in
        · exact Or.inr (Or.inl ⟨v, mem_varPart_iff.mpr hv_bd, rfl⟩)
  · -- Check if `z` is an open carried aux exiting through its parent `t_node`
    by_cases hopen_par : ∃ (t_z : Fin (L.tree h).numNodes) (hne_z : t_z ≠ (L.tree h).root),
        z = Sum.inr ⟨h, ⟨t_z, hne_z⟩⟩ ∧ res.1.sums h = some t_z.val ∧ (L.tree h).parent t_z = t_node
    · rcases hopen_par with ⟨t_z, hne_z, rfl, hsum_h, hpar_eq⟩
      exact Or.inr (Or.inr ⟨h, t_z, hne_z, rfl, hsum_h, hpar_eq ▸ hcl_w⟩)
    · have hnode_class :
          (∃ hc : stF.createdAt h t_node.val < Fintype.card (V ⊕ K),
            stF.createdAt h t_node.val < s.val ∧ π ⟨stF.createdAt h t_node.val, hc⟩ ∈ res.1.verts) ∨
          (st₀.nextId h ≤ t_node.val ∧ t_node.val < res.2.2.nextId h) := by
        cases z with
        | inl u =>
          left
          rcases hcl_z with ⟨i, hi_asg, hu_supp⟩
          have htd := hinvF.term_done h i (termStep_lt I π h i)
          have hcr_eq : stF.createdAt h t_node.val = termStep I π h i := by
            have hasg : stF.assignOf h i = t_node.val := congrArg Fin.val hi_asg
            rw [← hasg]; exact htd.2
          have hu_lt : (π.symm (Sum.inl u)).val < s.val := by
            rcases (hsum.verts_iff (Sum.inl u)).mp hz with ⟨p, hp, hup⟩
            exact hinv.hub.verts_lt p (hctx.leaves_mem p hp) (Sum.inl u) hup
          have hcr_lt : stF.createdAt h t_node.val < s.val := by
            rw [hcr_eq]; exact lt_of_le_of_lt (termStep_le_var I π h i hu_supp) hu_lt
          have hc : stF.createdAt h t_node.val < Fintype.card (V ⊕ K) := lt_trans hcr_lt s.isLt
          refine ⟨hc, hcr_lt, ?_⟩
          have hfin : (⟨stF.createdAt h t_node.val, hc⟩ : Fin (Fintype.card (V ⊕ K))) =
              ⟨termStep I π h i, termStep_lt I π h i⟩ := Fin.ext hcr_eq
          rw [hfin]
          rcases termStep_eq_or_adj I hI π h i hu_supp with heq | hadj_u
          · rw [heq]; exact hz
          · rcases hverts_step (Sum.inl u) hz _ hadj_u.symm with hin | hbd
            · exact hin
            · exfalso
              rw [← evalMergeTree_boundary_eq s.val none sub st₀] at hbd
              rcases (hsum.boundary_iff _).mp hbd with ⟨p, hp, hpb⟩
              have hge := ((hinv.hub.boundary_iff p (hctx.leaves_mem p hp) _).mp hpb).1
              have hsymm : (π.symm (π ⟨termStep I π h i, termStep_lt I π h i⟩)).val = termStep I π h i := by
                rw [π.symm_apply_apply]
              omega
        | inr a =>
          rcases a with ⟨h', ⟨t_z, hne_z⟩⟩
          rcases hcl_z with ⟨heq_h, htz_or⟩
          subst h'
          dsimp only at htz_or
          rcases htz_or with htz_eq | htz_par
          · exact htz_eq ▸ hz
          · have hz_int : Sum.inr ⟨h, ⟨t_z, hne_z⟩⟩ ∈ subtreeInterior I hI π policy s sub st₀ := by
              refine ⟨hz, fun ho => ?_⟩
              rw [Finset.mem_coe, mem_subtreeOpenAux_iff] at ho
              rcases ho with ⟨a', heq_a, hsum_a⟩
              cases heq_a
              exact hopen_par ⟨t_z, hne_z, rfl, hsum_a, htz_par⟩
            have hem_z := subtreeInterior_mem_emitted hctx hz_int
            have hpar_z := finalizeLifting_parent_of_ne_root I hI π policy h t_z hne_z
            have htn_eq : t_node.val = stF.parentOf h t_z.val := by
              rw [← htz_par]; exact hpar_z.1
            rcases hem_z with ⟨ht_prev, hcs_prev⟩ | hmem_res
            · left
              rcases Option.isSome_iff_exists.mp hcs_prev with ⟨e, he0⟩
              have hp0 := hinv.emitted_prop h t_z.val e ht_prev he0
              have hmF := hmono0F.emitted_eq h t_z.val ht_prev hcs_prev
              have hparF : t_node.val = prev.2.parentOf h t_z.val := htn_eq.trans hmF.1
              have hcr_n : stF.createdAt h t_node.val = e := by
                rw [hparF, hmono0F.createdAt_eq h _ hp0.2.2.1]; exact hp0.2.2.2.1
              have hc : stF.createdAt h t_node.val < Fintype.card (V ⊕ K) := by rw [hcr_n]; exact lt_trans hp0.1 s.isLt
              refine ⟨hc, by rw [hcr_n]; exact hp0.1, ?_⟩
              rcases hz with ⟨hc_z, _, hmem_z⟩ | ⟨hge0, _⟩
              · rcases hp0.2.2.2.2 with ⟨hc0, he_lt, hreach⟩
                have hcr_z := hmono0F.createdAt_eq h t_z.val ht_prev
                have hfin1 : (⟨stF.createdAt h t_z.val, hc_z⟩ : Fin (Fintype.card (V ⊕ K))) =
                    ⟨prev.2.createdAt h t_z.val, hc0⟩ := Fin.ext hcr_z
                have hfin2 : (⟨stF.createdAt h t_node.val, hc⟩ : Fin (Fintype.card (V ⊕ K))) =
                    ⟨e, he_lt⟩ := Fin.ext hcr_n
                rw [hfin1] at hmem_z; rw [hfin2]
                exact hverts_reach hp0.1 hmem_z hreach
              · exfalso; have := hctx.prev_le_st₀ h; omega
            · right
              have hge_lt := evalMergeTree_em_parent_ge s.val none sub st₀ hctx.leaves_disj_sums
                hctx.bounds hctx.fresh (fun _ h => by cases h) h t_z.val hmem_res
              have htz_lt_res : t_z.val < res.2.2.nextId h :=
                lt_trans (hsum.em_parent h t_z.val hmem_res).1 (hsum.em_parent h t_z.val hmem_res).2.1
              have hem_res := ((hsum.newly_emitted h t_z.val htz_lt_res).mpr hmem_res).1
              have hparF := (hctx.em_F h t_z.val htz_lt_res (by rw [hem_res]; rfl)).1
              rw [htn_eq, hparF]; exact hge_lt
      rcases hnode_class with ⟨hc_n, hcr_n_lt, hv_n_mem⟩ | ⟨hn_ge, hn_lt⟩
      · cases w with
        | inl v =>
          rcases hcl_w with ⟨i, hi_asg, hv_supp⟩
          have htd := hinvF.term_done h i (termStep_lt I π h i)
          have hcr_eq : stF.createdAt h t_node.val = termStep I π h i := by
            have hasg : stF.assignOf h i = t_node.val := congrArg Fin.val hi_asg
            rw [← hasg]; exact htd.2
          have hfin : (⟨stF.createdAt h t_node.val, hc_n⟩ : Fin (Fintype.card (V ⊕ K))) =
              ⟨termStep I π h i, termStep_lt I π h i⟩ := Fin.ext hcr_eq
          rw [hfin] at hv_n_mem
          rcases termStep_eq_or_adj I hI π h i hv_supp with heq | hadj_v
          · rw [heq] at hv_n_mem; exact Or.inl hv_n_mem
          · rcases hverts_step _ hv_n_mem (Sum.inl v) hadj_v with hv_in | hv_bd
            · exact Or.inl hv_in
            · exact Or.inr (Or.inl ⟨v, mem_varPart_iff.mpr hv_bd, rfl⟩)
        | inr b =>
          rcases b with ⟨h', ⟨t_w, hne_w⟩⟩
          rcases hcl_w with ⟨heq_h, htw_or⟩
          subst h'
          dsimp only at htw_or
          rcases htw_or with htw_eq | htw_par
          · exact Or.inl (Or.inl ⟨htw_eq ▸ hc_n, htw_eq ▸ hcr_n_lt, htw_eq ▸ hv_n_mem⟩)
          · have hpar_w := finalizeLifting_parent_of_ne_root I hI π policy h t_w hne_w
            rcases hpar_w.2.2 with ⟨e, he_lt, hem_w, hcr_par⟩
            have he_eq : e = stF.createdAt h t_node.val := by
              rw [← htw_par]
              exact hcr_par.symm.trans (congrArg (stF.createdAt h) hpar_w.1.symm)
            have he_lt_s : e < s.val := he_eq ▸ hcr_n_lt
            have hepF := hinvF.emitted_prop h t_w.val e t_w.isLt hem_w
            rcases hepF.2.2.2.2 with ⟨hc_w, he_lt', hreach⟩
            have hfin_e : (⟨e, he_lt'⟩ : Fin (Fintype.card (V ⊕ K))) =
                ⟨stF.createdAt h t_node.val, hc_n⟩ := Fin.ext he_eq
            have hv_w_mem : π ⟨stF.createdAt h t_w.val, hc_w⟩ ∈ res.1.verts :=
              hverts_reach he_lt_s (hfin_e.symm ▸ hv_n_mem) hreach.symm
            have hcr_w_lt : stF.createdAt h t_w.val < s.val := by
              rcases (hsum.verts_iff _).mp hv_w_mem with ⟨p, hp, hmp⟩
              have := hinv.hub.verts_lt p (hctx.leaves_mem p hp) _ hmp
              simpa using this
            exact Or.inl (Or.inl ⟨hc_w, hcr_w_lt, hv_w_mem⟩)
      · cases w with
        | inl v =>
          exfalso
          rcases hcl_w with ⟨i, hi_asg, _⟩
          exact term_assign_not_in_merge_nonroot I hI π policy s h i t_node.val
            ((hctx.prev_le_st₀ h).trans hn_ge)
            (lt_of_lt_of_le hn_lt (hctx.res_le_mres h))
            (hctx.new_ne_root h t_node.val hn_ge hn_lt)
            (congrArg Fin.val hi_asg)
        | inr b =>
          rcases b with ⟨h', ⟨t_w, hne_w⟩⟩
          rcases hcl_w with ⟨heq_h, htw_or⟩
          subst h'
          dsimp only at htw_or
          rcases htw_or with htw_eq | htw_par
          · exact Or.inl (Or.inr ⟨htw_eq ▸ hn_ge, htw_eq ▸ hn_lt⟩)
          · have hpar_w := finalizeLifting_parent_of_ne_root I hI π policy h t_w hne_w
            rcases hpar_w.2.2 with ⟨e, _, hem_w, _⟩
            have hpar_eq : stF.parentOf h t_w.val = t_node.val :=
              hpar_w.1.symm.trans (congrArg Fin.val htw_par)
            have hmem_w : (h, t_w.val) ∈ res.2.1 :=
              hctx.child_of_new h t_node.val t_w.val hn_ge hn_lt t_w.isLt (by rw [hem_w]; rfl) hpar_eq
            have hpe := hsum.em_parent h t_w.val hmem_w
            rcases hpe.2.2.2 with hge_w | ⟨p, hp_sub, hp_tw⟩
            · exact Or.inl (Or.inr ⟨hge_w, lt_trans hpe.1 hpe.2.1⟩)
            · have hsp := hinv.sums_prop p (hctx.leaves_mem p hp_sub) h t_w.val hp_tw
              have hcrF := hmono0F.createdAt_eq h t_w.val hsp.1
              have hlt_s := hinv.created_lt h t_w.val hsp.1
              rcases hsp.2.2 with ⟨hc0, hmp⟩
              have hc' : stF.createdAt h t_w.val < Fintype.card (V ⊕ K) := hcrF.symm ▸ hc0
              have hfin : (⟨stF.createdAt h t_w.val, hc'⟩ : Fin (Fintype.card (V ⊕ K))) =
                  ⟨prev.2.createdAt h t_w.val, hc0⟩ := Fin.ext hcrF
              exact Or.inl (Or.inl ⟨hc', hcrF.symm ▸ hlt_s,
                (hsum.verts_iff _).mpr ⟨p, hp_sub, hfin ▸ hmp⟩⟩)

/-- Interior specialization of `pieceClosed_region`: no parent exit is possible from `subtreeInterior`. -/
theorem pieceClosed_subtree {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {hI : I.Valid} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {s : Fin (Fintype.card (V ⊕ K))}
    {sub : MergeTree (RawPiece V K)} {st₀ : RawEGLState I}
    (hctx : SubtreeCtx I hI π policy s sub st₀)
    {z w : V ⊕ AuxVar (finalizeLifting I hI π policy)}
    (hz : z ∈ subtreeInterior I hI π policy s sub st₀)
    (hadj : (liftedGraph I (finalizeLifting I hI π policy)).Adj z w) :
    w ∈ subtreeInterior I hI π policy s sub st₀ ∨
    w ∈ subtreeOpenAux I hI π policy s sub st₀ ∨
    ∃ v ∈ varPart sub.boundary, w = Sum.inl v := by
  rcases pieceClosed_region hctx hz.1 hadj with hreg | hvar | ⟨h, t_z, hne_z, rfl, hsum_h, _⟩
  · by_cases ho : w ∈ subtreeOpenAux I hI π policy s sub st₀
    · exact Or.inr (Or.inl ho)
    · exact Or.inl ⟨hreg, ho⟩
  · exact Or.inr (Or.inr hvar)
  · exfalso
    exact hz.2 ((mem_subtreeOpenAux_iff I hI π policy s sub st₀ _).mpr ⟨_, rfl, hsum_h⟩)

/-! ### 3. Raw Split Ordering, `mergeTwoRaw` Degree Bound & `evalMergeTree` Induction -/

/-- Raw item corresponding to a finalized vertex `w : V ⊕ AuxVar L`. -/
def toRawItem {V K : Type*} {I : CouplingInstance V K} {L : PartialSumLifting I} :
    V ⊕ AuxVar L → V ⊕ (K × ℕ)
  | Sum.inl v => Sum.inl v
  | Sum.inr a => Sum.inr (a.1, a.2.1.val)

theorem toLiftedItem_toRawItem {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (w : V ⊕ AuxVar (finalizeLifting I hI π policy)) :
    toLiftedItem I hI π policy (toRawItem w) = some w := by
  cases w with
  | inl v => rfl
  | inr a =>
    dsimp only [toRawItem, toLiftedItem]
    rw [(toLiftedAux_eq_some_iff I hI π policy (a.1, a.2.1.val) a).mpr rfl]; rfl

/-- If `rawPrefixEmit n = L₁ ++ L₂`, then every finalized item in `L₁` precedes every item in `L₂`. -/
theorem symm_lt_of_rawSplit {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {hI : I.Valid} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {L₁ L₂ : List (V ⊕ (K × ℕ))}
    (hraw : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl = L₁ ++ L₂)
    {w₁ w₂ : V ⊕ AuxVar (finalizeLifting I hI π policy)}
    (hw₁ : toRawItem w₁ ∈ L₁) (hw₂ : toRawItem w₂ ∈ L₂) :
    ((finalizeOrdering I hI π policy).symm w₁).val <
      ((finalizeOrdering I hI π policy).symm w₂).val := by
  have hmap : (List.finRange (Fintype.card (V ⊕ AuxVar (finalizeLifting I hI π policy)))).map
      (finalizeOrdering I hI π policy) =
      L₁.filterMap (toLiftedItem I hI π policy) ++ L₂.filterMap (toLiftedItem I hI π policy) := by
    rw [finalizeOrdering, map_equivOfNodupComplete, liftedEmitList, hraw, List.filterMap_append]
  exact symm_lt_of_mem_append hmap
    (List.mem_filterMap.mpr ⟨toRawItem w₁, hw₁, toLiftedItem_toRawItem I hI π policy w₁⟩)
    (List.mem_filterMap.mpr ⟨toRawItem w₂, hw₂, toLiftedItem_toRawItem I hI π policy w₂⟩)

/-- Every finalized vertex `w` has `toRawItem w` in `rawPrefixEmit n`, so if it is not in `L₁`,
it lies in `L₂`. -/
theorem toRawItem_mem_right_of_not_left {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {hI : I.Valid} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {L₁ L₂ : List (V ⊕ (K × ℕ))}
    (hraw : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl = L₁ ++ L₂)
    {w : V ⊕ AuxVar (finalizeLifting I hI π policy)}
    (hnot : toRawItem w ∉ L₁) : toRawItem w ∈ L₂ := by
  have hmem : toRawItem w ∈ rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl := by
    have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
    rw [hinvF.em_mem]
    cases w with
    | inl v => exact (π.symm (Sum.inl v)).isLt
    | inr a =>
      rcases a with ⟨h, ⟨t, hne⟩⟩
      rcases (finalizeLifting_parent_of_ne_root I hI π policy h t hne).2.2 with ⟨e, _, he, _⟩
      exact ⟨t.isLt, by rw [he]; rfl⟩
  rw [hraw, List.mem_append] at hmem
  exact hmem.resolve_left hnot

/-- Decomposition of `rawPrefixEmit n` around macro-step `s`. -/
theorem rawPrefixEmit_split_step {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K))) :
    ∃ suf : List (V ⊕ (K × ℕ)),
      rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
        rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++
        rawStepEmit I π policy s ++ suf := by
  refine ⟨((List.finRange (Fintype.card (V ⊕ K) - (s.val + 1))).map
      (fun j => ⟨s.val + 1 + j.val, by omega⟩)).flatMap (rawStepEmit I π policy), ?_⟩
  dsimp only [rawPrefixEmit]
  have hsp := finRange_split s
  have hmap_id : (List.finRange (Fintype.card (V ⊕ K))).map (fun j => Fin.castLE le_rfl j) =
      List.finRange (Fintype.card (V ⊕ K)) := by
    simp
  rw [hmap_id, hsp, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

/-- Helper: every `z ∈ subtreeInterior` has `toRawItem z ∈ rawPrefixEmit s ++ res.2.1.map Sum.inr`. -/
theorem subtreeInterior_toRawItem_mem {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {hI : I.Valid} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {s : Fin (Fintype.card (V ⊕ K))}
    {sub : MergeTree (RawPiece V K)} {st₀ : RawEGLState I}
    (hctx : SubtreeCtx I hI π policy s sub st₀)
    {z : V ⊕ AuxVar (finalizeLifting I hI π policy)}
    (hz : z ∈ subtreeInterior I hI π policy s sub st₀) :
    toRawItem z ∈ rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ∨
    toRawItem z ∈ (evalMergeTree s.val none sub st₀).2.1.map Sum.inr := by
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hem := subtreeInterior_mem_emitted hctx hz
  cases z with
  | inl v => exact Or.inl ((hinv.em_mem (Sum.inl v)).mpr hem)
  | inr a =>
    rcases a with ⟨h, ⟨t, _⟩⟩
    rcases hem with hpre | hsub
    · exact Or.inl ((hinv.em_mem (Sum.inr (h, t.val))).mpr hpre)
    · exact Or.inr (List.mem_map.mpr ⟨(h, t.val), hsub, rfl⟩)

/-- Helper: variables in `rootOf hc` at hub step `π s = Sum.inr hc` lie in `M_bar`. -/
theorem root_term_var_mem_Mbar {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (hc : K) (hv : π s = Sum.inr hc)
    (i : Fin (I.terms hc).length)
    (hasg : ((finalizeLifting I hI π policy).tree hc).assign i =
      ((finalizeLifting I hI π policy).tree hc).root)
    {v : V} (hv_supp : v ∈ ((I.terms hc).get i).supp) :
    v ∈ varPart (rawUnelimNbrs I π s) := by
  have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
  have htd := hinvF.term_done hc i (termStep_lt I π hc i)
  have hhd := hinvF.hub_done hc (π.symm (Sum.inr hc)).isLt
  have hts : termStep I π hc i = s.val := by
    have hval : (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.assignOf hc i =
        (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf hc := congrArg Fin.val hasg
    have hcr := htd.2; rw [hval, hhd.2.2.2] at hcr
    have hs_eq : (π.symm (Sum.inr hc)).val = s.val := by rw [← hv, π.symm_apply_apply]
    exact hcr.symm.trans hs_eq
  have hrt : isRootTermAt I π s hc i := (isRootTermAt_iff_termStep I π s hc i hv).mpr hts
  rw [mem_varPart_iff]
  simp only [rawUnelimNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hrt v hv_supp, ?_⟩
  rw [hv]; exact ⟨(I.terms hc).get i, List.get_mem _ _, hv_supp⟩

/-- Fiberwise bound on aux-variable Finsets: if every `a ∈ S` has `a.1 ∈ J` and every fiber
over `k ∈ J` has size `≤ f k`, then `S.card ≤ ∑ k ∈ J, f k`. -/
theorem card_aux_le_sum_fiber {V K : Type*} [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {L : PartialSumLifting I} [DecidableEq (AuxVar L)]
    (S : Finset (V ⊕ AuxVar L)) (J : Finset K) (f : K → ℕ)
    (hS : ∀ z ∈ S, ∃ a : AuxVar L, z = Sum.inr a ∧ a.1 ∈ J)
    (hfiber : ∀ k ∈ J,
      (S.filter (fun z => (match z with | Sum.inl _ => false | Sum.inr a => decide (a.1 = k)) = true)).card ≤ f k) :
    S.card ≤ ∑ k ∈ J, f k := by
  have hdecomp : S = J.biUnion (fun k => S.filter (fun z => (match z with
      | Sum.inl _ => false | Sum.inr a => decide (a.1 = k)) = true)) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hz
      rcases hS z hz with ⟨a, rfl, haJ⟩
      exact ⟨a.1, haJ, hz, by simp⟩
    · rintro ⟨_, _, hz, _⟩; exact hz
  calc S.card
      = (J.biUnion (fun k => S.filter (fun z => (match z with
          | Sum.inl _ => false | Sum.inr a => decide (a.1 = k)) = true))).card := congrArg Finset.card hdecomp
    _ ≤ ∑ k ∈ J, (S.filter (fun z => (match z with
          | Sum.inl _ => false | Sum.inr a => decide (a.1 = k)) = true)).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ J, f k := Finset.sum_le_sum hfiber

/-- Helper: a Finset of aux variables of constraint `k` contained in `{n₁, n₂}` has card `≤ 2`. -/
theorem card_filter_le_two_of_subset_pair {α : Type*} [DecidableEq α]
    {S : Finset α} {x y : α} (h : ∀ a ∈ S, a = x ∨ a = y) : S.card ≤ 2 := by
  calc S.card ≤ ({x, y} : Finset α).card :=
        Finset.card_le_card (fun a ha => by rcases h a ha with rfl | rfl <;> simp)
    _ ≤ 2 := Finset.card_le_two

/-- Helper: a Finset contained in `{x}` has card `≤ 1`. -/
theorem card_filter_le_one_of_subset_singleton {α : Type*} [DecidableEq α]
    {S : Finset α} {x : α} (h : ∀ a ∈ S, a = x) : S.card ≤ 1 := by
  calc S.card ≤ ({x} : Finset α).card :=
        Finset.card_le_card (fun a ha => Finset.mem_singleton.mpr (h a ha))
    _ = 1 := Finset.card_singleton x

/-- Exact neighbors of a newly created merge node `nid = st₂.nextId k` inside `mergeTwoRaw`. -/
theorem mergeTwoRaw_parent_clique_neighbors {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {hI : I.Valid} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {s : Fin (Fintype.card (V ⊕ K))}
    {cH : Option K} {p₁ p₂ : RawPiece V K} {st₂ : RawEGLState I}
    (hprev_le : ∀ k, (runRawEGLState I π policy s.val).2.nextId k ≤ st₂.nextId k)
    (hdisj : ∀ k n₁ n₂, p₁.sums k = some n₁ → p₂.sums k = some n₂ → n₁ ≠ n₂)
    (hbounds : ∀ p ∈ [p₁, p₂], ∀ k n, p.sums k = some n → n < st₂.nextId k ∧ st₂.emittedAt k n = none)
    (hcH_hub : ∀ hc, cH = some hc → π s = Sum.inr hc)
    (hres_le_mres : ∀ k, (mergeTwoRaw s.val cH p₁ p₂ st₂).2.2.nextId k ≤
      (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
        (runRawEGLState I π policy s.val).2).2.2.nextId k)
    (hrt_F : ∀ hc, cH = some hc →
      (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf hc =
        (mergeTwoRaw s.val cH p₁ p₂ st₂).2.2.rootOf hc)
    (hnonroot : ∀ k t, cH ≠ some k → (mergeTwoRaw s.val cH p₁ p₂ st₂).1.sums k = some t →
      t ≠ (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf k)
    (hchild : ∀ k n₁ n₂, p₁.sums k = some n₁ → p₂.sums k = some n₂ →
      ∀ c < (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.nextId k,
        ((runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.emittedAt k c).isSome →
        (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.parentOf k c = st₂.nextId k →
        c = n₁ ∨ c = n₂)
    {k : K} {n₁ n₂ : ℕ} (hp1 : p₁.sums k = some n₁) (hp2 : p₂.sums k = some n₂)
    {t_par : Fin ((finalizeLifting I hI π policy).tree k).numNodes}
    (ht_par : t_par.val = st₂.nextId k)
    {w : V ⊕ AuxVar (finalizeLifting I hI π policy)}
    (hw : inNodeClique I (finalizeLifting I hI π policy) k t_par w) :
    (∃ v : V, w = Sum.inl v ∧ cH = some k ∧ v ∈ varPart (rawUnelimNbrs I π s)) ∨
    (∃ b : AuxVar (finalizeLifting I hI π policy),
      w = Sum.inr b ∧ b.1 = k ∧
      (b.2.1.val = n₁ ∨ b.2.1.val = n₂ ∨ (cH ≠ some k ∧ b.2.1.val = st₂.nextId k))) := by
  let L := finalizeLifting I hI π policy
  let res₃ := mergeTwoRaw s.val cH p₁ p₂ st₂
  have hspec := foldl_mergeOneKey_spec s.val cH p₁.sums p₂.sums (orderedKeys cH)
    (orderedKeys_nodup cH) (mergeBaseSums p₁ p₂) [] st₂
    (fun k' _ => hdisj k')
    (fun k' _ a₁ a₂ ha1 ha2 => ⟨(hbounds p₁ (by simp) k' a₁ ha1).1, (hbounds p₂ (by simp) k' a₂ ha2).1⟩)
  have hmk := hspec.2.2.2 k (mem_orderedKeys cH k)
  rw [hp1, hp2] at hmk
  have hlt_mres : st₂.nextId k <
      (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
        (runRawEGLState I π policy s.val).2).2.2.nextId k := by
    have h1 : (mergeTwoRaw s.val cH p₁ p₂ st₂).2.2.nextId k = st₂.nextId k + 1 := hmk.1
    have h2 := hres_le_mres k
    omega
  have hcl_branch := hmk.2.2.2.2.2.2.2.2
  cases w with
  | inl v =>
    left
    rcases hw with ⟨i, hi_asg, hv_supp⟩
    by_cases hcl : cH = some k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcl)] at hcl_branch
      have hrt_eq : t_par = (L.tree k).root := by
        apply Fin.ext
        rw [ht_par, ← hcl_branch.2.1]
        exact (hrt_F k hcl).symm
      exact ⟨v, rfl, hcl, root_term_var_mem_Mbar I hI π policy s k (hcH_hub k hcl) i
        (hi_asg.trans hrt_eq) hv_supp⟩
    · exfalso
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcl)] at hcl_branch
      have hne_rt : st₂.nextId k ≠ (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf k :=
        hnonroot k (st₂.nextId k) hcl hcl_branch.1
      exact term_assign_not_in_merge_nonroot I hI π policy s k i (st₂.nextId k)
        (hprev_le k) hlt_mres hne_rt ((congrArg Fin.val hi_asg).trans ht_par)
  | inr b =>
    right
    rcases b with ⟨k', ⟨t_b, hne_b⟩⟩
    rcases hw with ⟨heq_k, htb_or⟩
    subst k'
    dsimp only at htb_or
    refine ⟨⟨k, ⟨t_b, hne_b⟩⟩, rfl, rfl, ?_⟩
    rcases htb_or with htb_eq | htb_par
    · right; right
      have hval : t_b.val = st₂.nextId k := (congrArg Fin.val htb_eq).trans ht_par
      refine ⟨fun hcl => ?_, hval⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcl)] at hcl_branch
      have hrt : t_b.val = (L.tree k).root.val := by
        rw [hval, ← hcl_branch.2.1]; exact (hrt_F k hcl).symm
      exact hne_b (Fin.ext hrt)
    · have hpar := finalizeLifting_parent_of_ne_root I hI π policy k t_b hne_b
      rcases hpar.2.2 with ⟨e, _, hem, _⟩
      have hp_eq : (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.parentOf k t_b.val =
          st₂.nextId k := hpar.1.symm.trans ((congrArg Fin.val htb_par).trans ht_par)
      rcases hchild k n₁ n₂ hp1 hp2 t_b.val t_b.isLt (by rw [hem]; rfl) hp_eq with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)

/-- Elimination degree bound for every aux variable emitted during a single `mergeTwoRaw` step. -/
theorem mergeTwoRaw_elimDegree_le {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {hI : I.Valid} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {s : Fin (Fintype.card (V ⊕ K))}
    {l r : MergeTree (RawPiece V K)} {st₀ : RawEGLState I} {cH : Option K} {B : ℕ}
    (hctx_l : SubtreeCtx I hI π policy s l st₀)
    (hctx_r : SubtreeCtx I hI π policy s r (evalMergeTree s.val none l st₀).2.2)
    (hdisj_lr : ∀ p ∈ l.leaves, ∀ q ∈ r.leaves,
      ∀ h n₁ n₂, p.sums h = some n₁ → q.sums h = some n₂ → n₁ ≠ n₂)
    (hcH_valid : ∀ hc, cH = some hc →
      π s = Sum.inr hc ∧ ∀ p ∈ l.leaves ++ r.leaves, (p.sums hc).isSome)
    (hres₃_le_mres : ∀ k, (evalMergeTree s.val cH (.node l r) st₀).2.2.nextId k ≤
      (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
        (runRawEGLState I π policy s.val).2).2.2.nextId k)
    (hres₃_le_F : ∀ k, (evalMergeTree s.val cH (.node l r) st₀).2.2.nextId k ≤
      (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.nextId k)
    (hres₃_em_F : ∀ k x, x < (evalMergeTree s.val cH (.node l r) st₀).2.2.nextId k →
      ((evalMergeTree s.val cH (.node l r) st₀).2.2.emittedAt k x).isSome →
      (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.parentOf k x =
        (evalMergeTree s.val cH (.node l r) st₀).2.2.parentOf k x ∧
      (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.emittedAt k x =
        (evalMergeTree s.val cH (.node l r) st₀).2.2.emittedAt k x)
    (hres₃_rt_F : ∀ hc, cH = some hc →
      (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf hc =
        (evalMergeTree s.val cH (.node l r) st₀).2.2.rootOf hc)
    (hres₃_nonroot : ∀ k t, cH ≠ some k → (evalMergeTree s.val cH (.node l r) st₀).1.sums k = some t →
      t ≠ (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf k)
    (hchild_m2 : ∀ k n₁ n₂, (evalMergeTree s.val none l st₀).1.sums k = some n₁ →
      (evalMergeTree s.val none r (evalMergeTree s.val none l st₀).2.2).1.sums k = some n₂ →
      ∀ c < (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.nextId k,
        ((runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.emittedAt k c).isSome →
        (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.parentOf k c =
          (evalMergeTree s.val none r (evalMergeTree s.val none l st₀).2.2).2.2.nextId k →
        c = n₁ ∨ c = n₂)
    {preMid suf : List (V ⊕ (K × ℕ))}
    (hpre_em : ∀ x ∈ preMid, ∃ k t, x = Sum.inr (k, t) ∧ t < st₀.nextId k ∧ (st₀.emittedAt k t).isSome)
    (hraw : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
      rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ preMid ++
      (evalMergeTree s.val cH (.node l r) st₀).2.1.map Sum.inr ++ suf)
    (hcost : localMergeCost l.boundary r.boundary (varPart (rawUnelimNbrs I π s)) cH ≤ B)
    {h : K} {t : ℕ}
    (hmem : (h, t) ∈ (mergeTwoRaw s.val cH (evalMergeTree s.val none l st₀).1
      (evalMergeTree s.val none r (evalMergeTree s.val none l st₀).2.2).1
      (evalMergeTree s.val none r (evalMergeTree s.val none l st₀).2.2).2.2).2.1)
    (a : AuxVar (finalizeLifting I hI π policy)) (ha1 : a.1 = h) (ha2 : a.2.1.val = t) :
    elimDegree (liftedGraph I (finalizeLifting I hI π policy))
      (finalizeOrdering I hI π policy)
      ((finalizeOrdering I hI π policy).symm (Sum.inr a)) ≤ B := by
  classical
  let L := finalizeLifting I hI π policy
  let π' := finalizeOrdering I hI π policy
  let prev := runRawEGLState I π policy s.val
  let stF := (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2
  let res₁ := evalMergeTree s.val none l st₀
  let res₂ := evalMergeTree s.val none r res₁.2.2
  let res₃ := mergeTwoRaw s.val cH res₁.1 res₂.1 res₂.2.2
  let M_bar := varPart (rawUnelimNbrs I π s)
  let Q₁ := varPart l.boundary
  let Q₂ := varPart r.boundary
  let J₁ := hubPart l.boundary
  let J₂ := hubPart r.boundary
  let shared := J₁ ∩ J₂
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hs₁ := evalMergeTree_summary s.val none l st₀ hctx_l.leaves_disj_sums hctx_l.bounds
    hctx_l.fresh (fun _ hh => by cases hh)
  have hs₂ := evalMergeTree_summary s.val none r res₁.2.2 hctx_r.leaves_disj_sums hctx_r.bounds
    hctx_r.fresh (fun _ hh => by cases hh)
  rcases a with ⟨ah, ⟨at_, hne_a⟩⟩
  dsimp only at ha1 ha2
  subst ha1
  let a : AuxVar (finalizeLifting I hI π policy) := ⟨ah, ⟨at_, hne_a⟩⟩
  have hdisj₁₂ : ∀ k n₁ n₂, res₁.1.sums k = some n₁ → res₂.1.sums k = some n₂ → n₁ ≠ n₂ := by
    intro k n₁ n₂ h1 h2 heq; subst heq
    have op₁ := hs₁.out_sum_prop k n₁ h1; have op₂ := hs₂.out_sum_prop k n₁ h2
    rcases op₂.2.2 with hge2 | ⟨q, hq, hq2⟩
    · exact absurd op₁.1 (not_lt_of_ge hge2)
    · rcases op₁.2.2 with hge1 | ⟨p, hp, hp1⟩
      · have hsp := hinv.sums_prop q (hctx_r.leaves_mem q hq) k n₁ hq2
        have hlt_st := lt_of_lt_of_le hsp.1 (hctx_l.prev_le_st₀ k)
        exact absurd hlt_st (not_lt_of_ge hge1)
      · exact hdisj_lr p hp q hq k n₁ n₁ hp1 hq2 rfl
  have hbounds₁₂ : ∀ p ∈ [res₁.1, res₂.1], ∀ k n, p.sums k = some n →
      n < res₂.2.2.nextId k ∧ res₂.2.2.emittedAt k n = none := by
    intro p hp k n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have op₁ := hs₁.out_sum_prop k n hn
      have hout : ∀ q ∈ r.leaves, q.sums k ≠ some n := by
        intro q hq hqn
        rcases op₁.2.2 with hge1 | ⟨p₀, hp₀, hp₀n⟩
        · have hsp := hinv.sums_prop q (hctx_r.leaves_mem q hq) k n hqn
          have := hctx_l.prev_le_st₀ k; omega
        · exact hdisj_lr p₀ hp₀ q hq k n n hp₀n hqn rfl
      exact ⟨lt_of_lt_of_le op₁.1 (hs₂.nextId_le k), (hs₂.unemitted_outside k n op₁.1 op₁.2.1 hout).1⟩
    · exact ⟨(hs₂.out_sum_prop k n hn).1, (hs₂.out_sum_prop k n hn).2.1⟩
  have hopen_l : ∀ k, k ∈ J₁ ↔ (res₁.1.sums k).isSome := by
    intro k; rw [mem_hubPart_iff, ← evalMergeTree_boundary_eq s.val none l st₀, hs₁.boundary_iff,
      hs₁.sums_open k (Or.inl (by simp))]
    exact exists_congr fun p => and_congr_right fun hp => hinv.carry_iff p (hctx_l.leaves_mem p hp) k
  have hopen_r : ∀ k, k ∈ J₂ ↔ (res₂.1.sums k).isSome := by
    intro k; rw [mem_hubPart_iff, ← evalMergeTree_boundary_eq s.val none r res₁.2.2, hs₂.boundary_iff,
      hs₂.sums_open k (Or.inl (by simp))]
    exact exists_congr fun p => and_congr_right fun hp => hinv.carry_iff p (hctx_r.leaves_mem p hp) k
  have hclose₁₂ : ∀ hc, cH = some hc → (res₁.1.sums hc).isSome ∧ (res₂.1.sums hc).isSome := by
    intro hc hcl
    obtain ⟨pl, hpl⟩ := l.leaves_nonempty; obtain ⟨pr, hpr⟩ := r.leaves_nonempty
    exact ⟨(hs₁.sums_open hc (Or.inl (by simp))).mpr
        ⟨pl, hpl, (hcH_valid hc hcl).2 pl (List.mem_append_left _ hpl)⟩,
      (hs₂.sums_open hc (Or.inl (by simp))).mpr
        ⟨pr, hpr, (hcH_valid hc hcl).2 pr (List.mem_append_right _ hpr)⟩⟩
  have hs₃ := mergeTwoRaw_summary s.val cH res₁.1 res₂.1 res₂.2.2 hdisj₁₂ hbounds₁₂ hs₂.fresh_after hclose₁₂
  have hspec := foldl_mergeOneKey_spec s.val cH res₁.1.sums res₂.1.sums (orderedKeys cH)
    (orderedKeys_nodup cH) (mergeBaseSums res₁.1 res₂.1) [] res₂.2.2
    (fun k _ => hdisj₁₂ k)
    (fun k _ a₁ a₂ ha1 ha2 => ⟨(hbounds₁₂ res₁.1 (by simp) k a₁ ha1).1,
      (hbounds₁₂ res₂.1 (by simp) k a₂ ha2).1⟩)
  -- Helper: emit entry of a single key `k`
  let keyEmit : K → List (K × ℕ) := fun k =>
    match res₁.1.sums k, res₂.1.sums k with
    | some n₁, some n₂ => [(k, n₂), (k, n₁)]
    | _, _ => []
  have hem₃_eq : res₃.2.1 = (orderedKeys cH).flatMap keyEmit := by
    dsimp only [res₃, mergeTwoRaw, keyEmit]
    rw [hspec.1, List.nil_append]; rfl
  have hh_pair : ∃ n₁ n₂, res₁.1.sums ah = some n₁ ∧ res₂.1.sums ah = some n₂ ∧ (t = n₂ ∨ t = n₁) := by
    have hm' : (ah, t) ∈ res₃.2.1 := hmem
    rw [hem₃_eq, List.mem_flatMap] at hm'
    rcases hm' with ⟨k, _, hk⟩
    dsimp only [keyEmit] at hk
    cases h1 : res₁.1.sums k with
    | none => simp [h1] at hk
    | some m₁ =>
      cases h2 : res₂.1.sums k with
      | none => simp [h1, h2] at hk
      | some m₂ =>
        simp only [h1, h2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
        rcases hk with ⟨hk_eq, ht_e⟩ | ⟨hk_eq, ht_e⟩
        · subst hk_eq; exact ⟨m₁, m₂, h1, h2, Or.inl ht_e⟩
        · subst hk_eq; exact ⟨m₁, m₂, h1, h2, Or.inr ht_e⟩
  rcases hh_pair with ⟨n₁, n₂, hh1, hh2, ht_eq⟩
  have hh_sh : ah ∈ shared :=
    Finset.mem_inter.mpr ⟨(hopen_l ah).mpr (by rw [hh1]; rfl), (hopen_r ah).mpr (by rw [hh2]; rfl)⟩
  have hsh_ne : shared ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨ah, hh_sh⟩
  obtain ⟨ks_pre, ks_post, hks_eq⟩ := List.append_of_mem (mem_orderedKeys cH ah)
  have hks_nd : (ks_pre ++ ah :: ks_post).Nodup := hks_eq ▸ orderedKeys_nodup cH
  have hpre_ne_h : ah ∉ ks_pre := fun hm =>
    (List.nodup_append.mp hks_nd).2.2 ah hm ah List.mem_cons_self rfl
  have hem₃_split : res₃.2.1 = ks_pre.flatMap keyEmit ++ [(ah, n₂), (ah, n₁)] ++ ks_post.flatMap keyEmit := by
    rw [hem₃_eq, hks_eq, List.flatMap_append, List.flatMap_cons]
    simp [keyEmit, hh1, hh2, List.append_assoc]
  have hpre2_em : ∀ x ∈ rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++
      preMid ++ (res₁.2.1 ++ res₂.2.1).map Sum.inr,
      match x with
      | Sum.inl v => (π.symm (Sum.inl v)).val < s.val
      | Sum.inr (k, u) => u < res₂.2.2.nextId k ∧ (res₂.2.2.emittedAt k u).isSome := by
    intro x hx
    rw [List.map_append] at hx
    simp only [List.mem_append] at hx
    rcases hx with ((hx0 | hx_pre) | (hx_l | hx_r))
    · have hm0 := (hinv.em_mem x).mp hx0
      cases x with
      | inl v => exact hm0
      | inr ku =>
        rcases ku with ⟨k, u⟩
        have hlt0 : u < st₀.nextId k := lt_of_lt_of_le hm0.1 (hctx_l.prev_le_st₀ k)
        have hcs0 : (st₀.emittedAt k u).isSome := hctx_l.prev_em_st₀ k u hm0.1 hm0.2
        have p1 := hs₁.emitted_pres k u hlt0 hcs0
        have hlt1 : u < res₁.2.2.nextId k := lt_of_lt_of_le hlt0 (hs₁.nextId_le k)
        have hcs1 : (res₁.2.2.emittedAt k u).isSome := p1.2 ▸ hcs0
        have p2 := hs₂.emitted_pres k u hlt1 hcs1
        exact ⟨lt_of_lt_of_le hlt1 (hs₂.nextId_le k), p2.2 ▸ hcs1⟩
    · rcases hpre_em x hx_pre with ⟨k, u, rfl, hlt0, hcs0⟩
      have p1 := hs₁.emitted_pres k u hlt0 hcs0
      have hlt1 : u < res₁.2.2.nextId k := lt_of_lt_of_le hlt0 (hs₁.nextId_le k)
      have hcs1 : (res₁.2.2.emittedAt k u).isSome := p1.2 ▸ hcs0
      have p2 := hs₂.emitted_pres k u hlt1 hcs1
      exact ⟨lt_of_lt_of_le hlt1 (hs₂.nextId_le k), p2.2 ▸ hcs1⟩
    · rcases List.mem_map.mp hx_l with ⟨⟨k, u⟩, hku, rfl⟩
      have hp1 := hs₁.em_parent k u hku
      have hlt1 : u < res₁.2.2.nextId k := lt_trans hp1.1 hp1.2.1
      have hcs1 : (res₁.2.2.emittedAt k u).isSome := by
        rw [((hs₁.newly_emitted k u hlt1).mpr hku).1]; rfl
      have p2 := hs₂.emitted_pres k u hlt1 hcs1
      exact ⟨lt_of_lt_of_le hlt1 (hs₂.nextId_le k), p2.2 ▸ hcs1⟩
    · rcases List.mem_map.mp hx_r with ⟨⟨k, u⟩, hku, rfl⟩
      have hp2 := hs₂.em_parent k u hku
      have hlt2 : u < res₂.2.2.nextId k := lt_trans hp2.1 hp2.2.1
      exact ⟨hlt2, by rw [((hs₂.newly_emitted k u hlt2).mpr hku).1]; rfl⟩
  -- Helper: any `v ∈ Q₁ ∪ Q₂ ∪ M_bar` satisfies `s.val ≤ (π.symm (Sum.inl v)).val`
  have hvar_ge : ∀ v : V, (v ∈ Q₁ ∨ v ∈ Q₂ ∨ v ∈ M_bar) → s.val ≤ (π.symm (Sum.inl v)).val := by
    rintro v (hv1 | hv2 | hvm)
    · have hb : Sum.inl v ∈ res₁.1.boundary := by
        rw [evalMergeTree_boundary_eq]; exact mem_varPart_iff.mp hv1
      rcases (hs₁.boundary_iff _).mp hb with ⟨p, hp, hpb⟩
      exact ((hinv.hub.boundary_iff p (hctx_l.leaves_mem p hp) _).mp hpb).1
    · have hb : Sum.inl v ∈ res₂.1.boundary := by
        rw [evalMergeTree_boundary_eq]; exact mem_varPart_iff.mp hv2
      rcases (hs₂.boundary_iff _).mp hb with ⟨p, hp, hpb⟩
      exact ((hinv.hub.boundary_iff p (hctx_r.leaves_mem p hp) _).mp hpb).1
    · have hm : Sum.inl v ∈ rawUnelimNbrs I π s := mem_varPart_iff.mp hvm
      simp only [rawUnelimNbrs, Finset.mem_filter] at hm
      exact Nat.le_of_lt hm.2.1
  -- Helper: neighbors of any merged open aux `(k, u)` (`k ∈ shared`) via its merge parent `st₂.nextId k`
  have hpar_nbr : ∀ (k : K) (a₁ a₂ : ℕ) (hk1 : res₁.1.sums k = some a₁) (hk2 : res₂.1.sums k = some a₂)
      (t_z : Fin (L.tree k).numNodes) (hne_z : t_z ≠ (L.tree k).root)
      (htz : t_z.val = a₁ ∨ t_z.val = a₂) (w : V ⊕ AuxVar L),
      inNodeClique I L k ((L.tree k).parent t_z) w →
      (∃ v : V, w = Sum.inl v ∧ cH = some k ∧ v ∈ M_bar) ∨
      (∃ b : AuxVar L, w = Sum.inr b ∧ b.1 = k ∧
        (b.2.1.val = a₁ ∨ b.2.1.val = a₂ ∨ (cH ≠ some k ∧ b.2.1.val = res₂.2.2.nextId k))) := by
    intro k a₁ a₂ hk1 hk2 t_z hne_z htz w hw
    have hmk := hspec.2.2.2 k (mem_orderedKeys cH k)
    rw [hk1, hk2] at hmk
    have hpar_val : ((L.tree k).parent t_z).val = res₂.2.2.nextId k := by
      have hpL := (finalizeLifting_parent_of_ne_root I hI π policy k t_z hne_z).1
      have hlt3 : t_z.val < res₃.2.2.nextId k := by
        have hlt2 : t_z.val < res₂.2.2.nextId k := by
          rcases htz with hEq | hEq <;> rw [hEq]
          · exact (hbounds₁₂ res₁.1 (by simp) k a₁ hk1).1
          · exact (hbounds₁₂ res₂.1 (by simp) k a₂ hk2).1
        exact lt_of_lt_of_le hlt2 (hs₃.nextId_le k)
      have hpe : res₃.2.2.parentOf k t_z.val = res₂.2.2.nextId k ∧
          res₃.2.2.emittedAt k t_z.val = some s.val := by
        rcases htz with hEq | hEq <;> rw [hEq]
        · exact ⟨hmk.2.2.2.1, hmk.2.2.2.2.2.1⟩
        · exact ⟨hmk.2.2.2.2.1, hmk.2.2.2.2.2.2.1⟩
      have hmF := hres₃_em_F k t_z.val hlt3 (by
        change (res₃.2.2.emittedAt k t_z.val).isSome; rw [hpe.2]; rfl)
      exact hpL.trans (hmF.1.trans hpe.1)
    exact mergeTwoRaw_parent_clique_neighbors
      (fun k' => (hctx_l.prev_le_st₀ k').trans ((hs₁.nextId_le k').trans (hs₂.nextId_le k')))
      hdisj₁₂ hbounds₁₂ (fun hc hcl => (hcH_valid hc hcl).1) hres₃_le_mres hres₃_rt_F hres₃_nonroot
      hchild_m2 hk1 hk2 hpar_val hw
  have hraw' : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
      (rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ preMid ++
        (res₁.2.1 ++ res₂.2.1).map Sum.inr) ++
      (ks_pre.flatMap keyEmit).map Sum.inr ++ [Sum.inr (ah, n₂), Sum.inr (ah, n₁)] ++
      ((ks_post.flatMap keyEmit).map Sum.inr ++ suf) := by
    have hev : (evalMergeTree s.val cH (.node l r) st₀).2.1 = res₁.2.1 ++ res₂.2.1 ++ res₃.2.1 := rfl
    rw [hraw, hev, hem₃_split]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  have hcH_first : ∀ hc, cH = some hc → hc = ah ∨ hc ∈ ks_pre := by
    intro hc hcl
    have hok : orderedKeys cH = hc :: (Finset.univ : Finset K).toList.erase hc := by
      simp [orderedKeys, hcl]
    rw [hks_eq] at hok
    cases ks_pre with
    | nil =>
      rw [List.nil_append] at hok
      exact Or.inl (List.cons.inj hok).1.symm
    | cons k₀ ks₀ =>
      rw [List.cons_append] at hok
      right
      have : k₀ = hc := (List.cons.inj hok).1
      rw [this]; exact List.mem_cons_self
  have hmem_pre : ∀ k u, (k, u) ∈ ks_pre.flatMap keyEmit →
      k ∈ ks_pre ∧ k ∈ shared ∧ ∃ a₁ a₂, res₁.1.sums k = some a₁ ∧ res₂.1.sums k = some a₂ ∧ (u = a₁ ∨ u = a₂) := by
    intro k u hku
    rcases List.mem_flatMap.mp hku with ⟨k', hk', hk_em⟩
    dsimp only [keyEmit] at hk_em
    cases h1 : res₁.1.sums k' with
    | none => simp [h1] at hk_em
    | some m₁ =>
      cases h2 : res₂.1.sums k' with
      | none => simp [h1, h2] at hk_em
      | some m₂ =>
        simp only [h1, h2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk_em
        rcases hk_em with ⟨hk_eq, hu_eq⟩ | ⟨hk_eq, hu_eq⟩
        · subst hk_eq
          exact ⟨hk', Finset.mem_inter.mpr ⟨(hopen_l k).mpr (by rw [h1]; rfl),
            (hopen_r k).mpr (by rw [h2]; rfl)⟩, m₁, m₂, h1, h2, Or.inr hu_eq⟩
        · subst hk_eq
          exact ⟨hk', Finset.mem_inter.mpr ⟨(hopen_l k).mpr (by rw [h1]; rfl),
            (hopen_r k).mpr (by rw [h2]; rfl)⟩, m₁, m₂, h1, h2, Or.inl hu_eq⟩
  by_cases hcase1 : t = n₂ ∧ ∀ k ∈ ks_pre, k ∉ shared
  · have hpre_nil : ks_pre.flatMap keyEmit = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro ku hku
      have hm := hmem_pre ku.1 ku.2 hku
      exact hcase1.2 ku.1 hm.1 hm.2.1
    have ha_in_open_r : Sum.inr a ∈ subtreeOpenAux I hI π policy s r res₁.2.2 :=
      (mem_subtreeOpenAux_iff I hI π policy s r res₁.2.2 _).mpr ⟨a, rfl, by
        change res₂.1.sums ah = some at_.val; rw [ha2, hcase1.1]; exact hh2⟩
    have ha1_ex : ∃ a₁ : AuxVar L, a₁.1 = ah ∧ a₁.2.1.val = n₁ := by
      have hlt := lt_of_lt_of_le (hbounds₁₂ res₁.1 (by simp) ah n₁ hh1).1 ((hs₃.nextId_le ah).trans (hres₃_le_F ah))
      exact ⟨⟨ah, ⟨⟨n₁, hlt⟩, fun heq => hctx_l.out_ne_root ah n₁ hh1 (congrArg Fin.val heq)⟩⟩, rfl, rfl⟩
    rcases ha1_ex with ⟨a₁, ha₁_1, ha₁_2⟩
    have hraw_c1 : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
        (rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ preMid ++
          (res₁.2.1 ++ res₂.2.1).map Sum.inr) ++
        [Sum.inr (ah, n₂)] ++
        (Sum.inr (ah, n₁) :: ((ks_post.flatMap keyEmit).map Sum.inr ++ suf)) := by
      rw [hraw', hpre_nil]; simp [List.append_assoc]
    let Comp : Set (V ⊕ AuxVar L) := subtreeInterior I hI π policy s r res₁.2.2 ∪ {Sum.inr a}
    let nid_fin : Finset (V ⊕ AuxVar L) :=
      if hcl : cH = some ah then ∅
      else
        let hmk := hspec.2.2.2 ah (mem_orderedKeys cH ah)
        let hlt_nid : res₂.2.2.nextId ah < (L.tree ah).numNodes := by
          have h1 : res₃.2.2.nextId ah = res₂.2.2.nextId ah + 1 := by rw [hh1, hh2] at hmk; exact hmk.1
          have h2 : res₃.2.2.nextId ah ≤ (L.tree ah).numNodes := hres₃_le_F ah
          omega
        let hne_nid : (⟨res₂.2.2.nextId ah, hlt_nid⟩ : Fin (L.tree ah).numNodes) ≠ (L.tree ah).root := by
          intro heq
          have hcl_b := hmk; rw [hh1, hh2] at hcl_b
          have hs_nid : res₃.1.sums ah = some (res₂.2.2.nextId ah) := by
            have := hcl_b.2.2.2.2.2.2.2.2
            rw [ite_eq_right_of_eq_false _ _ (eq_false hcl)] at this; exact this.1
          exact hres₃_nonroot ah _ hcl hs_nid (congrArg Fin.val heq)
        {Sum.inr ⟨ah, ⟨⟨res₂.2.2.nextId ah, hlt_nid⟩, hne_nid⟩⟩}
    let Bvars : Finset V := if cH = some ah then Q₂ ∪ M_bar else Q₂
    let Bsep : Finset (V ⊕ AuxVar L) :=
      Bvars.image Sum.inl ∪ ((subtreeOpenAux I hI π policy s r res₁.2.2).erase (Sum.inr a) ∪ ({Sum.inr a₁} ∪ nid_fin))
    have hdeg_le : elimDegree (liftedGraph I L) π' (π'.symm (Sum.inr a)) ≤ Bsep.card := by
      refine elimDegree_le_of_separator (liftedGraph I L) π' (π'.symm (Sum.inr a)) Comp Bsep
        (by rw [π'.apply_symm_apply]; exact Or.inr rfl) ?_ ?_ ?_
      · intro z hz
        rw [π'.apply_symm_apply]
        rcases hz with hz_int | hz_eq
        · right
          have hmem_z : toRawItem z ∈ rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++
              preMid ++ (res₁.2.1 ++ res₂.2.1).map Sum.inr := by
            rcases subtreeInterior_toRawItem_mem hctx_r hz_int with h0 | hr
            · exact List.mem_append_left _ (List.mem_append_left _ h0)
            · exact List.mem_append_right _ (by rw [List.map_append]; exact List.mem_append_right _ hr)
          have hraw_sp : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
              (rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ preMid ++
                (res₁.2.1 ++ res₂.2.1).map Sum.inr) ++
              (Sum.inr (ah, n₂) :: Sum.inr (ah, n₁) :: ((ks_post.flatMap keyEmit).map Sum.inr ++ suf)) := by
            rw [hraw_c1]; simp [List.append_assoc]
          exact symm_lt_of_rawSplit hraw_sp hmem_z (by
            change Sum.inr (ah, at_.val) ∈ _; rw [ha2, hcase1.1]; exact List.mem_cons_self)
        · exact Or.inl hz_eq
      · intro b hb
        have hraw_sp : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
            ((rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ preMid ++
              (res₁.2.1 ++ res₂.2.1).map Sum.inr) ++ [Sum.inr (ah, n₂)]) ++
            (Sum.inr (ah, n₁) :: ((ks_post.flatMap keyEmit).map Sum.inr ++ suf)) := by
          rw [hraw_c1]
        refine symm_lt_of_rawSplit hraw_sp (by
          change Sum.inr (ah, at_.val) ∈ _; rw [ha2, hcase1.1]
          exact List.mem_append_right _ List.mem_cons_self) ?_
        refine toRawItem_mem_right_of_not_left hraw_sp fun hbad => ?_
        rw [List.mem_append, List.mem_singleton] at hbad
        rcases Finset.mem_union.mp hb with hbv | hba
        · rcases Finset.mem_image.mp hbv with ⟨v, hv, rfl⟩
          have hv_ge : s.val ≤ (π.symm (Sum.inl v)).val := by
            dsimp only [Bvars] at hv
            split_ifs at hv
            · rcases Finset.mem_union.mp hv with hv2 | hvm
              · exact hvar_ge v (Or.inr (Or.inl hv2))
              · exact hvar_ge v (Or.inr (Or.inr hvm))
            · exact hvar_ge v (Or.inr (Or.inl hv))
          rcases hbad with hpre | heq
          · have := hpre2_em (Sum.inl v) hpre; omega
          · exact Sum.inl_ne_inr heq
        · rcases Finset.mem_union.mp hba with hbo | hbn
          · rcases Finset.mem_erase.mp hbo with ⟨hne_a', hbo_r⟩
            rcases (mem_subtreeOpenAux_iff I hI π policy s r res₁.2.2 _).mp hbo_r with ⟨⟨bk, ⟨bt, hbn'⟩⟩, rfl, hb_sum⟩
            rcases hbad with hpre | heq
            · have hp2 := hpre2_em (Sum.inr (bk, bt.val)) hpre
              dsimp only at hp2
              rw [(hs₂.out_sum_prop bk bt.val hb_sum).2.1] at hp2; simp at hp2
            · have ⟨hk, hu⟩ := Prod.mk.inj (Sum.inr.inj heq)
              dsimp only at hk hu; subst hk
              exact hne_a' (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq
                (Subtype.ext (Fin.ext (hu.trans (hcase1.1.symm.trans ha2.symm)))))))
          · rcases Finset.mem_union.mp hbn with hba1 | hbnid
            · rw [Finset.mem_singleton] at hba1; subst hba1
              rcases hbad with hpre | heq
              · have hp2 := hpre2_em (Sum.inr (a₁.1, a₁.2.1.val)) hpre
                dsimp only at hp2
                have hnone : res₂.2.2.emittedAt a₁.1 a₁.2.1.val = none := by
                  rw [ha₁_2, ha₁_1]; exact (hbounds₁₂ res₁.1 (by simp) ah n₁ hh1).2
                rw [hnone] at hp2; simp at hp2
              · have hu := (Prod.mk.inj (Sum.inr.inj heq)).2
                exact hdisj₁₂ ah n₁ n₂ hh1 hh2 (ha₁_2.symm.trans hu)
            · dsimp only [nid_fin] at hbnid
              split_ifs at hbnid with hcl
              · simp at hbnid
              · rw [Finset.mem_singleton] at hbnid; subst hbnid
                rcases hbad with hpre | heq
                · have hp2 := hpre2_em (Sum.inr (ah, res₂.2.2.nextId ah)) hpre
                  dsimp only at hp2; omega
                · have hu := (Prod.mk.inj (Sum.inr.inj heq)).2
                  dsimp only at hu
                  have hlt := (hbounds₁₂ res₂.1 (by simp) ah n₂ hh2).1; omega
      · intro z hz w hadj
        have hz_reg : z ∈ subtreeRegion I hI π policy s r res₁.2.2 := by
          rcases hz with hz_int | rfl
          · exact hz_int.1
          · exact subtreeOpenAux_subset_region hctx_r ha_in_open_r
        rcases pieceClosed_region hctx_r hz_reg hadj with hw_reg | ⟨v, hv2, rfl⟩ | ⟨k, t_z, hne_z, rfl, hsum_k, hw_cl⟩
        · by_cases hwo : w ∈ subtreeOpenAux I hI π policy s r res₁.2.2
          · by_cases hwa : w = Sum.inr a
            · exact Or.inl (Or.inr hwa)
            · exact Or.inr (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwa, hwo⟩)))
          · exact Or.inl (Or.inl ⟨hw_reg, hwo⟩)
        · right; refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, ?_, rfl⟩)
          dsimp only [Bvars]; split_ifs
          · exact Finset.mem_union_left _ hv2
          · exact hv2
        · have hz_eq_a : (Sum.inr ⟨k, ⟨t_z, hne_z⟩⟩ : V ⊕ AuxVar L) = Sum.inr a := by
            rcases hz with hz_int | heq
            · exfalso; exact hz_int.2 ((mem_subtreeOpenAux_iff I hI π policy s r res₁.2.2 _).mpr ⟨_, rfl, hsum_k⟩)
            · exact heq
          have hk_eq : k = ah := congrArg Sigma.fst (Sum.inr.inj hz_eq_a)
          subst hk_eq
          have htz_eq : t_z.val = n₂ := Option.some.inj (hsum_k.symm.trans hh2)
          rcases hpar_nbr k n₁ n₂ hh1 hh2 t_z hne_z (Or.inr htz_eq) w hw_cl with
            ⟨v, rfl, hcl, hvm⟩ | ⟨b, rfl, hb1, hb_or⟩
          · right; refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, ?_, rfl⟩)
            dsimp only [Bvars]; simp only [hcl, ↓reduceIte]; exact Finset.mem_union_right _ hvm
          · rcases hb_or with h1 | h2 | ⟨hcl, hnid⟩
            · right; refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
              rw [Finset.mem_singleton]; congr 1
              rcases b with ⟨k', ⟨tb, hnb⟩⟩; rcases a₁ with ⟨k1, ⟨t1, hn1⟩⟩
              dsimp only at hb1 ha₁_1 h1 ha₁_2; subst hb1 ha₁_1
              exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext (h1.trans ha₁_2.symm))))
            · left; right; congr 1
              rcases b with ⟨k', ⟨tb, hnb⟩⟩
              dsimp only at hb1 h2 ha2 hcase1; subst hb1
              exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext (h2.trans (hcase1.1.symm.trans ha2.symm)))))
            · right; refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
              dsimp only [nid_fin]; simp only [hcl, ↓reduceDIte, Finset.mem_singleton]; congr 1
              rcases b with ⟨k', ⟨tb, hnb⟩⟩; dsimp only at hb1 hnid; subst hb1
              exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext hnid)))
    refine hdeg_le.trans (le_trans ?_ hcost)
    dsimp only [localMergeCost]
    have hsh_ne' : hubPart l.boundary ∩ hubPart r.boundary ≠ ∅ := hsh_ne
    simp only [hsh_ne', ↓reduceIte]
    have hcard_er : ((subtreeOpenAux I hI π policy s r res₁.2.2).erase (Sum.inr a)).card = J₂.card - 1 := by
      rw [Finset.card_erase_of_mem ha_in_open_r, subtreeOpenAux_card hctx_r]
    have hcard_sep : Bsep.card ≤ Bvars.card + ((J₂.card - 1) + (1 + nid_fin.card)) := by
      dsimp only [Bsep]
      have h1 := Finset.card_union_le (Bvars.image Sum.inl)
        ((subtreeOpenAux I hI π policy s r res₁.2.2).erase (Sum.inr a) ∪ ({Sum.inr a₁} ∪ nid_fin))
      have h2 := Finset.card_union_le ((subtreeOpenAux I hI π policy s r res₁.2.2).erase (Sum.inr a))
        ({Sum.inr a₁} ∪ nid_fin)
      have h3 := Finset.card_union_le ({Sum.inr a₁} : Finset (V ⊕ AuxVar L)) nid_fin
      rw [Finset.card_image_of_injective _ Sum.inl_injective] at h1
      rw [hcard_er] at h2
      rw [Finset.card_singleton] at h3
      omega
    have hh_J2 : ah ∈ J₂ := (Finset.mem_inter.mp hh_sh).2
    have hJ2_pos : 1 ≤ J₂.card := Finset.card_pos.mpr ⟨ah, hh_J2⟩
    have hB2_card : r.boundary.card = Q₂.card + J₂.card := card_eq_card_varPart_add_hubPart r.boundary
    cases hcH_eq : cH with
    | none =>
      have hbv_eq : Bvars = Q₂ := by simp [Bvars, hcH_eq]
      have hnid_card : nid_fin.card ≤ 1 := by dsimp only [nid_fin]; simp [hcH_eq]
      rw [hbv_eq] at hcard_sep
      exact le_trans (by omega : Bsep.card ≤ r.boundary.card + 1) (le_max_left _ _)
    | some hc =>
      by_cases hhc_sh : hc ∈ shared
      · have hhc_eq : hc = ah := (hcH_first hc hcH_eq).resolve_right (fun hpre => hcase1.2 hc hpre hhc_sh)
        subst hhc_eq
        have hbv_eq : Bvars = Q₂ ∪ M_bar := by simp [Bvars, hcH_eq]
        have hnid_card : nid_fin.card = 0 := by dsimp only [nid_fin]; simp [hcH_eq]
        have her_eq : (J₂.erase hc).card = J₂.card - 1 := Finset.card_erase_of_mem hh_J2
        rw [hbv_eq, hnid_card] at hcard_sep
        simp only [show hc ∈ hubPart l.boundary ∩ hubPart r.boundary from hhc_sh, ↓reduceIte]
        exact le_trans (by omega : Bsep.card ≤ (Q₂ ∪ M_bar).card + (J₂.erase hc).card + 1) (le_max_left _ _)
      · have hhc_ne : hc ≠ ah := fun heq => hhc_sh (heq ▸ hh_sh)
        have hbv_eq : Bvars = Q₂ := by simp [Bvars, hcH_eq, hhc_ne]
        have hnid_card : nid_fin.card ≤ 1 := by dsimp only [nid_fin]; simp [hcH_eq, hhc_ne]
        rw [hbv_eq] at hcard_sep
        simp only [show hc ∉ hubPart l.boundary ∩ hubPart r.boundary from hhc_sh, ↓reduceIte]
        exact le_trans (by omega : Bsep.card ≤ r.boundary.card + 1) (le_max_left _ _)
  · -- CASE 2: `t = n₁` OR `∃ k₀ ∈ ks_pre, k₀ ∈ shared` — combined `(l, r)` separator!
    have hcase2 : t = n₁ ∨ ∃ k₀ ∈ ks_pre, k₀ ∈ shared := by
      rcases ht_eq with ht2 | ht1
      · right; by_contra hno; push Not at hno; exact hcase1 ⟨ht2, hno⟩
      · exact Or.inl ht1
    let em_cur : List (K × ℕ) :=
      if t = n₂ then ks_pre.flatMap keyEmit ++ [(ah, n₂)]
      else ks_pre.flatMap keyEmit ++ [(ah, n₂), (ah, n₁)]
    let em_rem : List (K × ℕ) :=
      if t = n₂ then (ah, n₁) :: ks_post.flatMap keyEmit
      else ks_post.flatMap keyEmit
    have hraw_c2 : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
        ((rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ preMid ++
          (res₁.2.1 ++ res₂.2.1).map Sum.inr) ++ em_cur.map Sum.inr) ++
        (em_rem.map Sum.inr ++ suf) := by
      rw [hraw']
      dsimp only [em_cur, em_rem]
      rcases ht_eq with ht2 | ht1
      · simp [ht2, List.append_assoc]
      · have hne12 : t ≠ n₂ := ht1.symm ▸ hdisj₁₂ ah n₁ n₂ hh1 hh2
        simp [hne12, List.append_assoc]
    have hcur_last : ∃ em_init : List (K × ℕ), em_cur = em_init ++ [(ah, t)] := by
      dsimp only [em_cur]
      rcases ht_eq with ht2 | ht1
      · simp only [ht2, ↓reduceIte]; exact ⟨ks_pre.flatMap keyEmit, rfl⟩
      · have hne12 : t ≠ n₂ := ht1.symm ▸ hdisj₁₂ ah n₁ n₂ hh1 hh2
        simp only [hne12, ↓reduceIte]; rw [ht1]; exact ⟨ks_pre.flatMap keyEmit ++ [(ah, n₂)], by simp⟩
    rcases hcur_last with ⟨em_init, hem_cur_eq⟩
    have ha_in_cur : (ah, t) ∈ em_cur := by rw [hem_cur_eq]; exact List.mem_append_right _ List.mem_cons_self
    have hmem_cur_info : ∀ k u, (k, u) ∈ em_cur →
        (k ∈ ks_pre ∨ k = ah) ∧ k ∈ shared ∧
        ∃ a₁ a₂, res₁.1.sums k = some a₁ ∧ res₂.1.sums k = some a₂ ∧ (u = a₁ ∨ u = a₂) := by
      intro k u hku
      dsimp only [em_cur] at hku
      split_ifs at hku
      · rcases List.mem_append.mp hku with hpre | h1
        · have hm := hmem_pre k u hpre; exact ⟨Or.inl hm.1, hm.2⟩
        · simp only [List.mem_singleton, Prod.mk.injEq] at h1
          rcases h1 with ⟨hk_eq, hu_eq⟩; subst hk_eq
          exact ⟨Or.inr rfl, hh_sh, n₁, n₂, hh1, hh2, Or.inr hu_eq⟩
      · rcases List.mem_append.mp hku with hpre | h12
        · have hm := hmem_pre k u hpre; exact ⟨Or.inl hm.1, hm.2⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h12
          rcases h12 with ⟨hk_eq, hu_eq⟩ | ⟨hk_eq, hu_eq⟩
          · subst hk_eq; exact ⟨Or.inr rfl, hh_sh, n₁, n₂, hh1, hh2, Or.inr hu_eq⟩
          · subst hk_eq; exact ⟨Or.inr rfl, hh_sh, n₁, n₂, hh1, hh2, Or.inl hu_eq⟩
    let isClosed : Bool := decide (∃ hc, cH = some hc ∧ hc ∈ shared)
    let Bvars : Finset V := if isClosed then Q₁ ∪ Q₂ ∪ M_bar else Q₁ ∪ Q₂
    let Baux : Finset (V ⊕ AuxVar L) := Finset.univ.filter (fun z =>
      match z with
      | Sum.inl _ => false
      | Sum.inr b =>
          decide ((b.1, b.2.1.val) ∉ em_cur ∧
            (Sum.inr b ∈ subtreeOpenAux I hI π policy s l st₀ ∨
             Sum.inr b ∈ subtreeOpenAux I hI π policy s r res₁.2.2 ∨
             (b.1 ∈ shared ∧ cH ≠ some b.1 ∧ (b.1 ∈ ks_pre ∨ b.1 = ah) ∧
               b.2.1.val = res₂.2.2.nextId b.1))))
    let Comp : Set (V ⊕ AuxVar L) :=
      subtreeInterior I hI π policy s l st₀ ∪
      subtreeInterior I hI π policy s r res₁.2.2 ∪
      { z | ∃ b : AuxVar L, z = Sum.inr b ∧ (b.1, b.2.1.val) ∈ em_cur }
    let Bsep : Finset (V ⊕ AuxVar L) := Bvars.image Sum.inl ∪ Baux
    have hreg_to_CB : ∀ z, (z ∈ subtreeRegion I hI π policy s l st₀ ∨ z ∈ subtreeRegion I hI π policy s r res₁.2.2) →
        z ∈ Comp ∨ z ∈ Bsep := by
      intro z hz_lr
      rcases hz_lr with hzl | hzr
      · by_cases hol : z ∈ subtreeOpenAux I hI π policy s l st₀
        · rcases (mem_subtreeOpenAux_iff I hI π policy s l st₀ _).mp hol with ⟨b, rfl, _⟩
          by_cases hmc : (b.1, b.2.1.val) ∈ em_cur
          · exact Or.inl (Or.inr ⟨b, rfl, hmc⟩)
          · exact Or.inr (Finset.mem_union_right _ (by simp [Baux, hmc, hol]))
        · exact Or.inl (Or.inl (Or.inl ⟨hzl, hol⟩))
      · by_cases hor : z ∈ subtreeOpenAux I hI π policy s r res₁.2.2
        · rcases (mem_subtreeOpenAux_iff I hI π policy s r res₁.2.2 _).mp hor with ⟨b, rfl, _⟩
          by_cases hmc : (b.1, b.2.1.val) ∈ em_cur
          · exact Or.inl (Or.inr ⟨b, rfl, hmc⟩)
          · exact Or.inr (Finset.mem_union_right _ (by simp [Baux, hmc, hor]))
        · exact Or.inl (Or.inl (Or.inr ⟨hzr, hor⟩))
    have hdeg_le : elimDegree (liftedGraph I L) π' (π'.symm (Sum.inr a)) ≤ Bsep.card := by
      refine elimDegree_le_of_separator (liftedGraph I L) π' (π'.symm (Sum.inr a)) Comp Bsep
        (by rw [π'.apply_symm_apply]; exact Or.inr ⟨a, rfl, by
          change (ah, at_.val) ∈ em_cur; rw [ha2]; exact ha_in_cur⟩) ?_ ?_ ?_
      · intro z hz
        rw [π'.apply_symm_apply]
        by_cases hza : z = Sum.inr a
        · exact Or.inl hza
        · right
          have hraw_pre : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
              ((rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ preMid ++
                (res₁.2.1 ++ res₂.2.1).map Sum.inr) ++ em_init.map Sum.inr) ++
              (Sum.inr (ah, t) :: (em_rem.map Sum.inr ++ suf)) := by
            rw [hraw_c2, hem_cur_eq, List.map_append]; simp [List.append_assoc]
          refine symm_lt_of_rawSplit hraw_pre ?_ (by
            change Sum.inr (ah, at_.val) ∈ _; rw [ha2]; exact List.mem_cons_self)
          rcases hz with (hzl | hzr) | ⟨b, rfl, hmb⟩
          · apply List.mem_append_left
            rcases subtreeInterior_toRawItem_mem hctx_l hzl with h0 | hl
            · exact List.mem_append_left _ (List.mem_append_left _ h0)
            · exact List.mem_append_right _ (by rw [List.map_append]; exact List.mem_append_left _ hl)
          · apply List.mem_append_left
            rcases subtreeInterior_toRawItem_mem hctx_r hzr with h0 | hr
            · exact List.mem_append_left _ (List.mem_append_left _ h0)
            · exact List.mem_append_right _ (by rw [List.map_append]; exact List.mem_append_right _ hr)
          · apply List.mem_append_right
            rw [hem_cur_eq, List.mem_append, List.mem_singleton] at hmb
            rcases hmb with hinit | heq
            · exact List.mem_map.mpr ⟨(b.1, b.2.1.val), hinit, rfl⟩
            · exfalso
              have ⟨hk, hu⟩ := Prod.mk.inj heq
              rcases b with ⟨k', ⟨tb, hnb⟩⟩; dsimp only at hk hu; subst hk
              exact hza (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq
                (Subtype.ext (Fin.ext (hu.trans ha2.symm))))))
      · intro b hb
        refine symm_lt_of_rawSplit hraw_c2 (List.mem_append_right _ (List.mem_map.mpr ⟨(ah, t), ha_in_cur, by
          change Sum.inr (ah, t) = Sum.inr (ah, at_.val); rw [ha2]⟩)) ?_
        refine toRawItem_mem_right_of_not_left hraw_c2 fun hbad => ?_
        rw [List.mem_append] at hbad
        rcases Finset.mem_union.mp hb with hbv | hba
        · rcases Finset.mem_image.mp hbv with ⟨v, hv, rfl⟩
          have hv_ge : s.val ≤ (π.symm (Sum.inl v)).val := by
            dsimp only [Bvars] at hv; split_ifs at hv
            · rcases Finset.mem_union.mp hv with hv12 | hvm
              · rcases Finset.mem_union.mp hv12 with hv1 | hv2
                · exact hvar_ge v (Or.inl hv1)
                · exact hvar_ge v (Or.inr (Or.inl hv2))
              · exact hvar_ge v (Or.inr (Or.inr hvm))
            · rcases Finset.mem_union.mp hv with hv1 | hv2
              · exact hvar_ge v (Or.inl hv1)
              · exact hvar_ge v (Or.inr (Or.inl hv2))
          rcases hbad with hpre | hcur
          · have := hpre2_em (Sum.inl v) hpre; omega
          · rcases List.mem_map.mp hcur with ⟨_, _, heq⟩; exact Sum.inl_ne_inr heq.symm
        · simp only [Baux, Finset.mem_filter, Finset.mem_univ, true_and] at hba
          cases b with
          | inl _ => simp at hba
          | inr b' =>
            simp only [decide_eq_true_eq] at hba
            rcases hbad with hpre | hcur
            · have hp2 := hpre2_em (Sum.inr (b'.1, b'.2.1.val)) hpre
              dsimp only at hp2
              rcases hba.2 with hol | hor | ⟨_, _, _, hnid⟩
              · rcases (mem_subtreeOpenAux_iff I hI π policy s l st₀ _).mp hol with ⟨b'', heq, hsum⟩
                cases heq; rw [(hbounds₁₂ res₁.1 (by simp) b'.1 b'.2.1.val hsum).2] at hp2; simp at hp2
              · rcases (mem_subtreeOpenAux_iff I hI π policy s r res₁.2.2 _).mp hor with ⟨b'', heq, hsum⟩
                cases heq; rw [(hs₂.out_sum_prop b'.1 b'.2.1.val hsum).2.1] at hp2; simp at hp2
              · omega
            · rcases List.mem_map.mp hcur with ⟨ku, hku, heq⟩
              have := Sum.inr.inj heq; rw [← this] at hba; exact hba.1 hku
      · intro z hz w hadj
        rcases hz with (hzl | hzr) | ⟨b, rfl, hmb⟩
        · rcases pieceClosed_subtree hctx_l hzl hadj with hw1 | hw2 | ⟨v, hv1, rfl⟩
          · exact Or.inl (Or.inl (Or.inl hw1))
          · exact hreg_to_CB w (Or.inl (subtreeOpenAux_subset_region hctx_l hw2))
          · right; refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, ?_, rfl⟩)
            dsimp only [Bvars]; split_ifs
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv1)
            · exact Finset.mem_union_left _ hv1
        · rcases pieceClosed_subtree hctx_r hzr hadj with hw1 | hw2 | ⟨v, hv2, rfl⟩
          · exact Or.inl (Or.inl (Or.inr hw1))
          · exact hreg_to_CB w (Or.inr (subtreeOpenAux_subset_region hctx_r hw2))
          · right; refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, ?_, rfl⟩)
            dsimp only [Bvars]; split_ifs
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv2)
            · exact Finset.mem_union_right _ hv2
        · rcases hmem_cur_info b.1 b.2.1.val hmb with ⟨hb_kh, hb_sh, a₁, a₂, ha1_s, ha2_s, hb_val⟩
          have handle_par : inNodeClique I L b.1 ((L.tree b.1).parent b.2.1) w → w ∈ Comp ∨ w ∈ Bsep := by
            intro hw_cl
            rcases hpar_nbr b.1 a₁ a₂ ha1_s ha2_s b.2.1 b.2.2 hb_val w hw_cl with
              ⟨v, rfl, hcl, hvm⟩ | ⟨⟨ck, ⟨ct, hcn⟩⟩, rfl, hc1, hc_or⟩
            · right; refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, ?_, rfl⟩)
              have hic : isClosed = true := decide_eq_true ⟨b.1, hcl, hb_sh⟩
              dsimp only [Bvars]; rw [hic]; simp only [↓reduceIte]; exact Finset.mem_union_right _ hvm
            · dsimp only at hc1 hc_or; subst hc1
              by_cases hmc : (b.1, ct.val) ∈ em_cur
              · exact Or.inl (Or.inr ⟨⟨b.1, ⟨ct, hcn⟩⟩, rfl, hmc⟩)
              · right; refine Finset.mem_union_right _ ?_
                simp only [Baux, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
                refine ⟨hmc, ?_⟩
                rcases hc_or with h1 | h2 | ⟨hcl, hnid⟩
                · left; exact (mem_subtreeOpenAux_iff I hI π policy s l st₀ _).mpr ⟨_, rfl, by
                    change res₁.1.sums b.1 = some ct.val; rw [h1]; exact ha1_s⟩
                · right; left; exact (mem_subtreeOpenAux_iff I hI π policy s r res₁.2.2 _).mpr ⟨_, rfl, by
                    change res₂.1.sums b.1 = some ct.val; rw [h2]; exact ha2_s⟩
                · right; right; exact ⟨hb_sh, hcl, hb_kh, hnid⟩
          rcases hb_val with hb1 | hb2
          · have hb_open : Sum.inr b ∈ subtreeOpenAux I hI π policy s l st₀ :=
              (mem_subtreeOpenAux_iff I hI π policy s l st₀ _).mpr ⟨b, rfl, hb1 ▸ ha1_s⟩
            rcases pieceClosed_region hctx_l (subtreeOpenAux_subset_region hctx_l hb_open) hadj with
              hw_reg | ⟨v, hv1, rfl⟩ | ⟨k, tz, hnez, heq_b, _, hw_cl⟩
            · exact hreg_to_CB w (Or.inl hw_reg)
            · right; refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, ?_, rfl⟩)
              dsimp only [Bvars]; split_ifs
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv1)
              · exact Finset.mem_union_left _ hv1
            · have heq' : b = ⟨k, ⟨tz, hnez⟩⟩ := Sum.inr.inj heq_b
              subst heq'; exact handle_par hw_cl
          · have hb_open : Sum.inr b ∈ subtreeOpenAux I hI π policy s r res₁.2.2 :=
              (mem_subtreeOpenAux_iff I hI π policy s r res₁.2.2 _).mpr ⟨b, rfl, hb2 ▸ ha2_s⟩
            rcases pieceClosed_region hctx_r (subtreeOpenAux_subset_region hctx_r hb_open) hadj with
              hw_reg | ⟨v, hv2, rfl⟩ | ⟨k, tz, hnez, heq_b, _, hw_cl⟩
            · exact hreg_to_CB w (Or.inr hw_reg)
            · right; refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, ?_, rfl⟩)
              dsimp only [Bvars]; split_ifs
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv2)
              · exact Finset.mem_union_right _ hv2
            · have heq' : b = ⟨k, ⟨tz, hnez⟩⟩ := Sum.inr.inj heq_b
              subst heq'; exact handle_par hw_cl
    -- Now bound `Bsep.card` via fiberwise sum over `J₁ ∪ J₂`!
    refine hdeg_le.trans (le_trans ?_ hcost)
    have hBsep_le : Bsep.card ≤ Bvars.card + Baux.card := by
      have := Finset.card_union_le (Bvars.image Sum.inl) Baux
      rwa [Finset.card_image_of_injective _ Sum.inl_injective] at this
    have hBaux_in_J : ∀ z ∈ Baux, ∃ b : AuxVar L, z = Sum.inr b ∧ b.1 ∈ J₁ ∪ J₂ := by
      intro z hz
      simp only [Baux, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      cases z with
      | inl _ => simp at hz
      | inr b =>
        simp only [decide_eq_true_eq] at hz
        refine ⟨b, rfl, ?_⟩
        rcases hz.2 with hol | hor | ⟨hsh, _⟩
        · rcases (mem_subtreeOpenAux_iff I hI π policy s l st₀ _).mp hol with ⟨b', heq, hs⟩
          cases heq; exact Finset.mem_union_left _ ((hopen_l b.1).mpr (by rw [hs]; rfl))
        · rcases (mem_subtreeOpenAux_iff I hI π policy s r res₁.2.2 _).mp hor with ⟨b', heq, hs⟩
          cases heq; exact Finset.mem_union_right _ ((hopen_r b.1).mpr (by rw [hs]; rfl))
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp hsh).1
    let fib (k : K) : Finset (V ⊕ AuxVar L) :=
      Baux.filter (fun z => (match z with | Sum.inl _ => false | Sum.inr b => decide (b.1 = k)) = true)
    have hfib_nonsh : ∀ k ∈ J₁ ∪ J₂, k ∉ shared → (fib k).card ≤ 1 := by
      intro k hk hns
      have hsub : ∀ z₁ ∈ fib k, ∀ z₂ ∈ fib k, z₁ = z₂ := by
        intro z₁ hz₁ z₂ hz₂
        simp only [fib, Baux, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
        cases z₁ with
        | inl _ => simp at hz₁
        | inr b₁ =>
          cases z₂ with
          | inl _ => simp at hz₂
          | inr b₂ =>
            rcases b₁ with ⟨k₁, ⟨t₁, hn₁⟩⟩; rcases b₂ with ⟨k₂, ⟨t₂, hn₂⟩⟩
            simp only [decide_eq_true_eq] at hz₁ hz₂
            have hk1 : k₁ = k := hz₁.2; have hk2 : k₂ = k := hz₂.2
            subst k₁; subst k₂
            have heq_t : t₁.val = t₂.val := by
              rcases hz₁.1.2 with h1l | h1r | ⟨hsh, _⟩
              · rcases (mem_subtreeOpenAux_iff I hI π policy s l st₀ _).mp h1l with ⟨_, h1e, h1s⟩
                cases h1e
                rcases hz₂.1.2 with h2l | h2r | ⟨hsh, _⟩
                · rcases (mem_subtreeOpenAux_iff I hI π policy s l st₀ _).mp h2l with ⟨_, h2e, h2s⟩
                  cases h2e; exact Option.some.inj (h1s.symm.trans h2s)
                · rcases (mem_subtreeOpenAux_iff I hI π policy s r res₁.2.2 _).mp h2r with ⟨_, h2e, h2s⟩
                  cases h2e; exfalso; exact hns (Finset.mem_inter.mpr
                    ⟨(hopen_l k).mpr (by rw [h1s]; rfl), (hopen_r k).mpr (by rw [h2s]; rfl)⟩)
                · exact absurd hsh hns
              · rcases (mem_subtreeOpenAux_iff I hI π policy s r res₁.2.2 _).mp h1r with ⟨_, h1e, h1s⟩
                cases h1e
                rcases hz₂.1.2 with h2l | h2r | ⟨hsh, _⟩
                · rcases (mem_subtreeOpenAux_iff I hI π policy s l st₀ _).mp h2l with ⟨_, h2e, h2s⟩
                  cases h2e; exfalso; exact hns (Finset.mem_inter.mpr
                    ⟨(hopen_l k).mpr (by rw [h2s]; rfl), (hopen_r k).mpr (by rw [h1s]; rfl)⟩)
                · rcases (mem_subtreeOpenAux_iff I hI π policy s r res₁.2.2 _).mp h2r with ⟨_, h2e, h2s⟩
                  cases h2e; exact Option.some.inj (h1s.symm.trans h2s)
                · exact absurd hsh hns
              · exact absurd hsh hns
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext heq_t))))
      exact Finset.card_le_one.mpr hsub
    have hfib_done : ∀ k ∈ shared, (k ∈ ks_pre ∨ (k = ah ∧ t = n₁)) →
        (cH = some k → (fib k).card = 0) ∧ (cH ≠ some k → (fib k).card ≤ 1) := by
      intro k hk_sh hdone
      obtain ⟨a₁, ha1_s⟩ := Option.isSome_iff_exists.mp ((hopen_l k).mp (Finset.mem_inter.mp hk_sh).1)
      obtain ⟨a₂, ha2_s⟩ := Option.isSome_iff_exists.mp ((hopen_r k).mp (Finset.mem_inter.mp hk_sh).2)
      have hboth_cur : (k, a₁) ∈ em_cur ∧ (k, a₂) ∈ em_cur := by
        rcases hdone with hk_pre | ⟨hk_eq, ht1⟩
        · have hpre_in : (k, a₁) ∈ ks_pre.flatMap keyEmit ∧ (k, a₂) ∈ ks_pre.flatMap keyEmit := by
            constructor <;> refine List.mem_flatMap.mpr ⟨k, hk_pre, ?_⟩ <;> simp [keyEmit, ha1_s, ha2_s]
          dsimp only [em_cur]; split_ifs <;> exact ⟨List.mem_append_left _ hpre_in.1, List.mem_append_left _ hpre_in.2⟩
        · subst hk_eq
          have h1e : a₁ = n₁ := Option.some.inj (ha1_s.symm.trans hh1)
          have h2e : a₂ = n₂ := Option.some.inj (ha2_s.symm.trans hh2)
          have hne12 : t ≠ n₂ := ht1.symm ▸ hdisj₁₂ k n₁ n₂ hh1 hh2
          subst h1e h2e; dsimp only [em_cur]; simp [hne12]
      have honly_nid : ∀ z ∈ fib k, ∃ b : AuxVar L, z = Sum.inr b ∧ b.1 = k ∧ cH ≠ some k ∧ b.2.1.val = res₂.2.2.nextId k := by
        intro z hz
        simp only [fib, Baux, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        cases z with
        | inl _ => simp at hz
        | inr b =>
          rcases b with ⟨bk, ⟨bt, hbn⟩⟩
          simp only [decide_eq_true_eq] at hz
          have hbk : bk = k := hz.2; subst hbk
          rcases hz.1.2 with hol | hor | ⟨_, hcl, _, hnid⟩
          · rcases (mem_subtreeOpenAux_iff I hI π policy s l st₀ _).mp hol with ⟨_, heq, hsum⟩
            cases heq; have hval : bt.val = a₁ := Option.some.inj (hsum.symm.trans ha1_s)
            exact absurd (hval ▸ hboth_cur.1) hz.1.1
          · rcases (mem_subtreeOpenAux_iff I hI π policy s r res₁.2.2 _).mp hor with ⟨_, heq, hsum⟩
            cases heq; have hval : bt.val = a₂ := Option.some.inj (hsum.symm.trans ha2_s)
            exact absurd (hval ▸ hboth_cur.2) hz.1.1
          · exact ⟨⟨bk, ⟨bt, hbn⟩⟩, rfl, rfl, hcl, hnid⟩
      refine ⟨fun hcl => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
        absurd hcl (honly_nid z hz).choose_spec.2.2.1), fun _ => Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ => ?_⟩
      rcases honly_nid z₁ hz₁ with ⟨⟨k₁, ⟨t₁, hn₁⟩⟩, rfl, hk1, _, hv1⟩
      rcases honly_nid z₂ hz₂ with ⟨⟨k₂, ⟨t₂, hn₂⟩⟩, rfl, hk2, _, hv2⟩
      dsimp only at hk1 hk2 hv1 hv2; subst hk1 hk2
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext (hv1.trans hv2.symm)))))
    have hfib_sh_le2 : ∀ k ∈ shared, (fib k).card ≤ 2 := by
      intro k hk_sh
      by_cases hdone : k ∈ ks_pre ∨ (k = ah ∧ t = n₁)
      · by_cases hcl : cH = some k
        · rw [(hfib_done k hk_sh hdone).1 hcl]; omega
        · exact ((hfib_done k hk_sh hdone).2 hcl).trans (by omega)
      · obtain ⟨a₁, ha1_s⟩ := Option.isSome_iff_exists.mp ((hopen_l k).mp (Finset.mem_inter.mp hk_sh).1)
        obtain ⟨a₂, ha2_s⟩ := Option.isSome_iff_exists.mp ((hopen_r k).mp (Finset.mem_inter.mp hk_sh).2)
        have hnot_pre : k ∉ ks_pre := fun hp => hdone (Or.inl hp)
        have hcard_vals : ((fib k).image (fun z => match z with | Sum.inl _ => 0 | Sum.inr b => b.2.1.val)).card ≤ 2 := by
          by_cases hkh : k = ah
          · subst hkh
            have ht2 : t = n₂ := ht_eq.resolve_right (fun h1 => hdone (Or.inr ⟨rfl, h1⟩))
            have h2_cur : (k, n₂) ∈ em_cur := by dsimp only [em_cur]; simp [ht2]
            refine card_filter_le_two_of_subset_pair (x := n₁) (y := res₂.2.2.nextId k) fun u hu => ?_
            rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
            simp only [fib, Baux, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            cases z with
            | inl _ => simp at hz
            | inr b =>
              rcases b with ⟨bk, ⟨bt, hbn⟩⟩
              simp only [decide_eq_true_eq] at hz
              have hbk : bk = k := hz.2; subst hbk
              rcases hz.1.2 with hol | hor | ⟨_, _, _, hnid⟩
              · rcases (mem_subtreeOpenAux_iff I hI π policy s l st₀ _).mp hol with ⟨_, heq, hs⟩
                cases heq; exact Or.inl (Option.some.inj (hs.symm.trans hh1))
              · rcases (mem_subtreeOpenAux_iff I hI π policy s r res₁.2.2 _).mp hor with ⟨_, heq, hs⟩
                cases heq; have hv : bt.val = n₂ := Option.some.inj (hs.symm.trans hh2)
                exact absurd (hv ▸ h2_cur) hz.1.1
              · exact Or.inr hnid
          · refine card_filter_le_two_of_subset_pair (x := a₁) (y := a₂) fun u hu => ?_
            rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
            simp only [fib, Baux, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            cases z with
            | inl _ => simp at hz
            | inr b =>
              rcases b with ⟨bk, ⟨bt, hbn⟩⟩
              simp only [decide_eq_true_eq] at hz
              have hbk : bk = k := hz.2; subst hbk
              rcases hz.1.2 with hol | hor | ⟨_, _, hkh', _⟩
              · rcases (mem_subtreeOpenAux_iff I hI π policy s l st₀ _).mp hol with ⟨_, heq, hs⟩
                cases heq; exact Or.inl (Option.some.inj (hs.symm.trans ha1_s))
              · rcases (mem_subtreeOpenAux_iff I hI π policy s r res₁.2.2 _).mp hor with ⟨_, heq, hs⟩
                cases heq; exact Or.inr (Option.some.inj (hs.symm.trans ha2_s))
              · exact absurd hkh' (not_or.mpr ⟨hnot_pre, hkh⟩)
        have hinj : Set.InjOn (fun z : V ⊕ AuxVar L => match z with | Sum.inl _ => 0 | Sum.inr b => b.2.1.val) (fib k) := by
          intro z₁ hz₁ z₂ hz₂ heq
          simp only [Finset.mem_coe, fib, Finset.mem_filter] at hz₁ hz₂
          cases z₁ with
          | inl _ => simp at hz₁
          | inr b₁ =>
            cases z₂ with
            | inl _ => simp at hz₂
            | inr b₂ =>
              rcases b₁ with ⟨k₁, ⟨t₁, hn₁⟩⟩; rcases b₂ with ⟨k₂, ⟨t₂, hn₂⟩⟩
              simp only [decide_eq_true_eq] at hz₁ hz₂
              have hk1 : k₁ = k := hz₁.2; have hk2 : k₂ = k := hz₂.2
              subst k₁; subst k₂
              exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext heq))))
        rwa [Finset.card_image_of_injOn hinj] at hcard_vals
    dsimp only [localMergeCost]
    have hsh_ne' : hubPart l.boundary ∩ hubPart r.boundary ≠ ∅ := hsh_ne
    simp only [hsh_ne', ↓reduceIte]
    have hsh_sub : shared ⊆ J₁ ∪ J₂ := Finset.inter_subset_left.trans Finset.subset_union_left
    have hB12_card : (l.boundary ∪ r.boundary).card = (Q₁ ∪ Q₂).card + (J₁ ∪ J₂).card := by
      rw [card_eq_card_varPart_add_hubPart, varPart_union, hubPart_union]
    cases hcH_eq : cH with
    | none =>
      have hic : isClosed = false := by simp [isClosed, hcH_eq]
      have hbv_eq : Bvars = Q₁ ∪ Q₂ := by simp [Bvars, hic]
      obtain ⟨k₀, hk0_sh, hk0_done⟩ : ∃ k₀ ∈ shared, k₀ ∈ ks_pre ∨ (k₀ = ah ∧ t = n₁) := by
        rcases hcase2 with ht1 | ⟨k₀, hk0_pre, hk0_sh⟩
        · exact ⟨ah, hh_sh, Or.inr ⟨rfl, ht1⟩⟩
        · exact ⟨k₀, hk0_sh, Or.inl hk0_pre⟩
      have hsum_le : Baux.card ≤ ∑ k ∈ J₁ ∪ J₂, if k ∈ shared.erase k₀ then 2 else 1 := by
        refine card_aux_le_sum_fiber Baux (J₁ ∪ J₂) _ hBaux_in_J fun k hk => ?_
        split_ifs with hker
        · exact hfib_sh_le2 k (Finset.mem_of_mem_erase hker)
        · by_cases hks : k ∈ shared
          · have hkeq : k = k₀ := by
              by_contra hne; exact hker (Finset.mem_erase.mpr ⟨hne, hks⟩)
            subst hkeq; exact (hfib_done k hk0_sh hk0_done).2 (by simp [hcH_eq])
          · exact hfib_nonsh k hk hks
      have hsum_eval : (∑ k ∈ J₁ ∪ J₂, if k ∈ shared.erase k₀ then (2 : ℕ) else 1) =
          (J₁ ∪ J₂).card + (shared.erase k₀).card := by
        have hsub' : shared.erase k₀ ⊆ J₁ ∪ J₂ := (Finset.erase_subset _ _).trans hsh_sub
        have hsp : ∀ x, (if x ∈ shared.erase k₀ then (2 : ℕ) else 1) =
            1 + (if x ∈ shared.erase k₀ then 1 else 0) := fun x => by split_ifs <;> rfl
        simp only [hsp, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.sum_boole, Nat.cast_id]
        congr 1; rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub']
      have hsh_er : (shared.erase k₀).card = shared.card - 1 := Finset.card_erase_of_mem hk0_sh
      have hsh_pos : 1 ≤ shared.card := Finset.card_pos.mpr ⟨k₀, hk0_sh⟩
      rw [hbv_eq] at hBsep_le
      exact le_trans (by omega : Bsep.card ≤ (l.boundary ∪ r.boundary).card + shared.card - 1) (le_max_right _ _)
    | some hc =>
      by_cases hhc_sh : hc ∈ shared
      · have hic : isClosed = true := decide_eq_true ⟨hc, hcH_eq, hhc_sh⟩
        have hbv_eq : Bvars = Q₁ ∪ Q₂ ∪ M_bar := by simp [Bvars, hic]
        have hhc_done : hc ∈ ks_pre ∨ (hc = ah ∧ t = n₁) := by
          rcases hcH_first hc hcH_eq with hEq | hpre
          · subst hEq
            rcases hcase2 with ht1 | ⟨k₀, hk0_pre, _⟩
            · exact Or.inr ⟨rfl, ht1⟩
            · exfalso
              have hok : orderedKeys cH = hc :: (Finset.univ : Finset K).toList.erase hc := by
                simp [orderedKeys, hcH_eq]
              rw [hks_eq] at hok
              cases ks_pre with
              | nil => cases hk0_pre
              | cons k₁ ks₁ =>
                rw [List.cons_append] at hok
                have : k₁ = hc := (List.cons.inj hok).1
                exact hpre_ne_h (this ▸ List.mem_cons_self)
          · exact Or.inl hpre
        have hsum_le : Baux.card ≤ ∑ k ∈ J₁ ∪ J₂,
            if k = hc then 0 else if k ∈ shared.erase hc then 2 else 1 := by
          refine card_aux_le_sum_fiber Baux (J₁ ∪ J₂) _ hBaux_in_J fun k hk => ?_
          split_ifs with hkhc hker
          · subst hkhc; rw [(hfib_done k hhc_sh hhc_done).1 hcH_eq]
          · exact hfib_sh_le2 k (Finset.mem_of_mem_erase hker)
          · exact hfib_nonsh k hk (fun hks => hker (Finset.mem_erase.mpr ⟨hkhc, hks⟩))
        have hsum_eval : (∑ k ∈ J₁ ∪ J₂,
            if k = hc then (0 : ℕ) else if k ∈ shared.erase hc then 2 else 1) =
            ((J₁ ∪ J₂).erase hc).card + (shared.erase hc).card := by
          have hhc_U : hc ∈ J₁ ∪ J₂ := hsh_sub hhc_sh
          rw [← Finset.add_sum_erase _ _ hhc_U]
          simp only [↓reduceIte, zero_add]
          have hsub' : shared.erase hc ⊆ (J₁ ∪ J₂).erase hc := Finset.erase_subset_erase hc hsh_sub
          have hEq : ∑ x ∈ (J₁ ∪ J₂).erase hc, (if x = hc then (0 : ℕ) else if x ∈ shared.erase hc then 2 else 1) =
              ∑ x ∈ (J₁ ∪ J₂).erase hc, (1 + if x ∈ shared.erase hc then 1 else 0) :=
            Finset.sum_congr rfl fun x hx => by
              have hne : x ≠ hc := (Finset.mem_erase.mp hx).1
              simp only [hne, ↓reduceIte]; split_ifs <;> rfl
          rw [hEq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.sum_boole, Nat.cast_id]
          congr 1; rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub']
        rw [hbv_eq] at hBsep_le
        simp only [show hc ∈ hubPart l.boundary ∩ hubPart r.boundary from hhc_sh, ↓reduceIte]
        exact le_trans (by omega : Bsep.card ≤
          (Q₁ ∪ Q₂ ∪ M_bar).card + ((J₁ ∪ J₂).erase hc).card + (shared.erase hc).card) (le_max_right _ _)
      · have hic : isClosed = false := by
          simp only [isClosed, decide_eq_false_iff_not, not_exists, not_and]
          intro hc' hEq; rw [hcH_eq] at hEq; cases hEq; exact hhc_sh
        have hbv_eq : Bvars = Q₁ ∪ Q₂ := by simp [Bvars, hic]
        obtain ⟨k₀, hk0_sh, hk0_done⟩ : ∃ k₀ ∈ shared, k₀ ∈ ks_pre ∨ (k₀ = ah ∧ t = n₁) := by
          rcases hcase2 with ht1 | ⟨k₀, hk0_pre, hk0_sh⟩
          · exact ⟨ah, hh_sh, Or.inr ⟨rfl, ht1⟩⟩
          · exact ⟨k₀, hk0_sh, Or.inl hk0_pre⟩
        have hk0_ne_hc : cH ≠ some k₀ := by rw [hcH_eq]; intro hEq; cases hEq; exact hhc_sh hk0_sh
        have hsum_le : Baux.card ≤ ∑ k ∈ J₁ ∪ J₂, if k ∈ shared.erase k₀ then 2 else 1 := by
          refine card_aux_le_sum_fiber Baux (J₁ ∪ J₂) _ hBaux_in_J fun k hk => ?_
          split_ifs with hker
          · exact hfib_sh_le2 k (Finset.mem_of_mem_erase hker)
          · by_cases hks : k ∈ shared
            · have hkeq : k = k₀ := by
                by_contra hne; exact hker (Finset.mem_erase.mpr ⟨hne, hks⟩)
              subst hkeq; exact (hfib_done k hk0_sh hk0_done).2 hk0_ne_hc
            · exact hfib_nonsh k hk hks
        have hsum_eval : (∑ k ∈ J₁ ∪ J₂, if k ∈ shared.erase k₀ then (2 : ℕ) else 1) =
            (J₁ ∪ J₂).card + (shared.erase k₀).card := by
          have hsub' : shared.erase k₀ ⊆ J₁ ∪ J₂ := (Finset.erase_subset _ _).trans hsh_sub
          have hsp : ∀ x, (if x ∈ shared.erase k₀ then (2 : ℕ) else 1) =
              1 + (if x ∈ shared.erase k₀ then 1 else 0) := fun x => by split_ifs <;> rfl
          simp only [hsp, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.sum_boole, Nat.cast_id]
          congr 1; rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub']
        have hsh_er : (shared.erase k₀).card = shared.card - 1 := Finset.card_erase_of_mem hk0_sh
        have hsh_pos : 1 ≤ shared.card := Finset.card_pos.mpr ⟨k₀, hk0_sh⟩
        rw [hbv_eq] at hBsep_le
        simp only [show hc ∉ hubPart l.boundary ∩ hubPart r.boundary from hhc_sh, ↓reduceIte]
        exact le_trans (by omega : Bsep.card ≤ (l.boundary ∪ r.boundary).card + shared.card - 1) (le_max_right _ _)

end

end LiftedTreewidth
