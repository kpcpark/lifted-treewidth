module

public import LiftedTreewidth.EGLWidth
/-!
# Module 3A-5: Universal Degree Reduction (`buildEGL_elimWidth_le`) & Main Theorem 2a

Completes the separator-based Universal Degree Reduction Theorem by lifting `mergeTwoRaw_elimDegree_le`
over arbitrary `MergeTree`s (`evalMergeTree_elimDegree_le`), bounding all post-merge emissions
(`hub_emNode_elimDegree_le`, `var_emNode_elimDegree_le`, `var_vertex_elimDegree_le`), assembling
`buildEGL_elimWidth_le`, and proving **Main Theorem 2a** (`mainTheorem2a_alg1`, `mainTheorem2a_treewidth`).
-/

namespace LiftedTreewidth

@[expose] public section

open SimpleGraph

/-! ### 1. Emission-Step Monotonicity & Parent-Interval Child Localization -/

/-- If a node `(h, t)` is unemitted at macro-step `s₁` and emitted at step `e` by `s₂ ≥ s₁`, then `s₁ ≤ e`. -/
theorem emittedAt_ge_of_none {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) (hs₂ : s₂ ≤ Fintype.card (V ⊕ K))
    (h : K) (t e : ℕ)
    (hnone : (runRawEGLState I π policy s₁).2.emittedAt h t = none)
    (hem : (runRawEGLState I π policy s₂).2.emittedAt h t = some e) :
    s₁ ≤ e := by
  induction s₂ with
  | zero =>
    have h0 : s₁ = 0 := by omega
    subst h0; rw [hnone] at hem; cases hem
  | succ k ih =>
    by_cases heq : s₁ = k + 1
    · subst heq; rw [hnone] at hem; cases hem
    · have hk : k < Fintype.card (V ⊕ K) := by omega
      have hnext : (runRawEGLState I π policy (k + 1)).2 =
          (rawMacroStep I π policy ⟨k, hk⟩ (runRawEGLState I π policy k).1
            (runRawEGLState I π policy k).2).st' := by
        dsimp only [runRawEGLState]; simp only [hk, ↓reduceDIte]
      rw [hnext] at hem
      rcases rawMacroStep_emitted_eq_or_old I π policy ⟨k, hk⟩ _ _ h t e hem with hold | rfl
      · exact ih (by omega) (by omega) hold
      · omega

/-- Every emitted child in `stF` whose parent was allocated during `rawMergeRes` at step `s`
was itself emitted inside `rawMergeRes`. -/
theorem mres_child_of_new {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (k : K) (p c : ℕ)
    (hp_ge : (runRawEGLState I π policy s.val).2.nextId k ≤ p)
    (hp_lt : p < (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
      (runRawEGLState I π policy s.val).2).2.2.nextId k)
    (hc_lt : c < (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.nextId k)
    (hc_em : ((runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.emittedAt k c).isSome)
    (hc_par : (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.parentOf k c = p) :
    (k, c) ∈ (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
      (runRawEGLState I π policy s.val).2).2.1 := by
  let prev := runRawEGLState I π policy s.val
  let mres := rawMergeRes I π policy s prev.1 prev.2
  let out := rawMacroStep I π policy s prev.1 prev.2
  let stF := (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
  have hmono0F := runRawEGLState_mono I hI π policy (Nat.le_of_lt s.isLt) le_rfl
  have hmono1F := runRawEGLState_mono I hI π policy s.isLt le_rfl
  have hhms := rawMacroStep_mergeSummary I π policy s hinv
  have hnext : (runRawEGLState I π policy (s.val + 1)).2 = out.st' := by
    dsimp only [runRawEGLState, out, prev]; simp only [s.isLt, ↓reduceDIte, Fin.eta]
  have hp_lt' : p < mres.2.2.nextId k := hp_lt
  have hpost : PostStepProp I π policy s := by
    cases hv : π s with
    | inl x => exact rawMacroStep_post_inl I π policy s hinv x hv
    | inr hc => exact rawMacroStep_post_inr I hI π policy s hinv hc hv
  obtain ⟨e, he_F⟩ := Option.isSome_iff_exists.mp hc_em
  have hep := hinvF.emitted_prop k c e hc_lt he_F
  have hc_lt_p : c < p := hc_par ▸ hep.2.1
  have hmres_le_out : mres.2.2.nextId k ≤ out.st'.nextId k := by
    cases hv : π s with
    | inl x =>
      have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
      have hvspec := foldl_varNodeStep_spec I π s x mres.1.sums (Finset.univ : Finset K).toList
        (Finset.nodup_toList _) mres.1.sums [] mres.2.2
      have hvh := hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))
      dsimp only [out]; rw [hout]; dsimp only [varNodeStep]
      by_cases hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i
      · rw [(hvh.1 hact).2.1]; exact Nat.le_succ _
      · rw [(hvh.2 hact).2.1]
    | inr hc =>
      have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
      dsimp only [out]; rw [hout]; dsimp only
      change mres.2.2.nextId k ≤ _
      cases hm0 : mres.1.sums hc with
      | none =>
        dsimp only
        split_ifs
        · exact le_rfl
        · by_cases hkh : k = hc
          · subst hkh; dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]; omega
          · dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hkh]
      | some na =>
        dsimp only
        by_cases hkh : k = hc
        · subst hkh; dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
        · dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hkh]
  have hp_lt_out : p < out.st'.nextId k := lt_of_lt_of_le hp_lt hmres_le_out
  have he_eq_s : e = s.val := by
    have hcrF : stF.createdAt k p = out.st'.createdAt k p := by
      have := hmono1F.createdAt_eq k p (by rw [hnext]; exact hp_lt_out)
      rwa [hnext] at this
    have hcr_out : out.st'.createdAt k p = s.val := hpost.created_new k p hp_ge hp_lt_out
    have := hep.2.2.2.1; rw [hc_par, hcrF, hcr_out] at this; exact this.symm
  subst he_eq_s
  have hprev_none : c < prev.2.nextId k → prev.2.emittedAt k c = none := by
    intro hc_prev
    cases h0 : prev.2.emittedAt k c with
    | none => rfl
    | some e₀ =>
      have heF' := (hmono0F.emitted_eq k c hc_prev (by rw [h0]; rfl)).2
      have hlt0 := (hinv.emitted_prop k c e₀ hc_prev h0).1
      rw [he_F, h0] at heF'; have := Option.some.inj heF'; omega
  have hout_em : out.st'.emittedAt k c = some s.val := by
    cases h1 : out.st'.emittedAt k c with
    | none =>
      exfalso
      have := emittedAt_ge_of_none I π policy s.isLt le_rfl k c s.val (by rw [hnext]; exact h1) he_F
      omega
    | some e₁ =>
      have h1F := (hmono1F.emitted_eq k c (by rw [hnext]; exact lt_trans hc_lt_p hp_lt_out)
        (by rw [hnext, h1]; rfl)).2
      rw [he_F, hnext, h1] at h1F; exact congrArg some (Option.some.inj h1F).symm
  have hout_par : out.st'.parentOf k c = p := by
    have h1F := (hmono1F.emitted_eq k c (by rw [hnext]; exact lt_trans hc_lt_p hp_lt_out)
      (by rw [hnext, hout_em]; rfl)).1
    rw [hc_par, hnext] at h1F; exact h1F.symm
  have hmres_em : mres.2.2.emittedAt k c = some s.val := by
    cases hv : π s with
    | inl x =>
      have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
      have hvspec := foldl_varNodeStep_spec I π s x mres.1.sums (Finset.univ : Finset K).toList
        (Finset.nodup_toList _) mres.1.sums [] mres.2.2
      have hvh := hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))
      dsimp only [out] at hout_em hout_par; rw [hout] at hout_em hout_par
      dsimp only [varNodeStep] at hout_em hout_par
      by_cases hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i
      · have hpart := (hvh.1 hact).2.2.2.2.2
        cases hm0 : mres.1.sums k with
        | none => rw [hm0] at hpart; rw [hpart.2] at hout_em; exact hout_em
        | some na =>
          rw [hm0] at hpart
          by_cases hcn : c = na
          · subst hcn; rw [hpart.1] at hout_par; omega
          · rw [hpart.2.2.2 c hcn] at hout_em; exact hout_em
      · rw [(hvh.2 hact).2.2.2.2.2] at hout_em; exact hout_em
    | inr hc =>
      have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
      dsimp only [out] at hout_em hout_par; rw [hout] at hout_em hout_par; dsimp only at hout_em hout_par
      cases hm0 : mres.1.sums hc with
      | none =>
        have hm0' : (rawMergeRes I π policy s prev.1 prev.2).1.sums hc = none := hm0
        rw [hm0'] at hout_em hout_par
        by_cases h2 : 2 ≤ (prev.1.filter (fun p => π s ∈ p.boundary)).length
        · simp only [h2, ↓reduceIte] at hout_em; exact hout_em
        · simp only [h2, ↓reduceIte] at hout_em hout_par
          by_cases hkh : k = hc
          · subst hkh
            by_cases hcf : c = mres.2.2.nextId k
            · subst hcf; dsimp only [mres] at hout_par hp_lt'
              simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere] at hout_par; omega
            · dsimp only [mres] at hcf hout_em ⊢
              simp only [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere,
                true_and, hcf, ↓reduceIte] at hout_em; exact hout_em
          · simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hkh] at hout_em; exact hout_em
      | some na =>
        have hm0' : (rawMergeRes I π policy s prev.1 prev.2).1.sums hc = some na := hm0
        rw [hm0'] at hout_em hout_par
        by_cases hkh : k = hc
        · subst hkh
          by_cases hcn : c = na
          · subst hcn
            have hne_rt : c ≠ mres.2.2.nextId k := Nat.ne_of_lt (hhms.out_sum_prop k c hm0).1
            dsimp only [mres] at hne_rt hout_par hp_lt'
            simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hne_rt] at hout_par; omega
          · simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hcn] at hout_em; exact hout_em
        · simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hkh] at hout_em; exact hout_em
  exact (hhms.newly_emitted k c (lt_trans hc_lt_p hp_lt)).mp ⟨hmres_em, hprev_none⟩

/-! ### 2. Structural Tree Induction: `evalMergeTree_elimDegree_le` -/

/-- Structural induction lifting `mergeTwoRaw_elimDegree_le` over an arbitrary `MergeTree`:
every aux variable emitted inside `evalMergeTree s.val cH sub st₀` has elimination degree `≤ B`
whenever `MergeTreeCostLe (varPart (rawUnelimNbrs I π s)) cH B sub`. -/
theorem evalMergeTree_elimDegree_le {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {hI : I.Valid} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {s : Fin (Fintype.card (V ⊕ K))}
    (sub : MergeTree (RawPiece V K)) :
    ∀ {cH : Option K} {st₀ : RawEGLState I} {B : ℕ}
      {preMid suf : List (V ⊕ (K × ℕ))},
      (∀ p ∈ sub.leaves, p ∈ (runRawEGLState I π policy s.val).1) →
      sub.leaves.Pairwise (fun p₁ p₂ => Disjoint p₁.verts p₂.verts) →
      sub.leaves.Pairwise (fun p₁ p₂ =>
        ∀ h n₁ n₂, p₁.sums h = some n₁ → p₂.sums h = some n₂ → n₁ ≠ n₂) →
      (∀ h, (runRawEGLState I π policy s.val).2.nextId h ≤ st₀.nextId h) →
      (∀ h t, t < (runRawEGLState I π policy s.val).2.nextId h →
        ((runRawEGLState I π policy s.val).2.emittedAt h t).isSome → (st₀.emittedAt h t).isSome) →
      (∀ p ∈ sub.leaves, ∀ h n, p.sums h = some n → n < st₀.nextId h ∧ st₀.emittedAt h n = none) →
      (∀ h t, st₀.nextId h ≤ t → st₀.emittedAt h t = none) →
      (∀ hc, cH = some hc → π s = Sum.inr hc ∧ ∀ p ∈ sub.leaves, (p.sums hc).isSome) →
      (∀ k, (evalMergeTree s.val cH sub st₀).2.2.nextId k ≤
        (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
          (runRawEGLState I π policy s.val).2).2.2.nextId k) →
      (∀ k, (evalMergeTree s.val cH sub st₀).2.2.nextId k ≤
        (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.nextId k) →
      (∀ k x, x < (evalMergeTree s.val cH sub st₀).2.2.nextId k →
        ((evalMergeTree s.val cH sub st₀).2.2.emittedAt k x).isSome →
        (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.parentOf k x =
          (evalMergeTree s.val cH sub st₀).2.2.parentOf k x ∧
        (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.emittedAt k x =
          (evalMergeTree s.val cH sub st₀).2.2.emittedAt k x) →
      (∀ k x, x < (evalMergeTree s.val cH sub st₀).2.2.nextId k →
        (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.createdAt k x =
          (evalMergeTree s.val cH sub st₀).2.2.createdAt k x) →
      (∀ hc, cH = some hc → sub.isNonLeaf = true →
        (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf hc =
          (evalMergeTree s.val cH sub st₀).2.2.rootOf hc) →
      (∀ k t, st₀.nextId k ≤ t → t < (evalMergeTree s.val cH sub st₀).2.2.nextId k →
        ¬ (cH = some k ∧ sub.isNonLeaf = true ∧ t = (evalMergeTree s.val cH sub st₀).2.2.rootOf k) →
        t ≠ (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf k) →
      (∀ k t, (cH ≠ some k ∨ sub.isNonLeaf = false) → (evalMergeTree s.val cH sub st₀).1.sums k = some t →
        t ≠ (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf k) →
      (∀ k p c, st₀.nextId k ≤ p → p < (evalMergeTree s.val cH sub st₀).2.2.nextId k →
        c < (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.nextId k →
        ((runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.emittedAt k c).isSome →
        (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.parentOf k c = p →
        (k, c) ∈ (evalMergeTree s.val cH sub st₀).2.1) →
      (∀ x ∈ preMid, ∃ k t, x = Sum.inr (k, t) ∧ t < st₀.nextId k ∧ (st₀.emittedAt k t).isSome) →
      rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
        rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ preMid ++
        (evalMergeTree s.val cH sub st₀).2.1.map Sum.inr ++ suf →
      MergeTreeCostLe (varPart (rawUnelimNbrs I π s)) cH B sub →
      ∀ {h : K} {t : ℕ}, (h, t) ∈ (evalMergeTree s.val cH sub st₀).2.1 →
      ∀ (a : AuxVar (finalizeLifting I hI π policy)), a.1 = h → a.2.1.val = t →
      elimDegree (liftedGraph I (finalizeLifting I hI π policy))
        (finalizeOrdering I hI π policy)
        ((finalizeOrdering I hI π policy).symm (Sum.inr a)) ≤ B := by
  induction sub with
  | leaf p =>
    intro cH st₀ B preMid suf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h t hmem
    cases hmem
  | node l r ihl ihr =>
    intro cH st₀ B preMid suf hmem_lv hdisj_v hdisj_s hprev_le hprev_em hbounds hfresh
      hcH_val hle_mres hle_F hem_F hcr_F hrt_F hnew_ne hout_ne hchild hpre_em hraw hcost
      h t hmem a ha1 ha2
    let stF := (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2
    let res₁ := evalMergeTree s.val none l st₀
    let res₂ := evalMergeTree s.val none r res₁.2.2
    let res₃ := mergeTwoRaw s.val cH res₁.1 res₂.1 res₂.2.2
    have hlv_eq : (MergeTree.node l r).leaves = l.leaves ++ r.leaves := rfl
    rw [hlv_eq, List.pairwise_append] at hdisj_v hdisj_s
    have hmem_l : ∀ p ∈ l.leaves, p ∈ (runRawEGLState I π policy s.val).1 :=
      fun p hp => hmem_lv p (List.mem_append_left _ hp)
    have hmem_r : ∀ p ∈ r.leaves, p ∈ (runRawEGLState I π policy s.val).1 :=
      fun p hp => hmem_lv p (List.mem_append_right _ hp)
    have hbounds_l : ∀ p ∈ l.leaves, ∀ k n, p.sums k = some n → n < st₀.nextId k ∧ st₀.emittedAt k n = none :=
      fun p hp => hbounds p (List.mem_append_left _ hp)
    have hs₁ := evalMergeTree_summary s.val none l st₀ hdisj_s.1 hbounds_l hfresh (fun _ hh => by cases hh)
    have hbounds_r : ∀ q ∈ r.leaves, ∀ k n, q.sums k = some n →
        n < res₁.2.2.nextId k ∧ res₁.2.2.emittedAt k n = none := by
      intro q hq k n hn
      have hb := hbounds q (List.mem_append_right _ hq) k n hn
      refine ⟨lt_of_lt_of_le hb.1 (hs₁.nextId_le k), ?_⟩
      exact (hs₁.unemitted_outside k n hb.1 hb.2 (fun p hp hpn =>
        hdisj_s.2.2 p hp q hq k n n hpn hn rfl)).1
    have hs₂ := evalMergeTree_summary s.val none r res₁.2.2 hdisj_s.2.1 hbounds_r hs₁.fresh_after
      (fun _ hh => by cases hh)
    have hdisj₁₂ : ∀ k n₁ n₂, res₁.1.sums k = some n₁ → res₂.1.sums k = some n₂ → n₁ ≠ n₂ := by
      intro k n₁ n₂ h1 h2 heq; subst heq
      have op₁ := hs₁.out_sum_prop k n₁ h1; have op₂ := hs₂.out_sum_prop k n₁ h2
      rcases op₂.2.2 with hge2 | ⟨q, hq, hq2⟩
      · exact absurd op₁.1 (not_lt_of_ge hge2)
      · rcases op₁.2.2 with hge1 | ⟨p, hp, hp1⟩
        · exact absurd (hbounds q (List.mem_append_right _ hq) k n₁ hq2).1 (not_lt_of_ge hge1)
        · exact hdisj_s.2.2 p hp q hq k n₁ n₁ hp1 hq2 rfl
    have hbounds₁₂ : ∀ p ∈ [res₁.1, res₂.1], ∀ k n, p.sums k = some n →
        n < res₂.2.2.nextId k ∧ res₂.2.2.emittedAt k n = none := by
      intro p hp k n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · have op₁ := hs₁.out_sum_prop k n hn
        refine ⟨lt_of_lt_of_le op₁.1 (hs₂.nextId_le k), ?_⟩
        refine (hs₂.unemitted_outside k n op₁.1 op₁.2.1 (fun q hq hqn => ?_)).1
        rcases op₁.2.2 with hge1 | ⟨p', hp', hp1'⟩
        · exact absurd (hbounds q (List.mem_append_right _ hq) k n hqn).1 (not_lt_of_ge hge1)
        · exact hdisj_s.2.2 p' hp' q hq k n n hp1' hqn rfl
      · have op₂ := hs₂.out_sum_prop k n hn; exact ⟨op₂.1, op₂.2.1⟩
    have hclose₁₂ : ∀ hc, cH = some hc → (res₁.1.sums hc).isSome ∧ (res₂.1.sums hc).isSome := by
      intro hc hcl
      rcases l.leaves_nonempty with ⟨p₀, hp₀⟩
      rcases r.leaves_nonempty with ⟨q₀, hq₀⟩
      exact ⟨(hs₁.sums_open hc (Or.inl (by simp))).mpr ⟨p₀, hp₀, (hcH_val hc hcl).2 p₀ (List.mem_append_left _ hp₀)⟩,
        (hs₂.sums_open hc (Or.inl (by simp))).mpr ⟨q₀, hq₀, (hcH_val hc hcl).2 q₀ (List.mem_append_right _ hq₀)⟩⟩
    have hs₃ := mergeTwoRaw_summary s.val cH res₁.1 res₂.1 res₂.2.2 hdisj₁₂ hbounds₁₂ hs₂.fresh_after hclose₁₂
    have hle_mres₂ : ∀ k, res₂.2.2.nextId k ≤
        (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
          (runRawEGLState I π policy s.val).2).2.2.nextId k :=
      fun k => (hs₃.nextId_le k).trans (hle_mres k)
    have hle_mres₁ : ∀ k, res₁.2.2.nextId k ≤
        (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
          (runRawEGLState I π policy s.val).2).2.2.nextId k :=
      fun k => (hs₂.nextId_le k).trans (hle_mres₂ k)
    have hle_F₂ : ∀ k, res₂.2.2.nextId k ≤ stF.nextId k := fun k => (hs₃.nextId_le k).trans (hle_F k)
    have hle_F₁ : ∀ k, res₁.2.2.nextId k ≤ stF.nextId k := fun k => (hs₂.nextId_le k).trans (hle_F₂ k)
    have hem_F₂ : ∀ k x, x < res₂.2.2.nextId k → (res₂.2.2.emittedAt k x).isSome →
        stF.parentOf k x = res₂.2.2.parentOf k x ∧ stF.emittedAt k x = res₂.2.2.emittedAt k x := by
      intro k x hx hcs
      have p3 := hs₃.emitted_pres k x hx hcs
      have pF := hem_F k x (lt_of_lt_of_le hx (hs₃.nextId_le k)) (p3.2 ▸ hcs)
      exact ⟨pF.1.trans p3.1, pF.2.trans p3.2⟩
    have hem_F₁ : ∀ k x, x < res₁.2.2.nextId k → (res₁.2.2.emittedAt k x).isSome →
        stF.parentOf k x = res₁.2.2.parentOf k x ∧ stF.emittedAt k x = res₁.2.2.emittedAt k x := by
      intro k x hx hcs
      have p2 := hs₂.emitted_pres k x hx hcs
      have pF := hem_F₂ k x (lt_of_lt_of_le hx (hs₂.nextId_le k)) (p2.2 ▸ hcs)
      exact ⟨pF.1.trans p2.1, pF.2.trans p2.2⟩
    have hcr_F₂ : ∀ k x, x < res₂.2.2.nextId k → stF.createdAt k x = res₂.2.2.createdAt k x :=
      fun k x hx => (hcr_F k x (lt_of_lt_of_le hx (hs₃.nextId_le k))).trans (hs₃.createdAt_old k x hx)
    have hcr_F₁ : ∀ k x, x < res₁.2.2.nextId k → stF.createdAt k x = res₁.2.2.createdAt k x :=
      fun k x hx => (hcr_F₂ k x (lt_of_lt_of_le hx (hs₂.nextId_le k))).trans (hs₂.createdAt_old k x hx)
    have hnew_ne₁ : ∀ k x, st₀.nextId k ≤ x → x < res₁.2.2.nextId k → x ≠ stF.rootOf k := by
      intro k x hge hlt
      refine hnew_ne k x hge (lt_of_lt_of_le hlt ((hs₂.nextId_le k).trans (hs₃.nextId_le k))) ?_
      rintro ⟨hcl, _, hrt⟩
      have hge3 : res₂.2.2.nextId k ≤ res₃.2.2.rootOf k := (hs₃.root_closed k hcl rfl).1
      have hlt2 : x < res₂.2.2.nextId k := lt_of_lt_of_le hlt (hs₂.nextId_le k)
      change x = res₃.2.2.rootOf k at hrt
      omega
    have hnew_ne₂ : ∀ k x, res₁.2.2.nextId k ≤ x → x < res₂.2.2.nextId k → x ≠ stF.rootOf k := by
      intro k x hge hlt
      refine hnew_ne k x ((hs₁.nextId_le k).trans hge) (lt_of_lt_of_le hlt (hs₃.nextId_le k)) ?_
      rintro ⟨hcl, _, hrt⟩
      have hge3 : res₂.2.2.nextId k ≤ res₃.2.2.rootOf k := (hs₃.root_closed k hcl rfl).1
      change x = res₃.2.2.rootOf k at hrt
      omega
    have hout_ne₁ : ∀ k x, res₁.1.sums k = some x → x ≠ stF.rootOf k := by
      intro k x hx heq
      rcases hs₃.old_leaf_consumed res₁.1 (by simp) k x hx with hem3 | hsum3
      · have hlt3 := lt_of_lt_of_le (hbounds₁₂ res₁.1 (by simp) k x hx).1 (hs₃.nextId_le k)
        have hF := (hem_F k x hlt3 (by change (res₃.2.2.emittedAt k x).isSome; rw [hem3]; rfl)).2
        have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
        have hhd := hinvF.hub_done k (π.symm (Sum.inr k)).isLt
        have hrt_none : stF.emittedAt k (stF.rootOf k) = none :=
          (hinvF.unemitted_iff k (stF.rootOf k) hhd.2.1).mpr (Or.inl ⟨(π.symm (Sum.inr k)).isLt, rfl⟩)
        change stF.emittedAt k x = res₃.2.2.emittedAt k x at hF
        rw [← heq] at hrt_none; rw [hrt_none, hem3] at hF; cases hF
      · have hne_cH : cH ≠ some k := by
          intro hcl; rw [hs₃.sums_closed k hcl rfl] at hsum3; cases hsum3
        exact hout_ne k x (Or.inl hne_cH) hsum3 heq
    have hout_ne₂ : ∀ k x, res₂.1.sums k = some x → x ≠ stF.rootOf k := by
      intro k x hx heq
      rcases hs₃.old_leaf_consumed res₂.1 (by simp) k x hx with hem3 | hsum3
      · have hlt3 := lt_of_lt_of_le (hbounds₁₂ res₂.1 (by simp) k x hx).1 (hs₃.nextId_le k)
        have hF := (hem_F k x hlt3 (by change (res₃.2.2.emittedAt k x).isSome; rw [hem3]; rfl)).2
        have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
        have hhd := hinvF.hub_done k (π.symm (Sum.inr k)).isLt
        have hrt_none : stF.emittedAt k (stF.rootOf k) = none :=
          (hinvF.unemitted_iff k (stF.rootOf k) hhd.2.1).mpr (Or.inl ⟨(π.symm (Sum.inr k)).isLt, rfl⟩)
        change stF.emittedAt k x = res₃.2.2.emittedAt k x at hF
        rw [← heq] at hrt_none; rw [hrt_none, hem3] at hF; cases hF
      · have hne_cH : cH ≠ some k := by
          intro hcl; rw [hs₃.sums_closed k hcl rfl] at hsum3; cases hsum3
        exact hout_ne k x (Or.inl hne_cH) hsum3 heq
    have hpar_r1 : ∀ k c, (k, c) ∈ res₁.2.1 →
        st₀.nextId k ≤ stF.parentOf k c ∧ stF.parentOf k c < res₁.2.2.nextId k := by
      intro k c hkc
      have hp := hs₁.em_parent k c hkc
      have hlt := lt_trans hp.1 hp.2.1
      have hF := (hem_F₁ k c hlt (by rw [((hs₁.newly_emitted k c hlt).mpr hkc).1]; rfl)).1
      rw [hF]
      exact evalMergeTree_em_parent_ge s.val none l st₀ hdisj_s.1 hbounds_l hfresh (fun _ hh => by cases hh) k c hkc
    have hpar_r2 : ∀ k c, (k, c) ∈ res₂.2.1 →
        res₁.2.2.nextId k ≤ stF.parentOf k c ∧ stF.parentOf k c < res₂.2.2.nextId k := by
      intro k c hkc
      have hp := hs₂.em_parent k c hkc
      have hlt := lt_trans hp.1 hp.2.1
      have hF := (hem_F₂ k c hlt (by rw [((hs₂.newly_emitted k c hlt).mpr hkc).1]; rfl)).1
      rw [hF]
      exact evalMergeTree_em_parent_ge s.val none r res₁.2.2 hdisj_s.2.1 hbounds_r hs₁.fresh_after
        (fun _ hh => by cases hh) k c hkc
    have hpar_r3 : ∀ k c, (k, c) ∈ res₃.2.1 → res₂.2.2.nextId k ≤ stF.parentOf k c := by
      intro k c hkc
      have hp := hs₃.em_parent k c hkc
      have hlt := lt_trans hp.1 hp.2.1
      have hF := (hem_F k c hlt (by change (res₃.2.2.emittedAt k c).isSome; rw [((hs₃.newly_emitted k c hlt).mpr hkc).1]; rfl)).1
      change stF.parentOf k c = res₃.2.2.parentOf k c at hF
      rw [hF]
      exact (mergeTwoRaw_em_parent_ge s.val cH res₁.1 res₂.1 res₂.2.2 hdisj₁₂ hbounds₁₂ k c hkc).1
    have hchild₁ : ∀ k p c, st₀.nextId k ≤ p → p < res₁.2.2.nextId k →
        c < stF.nextId k → (stF.emittedAt k c).isSome → stF.parentOf k c = p → (k, c) ∈ res₁.2.1 := by
      intro k p c hge hlt hcl hce hcp
      have hall := hchild k p c hge (lt_of_lt_of_le hlt ((hs₂.nextId_le k).trans (hs₃.nextId_le k))) hcl hce hcp
      change (k, c) ∈ res₁.2.1 ++ res₂.2.1 ++ res₃.2.1 at hall
      simp only [List.mem_append] at hall
      rcases hall with (h1 | h2) | h3
      · exact h1
      · have := (hpar_r2 k c h2).1; omega
      · have := hpar_r3 k c h3; have hle12 : res₁.2.2.nextId k ≤ res₂.2.2.nextId k := hs₂.nextId_le k; omega
    have hchild₂ : ∀ k p c, res₁.2.2.nextId k ≤ p → p < res₂.2.2.nextId k →
        c < stF.nextId k → (stF.emittedAt k c).isSome → stF.parentOf k c = p → (k, c) ∈ res₂.2.1 := by
      intro k p c hge hlt hcl hce hcp
      have hall := hchild k p c ((hs₁.nextId_le k).trans hge) (lt_of_lt_of_le hlt (hs₃.nextId_le k)) hcl hce hcp
      change (k, c) ∈ res₁.2.1 ++ res₂.2.1 ++ res₃.2.1 at hall
      simp only [List.mem_append] at hall
      rcases hall with (h1 | h2) | h3
      · have := (hpar_r1 k c h1).2; omega
      · exact h2
      · have := hpar_r3 k c h3; omega
    have hchild_m2 : ∀ k n₁ n₂, res₁.1.sums k = some n₁ → res₂.1.sums k = some n₂ →
        ∀ c < stF.nextId k, (stF.emittedAt k c).isSome → stF.parentOf k c = res₂.2.2.nextId k →
        c = n₁ ∨ c = n₂ := by
      intro k n₁ n₂ hk1 hk2 c hcl hce hcp
      have hspec := foldl_mergeOneKey_spec s.val cH res₁.1.sums res₂.1.sums (orderedKeys cH)
        (orderedKeys_nodup cH) (mergeBaseSums res₁.1 res₂.1) [] res₂.2.2
        (fun k' _ => hdisj₁₂ k')
        (fun k' _ a₁ a₂ ha1 ha2 => ⟨(hbounds₁₂ res₁.1 (by simp) k' a₁ ha1).1,
          (hbounds₁₂ res₂.1 (by simp) k' a₂ ha2).1⟩)
      have hmk := hspec.2.2.2 k (mem_orderedKeys cH k)
      rw [hk1, hk2] at hmk
      have hlt3 : res₂.2.2.nextId k < res₃.2.2.nextId k := by
        show res₂.2.2.nextId k < _; rw [show res₃.2.2.nextId k = res₂.2.2.nextId k + 1 from hmk.1]; omega
      have hall := hchild k (res₂.2.2.nextId k) c ((hs₁.nextId_le k).trans (hs₂.nextId_le k)) hlt3 hcl hce hcp
      change (k, c) ∈ res₁.2.1 ++ res₂.2.1 ++ res₃.2.1 at hall
      simp only [List.mem_append] at hall
      have hm3 : (k, c) ∈ res₃.2.1 := by
        rcases hall with (h1 | h2) | h3
        · have := (hpar_r1 k c h1).2; have hle12 : res₁.2.2.nextId k ≤ res₂.2.2.nextId k := hs₂.nextId_le k; omega
        · have := (hpar_r2 k c h2).2; omega
        · exact h3
      have hem3 : res₃.2.1 = (orderedKeys cH).flatMap (fun k' =>
          match res₁.1.sums k', res₂.1.sums k' with
          | some a₁, some a₂ => [(k', a₂), (k', a₁)]
          | _, _ => []) := hspec.1.trans (List.nil_append _)
      rw [hem3, List.mem_flatMap] at hm3
      rcases hm3 with ⟨k', _, hk'⟩
      cases h1' : res₁.1.sums k' with
      | none => simp [h1'] at hk'
      | some a₁ =>
        cases h2' : res₂.1.sums k' with
        | none => simp [h1', h2'] at hk'
        | some a₂ =>
          simp only [h1', h2', List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk'
          rcases hk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Option.some.inj (h2'.symm.trans hk2))
          · exact Or.inl (Option.some.inj (h1'.symm.trans hk1))
    have hev : (evalMergeTree s.val cH (.node l r) st₀).2.1 = res₁.2.1 ++ res₂.2.1 ++ res₃.2.1 := rfl
    change (h, t) ∈ res₁.2.1 ++ res₂.2.1 ++ res₃.2.1 at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (hl_mem | hr_mem) | hm_mem
    · refine ihl (suf := (res₂.2.1 ++ res₃.2.1).map Sum.inr ++ suf) hmem_l hdisj_v.1 hdisj_s.1 hprev_le hprev_em hbounds_l hfresh
        (fun _ hh => by cases hh) hle_mres₁ hle_F₁ hem_F₁ hcr_F₁
        (fun _ hh => by cases hh) (fun k x hge hlt _ => hnew_ne₁ k x hge hlt)
        (fun k x _ hx => hout_ne₁ k x hx) hchild₁ hpre_em ?_ hcost.1 hl_mem a ha1 ha2
      rw [hraw, hev]; simp [List.append_assoc]; rfl
    · refine ihr (preMid := preMid ++ res₁.2.1.map Sum.inr) (suf := res₃.2.1.map Sum.inr ++ suf) hmem_r hdisj_v.2.1 hdisj_s.2.1
        (fun k => (hprev_le k).trans (hs₁.nextId_le k))
        (fun k x hx hcs => (hs₁.emitted_pres k x (lt_of_lt_of_le hx (hprev_le k)) (hprev_em k x hx hcs)).2 ▸
          hprev_em k x hx hcs)
        hbounds_r hs₁.fresh_after (fun _ hh => by cases hh) hle_mres₂ hle_F₂ hem_F₂ hcr_F₂
        (fun _ hh => by cases hh) (fun k x hge hlt _ => hnew_ne₂ k x hge hlt)
        (fun k x _ hx => hout_ne₂ k x hx) hchild₂ ?_ ?_ hcost.2.1 hr_mem a ha1 ha2
      · intro x hx
        rcases List.mem_append.mp hx with hp | hl
        · rcases hpre_em x hp with ⟨k, u, rfl, hlt0, hcs0⟩
          exact ⟨k, u, rfl, lt_of_lt_of_le hlt0 (hs₁.nextId_le k), (hs₁.emitted_pres k u hlt0 hcs0).2 ▸ hcs0⟩
        · rcases List.mem_map.mp hl with ⟨⟨k, u⟩, hku, rfl⟩
          have hp1 := hs₁.em_parent k u hku
          have hlt1 := lt_trans hp1.1 hp1.2.1
          exact ⟨k, u, rfl, hlt1, by rw [((hs₁.newly_emitted k u hlt1).mpr hku).1]; rfl⟩
      · rw [hraw, hev]; simp [List.append_assoc]; rfl
    · have hctx_l : SubtreeCtx I hI π policy s l st₀ :=
        ⟨hmem_l, hdisj_v.1, hdisj_s.1, hprev_le, hprev_em, hbounds_l, hfresh,
          hle_mres₁, hle_F₁, hem_F₁, hcr_F₁, hnew_ne₁, hout_ne₁, hchild₁⟩
      have hctx_r : SubtreeCtx I hI π policy s r res₁.2.2 :=
        ⟨hmem_r, hdisj_v.2.1, hdisj_s.2.1,
          fun k => (hprev_le k).trans (hs₁.nextId_le k),
          fun k x hx hcs => (hs₁.emitted_pres k x (lt_of_lt_of_le hx (hprev_le k)) (hprev_em k x hx hcs)).2 ▸
            hprev_em k x hx hcs,
          hbounds_r, hs₁.fresh_after, hle_mres₂, hle_F₂, hem_F₂, hcr_F₂, hnew_ne₂, hout_ne₂, hchild₂⟩
      exact mergeTwoRaw_elimDegree_le hctx_l hctx_r hdisj_s.2.2 hcH_val
        hle_mres hle_F hem_F (fun hc hcl => hrt_F hc hcl rfl)
        (fun k x hne hx => hout_ne k x (Or.inl hne) hx) hchild_m2 hpre_em hraw hcost.2.2 hm_mem a ha1 ha2

/-! ### 3. Post-Merge Emission Bounds (Hub Step `emNode`) -/

/-- Unfolding `rawMergeRes` when `adjPs` is nonempty. -/
theorem rawMergeRes_eq_of_ne {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (pieces : List (RawPiece V K)) (st : RawEGLState I)
    (hne : pieces.filter (fun p => π s ∈ p.boundary) ≠ []) :
    rawMergeRes I π policy s pieces st =
      evalMergeTree s.val
        (match π s with
         | Sum.inr hc => if policy.closeAtHub then some hc else none
         | Sum.inl _ => none)
        (policy.buildTree (π s) (pieces.filter (fun p => π s ∈ p.boundary)) hne) st := by
  dsimp only [rawMergeRes]; simp only [hne, ne_eq, not_false_eq_true, ↓reduceDIte]; rfl

/-- At a hub macro-step `π s = Sum.inr hc`, every aux variable emitted in `out.emNode` has
elimination degree `≤ w`. -/
theorem hub_emNode_elimDegree_le {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {hI : I.Valid} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {s : Fin (Fintype.card (V ⊕ K))} {w : ℕ}
    (hw : elimWidth (hubGraph I) π ≤ w)
    (hc : K) (hv : π s = Sum.inr hc)
    {h : K} {t : ℕ}
    (hmem : (h, t) ∈ (rawMacroStep I π policy s (runRawEGLState I π policy s.val).1
      (runRawEGLState I π policy s.val).2).emNode)
    (a : AuxVar (finalizeLifting I hI π policy)) (ha1 : a.1 = h) (ha2 : a.2.1.val = t) :
    elimDegree (liftedGraph I (finalizeLifting I hI π policy))
      (finalizeOrdering I hI π policy)
      ((finalizeOrdering I hI π policy).symm (Sum.inr a)) ≤ w := by
  classical
  let L := finalizeLifting I hI π policy
  let π' := finalizeOrdering I hI π policy
  let prev := runRawEGLState I π policy s.val
  let adjPs := prev.1.filter (fun p => π s ∈ p.boundary)
  let mres := rawMergeRes I π policy s prev.1 prev.2
  let out := rawMacroStep I π policy s prev.1 prev.2
  let stF := (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2
  let M_bar := varPart (rawUnelimNbrs I π s)
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
  have hmono0F := runRawEGLState_mono I hI π policy (Nat.le_of_lt s.isLt) le_rfl
  have hmono1F := runRawEGLState_mono I hI π policy s.isLt le_rfl
  have hnext : (runRawEGLState I π policy (s.val + 1)).2 = out.st' := by
    dsimp only [runRawEGLState, out, prev]; simp only [s.isLt, ↓reduceDIte, Fin.eta]
  have hpost := rawMacroStep_post_inr I hI π policy s hinv hc hv
  have hms := rawMacroStep_mergeSummary I π policy s hinv
  have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
  have hacc'_card : out.acc'.boundary.card ≤ w :=
    (rawMacroStep_acc'_boundary_card_le I hI π policy s).trans hw
  have hacc'_eq : out.acc'.boundary = (mres.1.boundary ∪ rawUnelimNbrs I π s).erase (π s) :=
    rawMacroStep_acc'_boundary_eq I π policy s
  obtain ⟨suf, hraw_step⟩ := rawPrefixEmit_split_step I π policy s
  have hstep_em : rawStepEmit I π policy s = (mres.2.1 ++ out.emNode).map Sum.inr := by
    dsimp only [rawStepEmit, out, mres]; rw [hout]; dsimp only
    cases hm0' : (rawMergeRes I π policy s prev.1 prev.2).1.sums hc with
    | none =>
      by_cases h2 : 2 ≤ (prev.1.filter (fun p => π s ∈ p.boundary)).length <;> simp [h2]
    | some na => rfl
  rcases a with ⟨ah, ⟨at_, hne_a⟩⟩; dsimp only at ha1 ha2; subst ha1
  let a : AuxVar L := ⟨ah, ⟨at_, hne_a⟩⟩
  cases hm0 : mres.1.sums hc with
  | none =>
    have hm0' : (rawMergeRes I π policy s prev.1 prev.2).1.sums hc = none := hm0
    have hem_eq : out.emNode = if 2 ≤ adjPs.length then [] else [(hc, mres.2.2.nextId hc)] := by
      dsimp only [out]; rw [hout]; dsimp only [adjPs]; rw [hm0']; split_ifs <;> rfl
    rw [hem_eq] at hmem
    by_cases h2 : 2 ≤ adjPs.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hmem; cases hmem
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨hk_eq, ht_eq⟩; subst hk_eq
      have hadj_nil : adjPs = [] := by
        cases h0 : adjPs with
        | nil => rfl
        | cons p ps =>
          exfalso
          have hp_adj : p ∈ adjPs := by rw [h0]; exact List.mem_cons_self
          have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp_adj).1
          have hp_b : Sum.inr ah ∈ p.boundary := by
            have := (List.mem_filter.mp hp_adj).2; simpa [hv] using this
          have hps := (hinv.carry_iff p hp_mem ah).mp hp_b
          have hnl_f : decide (2 ≤ adjPs.length) = false := by simp [h2]
          have hop := (hms.sums_open ah (Or.inr hnl_f)).mpr ⟨p, hp_adj, hps⟩
          rw [hm0] at hop; simp at hop
      have hmres_eq : mres = (⟨∅, ∅, fun _ => none⟩, [], prev.2) := by
        dsimp only [mres, rawMergeRes]; simp [adjPs, hadj_nil]
      have hlf_eq : mres.2.2.nextId ah = prev.2.nextId ah := by rw [hmres_eq]
      let lf := prev.2.nextId ah
      let rt := lf + 1
      have ha_lf : at_.val = lf := ha2.trans (ht_eq.trans hlf_eq)
      have hst_out : out.st'.nextId ah = lf + 2 ∧ out.st'.rootOf ah = rt ∧
          out.st'.parentOf ah lf = rt ∧ out.st'.emittedAt ah lf = some s.val ∧
          out.st'.createdAt ah lf = s.val ∧ out.st'.createdAt ah rt = s.val := by
        dsimp only [out]; rw [hout]; dsimp only; rw [hm0']
        have h2' : ¬ (2 ≤ (prev.1.filter (fun p => π s ∈ p.boundary)).length) := h2
        simp only [h2', ↓reduceIte]
        have hlf' : (rawMergeRes I π policy s prev.1 prev.2).2.2.nextId ah = lf := hlf_eq
        simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hlf', rt]
      have hrt_F : stF.rootOf ah = rt := by
        have := (hmono1F.rootOf_eq ah (by rw [← hv, π.symm_apply_apply]; omega)).1
        rw [hnext, hst_out.2.1] at this; exact this
      have hraw_sp : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
          (rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ [Sum.inr (ah, lf)]) ++ suf := by
        rw [hraw_step, hstep_em, hem_eq, ite_eq_right_of_eq_false _ _ (eq_false h2)]
        have : mres.2.1 = [] := by rw [hmres_eq]
        rw [this, hlf_eq]; simp [List.append_assoc, lf]
      have hno_child : ∀ (c : ℕ), c < stF.nextId ah → (stF.emittedAt ah c).isSome →
          (stF.parentOf ah c = lf → False) ∧ (stF.parentOf ah c = rt → c = lf) := by
        intro c hc_lt hc_em
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hc_em
        have hep := hinvF.emitted_prop ah c e hc_lt he
        have hcr_lf : stF.createdAt ah lf = s.val := by
          have := hmono1F.createdAt_eq ah lf (by rw [hnext, hst_out.1]; omega)
          rwa [hnext, hst_out.2.2.2.2.1] at this
        have hcr_rt : stF.createdAt ah rt = s.val := by
          have := hmono1F.createdAt_eq ah rt (by rw [hnext, hst_out.1]; omega)
          rwa [hnext, hst_out.2.2.2.2.2] at this
        have hstep_c : stF.parentOf ah c = lf ∨ stF.parentOf ah c = rt → c = lf := by
          intro hpar_or
          have he_s : e = s.val := by
            rcases hpar_or with hpl | hpr
            · have := hep.2.2.2.1; rw [hpl, hcr_lf] at this; exact this.symm
            · have := hep.2.2.2.1; rw [hpr, hcr_rt] at this; exact this.symm
          subst he_s
          have hc_lt_out : c < out.st'.nextId ah := by
            have hlt_p : c < stF.parentOf ah c := hep.2.1
            rw [hst_out.1]; dsimp only [rt] at hpar_or; rcases hpar_or with hpl | hpr <;> omega
          have hout_c : out.st'.emittedAt ah c = some s.val := by
            cases h1 : out.st'.emittedAt ah c with
            | none =>
              exfalso
              have := emittedAt_ge_of_none I π policy s.isLt le_rfl ah c s.val (by rw [hnext]; exact h1) he
              omega
            | some e₁ =>
              have h1F := (hmono1F.emitted_eq ah c (by rw [hnext]; exact hc_lt_out) (by rw [hnext, h1]; rfl)).2
              rw [he, hnext, h1] at h1F; exact congrArg some (Option.some.inj h1F).symm
          have hinv1 := runRawEGLState_inv I hI π policy (s.val + 1) s.isLt
          have hmem1 := (hinv1.em_mem (Sum.inr (ah, c))).mpr ⟨by rw [hnext]; exact hc_lt_out, by rw [hnext, hout_c]; rfl⟩
          rw [rawPrefixEmit_succ, List.mem_append] at hmem1
          rcases hmem1 with hpre | hcur
          · have h0 := (hinv.em_mem (Sum.inr (ah, c))).mp hpre
            obtain ⟨e₀, he₀⟩ := Option.isSome_iff_exists.mp h0.2
            have h0F := (hmono0F.emitted_eq ah c h0.1 h0.2).2
            have hlt0 := (hinv.emitted_prop ah c e₀ h0.1 he₀).1
            rw [he, he₀] at h0F; have := Option.some.inj h0F; omega
          · rw [hstep_em, hem_eq, ite_eq_right_of_eq_false _ _ (eq_false h2)] at hcur
            have : mres.2.1 = [] := by rw [hmres_eq]
            rw [this, hlf_eq] at hcur; simp at hcur; exact hcur
        exact ⟨fun hpl => by have hc_eq := hstep_c (Or.inl hpl); have hlt_p : c < stF.parentOf ah c := hep.2.1; omega,
          fun hpr => hstep_c (Or.inr hpr)⟩
      let Bsep : Finset (V ⊕ AuxVar L) := M_bar.image Sum.inl
      have hdeg : elimDegree (liftedGraph I L) π' (π'.symm (Sum.inr a)) ≤ Bsep.card := by
        refine elimDegree_le_of_separator (liftedGraph I L) π' (π'.symm (Sum.inr a)) {Sum.inr a} Bsep
          (by rw [π'.apply_symm_apply]; rfl) (fun z hz => Or.inl (by rw [π'.apply_symm_apply]; exact hz)) ?_ ?_
        · intro b hb
          rcases Finset.mem_image.mp hb with ⟨v, hv_m, rfl⟩
          refine symm_lt_of_rawSplit hraw_sp (List.mem_append_right _ (by
            change Sum.inr (ah, at_.val) ∈ _; rw [ha_lf]; exact List.mem_cons_self)) ?_
          refine toRawItem_mem_right_of_not_left hraw_sp fun hbad => ?_
          rw [List.mem_append, List.mem_singleton] at hbad
          rcases hbad with hpre | hEq
          · have hlt := (hinv.em_mem (Sum.inl v)).mp hpre
            have hm : Sum.inl v ∈ rawUnelimNbrs I π s := mem_varPart_iff.mp hv_m
            simp only [rawUnelimNbrs, Finset.mem_filter] at hm; omega
          · exact Sum.inl_ne_inr hEq
        · intro z hz w hadj
          rw [Set.mem_singleton_iff] at hz; subst hz
          rcases hadj with ⟨_, hcore | ⟨k, t_node, hcl_a, hcl_w⟩⟩
          · exact False.elim hcore
          · rcases hcl_a with ⟨hk_eq, ha_or⟩; subst hk_eq; dsimp only at ha_or
            have htn_or : t_node.val = lf ∨ t_node.val = rt := by
              rcases ha_or with h1 | h2
              · exact Or.inl ((congrArg Fin.val h1).symm.trans ha_lf)
              · have hpL := (finalizeLifting_parent_of_ne_root I hI π policy ah at_ hne_a).1
                have hpF := (hmono1F.emitted_eq ah lf (by rw [hnext, hst_out.1]; omega)
                  (by rw [hnext, hst_out.2.2.2.1]; rfl)).1
                rw [hnext, hst_out.2.2.1] at hpF
                exact Or.inr ((congrArg Fin.val h2).symm.trans (hpL.trans (by rw [ha_lf]; exact hpF)))
            cases w with
            | inl v =>
              right; refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
              rcases hcl_w with ⟨i, hi_asg, hv_supp⟩
              have htd := hinvF.term_done ah i (termStep_lt I π ah i)
              have hts : termStep I π ah i = s.val := by
                have hasg : stF.assignOf ah i = t_node.val := congrArg Fin.val hi_asg
                have hcr := htd.2; rw [hasg] at hcr
                rcases htn_or with h1 | h2
                · have hcf := hmono1F.createdAt_eq ah lf (by rw [hnext, hst_out.1]; omega)
                  rw [hnext, hst_out.2.2.2.2.1] at hcf; rw [h1, hcf] at hcr; exact hcr.symm
                · have hcf := hmono1F.createdAt_eq ah rt (by rw [hnext, hst_out.1]; omega)
                  rw [hnext, hst_out.2.2.2.2.2] at hcf; rw [h2, hcf] at hcr; exact hcr.symm
              have hrt_i := (isRootTermAt_iff_termStep I π s ah i hv).mpr hts
              rw [mem_varPart_iff]; simp only [rawUnelimNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hrt_i v hv_supp, by rw [hv]; exact ⟨(I.terms ah).get i, List.get_mem _ _, hv_supp⟩⟩
            | inr b =>
              rcases b with ⟨k', ⟨tb, hnb⟩⟩
              rcases hcl_w with ⟨hk', htb_or⟩; subst k'; dsimp only at htb_or
              left; rw [Set.mem_singleton_iff]
              have htb_lf : tb.val = lf := by
                rcases htb_or with h1 | h2
                · rcases htn_or with htl | htr
                  · exact (congrArg Fin.val h1).trans htl
                  · exfalso; exact hnb (Fin.ext ((congrArg Fin.val h1).trans (htr.trans hrt_F.symm)))
                · have hp := finalizeLifting_parent_of_ne_root I hI π policy ah tb hnb
                  rcases hp.2.2 with ⟨e, _, he, _⟩
                  have hp_eq : stF.parentOf ah tb.val = t_node.val := hp.1.symm.trans (congrArg Fin.val h2)
                  rcases htn_or with htl | htr
                  · exact False.elim ((hno_child tb.val tb.isLt (by rw [he]; rfl)).1 (hp_eq.trans htl))
                  · exact (hno_child tb.val tb.isLt (by rw [he]; rfl)).2 (hp_eq.trans htr)
              exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext (htb_lf.trans ha_lf.symm)))))
      refine hdeg.trans (le_trans ?_ hacc'_card)
      have hcard_b : Bsep.card = M_bar.card := Finset.card_image_of_injective _ Sum.inl_injective
      rw [hcard_b, hacc'_eq, show mres.1.boundary = ∅ from by rw [hmres_eq], Finset.empty_union]
      have hnot_hc : π s ∉ rawUnelimNbrs I π s := by
        simp [rawUnelimNbrs, SimpleGraph.irrefl]
      rw [Finset.erase_eq_of_notMem hnot_hc]
      have hsp := card_eq_card_varPart_add_hubPart (rawUnelimNbrs I π s)
      dsimp only [M_bar]; omega
  | some na =>
    have hm0' : (rawMergeRes I π policy s prev.1 prev.2).1.sums hc = some na := hm0
    have hem_eq : out.emNode = [(hc, na)] := by
      dsimp only [out]; rw [hout]; dsimp only; rw [hm0']
    rw [hem_eq, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hk_eq, ht_eq⟩; subst hk_eq
    have ha_na : at_.val = na := ha2.trans ht_eq
    have hadj_ne : adjPs ≠ [] := by
      intro hnil
      have : mres.1.sums ah = none := by dsimp only [mres, rawMergeRes]; simp [adjPs, hnil]
      rw [hm0] at this; cases this
    set t_tree := policy.buildTree (π s) adjPs hadj_ne
    have hmres_none : mres = evalMergeTree s.val none t_tree prev.2 := by
      have h1 := rawMergeRes_eq_of_ne I π policy s prev.1 prev.2 hadj_ne
      change mres = evalMergeTree s.val none t_tree prev.2
      rw [show mres = rawMergeRes I π policy s prev.1 prev.2 from rfl, h1]
      change evalMergeTree s.val
        (match π s with | Sum.inr hc => if policy.closeAtHub then some hc else none | Sum.inl _ => none)
        t_tree prev.2 = evalMergeTree s.val none t_tree prev.2
      rw [hv]
      by_cases hcl : policy.closeAtHub = true
      · simp only [hcl, ↓reduceIte]
        cases ht : t_tree with
        | leaf p => rfl
        | node l r =>
          exfalso
          have h2 : 2 ≤ adjPs.length := by
            have hperm := policy.leaves_perm (π s) adjPs hadj_ne
            have hlen : t_tree.leaves.length = adjPs.length := hperm.length_eq
            rw [← hlen, ht, MergeTree.leaves_length]; simp [MergeTree.numNodes]
          have hcl_sum := hms.sums_closed ah (by simp [hv, hcl]) (decide_eq_true h2)
          rw [hm0] at hcl_sum; cases hcl_sum
      · simp [hcl]
    have hperm := policy.leaves_perm (π s) adjPs hadj_ne
    have hmem_t : ∀ p ∈ t_tree.leaves, p ∈ prev.1 :=
      fun p hp => (List.mem_filter.mp (hperm.subset hp)).1
    have hdisj_v : t_tree.leaves.Pairwise (fun p₁ p₂ => Disjoint p₁.verts p₂.verts) :=
      (hperm.pairwise_iff (fun {_ _} h => h.symm)).mpr (hinv.hub.verts_disjoint.filter _)
    have hdisj_s : t_tree.leaves.Pairwise (fun p₁ p₂ =>
        ∀ k n₁ n₂, p₁.sums k = some n₁ → p₂.sums k = some n₂ → n₁ ≠ n₂) :=
      (hperm.pairwise_iff (fun {_ _} h k n₁ n₂ h1 h2 => (h k n₂ n₁ h2 h1).symm)).mpr
        (hinv.sums_disjoint.filter _)
    have hbounds_t : ∀ p ∈ t_tree.leaves, ∀ k n, p.sums k = some n →
        n < prev.2.nextId k ∧ prev.2.emittedAt k n = none :=
      fun p hp k n hn => ⟨(hinv.sums_prop p (hmem_t p hp) k n hn).1, (hinv.sums_prop p (hmem_t p hp) k n hn).2.1⟩
    have hmres_le_out : ∀ k, mres.2.2.nextId k ≤ out.st'.nextId k := by
      intro k; dsimp only [out]; rw [hout]; dsimp only; rw [hm0']
      by_cases hkh : k = ah
      · subst hkh; dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
      · dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hkh]
    have hst_out : out.st'.nextId ah = mres.2.2.nextId ah + 1 ∧ out.st'.rootOf ah = mres.2.2.nextId ah ∧
        out.st'.parentOf ah na = mres.2.2.nextId ah ∧ out.st'.emittedAt ah na = some s.val ∧
        out.st'.createdAt ah (mres.2.2.nextId ah) = s.val := by
      dsimp only [out]; rw [hout]; dsimp only; rw [hm0']
      have hne_rt : na ≠ mres.2.2.nextId ah := Nat.ne_of_lt (hms.out_sum_prop ah na hm0).1
      dsimp only [mres] at hne_rt ⊢
      simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hne_rt]
    have hrt_F : stF.rootOf ah = mres.2.2.nextId ah := by
      have := (hmono1F.rootOf_eq ah (by rw [← hv, π.symm_apply_apply]; omega)).1
      rw [hnext, hst_out.2.1] at this; exact this
    have hem_mres_out : ∀ k x, x < mres.2.2.nextId k → (mres.2.2.emittedAt k x).isSome →
        out.st'.parentOf k x = mres.2.2.parentOf k x ∧ out.st'.emittedAt k x = mres.2.2.emittedAt k x := by
      intro k x hx hcs
      dsimp only [out]; rw [hout]; dsimp only; rw [hm0']
      by_cases hkh : k = ah
      · subst hkh
        have hne_na : x ≠ na := fun hEq => by subst hEq; rw [(hms.out_sum_prop k x hm0).2.1] at hcs; simp at hcs
        have hne_rt : x ≠ mres.2.2.nextId k := Nat.ne_of_lt hx
        dsimp only [mres] at hne_rt ⊢
        simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hne_na, hne_rt]
      · dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hkh]
    have hcr_mres_out : ∀ k x, x < mres.2.2.nextId k → out.st'.createdAt k x = mres.2.2.createdAt k x := by
      intro k x hx; dsimp only [out]; rw [hout]; dsimp only; rw [hm0']
      by_cases hkh : k = ah
      · subst hkh; have hne_rt : x ≠ mres.2.2.nextId k := Nat.ne_of_lt hx
        dsimp only [mres] at hne_rt ⊢
        simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hne_rt]
      · dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hkh]
    have hctx : SubtreeCtx I hI π policy s t_tree prev.2 := by
      refine ⟨hmem_t, hdisj_v, hdisj_s, fun _ => le_rfl, fun _ _ _ h => h, hbounds_t, hinv.fresh,
        fun k => by rw [← hmres_none],
        fun k => by rw [← hmres_none]; exact (hmres_le_out k).trans (by rw [← hnext]; exact hmono1F.nextId_le k),
        ?_, ?_, ?_, ?_, ?_⟩
      · intro k x hx hcs
        rw [← hmres_none] at hx hcs ⊢
        have ho := hem_mres_out k x hx hcs
        have hF := hmono1F.emitted_eq k x (by rw [hnext]; exact lt_of_lt_of_le hx (hmres_le_out k))
          (by rw [hnext, ho.2]; exact hcs)
        rw [hnext] at hF; exact ⟨hF.1.trans ho.1, hF.2.trans ho.2⟩
      · intro k x hx
        rw [← hmres_none] at hx ⊢
        have hF := hmono1F.createdAt_eq k x (by rw [hnext]; exact lt_of_lt_of_le hx (hmres_le_out k))
        rw [hnext] at hF; exact hF.trans (hcr_mres_out k x hx)
      · intro k x hge hlt heq
        change x < (evalMergeTree s.val none t_tree prev.2).2.2.nextId k at hlt
        rw [← hmres_none] at hlt
        change x = stF.rootOf k at heq
        by_cases hkh : k = ah
        · subst hkh; rw [hrt_F] at heq; omega
        · have hne : (π.symm (Sum.inr k)).val ≠ s.val := fun hEq => by
            have hfin : π.symm (Sum.inr k) = s := Fin.ext hEq
            exact hkh (Sum.inr.inj (by rw [← hv, ← hfin, π.apply_symm_apply]))
          have hhd := hinvF.hub_done k (π.symm (Sum.inr k)).isLt
          have hcr_rt : stF.createdAt k (stF.rootOf k) = (π.symm (Sum.inr k)).val := hhd.2.2.2
          have hcr_x : stF.createdAt k x = s.val := by
            have hF := hmono1F.createdAt_eq k x (by rw [hnext]; exact lt_of_lt_of_le hlt (hmres_le_out k))
            rw [hnext] at hF; exact hF.trans (hpost.created_new k x hge (lt_of_lt_of_le hlt (hmres_le_out k)))
          rw [← heq] at hcr_rt; omega
      · intro k x hx heq
        change (evalMergeTree s.val none t_tree prev.2).1.sums k = some x at hx
        rw [← hmres_none] at hx
        change x = stF.rootOf k at heq
        have hlt : x < mres.2.2.nextId k := (hms.out_sum_prop k x hx).1
        by_cases hkh : k = ah
        · subst hkh; rw [hrt_F] at heq; omega
        · have hinv1 := runRawEGLState_inv I hI π policy (s.val + 1) s.isLt
          have hne_s : (π.symm (Sum.inr k)).val ≠ s.val := fun hEq => by
            have hfin : π.symm (Sum.inr k) = s := Fin.ext hEq
            exact hkh (Sum.inr.inj (by rw [← hv, ← hfin, π.apply_symm_apply]))
          have hnot_lt : ¬ (π.symm (Sum.inr k)).val < s.val := by
            intro hlt_k
            have hsum_t := evalMergeTree_summary s.val none t_tree prev.2 hdisj_s hbounds_t hinv.fresh (fun _ h => by cases h)
            have hb_in : Sum.inr k ∈ mres.1.boundary := by
              rw [hmres_none] at hx ⊢
              rcases (hsum_t.sums_open k (Or.inl (by simp))).mp (by rw [hx]; rfl) with ⟨p, hp, hps⟩
              exact (hsum_t.boundary_iff _).mpr ⟨p, hp, (hinv.carry_iff p (hmem_t p hp) k).mpr hps⟩
            rcases (hms.boundary_iff _).mp hb_in with ⟨p, hp, hpb⟩
            have := ((hinv.hub.boundary_iff p (List.mem_filter.mp hp).1 _).mp hpb).1; omega
          have hge_rt : out.st'.nextId k ≤ stF.rootOf k := by
            have hhd := hinvF.hub_done k (π.symm (Sum.inr k)).isLt
            by_contra hlt_rt
            have hcr := hmono1F.createdAt_eq k (stF.rootOf k) (by rw [hnext]; omega)
            have hlt_c := hinv1.created_lt k (stF.rootOf k) (by rw [hnext]; omega)
            rw [hnext] at hcr hlt_c; rw [hhd.2.2.2] at hcr; omega
          have hlt_out := lt_of_lt_of_le hlt (hmres_le_out k); omega
      · intro k p c hge hlt hcl hce hcp
        rw [← hmres_none] at hlt ⊢
        exact mres_child_of_new I hI π policy s k p c hge hlt hcl hce hcp
    have ha_in_open : Sum.inr a ∈ subtreeOpenAux I hI π policy s t_tree prev.2 :=
      (mem_subtreeOpenAux_iff I hI π policy s t_tree prev.2 _).mpr ⟨a, rfl, by
        rw [← hmres_none]; change mres.1.sums ah = some at_.val; rw [ha_na]; exact hm0⟩
    have hraw_sp : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
        ((rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ mres.2.1.map Sum.inr) ++ [Sum.inr (ah, na)]) ++ suf := by
      rw [hraw_step, hstep_em, hem_eq]; simp [List.append_assoc]
    have hpre_em : ∀ x ∈ rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ mres.2.1.map Sum.inr,
        match x with
        | Sum.inl v => (π.symm (Sum.inl v)).val < s.val
        | Sum.inr (k, u) => u < mres.2.2.nextId k ∧ (mres.2.2.emittedAt k u).isSome := by
      intro x hx
      rcases List.mem_append.mp hx with h0 | hm
      · have hmem0 := (hinv.em_mem x).mp h0
        cases x with
        | inl v => exact hmem0
        | inr ku =>
          rcases ku with ⟨k, u⟩
          exact ⟨lt_of_lt_of_le hmem0.1 (hms.nextId_le k), (hms.emitted_pres k u hmem0.1 hmem0.2).2 ▸ hmem0.2⟩
      · rcases List.mem_map.mp hm with ⟨⟨k, u⟩, hku, rfl⟩
        have hp := hms.em_parent k u hku
        have hlt := lt_trans hp.1 hp.2.1
        exact ⟨hlt, by rw [((hms.newly_emitted k u hlt).mpr hku).1]; rfl⟩
    let Comp : Set (V ⊕ AuxVar L) := subtreeInterior I hI π policy s t_tree prev.2 ∪ {Sum.inr a}
    let Bvars : Finset V := varPart t_tree.boundary ∪ M_bar
    let Bsep : Finset (V ⊕ AuxVar L) := Bvars.image Sum.inl ∪ (subtreeOpenAux I hI π policy s t_tree prev.2).erase (Sum.inr a)
    have hdeg : elimDegree (liftedGraph I L) π' (π'.symm (Sum.inr a)) ≤ Bsep.card := by
      refine elimDegree_le_of_separator (liftedGraph I L) π' (π'.symm (Sum.inr a)) Comp Bsep
        (by rw [π'.apply_symm_apply]; exact Or.inr rfl) ?_ ?_ ?_
      · intro z hz
        rw [π'.apply_symm_apply]
        rcases hz with hz_int | hz_eq
        · right
          have hmem_z : toRawItem z ∈ rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ mres.2.1.map Sum.inr := by
            rcases subtreeInterior_toRawItem_mem hctx hz_int with h0 | hm
            · exact List.mem_append_left _ h0
            · exact List.mem_append_right _ (by rw [hmres_none]; exact hm)
          have hraw_sp' : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
              (rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ mres.2.1.map Sum.inr) ++
              (Sum.inr (ah, na) :: suf) := by rw [hraw_sp]; simp [List.append_assoc]
          exact symm_lt_of_rawSplit hraw_sp' hmem_z (by
            change Sum.inr (ah, at_.val) ∈ _; rw [ha_na]; exact List.mem_cons_self)
        · exact Or.inl hz_eq
      · intro b hb
        refine symm_lt_of_rawSplit hraw_sp (List.mem_append_right _ (by
          change Sum.inr (ah, at_.val) ∈ _; rw [ha_na]; exact List.mem_cons_self)) ?_
        refine toRawItem_mem_right_of_not_left hraw_sp fun hbad => ?_
        rw [List.mem_append, List.mem_singleton] at hbad
        rcases Finset.mem_union.mp hb with hbv | hba
        · rcases Finset.mem_image.mp hbv with ⟨v, hv_b, rfl⟩
          have hv_ge : s.val ≤ (π.symm (Sum.inl v)).val := by
            rcases Finset.mem_union.mp hv_b with hvt | hvm
            · have hb_m : Sum.inl v ∈ mres.1.boundary := by
                rw [hmres_none, evalMergeTree_boundary_eq]; exact mem_varPart_iff.mp hvt
              rcases (hms.boundary_iff _).mp hb_m with ⟨p, hp, hpb⟩
              exact ((hinv.hub.boundary_iff p (List.mem_filter.mp hp).1 _).mp hpb).1
            · have hm : Sum.inl v ∈ rawUnelimNbrs I π s := mem_varPart_iff.mp hvm
              simp only [rawUnelimNbrs, Finset.mem_filter] at hm; exact Nat.le_of_lt hm.2.1
          rcases hbad with hpre | hEq
          · have := hpre_em (Sum.inl v) hpre; omega
          · exact Sum.inl_ne_inr hEq
        · rcases Finset.mem_erase.mp hba with ⟨hne_a', hbo⟩
          rcases (mem_subtreeOpenAux_iff I hI π policy s t_tree prev.2 _).mp hbo with ⟨⟨bk, ⟨bt, hbn⟩⟩, rfl, hsum_b⟩
          rw [← hmres_none] at hsum_b
          rcases hbad with hpre | hEq
          · have hp := hpre_em (Sum.inr (bk, bt.val)) hpre; dsimp only at hp
            rw [(hms.out_sum_prop bk bt.val hsum_b).2.1] at hp; simp at hp
          · have ⟨hk, hu⟩ := Prod.mk.inj (Sum.inr.inj hEq); dsimp only at hk hu; subst hk
            exact hne_a' (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext (hu.trans ha_na.symm))))))
      · intro z hz w hadj
        have hz_reg : z ∈ subtreeRegion I hI π policy s t_tree prev.2 := by
          rcases hz with hz_int | rfl
          · exact hz_int.1
          · exact subtreeOpenAux_subset_region hctx ha_in_open
        rcases pieceClosed_region hctx hz_reg hadj with hw_reg | ⟨v, hvt, rfl⟩ | ⟨k, tz, hnez, rfl, hsum_k, hw_cl⟩
        · by_cases hwo : w ∈ subtreeOpenAux I hI π policy s t_tree prev.2
          · by_cases hwa : w = Sum.inr a
            · exact Or.inl (Or.inr hwa)
            · exact Or.inr (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwa, hwo⟩))
          · exact Or.inl (Or.inl ⟨hw_reg, hwo⟩)
        · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_union_left _ hvt, rfl⟩))
        · have hz_eq_a : (Sum.inr ⟨k, ⟨tz, hnez⟩⟩ : V ⊕ AuxVar L) = Sum.inr a := by
            rcases hz with hz_int | heq
            · exfalso; exact hz_int.2 ((mem_subtreeOpenAux_iff I hI π policy s t_tree prev.2 _).mpr ⟨_, rfl, hsum_k⟩)
            · exact heq
          have hk_eq : k = ah := congrArg Sigma.fst (Sum.inr.inj hz_eq_a); subst hk_eq
          have htz_eq : tz.val = na := Option.some.inj ((hmres_none ▸ hsum_k).symm.trans hm0)
          have hpar_rt : (L.tree k).parent tz = (L.tree k).root := by
            apply Fin.ext
            have hpL := (finalizeLifting_parent_of_ne_root I hI π policy k tz hnez).1
            have hpF := (hmono1F.emitted_eq k na (by rw [hnext, hst_out.1]; exact lt_trans (hms.out_sum_prop k na hm0).1 (Nat.lt_succ_self _))
              (by rw [hnext, hst_out.2.2.2.1]; rfl)).1
            rw [hnext, hst_out.2.2.1] at hpF
            exact hpL.trans (by rw [htz_eq]; exact hpF.trans hrt_F.symm)
          rw [hpar_rt] at hw_cl
          cases w with
          | inl v =>
            rcases hw_cl with ⟨i, hi_asg, hv_supp⟩
            exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨v, Finset.mem_union_right _ (root_term_var_mem_Mbar I hI π policy s k hv i hi_asg hv_supp), rfl⟩))
          | inr b =>
            rcases b with ⟨k', ⟨tb, hnb⟩⟩
            rcases hw_cl with ⟨hk', htb_or⟩; subst k'; dsimp only at htb_or
            rcases htb_or with h1 | h2
            · exact absurd h1 hnb
            · left; right
              have hp := finalizeLifting_parent_of_ne_root I hI π policy k tb hnb
              rcases hp.2.2 with ⟨e, _, he, _⟩
              have hp_val : stF.parentOf k tb.val = mres.2.2.nextId k :=
                hp.1.symm.trans ((congrArg Fin.val h2).trans hrt_F)
              have hep := hinvF.emitted_prop k tb.val e tb.isLt he
              have he_s : e = s.val := by
                have hcrF := hmono1F.createdAt_eq k (mres.2.2.nextId k) (by rw [hnext, hst_out.1]; omega)
                rw [hnext, hst_out.2.2.2.2] at hcrF
                have := hep.2.2.2.1; rw [hp_val, hcrF] at this; exact this.symm
              subst he_s
              have htb_lt_m : tb.val < mres.2.2.nextId k := hp_val ▸ hep.2.1
              have hout_b : out.st'.emittedAt k tb.val = some s.val := by
                cases h1 : out.st'.emittedAt k tb.val with
                | none =>
                  exfalso; have := emittedAt_ge_of_none I π policy s.isLt le_rfl k tb.val s.val (by rw [hnext]; exact h1) he; omega
                | some e₁ =>
                  have h1F := (hmono1F.emitted_eq k tb.val (by rw [hnext, hst_out.1]; omega) (by rw [hnext, h1]; rfl)).2
                  rw [he, hnext, h1] at h1F; exact congrArg some (Option.some.inj h1F).symm
              have htb_eq_na : tb.val = na := by
                by_contra hne_na
                have hm_em : mres.2.2.emittedAt k tb.val = some s.val := by
                  dsimp only [out] at hout_b; rw [hout] at hout_b; dsimp only at hout_b; rw [hm0'] at hout_b
                  simp only [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere,
                    true_and, hne_na, ↓reduceIte] at hout_b; exact hout_b
                have hp_m := (hem_mres_out k tb.val htb_lt_m (by rw [hm_em]; rfl)).1
                have hp_F' := (hmono1F.emitted_eq k tb.val (by rw [hnext, hst_out.1]; omega)
                  (by rw [hnext, hout_b]; rfl)).1
                rw [hnext] at hp_F'
                have hlt_m : mres.2.2.parentOf k tb.val < mres.2.2.nextId k := by
                  cases h0 : prev.2.emittedAt k tb.val with
                  | some e₀ =>
                    have hlt0 : tb.val < prev.2.nextId k := by
                      by_contra hge; rw [hinv.fresh k tb.val (by dsimp only [prev] at hge; omega)] at h0; cases h0
                    have := (hms.emitted_pres k tb.val hlt0 (by rw [h0]; rfl)).1
                    rw [this]; exact lt_of_lt_of_le (hinv.emitted_prop k tb.val e₀ hlt0 h0).2.2.1 (hms.nextId_le k)
                  | none =>
                    have hmem_m := (hms.newly_emitted k tb.val htb_lt_m).mp ⟨hm_em, fun _ => h0⟩
                    exact (hms.em_parent k tb.val hmem_m).2.1
                rw [hp_val, hp_m] at hp_F'; omega
              exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext (htb_eq_na.trans ha_na.symm)))))
    refine hdeg.trans (le_trans ?_ hacc'_card)
    have hBsep_le : Bsep.card ≤ Bvars.card + ((hubPart t_tree.boundary).card - 1) := by
      have h1 := Finset.card_union_le (Bvars.image Sum.inl) ((subtreeOpenAux I hI π policy s t_tree prev.2).erase (Sum.inr a))
      rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_erase_of_mem ha_in_open, subtreeOpenAux_card hctx] at h1
      exact h1
    have hV_eq : varPart out.acc'.boundary = Bvars := by
      rw [hacc'_eq, hv]; ext v
      simp only [Bvars, M_bar, Finset.mem_union, mem_varPart_iff, Finset.mem_erase, ne_eq,
        reduceCtorEq, not_false_eq_true, true_and]
      rw [hmres_none, evalMergeTree_boundary_eq]
    have hH_eq : hubPart out.acc'.boundary = (hubPart t_tree.boundary).erase ah := by
      rw [hacc'_eq, hv]; ext k
      simp only [Finset.mem_erase, mem_hubPart_iff, Finset.mem_union]
      rw [hmres_none, evalMergeTree_boundary_eq]
      have hno_k : Sum.inr k ∉ rawUnelimNbrs I π s := fun h => by
        rcases rawUnelimNbrs_hub_only_vars I π s ah hv h with ⟨_, heq, _⟩; exact Sum.inr_ne_inl heq
      simp [hno_k]
    have hah_in : ah ∈ hubPart t_tree.boundary := by
      have hsum_t := evalMergeTree_summary s.val none t_tree prev.2 hdisj_s hbounds_t hinv.fresh (fun _ h => by cases h)
      rw [mem_hubPart_iff, ← evalMergeTree_boundary_eq s.val none t_tree prev.2, hsum_t.boundary_iff]
      have hm_t : (evalMergeTree s.val none t_tree prev.2).1.sums ah = some na := by rw [← hmres_none]; exact hm0
      rcases (hsum_t.sums_open ah (Or.inl (by simp))).mp (by rw [hm_t]; rfl) with ⟨p, hp, hps⟩
      exact ⟨p, hp, (hinv.carry_iff p (hmem_t p hp) ah).mpr hps⟩
    have hacc_split := card_eq_card_varPart_add_hubPart out.acc'.boundary
    rw [hV_eq, hH_eq, Finset.card_erase_of_mem hah_in] at hacc_split
    omega

/-! ### 4. Post-Merge Emission Bounds (Variable Step `emNode` & Variable Vertex `x`) -/

/-- At a variable macro-step `π s = Sum.inl x`, every neighbor in the clique of the freshly
allocated node `nid = mres.2.2.nextId k` (for active `k`) is either `x`, a variable in
`varPart out.acc'.boundary`, `nid` itself, or `na` (when `mres.1.sums k = some na`). -/
theorem varStep_newNode_clique_neighbors {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (x : V) (hv : π s = Sum.inl x) (k : K)
    (hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i)
    {t_node : Fin ((finalizeLifting I hI π policy).tree k).numNodes}
    (ht_eq : t_node.val = (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
      (runRawEGLState I π policy s.val).2).2.2.nextId k)
    (w : V ⊕ AuxVar (finalizeLifting I hI π policy))
    (hw : inNodeClique I (finalizeLifting I hI π policy) k t_node w) :
    (∃ v : V, w = Sum.inl v ∧
      (v = x ∨ v ∈ varPart (rawMacroStep I π policy s (runRawEGLState I π policy s.val).1
        (runRawEGLState I π policy s.val).2).acc'.boundary)) ∨
    (∃ b : AuxVar (finalizeLifting I hI π policy), w = Sum.inr b ∧ b.1 = k ∧
      (b.2.1.val = (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
        (runRawEGLState I π policy s.val).2).2.2.nextId k ∨
       (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
        (runRawEGLState I π policy s.val).2).1.sums k = some b.2.1.val)) := by
  let L := finalizeLifting I hI π policy
  let prev := runRawEGLState I π policy s.val
  let mres := rawMergeRes I π policy s prev.1 prev.2
  let out := rawMacroStep I π policy s prev.1 prev.2
  let stF := (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
  have hmono0F := runRawEGLState_mono I hI π policy (Nat.le_of_lt s.isLt) le_rfl
  have hmono1F := runRawEGLState_mono I hI π policy s.isLt le_rfl
  have hnext : (runRawEGLState I π policy (s.val + 1)).2 = out.st' := by
    dsimp only [runRawEGLState, out, prev]; simp only [s.isLt, ↓reduceDIte, Fin.eta]
  have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
  have hms := rawMacroStep_mergeSummary I π policy s hinv
  have hvspec := foldl_varNodeStep_spec I π s x mres.1.sums (Finset.univ : Finset K).toList
    (Finset.nodup_toList _) mres.1.sums [] mres.2.2
  have hvh := (hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))).1 hact
  have hnid_out : out.st'.nextId k = mres.2.2.nextId k + 1 ∧
      out.st'.createdAt k (mres.2.2.nextId k) = s.val := by
    dsimp only [out]; rw [hout]; dsimp only [varNodeStep]; exact ⟨hvh.2.1, hvh.2.2.1⟩
  have hcr_nid : stF.createdAt k (mres.2.2.nextId k) = s.val := by
    have hF := hmono1F.createdAt_eq k (mres.2.2.nextId k) (by rw [hnext, hnid_out.1]; omega)
    rwa [hnext, hnid_out.2] at hF
  cases w with
  | inl v =>
    left; refine ⟨v, rfl, ?_⟩
    rcases hw with ⟨i, hi_asg, hv_supp⟩
    have htd := hinvF.term_done k i (termStep_lt I π k i)
    have hts : termStep I π k i = s.val := by
      have hasg : stF.assignOf k i = mres.2.2.nextId k := (congrArg Fin.val hi_asg).trans ht_eq
      have hcr := htd.2; rw [hasg, hcr_nid] at hcr; exact hcr.symm
    have hact_i := (isActiveTermAt_iff_termStep I π s x k i hv).mpr hts
    by_cases hvx : v = x
    · exact Or.inl hvx
    · right
      rw [rawMacroStep_acc'_boundary_eq I π policy s, hv, mem_varPart_iff, Finset.mem_erase, Finset.mem_union]
      refine ⟨fun hEq => hvx (Sum.inl.inj hEq), Or.inr ?_⟩
      simp only [rawUnelimNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hv]
      have hv_ge := hact_i.2.2 v hv_supp
      have hv_ne : (π.symm (Sum.inl v)).val ≠ s.val := fun hEq => by
        have hfin : π.symm (Sum.inl v) = s := Fin.ext hEq
        exact hvx (Sum.inl.inj (by rw [← hv, ← hfin, π.apply_symm_apply]))
      exact ⟨by omega, hI.2.2 k ((I.terms k).get i) (List.get_mem _ _) x hact_i.1 v hv_supp (Ne.symm hvx)⟩
  | inr b =>
    right
    rcases b with ⟨k', ⟨tb, hnb⟩⟩
    rcases hw with ⟨hk', htb_or⟩; subst k'; dsimp only at htb_or
    refine ⟨⟨k, ⟨tb, hnb⟩⟩, rfl, rfl, ?_⟩
    rcases htb_or with h1 | h2
    · exact Or.inl ((congrArg Fin.val h1).trans ht_eq)
    · right
      have hp := finalizeLifting_parent_of_ne_root I hI π policy k tb hnb
      rcases hp.2.2 with ⟨e, _, he, _⟩
      have hp_val : stF.parentOf k tb.val = mres.2.2.nextId k := hp.1.symm.trans ((congrArg Fin.val h2).trans ht_eq)
      have hep := hinvF.emitted_prop k tb.val e tb.isLt he
      have he_s : e = s.val := by
        have := hep.2.2.2.1; rw [hp_val, hcr_nid] at this; exact this.symm
      subst he_s
      have htb_lt_m : tb.val < mres.2.2.nextId k := hp_val ▸ hep.2.1
      have hout_b : out.st'.emittedAt k tb.val = some s.val := by
        cases h1 : out.st'.emittedAt k tb.val with
        | none =>
          exfalso; have := emittedAt_ge_of_none I π policy s.isLt le_rfl k tb.val s.val (by rw [hnext]; exact h1) he; omega
        | some e₁ =>
          have h1F := (hmono1F.emitted_eq k tb.val (by rw [hnext, hnid_out.1]; omega) (by rw [hnext, h1]; rfl)).2
          rw [he, hnext, h1] at h1F; exact congrArg some (Option.some.inj h1F).symm
      have hpart := hvh.2.2.2.2.2
      cases hm0 : mres.1.sums k with
      | none =>
        exfalso
        rw [hm0] at hpart
        have hm_em : mres.2.2.emittedAt k tb.val = some s.val := by
          dsimp only [out] at hout_b; rw [hout] at hout_b; dsimp only [varNodeStep] at hout_b
          rw [hpart.2] at hout_b; exact hout_b
        have hpar_m : out.st'.parentOf k tb.val = mres.2.2.parentOf k tb.val := by
          dsimp only [out]; rw [hout]; dsimp only [varNodeStep]; rw [hpart.1]
        have hp_F' := (hmono1F.emitted_eq k tb.val (by rw [hnext, hnid_out.1]; omega) (by rw [hnext, hout_b]; rfl)).1
        rw [hnext, hpar_m] at hp_F'
        have hlt_m : mres.2.2.parentOf k tb.val < mres.2.2.nextId k := by
          cases h0 : prev.2.emittedAt k tb.val with
          | some e₀ =>
            have hlt0 : tb.val < prev.2.nextId k := by
              by_contra hge; rw [hinv.fresh k tb.val (by dsimp only [prev] at hge; omega)] at h0; cases h0
            rw [(hms.emitted_pres k tb.val hlt0 (by rw [h0]; rfl)).1]
            exact lt_of_lt_of_le (hinv.emitted_prop k tb.val e₀ hlt0 h0).2.2.1 (hms.nextId_le k)
          | none =>
            exact (hms.em_parent k tb.val ((hms.newly_emitted k tb.val htb_lt_m).mp ⟨hm_em, fun _ => h0⟩)).2.1
        rw [hp_val] at hp_F'; omega
      | some na =>
        rw [hm0] at hpart
        by_cases hbn : tb.val = na
        · exact hbn ▸ rfl
        · exfalso
          have hm_em : mres.2.2.emittedAt k tb.val = some s.val := by
            dsimp only [out] at hout_b; rw [hout] at hout_b; dsimp only [varNodeStep] at hout_b
            rw [hpart.2.2.2 tb.val hbn] at hout_b; exact hout_b
          have hpar_m : out.st'.parentOf k tb.val = mres.2.2.parentOf k tb.val := by
            dsimp only [out]; rw [hout]; dsimp only [varNodeStep]; exact hpart.2.1 tb.val hbn
          have hp_F' := (hmono1F.emitted_eq k tb.val (by rw [hnext, hnid_out.1]; omega) (by rw [hnext, hout_b]; rfl)).1
          rw [hnext, hpar_m] at hp_F'
          have hlt_m : mres.2.2.parentOf k tb.val < mres.2.2.nextId k := by
            cases h0 : prev.2.emittedAt k tb.val with
            | some e₀ =>
              have hlt0 : tb.val < prev.2.nextId k := by
                by_contra hge; rw [hinv.fresh k tb.val (by dsimp only [prev] at hge; omega)] at h0; cases h0
              rw [(hms.emitted_pres k tb.val hlt0 (by rw [h0]; rfl)).1]
              exact lt_of_lt_of_le (hinv.emitted_prop k tb.val e₀ hlt0 h0).2.2.1 (hms.nextId_le k)
            | none =>
              exact (hms.em_parent k tb.val ((hms.newly_emitted k tb.val htb_lt_m).mp ⟨hm_em, fun _ => h0⟩)).2.1
          rw [hp_val] at hp_F'; omega

/-- At a variable macro-step `π s = Sum.inl x`, every aux emitted in `out.emNode` witnesses
`1 ≤ w ∧ 1 ≤ Fintype.card K` and has elimination degree `≤ w + 1`. -/
theorem var_emNode_elimDegree_le {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {hI : I.Valid} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {s : Fin (Fintype.card (V ⊕ K))} {w : ℕ}
    (hw : elimWidth (hubGraph I) π ≤ w)
    (x : V) (hv : π s = Sum.inl x)
    {h : K} {t : ℕ}
    (hmem : (h, t) ∈ (rawMacroStep I π policy s (runRawEGLState I π policy s.val).1
      (runRawEGLState I π policy s.val).2).emNode)
    (a : AuxVar (finalizeLifting I hI π policy)) (ha1 : a.1 = h) (ha2 : a.2.1.val = t) :
    1 ≤ w ∧ 1 ≤ Fintype.card K ∧
    elimDegree (liftedGraph I (finalizeLifting I hI π policy))
      (finalizeOrdering I hI π policy)
      ((finalizeOrdering I hI π policy).symm (Sum.inr a)) ≤ w + 1 := by
  classical
  let L := finalizeLifting I hI π policy
  let π' := finalizeOrdering I hI π policy
  let prev := runRawEGLState I π policy s.val
  let adjPs := prev.1.filter (fun p => π s ∈ p.boundary)
  let mres := rawMergeRes I π policy s prev.1 prev.2
  let out := rawMacroStep I π policy s prev.1 prev.2
  let stF := (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hinv1 := runRawEGLState_inv I hI π policy (s.val + 1) s.isLt
  have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
  have hmono1F := runRawEGLState_mono I hI π policy s.isLt le_rfl
  have hnext : (runRawEGLState I π policy (s.val + 1)).2 = out.st' := by
    dsimp only [runRawEGLState, out, prev]; simp only [s.isLt, ↓reduceDIte, Fin.eta]
  have hpost := rawMacroStep_post_inl I π policy s hinv x hv
  have hms := rawMacroStep_mergeSummary I π policy s hinv
  have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
  have hacc'_card : out.acc'.boundary.card ≤ w :=
    (rawMacroStep_acc'_boundary_card_le I hI π policy s).trans hw
  have hacc'_eq : out.acc'.boundary = (mres.1.boundary ∪ rawUnelimNbrs I π s).erase (π s) :=
    rawMacroStep_acc'_boundary_eq I π policy s
  have hvspec := foldl_varNodeStep_spec I π s x mres.1.sums (Finset.univ : Finset K).toList
    (Finset.nodup_toList _) mres.1.sums [] mres.2.2
  let keyV : K → List (K × ℕ) := fun k =>
    if ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i then
      match mres.1.sums k with | some na => [(k, na)] | none => []
    else []
  have hem_eq : out.emNode = (Finset.univ : Finset K).toList.flatMap keyV := by
    dsimp only [out]; rw [hout]; dsimp only [varNodeStep]; rw [hvspec.1, List.nil_append]
    congr 1; funext k; dsimp only [keyV]; split_ifs <;> rfl
  rcases a with ⟨ah, ⟨at_, hne_a⟩⟩; dsimp only at ha1 ha2; subst ha1
  let a : AuxVar L := ⟨ah, ⟨at_, hne_a⟩⟩
  have hmem_v : (ah, t) ∈ (Finset.univ : Finset K).toList.flatMap keyV := hem_eq ▸ hmem
  have hah_info : (∃ i : Fin (I.terms ah).length, isActiveTermAt I π s x ah i) ∧ mres.1.sums ah = some t := by
    rcases List.mem_flatMap.mp hmem_v with ⟨k, _, hk⟩
    dsimp only [keyV] at hk; split_ifs at hk with hact_k
    · cases hs0 : mres.1.sums k with
      | none => simp [hs0] at hk
      | some na =>
        simp only [hs0, List.mem_singleton, Prod.mk.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩; exact ⟨hact_k, hs0⟩
    · simp at hk
  have hw_pos : 1 ≤ w := by
    rcases hah_info.1 with ⟨i, hxi, hlt_h, _⟩
    have hmem_b : Sum.inr ah ∈ out.acc'.boundary := by
      rw [hacc'_eq, hv, Finset.mem_erase, Finset.mem_union]
      refine ⟨Sum.inr_ne_inl, Or.inr ?_⟩
      simp only [rawUnelimNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hv]
      exact ⟨hlt_h, (I.terms ah).get i, List.get_mem _ _, hxi⟩
    exact le_trans (Finset.card_pos.mpr ⟨Sum.inr ah, hmem_b⟩) hacc'_card
  refine ⟨hw_pos, Fintype.card_pos_iff.mpr ⟨ah⟩, ?_⟩
  have hadj_ne : adjPs ≠ [] := by
    intro hnil
    have : mres.1.sums ah = none := by dsimp only [mres, rawMergeRes]; simp [adjPs, hnil]
    rw [hah_info.2] at this; cases this
  set t_tree := policy.buildTree (π s) adjPs hadj_ne
  have hmres_none : mres = evalMergeTree s.val none t_tree prev.2 := by
    have h1 := rawMergeRes_eq_of_ne I π policy s prev.1 prev.2 hadj_ne
    rw [show mres = rawMergeRes I π policy s prev.1 prev.2 from rfl, h1]
    change evalMergeTree s.val
      (match π s with | Sum.inr hc => if policy.closeAtHub then some hc else none | Sum.inl _ => none)
      t_tree prev.2 = evalMergeTree s.val none t_tree prev.2
    rw [hv]
  have hperm := policy.leaves_perm (π s) adjPs hadj_ne
  have hmem_t : ∀ p ∈ t_tree.leaves, p ∈ prev.1 := fun p hp => (List.mem_filter.mp (hperm.subset hp)).1
  have hdisj_v : t_tree.leaves.Pairwise (fun p₁ p₂ => Disjoint p₁.verts p₂.verts) :=
    (hperm.pairwise_iff (fun {_ _} h => h.symm)).mpr (hinv.hub.verts_disjoint.filter _)
  have hdisj_s : t_tree.leaves.Pairwise (fun p₁ p₂ =>
      ∀ k n₁ n₂, p₁.sums k = some n₁ → p₂.sums k = some n₂ → n₁ ≠ n₂) :=
    (hperm.pairwise_iff (fun {_ _} h k n₁ n₂ h1 h2 => (h k n₂ n₁ h2 h1).symm)).mpr (hinv.sums_disjoint.filter _)
  have hbounds_t : ∀ p ∈ t_tree.leaves, ∀ k n, p.sums k = some n →
      n < prev.2.nextId k ∧ prev.2.emittedAt k n = none :=
    fun p hp k n hn => ⟨(hinv.sums_prop p (hmem_t p hp) k n hn).1, (hinv.sums_prop p (hmem_t p hp) k n hn).2.1⟩
  have hmres_le_out : ∀ k, mres.2.2.nextId k ≤ out.st'.nextId k := by
    intro k; dsimp only [out]; rw [hout]; dsimp only [varNodeStep]
    have hvk := hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))
    by_cases hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i
    · rw [(hvk.1 hact).2.1]; exact Nat.le_succ _
    · rw [(hvk.2 hact).2.1]
  have hem_mres_out : ∀ k u, u < mres.2.2.nextId k → (mres.2.2.emittedAt k u).isSome →
      out.st'.parentOf k u = mres.2.2.parentOf k u ∧ out.st'.emittedAt k u = mres.2.2.emittedAt k u := by
    intro k u hu hcs; dsimp only [out]; rw [hout]; dsimp only [varNodeStep]
    have hvk := hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))
    by_cases hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i
    · have hp := (hvk.1 hact).2.2.2.2.2
      cases hm0 : mres.1.sums k with
      | none => rw [hm0] at hp; exact ⟨congrFun hp.1 u, congrFun hp.2 u⟩
      | some na =>
        rw [hm0] at hp
        have hne : u ≠ na := fun hEq => by subst hEq; rw [(hms.out_sum_prop k u hm0).2.1] at hcs; simp at hcs
        exact ⟨hp.2.1 u hne, hp.2.2.2 u hne⟩
    · exact ⟨congrFun (hvk.2 hact).2.2.1 u, congrFun (hvk.2 hact).2.2.2.2.2 u⟩
  have hcr_mres_out : ∀ k u, u < mres.2.2.nextId k → out.st'.createdAt k u = mres.2.2.createdAt k u := by
    intro k u hu; dsimp only [out]; rw [hout]; dsimp only [varNodeStep]
    have hvk := hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))
    by_cases hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i
    · exact (hvk.1 hact).2.2.2.1 u (Nat.ne_of_lt hu)
    · exact congrFun (hvk.2 hact).2.2.2.2.1 u
  have hctx : SubtreeCtx I hI π policy s t_tree prev.2 := by
    refine ⟨hmem_t, hdisj_v, hdisj_s, fun _ => le_rfl, fun _ _ _ h => h, hbounds_t, hinv.fresh,
      fun k => by rw [← hmres_none],
      fun k => by rw [← hmres_none]; exact (hmres_le_out k).trans (by rw [← hnext]; exact hmono1F.nextId_le k),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro k u hu hcs
      rw [← hmres_none] at hu hcs ⊢
      have ho := hem_mres_out k u hu hcs
      have hF := hmono1F.emitted_eq k u (by rw [hnext]; exact lt_of_lt_of_le hu (hmres_le_out k)) (by rw [hnext, ho.2]; exact hcs)
      rw [hnext] at hF; exact ⟨hF.1.trans ho.1, hF.2.trans ho.2⟩
    · intro k u hu
      rw [← hmres_none] at hu ⊢
      have hF := hmono1F.createdAt_eq k u (by rw [hnext]; exact lt_of_lt_of_le hu (hmres_le_out k))
      rw [hnext] at hF; exact hF.trans (hcr_mres_out k u hu)
    · intro k u hge hlt heq
      change u < (evalMergeTree s.val none t_tree prev.2).2.2.nextId k at hlt; rw [← hmres_none] at hlt
      change u = stF.rootOf k at heq
      have hne_s : (π.symm (Sum.inr k)).val ≠ s.val := fun hEq => by
        have hfin : π.symm (Sum.inr k) = s := Fin.ext hEq
        exact Sum.inr_ne_inl (by rw [← hv, ← hfin, π.apply_symm_apply])
      have hcr_rt : stF.createdAt k (stF.rootOf k) = (π.symm (Sum.inr k)).val := (hinvF.hub_done k (π.symm (Sum.inr k)).isLt).2.2.2
      have hcr_u : stF.createdAt k u = s.val := by
        have hF := hmono1F.createdAt_eq k u (by rw [hnext]; exact lt_of_lt_of_le hlt (hmres_le_out k))
        rw [hnext] at hF; exact hF.trans (hpost.created_new k u hge (lt_of_lt_of_le hlt (hmres_le_out k)))
      rw [← heq] at hcr_rt; omega
    · intro k u hu heq
      change (evalMergeTree s.val none t_tree prev.2).1.sums k = some u at hu; rw [← hmres_none] at hu
      change u = stF.rootOf k at heq
      have hlt : u < mres.2.2.nextId k := (hms.out_sum_prop k u hu).1
      have hne_s : (π.symm (Sum.inr k)).val ≠ s.val := fun hEq => by
        have hfin : π.symm (Sum.inr k) = s := Fin.ext hEq
        exact Sum.inr_ne_inl (by rw [← hv, ← hfin, π.apply_symm_apply])
      have hnot_lt : ¬ (π.symm (Sum.inr k)).val < s.val := by
        intro hlt_k
        rcases (hms.sums_open k (Or.inl (by simp [hv]))).mp (by rw [hu]; rfl) with ⟨p, hp, hps⟩
        have hpb := (hinv.carry_iff p (List.mem_filter.mp hp).1 k).mpr hps
        have := ((hinv.hub.boundary_iff p (List.mem_filter.mp hp).1 _).mp hpb).1; omega
      have hge_rt : out.st'.nextId k ≤ stF.rootOf k := by
        have hhd := hinvF.hub_done k (π.symm (Sum.inr k)).isLt
        by_contra hlt_rt
        have hcr := hmono1F.createdAt_eq k (stF.rootOf k) (by rw [hnext]; omega)
        have hlt_c := hinv1.created_lt k (stF.rootOf k) (by rw [hnext]; omega)
        rw [hnext] at hcr hlt_c; rw [hhd.2.2.2] at hcr; omega
      have hlt_out := lt_of_lt_of_le hlt (hmres_le_out k); omega
    · intro k p c hge hlt hcl hce hcp
      rw [← hmres_none] at hlt ⊢
      exact mres_child_of_new I hI π policy s k p c hge hlt hcl hce hcp
  obtain ⟨ks_pre, ks_post, hks_eq⟩ := List.append_of_mem (Finset.mem_toList.mpr (Finset.mem_univ ah))
  have hks_nd : (ks_pre ++ ah :: ks_post).Nodup := hks_eq ▸ Finset.nodup_toList _
  have hpre_ne_h : ah ∉ ks_pre := fun hm => (List.nodup_append.mp hks_nd).2.2 ah hm ah List.mem_cons_self rfl
  let em_cur : List (K × ℕ) := ks_pre.flatMap keyV ++ [(ah, t)]
  let em_rem : List (K × ℕ) := ks_post.flatMap keyV
  have hem_split : out.emNode = em_cur ++ em_rem := by
    rw [hem_eq, hks_eq, List.flatMap_append, List.flatMap_cons]
    dsimp only [em_cur, em_rem, keyV]
    simp [hah_info.1, hah_info.2, List.append_assoc]
  obtain ⟨suf, hraw_step⟩ := rawPrefixEmit_split_step I π policy s
  have hstep_em : rawStepEmit I π policy s = (mres.2.1 ++ out.emNode).map Sum.inr ++ [Sum.inl x] := by
    dsimp only [rawStepEmit, out, mres]; rw [hout]
  have hraw_sp : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
      ((rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ mres.2.1.map Sum.inr) ++ em_cur.map Sum.inr) ++
      (em_rem.map Sum.inr ++ [Sum.inl x] ++ suf) := by
    rw [hraw_step, hstep_em, hem_split]; simp [List.append_assoc]
  have hmem_cur : ∀ k u, (k, u) ∈ em_cur →
      (k ∈ ks_pre ∨ k = ah) ∧ (∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i) ∧ mres.1.sums k = some u := by
    intro k u hku
    rcases List.mem_append.mp hku with hpre | h1
    · rcases List.mem_flatMap.mp hpre with ⟨k', hk', hk_em⟩
      dsimp only [keyV] at hk_em; split_ifs at hk_em with hact_k
      · cases hs0 : mres.1.sums k' with
        | none => simp [hs0] at hk_em
        | some na =>
          simp only [hs0, List.mem_singleton, Prod.mk.injEq] at hk_em
          rcases hk_em with ⟨rfl, rfl⟩; exact ⟨Or.inl hk', hact_k, hs0⟩
      · simp at hk_em
    · simp only [List.mem_singleton, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩; exact ⟨Or.inr rfl, hah_info.1, hah_info.2⟩
  have hcur_iff : ∀ k u, (k, u) ∈ em_cur ↔
      (k ∈ ks_pre ∨ k = ah) ∧ (∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i) ∧ mres.1.sums k = some u := by
    intro k u
    refine ⟨hmem_cur k u, ?_⟩
    rintro ⟨hkh, hact_k, hsum_k⟩
    rcases hkh with hk_pre | rfl
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, hk_pre, by dsimp only [keyV]; simp [hact_k, hsum_k]⟩)
    · have : u = t := Option.some.inj (hsum_k.symm.trans hah_info.2)
      subst this; exact List.mem_append_right _ List.mem_cons_self
  have hpre_em : ∀ z ∈ rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ mres.2.1.map Sum.inr,
      match z with
      | Sum.inl v => (π.symm (Sum.inl v)).val < s.val
      | Sum.inr (k, u) => u < mres.2.2.nextId k ∧ (mres.2.2.emittedAt k u).isSome := by
    intro z hz
    rcases List.mem_append.mp hz with h0 | hm
    · have hmem0 := (hinv.em_mem z).mp h0
      cases z with
      | inl v => exact hmem0
      | inr ku =>
        rcases ku with ⟨k, u⟩
        exact ⟨lt_of_lt_of_le hmem0.1 (hms.nextId_le k), (hms.emitted_pres k u hmem0.1 hmem0.2).2 ▸ hmem0.2⟩
    · rcases List.mem_map.mp hm with ⟨⟨k, u⟩, hku, rfl⟩
      have hp := hms.em_parent k u hku; have hlt := lt_trans hp.1 hp.2.1
      exact ⟨hlt, by rw [((hms.newly_emitted k u hlt).mpr hku).1]; rfl⟩
  let Comp : Set (V ⊕ AuxVar L) :=
    subtreeInterior I hI π policy s t_tree prev.2 ∪
    { z | ∃ b : AuxVar L, z = Sum.inr b ∧ (b.1, b.2.1.val) ∈ em_cur }
  let Bvars : Finset V := insert x (varPart out.acc'.boundary)
  let Baux : Finset (V ⊕ AuxVar L) := Finset.univ.filter (fun z =>
    match z with
    | Sum.inl _ => false
    | Sum.inr b =>
        decide (((b.1, b.2.1.val) ∉ em_cur ∧ mres.1.sums b.1 = some b.2.1.val) ∨
          ((b.1 ∈ ks_pre ∨ b.1 = ah) ∧ (∃ i : Fin (I.terms b.1).length, isActiveTermAt I π s x b.1 i) ∧
            (mres.1.sums b.1).isSome ∧ b.2.1.val = mres.2.2.nextId b.1)))
  let Bsep : Finset (V ⊕ AuxVar L) := Bvars.image Sum.inl ∪ Baux
  have hdeg : elimDegree (liftedGraph I L) π' (π'.symm (Sum.inr a)) ≤ Bsep.card := by
    refine elimDegree_le_of_separator (liftedGraph I L) π' (π'.symm (Sum.inr a)) Comp Bsep
      (by rw [π'.apply_symm_apply]; exact Or.inr ⟨a, rfl, by
        change (ah, at_.val) ∈ em_cur; rw [ha2]; exact List.mem_append_right _ List.mem_cons_self⟩) ?_ ?_ ?_
    · intro z hz
      rw [π'.apply_symm_apply]
      by_cases hza : z = Sum.inr a
      · exact Or.inl hza
      · right
        have hraw_pre : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
            ((rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ mres.2.1.map Sum.inr) ++
              (ks_pre.flatMap keyV).map Sum.inr) ++
            (Sum.inr (ah, t) :: (em_rem.map Sum.inr ++ [Sum.inl x] ++ suf)) := by
          rw [hraw_sp]; dsimp only [em_cur]; simp [List.append_assoc]
        refine symm_lt_of_rawSplit hraw_pre ?_ (by change Sum.inr (ah, at_.val) ∈ _; rw [ha2]; exact List.mem_cons_self)
        rcases hz with hz_int | ⟨b, rfl, hmb⟩
        · apply List.mem_append_left
          rcases subtreeInterior_toRawItem_mem hctx hz_int with h0 | hm
          · exact List.mem_append_left _ h0
          · exact List.mem_append_right _ (by rw [hmres_none]; exact hm)
        · apply List.mem_append_right
          rcases List.mem_append.mp hmb with hpre | h1
          · exact List.mem_map.mpr ⟨(b.1, b.2.1.val), hpre, rfl⟩
          · exfalso
            simp only [List.mem_singleton, Prod.mk.injEq] at h1
            rcases b with ⟨bk, ⟨bt, hbn⟩⟩; dsimp only at h1; rcases h1 with ⟨rfl, hbt⟩
            exact hza (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext (hbt.trans ha2.symm))))))
    · intro b hb
      refine symm_lt_of_rawSplit hraw_sp (List.mem_append_right _ (List.mem_map.mpr ⟨(ah, t),
        List.mem_append_right _ List.mem_cons_self, by change Sum.inr (ah, t) = Sum.inr (ah, at_.val); rw [ha2]⟩)) ?_
      refine toRawItem_mem_right_of_not_left hraw_sp fun hbad => ?_
      rw [List.mem_append] at hbad
      rcases Finset.mem_union.mp hb with hbv | hba
      · rcases Finset.mem_image.mp hbv with ⟨v, hv_b, rfl⟩
        have hv_ge : s.val ≤ (π.symm (Sum.inl v)).val := by
          rcases Finset.mem_insert.mp hv_b with rfl | hv_o
          · rw [← hv, π.symm_apply_apply]
          · rw [hacc'_eq, mem_varPart_iff, Finset.mem_erase, Finset.mem_union] at hv_o
            rcases hv_o.2 with hbm | hbu
            · rcases (hms.boundary_iff _).mp hbm with ⟨p, hp, hpb⟩
              exact ((hinv.hub.boundary_iff p (List.mem_filter.mp hp).1 _).mp hpb).1
            · simp only [rawUnelimNbrs, Finset.mem_filter] at hbu; exact Nat.le_of_lt hbu.2.1
        rcases hbad with hpre | hcur
        · have := hpre_em (Sum.inl v) hpre; omega
        · rcases List.mem_map.mp hcur with ⟨_, _, hEq⟩; exact Sum.inl_ne_inr hEq.symm
      · simp only [Baux, Finset.mem_filter, Finset.mem_univ, true_and] at hba
        cases b with
        | inl _ => simp at hba
        | inr b' =>
          simp only [decide_eq_true_eq] at hba
          rcases hbad with hpre | hcur
          · have hp := hpre_em (Sum.inr (b'.1, b'.2.1.val)) hpre; dsimp only at hp
            rcases hba with ⟨_, hsum⟩ | ⟨_, _, _, hnid⟩
            · rw [(hms.out_sum_prop b'.1 b'.2.1.val hsum).2.1] at hp; simp at hp
            · omega
          · rcases List.mem_map.mp hcur with ⟨ku, hku, hEq⟩
            have hku' : (b'.1, b'.2.1.val) ∈ em_cur := (Sum.inr.inj hEq) ▸ hku
            rcases hba with ⟨hnot, _⟩ | ⟨_, _, _, hnid⟩
            · exact hnot hku'
            · have hsum := (hmem_cur b'.1 b'.2.1.val hku').2.2
              have hlt : b'.2.1.val < mres.2.2.nextId b'.1 := (hms.out_sum_prop b'.1 b'.2.1.val hsum).1
              omega
    · intro z hz w hadj
      have hreg_to_CB : ∀ y, y ∈ subtreeRegion I hI π policy s t_tree prev.2 → y ∈ Comp ∨ y ∈ Bsep := by
        intro y hy
        by_cases hyo : y ∈ subtreeOpenAux I hI π policy s t_tree prev.2
        · rcases (mem_subtreeOpenAux_iff I hI π policy s t_tree prev.2 _).mp hyo with ⟨b, rfl, hsum⟩
          rw [← hmres_none] at hsum
          by_cases hmc : (b.1, b.2.1.val) ∈ em_cur
          · exact Or.inl (Or.inr ⟨b, rfl, hmc⟩)
          · exact Or.inr (Finset.mem_union_right _ (by simp [Baux, hmc, hsum]))
        · exact Or.inl (Or.inl ⟨hy, hyo⟩)
      have hvt_to_Bvars : ∀ v ∈ varPart t_tree.boundary, v ∈ Bvars := by
        intro v hvt
        by_cases hvx : v = x
        · exact hvx ▸ Finset.mem_insert_self x _
        · refine Finset.mem_insert_of_mem ?_
          rw [hacc'_eq, hv, mem_varPart_iff, Finset.mem_erase, Finset.mem_union]
          refine ⟨fun hEq => hvx (Sum.inl.inj hEq), Or.inl ?_⟩
          rw [hmres_none, evalMergeTree_boundary_eq]; exact mem_varPart_iff.mp hvt
      rcases hz with hz_int | ⟨b, rfl, hmb⟩
      · rcases pieceClosed_subtree hctx hz_int hadj with hw1 | hw2 | ⟨v, hvt, rfl⟩
        · exact Or.inl (Or.inl hw1)
        · exact hreg_to_CB w (subtreeOpenAux_subset_region hctx hw2)
        · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hvt_to_Bvars v hvt, rfl⟩))
      · rcases hmem_cur b.1 b.2.1.val hmb with ⟨hb_kh, hb_act, hb_sum⟩
        have hb_open : Sum.inr b ∈ subtreeOpenAux I hI π policy s t_tree prev.2 :=
          (mem_subtreeOpenAux_iff I hI π policy s t_tree prev.2 _).mpr ⟨b, rfl, by rw [← hmres_none]; exact hb_sum⟩
        rcases pieceClosed_region hctx (subtreeOpenAux_subset_region hctx hb_open) hadj with
          hw_reg | ⟨v, hvt, rfl⟩ | ⟨k, tz, hnez, heq_b, _, hw_cl⟩
        · exact hreg_to_CB w hw_reg
        · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hvt_to_Bvars v hvt, rfl⟩))
        · have heq' : b = ⟨k, ⟨tz, hnez⟩⟩ := Sum.inr.inj heq_b; subst heq'
          have hvk := (hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))).1 hb_act
          have hpar_val : ((L.tree k).parent tz).val = mres.2.2.nextId k := by
            have hpL := (finalizeLifting_parent_of_ne_root I hI π policy k tz hnez).1
            have hpart := hvk.2.2.2.2.2; rw [hb_sum] at hpart
            have hlt_out : tz.val < out.st'.nextId k := lt_of_lt_of_le (hms.out_sum_prop k tz.val hb_sum).1 (hmres_le_out k)
            have hem_out : out.st'.emittedAt k tz.val = some s.val := by
              dsimp only [out]; rw [hout]; dsimp only [varNodeStep]; exact hpart.2.2.1
            have hpar_out : out.st'.parentOf k tz.val = mres.2.2.nextId k := by
              dsimp only [out]; rw [hout]; dsimp only [varNodeStep]; exact hpart.1
            have hF := (hmono1F.emitted_eq k tz.val (by rw [hnext]; exact hlt_out) (by rw [hnext, hem_out]; rfl)).1
            rw [hnext, hpar_out] at hF; exact hpL.trans hF
          rcases varStep_newNode_clique_neighbors I hI π policy s x hv k hb_act hpar_val w hw_cl with
            ⟨v, rfl, hv_or⟩ | ⟨b', rfl, hb1', hb_or⟩
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,
              hv_or.elim (fun h => h ▸ Finset.mem_insert_self x _) Finset.mem_insert_of_mem, rfl⟩))
          · rcases b' with ⟨k', ⟨tb, hnb⟩⟩; dsimp only at hb1' hb_or; subst k'
            rcases hb_or with hnid | hsum_b'
            · right; refine Finset.mem_union_right _ ?_
              simp only [Baux, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
              exact Or.inr ⟨hb_kh, hb_act, by rw [hb_sum]; rfl, hnid⟩
            · left; exact Or.inr ⟨⟨k, ⟨tb, hnb⟩⟩, rfl, (hcur_iff k tb.val).mpr ⟨hb_kh, hb_act, hsum_b'⟩⟩
  refine hdeg.trans (le_trans ?_ (Nat.add_le_add_right hacc'_card 1))
  have hBsep_le : Bsep.card ≤ Bvars.card + Baux.card := by
    have h1 := Finset.card_union_le (Bvars.image Sum.inl) Baux
    rwa [Finset.card_image_of_injective _ Sum.inl_injective] at h1
  have hBvars_le : Bvars.card ≤ (varPart out.acc'.boundary).card + 1 := Finset.card_insert_le _ _
  have hBaux_in_H : ∀ z ∈ Baux, ∃ b : AuxVar L, z = Sum.inr b ∧ b.1 ∈ hubPart out.acc'.boundary := by
    intro z hz
    simp only [Baux, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    cases z with
    | inl _ => simp at hz
    | inr b =>
      simp only [decide_eq_true_eq] at hz
      refine ⟨b, rfl, ?_⟩
      rw [hacc'_eq, hv, mem_hubPart_iff, Finset.mem_erase, Finset.mem_union]
      refine ⟨Sum.inr_ne_inl, Or.inl ?_⟩
      have hopen : (mres.1.sums b.1).isSome := by
        rcases hz with ⟨_, hsum⟩ | ⟨_, _, hsome, _⟩
        · rw [hsum]; rfl
        · exact hsome
      rcases (hms.sums_open b.1 (Or.inl (by simp [hv]))).mp hopen with ⟨p, hp, hps⟩
      exact (hms.boundary_iff _).mpr ⟨p, hp, (hinv.carry_iff p (List.mem_filter.mp hp).1 b.1).mpr hps⟩
  have hBaux_le : Baux.card ≤ (hubPart out.acc'.boundary).card := by
    have hsum := card_aux_le_sum_fiber Baux (hubPart out.acc'.boundary) (fun _ => 1) hBaux_in_H fun k _ => by
      refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ => ?_
      simp only [Baux, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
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
            rcases hz₁.1 with ⟨hnot1, hs1⟩ | ⟨hkh1, hact1, _, hnid1⟩
            · rcases hz₂.1 with ⟨_, hs2⟩ | ⟨hkh2, hact2, _, _⟩
              · exact Option.some.inj (hs1.symm.trans hs2)
              · exact absurd ((hcur_iff k t₁.val).mpr ⟨hkh2, hact2, hs1⟩) hnot1
            · rcases hz₂.1 with ⟨hnot2, hs2⟩ | ⟨_, _, _, hnid2⟩
              · exact absurd ((hcur_iff k t₂.val).mpr ⟨hkh1, hact1, hs2⟩) hnot2
              · exact hnid1.trans hnid2.symm
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext heq_t))))
    simpa using hsum
  have hacc_split := card_eq_card_varPart_add_hubPart out.acc'.boundary
  omega

/-- At a variable macro-step `π s = Sum.inl x`, the eliminated variable `Sum.inl x` has
elimination degree `≤ w`. -/
theorem var_vertex_elimDegree_le {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {hI : I.Valid} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {s : Fin (Fintype.card (V ⊕ K))} {w : ℕ}
    (hw : elimWidth (hubGraph I) π ≤ w)
    (x : V) (hv : π s = Sum.inl x) :
    elimDegree (liftedGraph I (finalizeLifting I hI π policy))
      (finalizeOrdering I hI π policy)
      ((finalizeOrdering I hI π policy).symm (Sum.inl x)) ≤ w := by
  classical
  let L := finalizeLifting I hI π policy
  let π' := finalizeOrdering I hI π policy
  let prev := runRawEGLState I π policy s.val
  let adjPs := prev.1.filter (fun p => π s ∈ p.boundary)
  let mres := rawMergeRes I π policy s prev.1 prev.2
  let out := rawMacroStep I π policy s prev.1 prev.2
  let stF := (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hinv1 := runRawEGLState_inv I hI π policy (s.val + 1) s.isLt
  have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
  have hmono0F := runRawEGLState_mono I hI π policy (Nat.le_of_lt s.isLt) le_rfl
  have hmono1F := runRawEGLState_mono I hI π policy s.isLt le_rfl
  have hnext : (runRawEGLState I π policy (s.val + 1)).2 = out.st' := by
    dsimp only [runRawEGLState, out, prev]; simp only [s.isLt, ↓reduceDIte, Fin.eta]
  have hnext1 : (runRawEGLState I π policy (s.val + 1)).1 = out.nextPieces := by
    dsimp only [runRawEGLState, out, prev]; simp only [s.isLt, ↓reduceDIte, Fin.eta]
  have hpost := rawMacroStep_post_inl I π policy s hinv x hv
  have hms := rawMacroStep_mergeSummary I π policy s hinv
  have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
  have hacc'_card : out.acc'.boundary.card ≤ w :=
    (rawMacroStep_acc'_boundary_card_le I hI π policy s).trans hw
  have hacc'_eq : out.acc'.boundary = (mres.1.boundary ∪ rawUnelimNbrs I π s).erase (π s) :=
    rawMacroStep_acc'_boundary_eq I π policy s
  have hvspec := foldl_varNodeStep_spec I π s x mres.1.sums (Finset.univ : Finset K).toList
    (Finset.nodup_toList _) mres.1.sums [] mres.2.2
  have hstep_em : rawStepEmit I π policy s = (mres.2.1 ++ out.emNode).map Sum.inr ++ [Sum.inl x] := by
    dsimp only [rawStepEmit, out, mres]; rw [hout]
  obtain ⟨suf, hraw_step⟩ := rawPrefixEmit_split_step I π policy s
  have hraw_sp : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
      ((rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ (mres.2.1 ++ out.emNode).map Sum.inr) ++ [Sum.inl x]) ++ suf := by
    rw [hraw_step, hstep_em]; simp [List.append_assoc]
  have hmres_le_out : ∀ k, mres.2.2.nextId k ≤ out.st'.nextId k := by
    intro k; dsimp only [out]; rw [hout]; dsimp only [varNodeStep]
    have hvk := hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))
    by_cases hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i
    · rw [(hvk.1 hact).2.1]; exact Nat.le_succ _
    · rw [(hvk.2 hact).2.1]
  have hem_mres_out : ∀ k u, u < mres.2.2.nextId k → (mres.2.2.emittedAt k u).isSome →
      out.st'.parentOf k u = mres.2.2.parentOf k u ∧ out.st'.emittedAt k u = mres.2.2.emittedAt k u := by
    intro k u hu hcs; dsimp only [out]; rw [hout]; dsimp only [varNodeStep]
    have hvk := hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))
    by_cases hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i
    · have hp := (hvk.1 hact).2.2.2.2.2
      cases hm0 : mres.1.sums k with
      | none => rw [hm0] at hp; exact ⟨congrFun hp.1 u, congrFun hp.2 u⟩
      | some na =>
        rw [hm0] at hp
        have hne : u ≠ na := fun hEq => by subst hEq; rw [(hms.out_sum_prop k u hm0).2.1] at hcs; simp at hcs
        exact ⟨hp.2.1 u hne, hp.2.2.2 u hne⟩
    · exact ⟨congrFun (hvk.2 hact).2.2.1 u, congrFun (hvk.2 hact).2.2.2.2.2 u⟩
  have hcr_mres_out : ∀ k u, u < mres.2.2.nextId k → out.st'.createdAt k u = mres.2.2.createdAt k u := by
    intro k u hu; dsimp only [out]; rw [hout]; dsimp only [varNodeStep]
    have hvk := hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))
    by_cases hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i
    · exact (hvk.1 hact).2.2.2.1 u (Nat.ne_of_lt hu)
    · exact congrFun (hvk.2 hact).2.2.2.2.1 u
  have hctx_of_ne : ∀ hne : adjPs ≠ [], SubtreeCtx I hI π policy s (policy.buildTree (π s) adjPs hne) prev.2 := by
    intro hne
    set t_tree := policy.buildTree (π s) adjPs hne
    have hmres_none : mres = evalMergeTree s.val none t_tree prev.2 := by
      have h1 := rawMergeRes_eq_of_ne I π policy s prev.1 prev.2 hne
      rw [show mres = rawMergeRes I π policy s prev.1 prev.2 from rfl, h1]
      change evalMergeTree s.val
        (match π s with | Sum.inr hc => if policy.closeAtHub then some hc else none | Sum.inl _ => none)
        t_tree prev.2 = evalMergeTree s.val none t_tree prev.2
      rw [hv]
    have hperm := policy.leaves_perm (π s) adjPs hne
    have hmem_t : ∀ p ∈ t_tree.leaves, p ∈ prev.1 := fun p hp => (List.mem_filter.mp (hperm.subset hp)).1
    refine ⟨hmem_t,
      (hperm.pairwise_iff (fun {_ _} h => h.symm)).mpr (hinv.hub.verts_disjoint.filter _),
      (hperm.pairwise_iff (fun {_ _} h k n₁ n₂ h1 h2 => (h k n₂ n₁ h2 h1).symm)).mpr (hinv.sums_disjoint.filter _),
      fun _ => le_rfl, fun _ _ _ h => h,
      fun p hp k n hn => ⟨(hinv.sums_prop p (hmem_t p hp) k n hn).1, (hinv.sums_prop p (hmem_t p hp) k n hn).2.1⟩,
      hinv.fresh, fun k => by rw [← hmres_none],
      fun k => by rw [← hmres_none]; exact (hmres_le_out k).trans (by rw [← hnext]; exact hmono1F.nextId_le k),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro k u hu hcs; rw [← hmres_none] at hu hcs ⊢
      have ho := hem_mres_out k u hu hcs
      have hF := hmono1F.emitted_eq k u (by rw [hnext]; exact lt_of_lt_of_le hu (hmres_le_out k)) (by rw [hnext, ho.2]; exact hcs)
      rw [hnext] at hF; exact ⟨hF.1.trans ho.1, hF.2.trans ho.2⟩
    · intro k u hu; rw [← hmres_none] at hu ⊢
      have hF := hmono1F.createdAt_eq k u (by rw [hnext]; exact lt_of_lt_of_le hu (hmres_le_out k))
      rw [hnext] at hF; exact hF.trans (hcr_mres_out k u hu)
    · intro k u hge hlt heq
      change u < (evalMergeTree s.val none t_tree prev.2).2.2.nextId k at hlt; rw [← hmres_none] at hlt
      change u = stF.rootOf k at heq
      have hne_s : (π.symm (Sum.inr k)).val ≠ s.val := fun hEq => by
        have hfin : π.symm (Sum.inr k) = s := Fin.ext hEq
        exact Sum.inr_ne_inl (by rw [← hv, ← hfin, π.apply_symm_apply])
      have hcr_rt : stF.createdAt k (stF.rootOf k) = (π.symm (Sum.inr k)).val := (hinvF.hub_done k (π.symm (Sum.inr k)).isLt).2.2.2
      have hcr_u : stF.createdAt k u = s.val := by
        have hF := hmono1F.createdAt_eq k u (by rw [hnext]; exact lt_of_lt_of_le hlt (hmres_le_out k))
        rw [hnext] at hF; exact hF.trans (hpost.created_new k u hge (lt_of_lt_of_le hlt (hmres_le_out k)))
      rw [← heq] at hcr_rt; omega
    · intro k u hu heq
      change (evalMergeTree s.val none t_tree prev.2).1.sums k = some u at hu; rw [← hmres_none] at hu
      change u = stF.rootOf k at heq
      have hlt : u < mres.2.2.nextId k := (hms.out_sum_prop k u hu).1
      have hne_s : (π.symm (Sum.inr k)).val ≠ s.val := fun hEq => by
        have hfin : π.symm (Sum.inr k) = s := Fin.ext hEq
        exact Sum.inr_ne_inl (by rw [← hv, ← hfin, π.apply_symm_apply])
      have hnot_lt : ¬ (π.symm (Sum.inr k)).val < s.val := by
        intro hlt_k
        rcases (hms.sums_open k (Or.inl (by simp [hv]))).mp (by rw [hu]; rfl) with ⟨p, hp, hps⟩
        have hpb := (hinv.carry_iff p (List.mem_filter.mp hp).1 k).mpr hps
        have := ((hinv.hub.boundary_iff p (List.mem_filter.mp hp).1 _).mp hpb).1; omega
      have hge_rt : out.st'.nextId k ≤ stF.rootOf k := by
        have hhd := hinvF.hub_done k (π.symm (Sum.inr k)).isLt
        by_contra hlt_rt
        have hcr := hmono1F.createdAt_eq k (stF.rootOf k) (by rw [hnext]; omega)
        have hlt_c := hinv1.created_lt k (stF.rootOf k) (by rw [hnext]; omega)
        rw [hnext] at hcr hlt_c; rw [hhd.2.2.2] at hcr; omega
      have hlt_out := lt_of_lt_of_le hlt (hmres_le_out k); omega
    · intro k p c hge hlt hcl hce hcp; rw [← hmres_none] at hlt ⊢
      exact mres_child_of_new I hI π policy s k p c hge hlt hcl hce hcp
  have hemNode_iff : ∀ k u, (k, u) ∈ out.emNode ↔
      (∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i) ∧ mres.1.sums k = some u := by
    intro k u
    have heq_em : out.emNode = (Finset.univ : Finset K).toList.flatMap (fun k' =>
        if ∃ i : Fin (I.terms k').length, isActiveTermAt I π s x k' i then
          match mres.1.sums k' with | some na => [(k', na)] | none => []
        else []) := by
      dsimp only [out]; rw [hout]; dsimp only [varNodeStep]; rw [hvspec.1, List.nil_append]
      congr 1; funext k'; split_ifs <;> rfl
    rw [heq_em, List.mem_flatMap]
    constructor
    · rintro ⟨k', _, hk'⟩; split_ifs at hk' with hact
      · cases hs0 : mres.1.sums k' with
        | none => simp [hs0] at hk'
        | some na => simp only [hs0, List.mem_singleton, Prod.mk.injEq] at hk'; rcases hk' with ⟨rfl, rfl⟩; exact ⟨hact, hs0⟩
      · simp at hk'
    · rintro ⟨hact, hs0⟩
      exact ⟨k, Finset.mem_toList.mpr (Finset.mem_univ k), by simp [hact, hs0]⟩
  let subInt : Set (V ⊕ AuxVar L) :=
    if hne : adjPs ≠ [] then subtreeInterior I hI π policy s (policy.buildTree (π s) adjPs hne) prev.2 else ∅
  let Comp : Set (V ⊕ AuxVar L) :=
    subInt ∪ { z | ∃ b : AuxVar L, z = Sum.inr b ∧ (b.1, b.2.1.val) ∈ out.emNode } ∪ {Sum.inl x}
  let Baux : Finset (V ⊕ AuxVar L) := Finset.univ.filter (fun z =>
    match z with | Sum.inl _ => false | Sum.inr b => decide (out.acc'.sums b.1 = some b.2.1.val))
  let Bsep : Finset (V ⊕ AuxVar L) := (varPart out.acc'.boundary).image Sum.inl ∪ Baux
  have hdeg : elimDegree (liftedGraph I L) π' (π'.symm (Sum.inl x)) ≤ Bsep.card := by
    refine elimDegree_le_of_separator (liftedGraph I L) π' (π'.symm (Sum.inl x)) Comp Bsep
      (by rw [π'.apply_symm_apply]; exact Or.inr rfl) ?_ ?_ ?_
    · intro z hz
      rw [π'.apply_symm_apply]
      rcases hz with (hz_int | ⟨b, rfl, hmb⟩) | hz_eq
      · right
        have hraw_pre : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
            (rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ (mres.2.1 ++ out.emNode).map Sum.inr) ++
            (Sum.inl x :: suf) := by rw [hraw_sp]; simp [List.append_assoc]
        refine symm_lt_of_rawSplit hraw_pre ?_ List.mem_cons_self
        dsimp only [subInt] at hz_int; split_ifs at hz_int with hne
        · have hmres_eq : mres = evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2 := by
            have h1 := rawMergeRes_eq_of_ne I π policy s prev.1 prev.2 hne
            rw [show mres = rawMergeRes I π policy s prev.1 prev.2 from rfl, h1]
            change evalMergeTree s.val
              (match π s with | Sum.inr hc => if policy.closeAtHub then some hc else none | Sum.inl _ => none)
              (policy.buildTree (π s) adjPs hne) prev.2 = evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2
            rw [hv]
          rcases subtreeInterior_toRawItem_mem (hctx_of_ne hne) hz_int with h0 | hm
          · exact List.mem_append_left _ h0
          · apply List.mem_append_right; rw [List.map_append]; exact List.mem_append_left _ (by rw [hmres_eq]; exact hm)
        · cases hz_int
      · right
        have hraw_pre : rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
            (rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ (mres.2.1 ++ out.emNode).map Sum.inr) ++
            (Sum.inl x :: suf) := by rw [hraw_sp]; simp [List.append_assoc]
        refine symm_lt_of_rawSplit hraw_pre ?_ List.mem_cons_self
        apply List.mem_append_right; rw [List.map_append]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨(b.1, b.2.1.val), hmb, rfl⟩)
      · exact Or.inl hz_eq
    · intro b hb
      refine symm_lt_of_rawSplit hraw_sp (List.mem_append_right _ List.mem_cons_self) ?_
      refine toRawItem_mem_right_of_not_left hraw_sp fun hbad => ?_
      have hbad1 : toRawItem b ∈ rawPrefixEmit I π policy (s.val + 1) s.isLt := by
        rw [rawPrefixEmit_succ, hstep_em]; simp only [List.append_assoc] at hbad ⊢; exact hbad
      have hmem1 := (hinv1.em_mem (toRawItem b)).mp hbad1
      rcases Finset.mem_union.mp hb with hbv | hba
      · rcases Finset.mem_image.mp hbv with ⟨v, hv_b, rfl⟩
        dsimp only [toRawItem] at hmem1
        rw [hacc'_eq, hv, mem_varPart_iff, Finset.mem_erase, Finset.mem_union] at hv_b
        have hv_ne : v ≠ x := fun hEq => hv_b.1 (congrArg Sum.inl hEq)
        have hv_ge : s.val ≤ (π.symm (Sum.inl v)).val := by
          rcases hv_b.2 with hbm | hbu
          · rcases (hms.boundary_iff _).mp hbm with ⟨p, hp, hpb⟩
            exact ((hinv.hub.boundary_iff p (List.mem_filter.mp hp).1 _).mp hpb).1
          · simp only [rawUnelimNbrs, Finset.mem_filter] at hbu; exact Nat.le_of_lt hbu.2.1
        have hv_ne_s : (π.symm (Sum.inl v)).val ≠ s.val := fun hEq => by
          have hfin : π.symm (Sum.inl v) = s := Fin.ext hEq
          exact hv_ne (Sum.inl.inj (by rw [← hv, ← hfin, π.apply_symm_apply]))
        omega
      · simp only [Baux, Finset.mem_filter, Finset.mem_univ, true_and] at hba
        cases b with
        | inl _ => simp at hba
        | inr b' =>
          simp only [decide_eq_true_eq] at hba
          dsimp only [toRawItem] at hmem1
          have hacc'_in : out.acc' ∈ (runRawEGLState I π policy (s.val + 1)).1 := by
            rw [hnext1]; dsimp only [out]; rw [hout]; dsimp only
            have hcond : out.acc'.boundary.Nonempty ∨ ∃ h, (out.acc'.sums h).isSome :=
              Or.inr ⟨b'.1, by rw [hba]; rfl⟩
            dsimp only [out] at hcond; rw [hout] at hcond
            simp only [hcond, ↓reduceIte]; exact List.mem_cons_self
          have hnone := (hinv1.sums_prop out.acc' hacc'_in b'.1 b'.2.1.val hba).2.1
          rw [hnone] at hmem1; simp at hmem1
    · intro z hz w hadj
      have hreg_to_CB : ∀ (hne : adjPs ≠ []) (y : V ⊕ AuxVar L),
          y ∈ subtreeRegion I hI π policy s (policy.buildTree (π s) adjPs hne) prev.2 → y ∈ Comp ∨ y ∈ Bsep := by
        intro hne y hy
        by_cases hyo : y ∈ subtreeOpenAux I hI π policy s (policy.buildTree (π s) adjPs hne) prev.2
        · rcases (mem_subtreeOpenAux_iff I hI π policy s (policy.buildTree (π s) adjPs hne) prev.2 _).mp hyo with ⟨b, rfl, hsum⟩
          have hmres_eq : mres = evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2 := by
            have h1 := rawMergeRes_eq_of_ne I π policy s prev.1 prev.2 hne
            rw [show mres = rawMergeRes I π policy s prev.1 prev.2 from rfl, h1]
            change evalMergeTree s.val
              (match π s with | Sum.inr hc => if policy.closeAtHub then some hc else none | Sum.inl _ => none)
              (policy.buildTree (π s) adjPs hne) prev.2 = evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2
            rw [hv]
          rw [← hmres_eq] at hsum
          by_cases hact : ∃ i : Fin (I.terms b.1).length, isActiveTermAt I π s x b.1 i
          · exact Or.inl (Or.inl (Or.inr ⟨b, rfl, (hemNode_iff b.1 b.2.1.val).mpr ⟨hact, hsum⟩⟩))
          · right; refine Finset.mem_union_right _ ?_
            simp only [Baux, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
            dsimp only [out]; rw [hout]; dsimp only [varNodeStep]
            rw [((hvspec.2.2.2 b.1 (Finset.mem_toList.mpr (Finset.mem_univ b.1))).2 hact).1]; exact hsum
        · exact Or.inl (Or.inl (Or.inl (by dsimp only [subInt]; simp only [hne, ne_eq, not_false_eq_true, ↓reduceDIte]; exact ⟨hy, hyo⟩)))
      have hvar_bd_to_CB : ∀ v : V, Sum.inl v ∈ mres.1.boundary ∨ Sum.inl v ∈ rawUnelimNbrs I π s →
          Sum.inl v ∈ Comp ∨ Sum.inl v ∈ Bsep := by
        intro v hvb
        by_cases hvx : v = x
        · exact Or.inl (Or.inr (congrArg Sum.inl hvx))
        · right; refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, ?_, rfl⟩)
          rw [hacc'_eq, hv, mem_varPart_iff, Finset.mem_erase, Finset.mem_union]
          exact ⟨fun hEq => hvx (Sum.inl.inj hEq), hvb⟩
      rcases hz with (hz_int | ⟨b, rfl, hmb⟩) | rfl
      · dsimp only [subInt] at hz_int; split_ifs at hz_int with hne
        · rcases pieceClosed_subtree (hctx_of_ne hne) hz_int hadj with hw1 | hw2 | ⟨v, hvt, rfl⟩
          · exact Or.inl (Or.inl (Or.inl (by dsimp only [subInt]; simp only [hne, ne_eq, not_false_eq_true, ↓reduceDIte]; exact hw1)))
          · exact hreg_to_CB hne w (subtreeOpenAux_subset_region (hctx_of_ne hne) hw2)
          · apply hvar_bd_to_CB v; left
            have hmres_eq : mres = evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2 := by
              have h1 := rawMergeRes_eq_of_ne I π policy s prev.1 prev.2 hne
              rw [show mres = rawMergeRes I π policy s prev.1 prev.2 from rfl, h1]
              change evalMergeTree s.val
                (match π s with | Sum.inr hc => if policy.closeAtHub then some hc else none | Sum.inl _ => none)
                (policy.buildTree (π s) adjPs hne) prev.2 = evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2
              rw [hv]
            rw [hmres_eq, evalMergeTree_boundary_eq]; exact mem_varPart_iff.mp hvt
        · cases hz_int
      · rcases (hemNode_iff b.1 b.2.1.val).mp hmb with ⟨hb_act, hb_sum⟩
        have hne : adjPs ≠ [] := by
          intro hnil; have : mres.1.sums b.1 = none := by dsimp only [mres, rawMergeRes]; simp [adjPs, hnil]
          rw [hb_sum] at this; cases this
        have hmres_eq : mres = evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2 := by
          have h1 := rawMergeRes_eq_of_ne I π policy s prev.1 prev.2 hne
          rw [show mres = rawMergeRes I π policy s prev.1 prev.2 from rfl, h1]
          change evalMergeTree s.val
            (match π s with | Sum.inr hc => if policy.closeAtHub then some hc else none | Sum.inl _ => none)
            (policy.buildTree (π s) adjPs hne) prev.2 = evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2
          rw [hv]
        have hb_open : Sum.inr b ∈ subtreeOpenAux I hI π policy s (policy.buildTree (π s) adjPs hne) prev.2 :=
          (mem_subtreeOpenAux_iff I hI π policy s _ prev.2 _).mpr ⟨b, rfl, by rw [← hmres_eq]; exact hb_sum⟩
        rcases pieceClosed_region (hctx_of_ne hne) (subtreeOpenAux_subset_region (hctx_of_ne hne) hb_open) hadj with
          hw_reg | ⟨v, hvt, rfl⟩ | ⟨k, tz, hnez, heq_b, _, hw_cl⟩
        · exact hreg_to_CB hne w hw_reg
        · apply hvar_bd_to_CB v; left; rw [hmres_eq, evalMergeTree_boundary_eq]; exact mem_varPart_iff.mp hvt
        · have heq' : b = ⟨k, ⟨tz, hnez⟩⟩ := Sum.inr.inj heq_b; subst heq'
          have hvk := (hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))).1 hb_act
          have hpar_val : ((L.tree k).parent tz).val = mres.2.2.nextId k := by
            have hpL := (finalizeLifting_parent_of_ne_root I hI π policy k tz hnez).1
            have hpart := hvk.2.2.2.2.2; rw [hb_sum] at hpart
            have hlt_out : tz.val < out.st'.nextId k := lt_of_lt_of_le (hms.out_sum_prop k tz.val hb_sum).1 (hmres_le_out k)
            have hem_out : out.st'.emittedAt k tz.val = some s.val := by
              dsimp only [out]; rw [hout]; dsimp only [varNodeStep]; exact hpart.2.2.1
            have hpar_out : out.st'.parentOf k tz.val = mres.2.2.nextId k := by
              dsimp only [out]; rw [hout]; dsimp only [varNodeStep]; exact hpart.1
            have hF := (hmono1F.emitted_eq k tz.val (by rw [hnext]; exact hlt_out) (by rw [hnext, hem_out]; rfl)).1
            rw [hnext, hpar_out] at hF; exact hpL.trans hF
          rcases varStep_newNode_clique_neighbors I hI π policy s x hv k hb_act hpar_val w hw_cl with
            ⟨v, rfl, hv_or⟩ | ⟨b', rfl, hb1', hb_or⟩
          · rcases hv_or with rfl | hvo
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hvo, rfl⟩))
          · rcases b' with ⟨k', ⟨tb, hnb⟩⟩; dsimp only at hb1' hb_or; subst k'
            rcases hb_or with hnid | hsum_b'
            · right; refine Finset.mem_union_right _ ?_
              simp only [Baux, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
              dsimp only [out]; rw [hout]; dsimp only [varNodeStep]; rw [hvk.1, hnid]
            · exact Or.inl (Or.inl (Or.inr ⟨⟨k, ⟨tb, hnb⟩⟩, rfl, (hemNode_iff k tb.val).mpr ⟨hb_act, hsum_b'⟩⟩))
      · rcases hadj with ⟨hne_xw, hcore | ⟨k, t_node, hcl_x, hcl_w⟩⟩
        · cases w with
          | inr _ => exact False.elim hcore
          | inl v =>
            have hx_pos : (π.symm (Sum.inl x)).val = s.val := by rw [← hv, π.symm_apply_apply]
            have hvnx : v ≠ x := fun hEq => hne_xw (congrArg Sum.inl hEq.symm)
            by_cases hv_lt : (π.symm (Sum.inl v)).val < s.val
            · obtain ⟨p, hp_mem, hv_p⟩ := hinv.hub.complete_unelim (Sum.inl v) (Sum.inl x) hv_lt (le_of_eq hx_pos.symm) hcore.symm
              have hp_adj : p ∈ adjPs := List.mem_filter.mpr ⟨hp_mem, by
                have := (hinv.hub.boundary_iff p hp_mem (Sum.inl x)).mpr ⟨le_of_eq hx_pos.symm, Sum.inl v, hv_p, hcore.symm⟩
                simpa [hv] using this⟩
              have hne : adjPs ≠ [] := fun hnil => by rw [hnil] at hp_adj; cases hp_adj
              have hmres_eq : mres = evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2 := by
                have h1 := rawMergeRes_eq_of_ne I π policy s prev.1 prev.2 hne
                rw [show mres = rawMergeRes I π policy s prev.1 prev.2 from rfl, h1]
                change evalMergeTree s.val
                  (match π s with | Sum.inr hc => if policy.closeAtHub then some hc else none | Sum.inl _ => none)
                  (policy.buildTree (π s) adjPs hne) prev.2 = evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2
                rw [hv]
              have hv_reg : Sum.inl v ∈ subtreeRegion I hI π policy s (policy.buildTree (π s) adjPs hne) prev.2 := by
                change Sum.inl v ∈ (evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2).1.verts
                rw [← hmres_eq]; exact (hms.verts_iff _).mpr ⟨p, hp_adj, hv_p⟩
              exact hreg_to_CB hne (Sum.inl v) hv_reg
            · apply hvar_bd_to_CB v; right
              simp only [rawUnelimNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hv]
              have hv_ne_s : (π.symm (Sum.inl v)).val ≠ s.val := fun hEq => by
                have hfin : π.symm (Sum.inl v) = s := Fin.ext hEq
                exact hvnx (Sum.inl.inj (by rw [← hv, ← hfin, π.apply_symm_apply]))
              exact ⟨by omega, hcore⟩
        · rcases hcl_x with ⟨i, hi_asg, hxi⟩
          have htd := hinvF.term_done k i (termStep_lt I π k i)
          have hts_le : termStep I π k i ≤ s.val := by
            have := termStep_le_var I π k i hxi; rw [← hv, π.symm_apply_apply] at this; exact this
          by_cases hts_eq : termStep I π k i = s.val
          · have hact_i := (isActiveTermAt_iff_termStep I π s x k i hv).mpr hts_eq
            have hact : ∃ i' : Fin (I.terms k).length, isActiveTermAt I π s x k i' := ⟨i, hact_i⟩
            have hvk := (hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))).1 hact
            have ht_nid : t_node.val = mres.2.2.nextId k := by
              have hF := hmono1F.assignOf_eq k i (by omega)
              rw [hnext] at hF
              have hasg_out : out.st'.assignOf k i = mres.2.2.nextId k := by
                dsimp only [out]; rw [hout]; dsimp only [varNodeStep]; exact (hvk.2.2.2.2.1 i).1 hact_i
              exact (congrArg Fin.val hi_asg).symm.trans (hF.trans hasg_out)
            rcases varStep_newNode_clique_neighbors I hI π policy s x hv k hact ht_nid w hcl_w with
              ⟨v, rfl, hv_or⟩ | ⟨b', rfl, hb1', hb_or⟩
            · rcases hv_or with rfl | hvo
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hvo, rfl⟩))
            · rcases b' with ⟨k', ⟨tb, hnb⟩⟩; dsimp only at hb1' hb_or; subst k'
              rcases hb_or with hnid | hsum_b'
              · right; refine Finset.mem_union_right _ ?_
                simp only [Baux, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
                dsimp only [out]; rw [hout]; dsimp only [varNodeStep]; rw [hvk.1, hnid]
              · exact Or.inl (Or.inl (Or.inr ⟨⟨k, ⟨tb, hnb⟩⟩, rfl, (hemNode_iff k tb.val).mpr ⟨hact, hsum_b'⟩⟩))
          · have hts_lt : termStep I π k i < s.val := by omega
            let t0 : Fin (Fintype.card (V ⊕ K)) := ⟨termStep I π k i, termStep_lt I π k i⟩
            have hv0_ne : π t0 ≠ Sum.inl x := fun hEq => by
              have := congrArg (fun u => (π.symm u).val) hEq; simp [t0, ← hv] at this; omega
            have hadj0 : (hubGraph I).Adj (π t0) (Sum.inl x) :=
              (termStep_eq_or_adj I hI π k i hxi).resolve_left hv0_ne
            have hx_pos : (π.symm (Sum.inl x)).val = s.val := by rw [← hv, π.symm_apply_apply]
            obtain ⟨p, hp_mem, hv0_p⟩ := hinv.hub.complete_unelim (π t0) (Sum.inl x)
              (by simp [t0]; exact hts_lt) (le_of_eq hx_pos.symm) hadj0
            have hp_adj : p ∈ adjPs := List.mem_filter.mpr ⟨hp_mem, by
              have := (hinv.hub.boundary_iff p hp_mem (Sum.inl x)).mpr ⟨le_of_eq hx_pos.symm, π t0, hv0_p, hadj0⟩
              simpa [hv] using this⟩
            have hne : adjPs ≠ [] := fun hnil => by rw [hnil] at hp_adj; cases hp_adj
            have hmres_eq : mres = evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2 := by
              have h1 := rawMergeRes_eq_of_ne I π policy s prev.1 prev.2 hne
              rw [show mres = rawMergeRes I π policy s prev.1 prev.2 from rfl, h1]
              change evalMergeTree s.val
                (match π s with | Sum.inr hc => if policy.closeAtHub then some hc else none | Sum.inl _ => none)
                (policy.buildTree (π s) adjPs hne) prev.2 = evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2
              rw [hv]
            have hcr_tn : stF.createdAt k t_node.val = termStep I π k i := by
              have hasg : stF.assignOf k i = t_node.val := congrArg Fin.val hi_asg
              rw [← hasg]; exact htd.2
            cases w with
            | inl v =>
              rcases hcl_w with ⟨j, hj_asg, hvj⟩
              have htdj := hinvF.term_done k j (termStep_lt I π k j)
              have htsj : termStep I π k j = termStep I π k i := by
                have hasgj : stF.assignOf k j = t_node.val := congrArg Fin.val hj_asg
                have := htdj.2; rw [hasgj, hcr_tn] at this; exact this.symm
              have hfinj : (⟨termStep I π k j, termStep_lt I π k j⟩ : Fin (Fintype.card (V ⊕ K))) = t0 := Fin.ext htsj
              rcases termStep_eq_or_adj I hI π k j hvj with heqv | hadjv
              · rw [hfinj] at heqv
                have hv_reg : Sum.inl v ∈ subtreeRegion I hI π policy s (policy.buildTree (π s) adjPs hne) prev.2 := by
                  change Sum.inl v ∈ (evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2).1.verts
                  rw [← hmres_eq]; exact (hms.verts_iff _).mpr ⟨p, hp_adj, heqv ▸ hv0_p⟩
                exact hreg_to_CB hne (Sum.inl v) hv_reg
              · rw [hfinj] at hadjv
                by_cases hv_lt : (π.symm (Sum.inl v)).val < s.val
                · have hv_p := hinv.hub.verts_closed p hp_mem (π t0) hv0_p (Sum.inl v) hv_lt hadjv
                  have hv_reg : Sum.inl v ∈ subtreeRegion I hI π policy s (policy.buildTree (π s) adjPs hne) prev.2 := by
                    change Sum.inl v ∈ (evalMergeTree s.val none (policy.buildTree (π s) adjPs hne) prev.2).1.verts
                    rw [← hmres_eq]; exact (hms.verts_iff _).mpr ⟨p, hp_adj, hv_p⟩
                  exact hreg_to_CB hne (Sum.inl v) hv_reg
                · apply hvar_bd_to_CB v; left
                  exact (hms.boundary_iff _).mpr ⟨p, hp_adj, (hinv.hub.boundary_iff p hp_mem _).mpr ⟨by omega, π t0, hv0_p, hadjv⟩⟩
            | inr b =>
              rcases b with ⟨k', ⟨tb, hnb⟩⟩
              rcases hcl_w with ⟨hk', htb_or⟩; subst k'; dsimp only at htb_or
              refine hreg_to_CB hne (Sum.inr ⟨k, ⟨tb, hnb⟩⟩) (Or.inl ?_)
              rcases htb_or with h1 | h2
              · have hcr_tb : stF.createdAt k tb.val = termStep I π k i := (congrArg (fun u : Fin _ => stF.createdAt k u.val) h1).trans hcr_tn
                refine ⟨by rw [hcr_tb]; exact termStep_lt I π k i, by rw [hcr_tb]; exact hts_lt, ?_⟩
                rw [← hmres_eq]; refine (hms.verts_iff _).mpr ⟨p, hp_adj, ?_⟩
                have hfin : (⟨stF.createdAt k tb.val, by rw [hcr_tb]; exact termStep_lt I π k i⟩ : Fin _) = t0 := Fin.ext hcr_tb
                rw [hfin]; exact hv0_p
              · have hp := finalizeLifting_parent_of_ne_root I hI π policy k tb hnb
                rcases hp.2.2 with ⟨e, _, he, _⟩
                have hep := hinvF.emitted_prop k tb.val e tb.isLt he
                have he_ts : e = termStep I π k i := by
                  have hpar_eq : stF.parentOf k tb.val = t_node.val := hp.1.symm.trans (congrArg Fin.val h2)
                  have := hep.2.2.2.1; rw [hpar_eq, hcr_tn] at this; exact this.symm
                subst he_ts
                rcases hep.2.2.2.2 with ⟨hc_tb, he_lt, hreach⟩
                have htb_lt_s : stF.createdAt k tb.val < s.val := by
                  have htb_prev : tb.val < prev.2.nextId k := by
                    by_contra hge
                    have := createdAt_ge_of_ge_nextId I hI π policy (Nat.le_of_lt s.isLt) le_rfl k tb.val
                      (by dsimp only [prev] at hge; omega) tb.isLt
                    have hpar_prev : t_node.val < prev.2.nextId k := by
                      by_contra hge'; have hcr_ge := createdAt_ge_of_ge_nextId I hI π policy (Nat.le_of_lt s.isLt) le_rfl k t_node.val
                        (by dsimp only [prev] at hge'; omega) t_node.isLt
                      dsimp only [stF] at hcr_tn; omega
                    have : tb.val < t_node.val := (hp.1.symm.trans (congrArg Fin.val h2)) ▸ hep.2.1
                    omega
                  rw [hmono0F.createdAt_eq k tb.val htb_prev]; exact hinv.created_lt k tb.val htb_prev
                refine ⟨hc_tb, htb_lt_s, ?_⟩
                rw [← hmres_eq]; refine (hms.verts_iff _).mpr ⟨p, hp_adj, ?_⟩
                have hreach' : ReachableUpTo I π (termStep I π k i) (π t0) (π ⟨stF.createdAt k tb.val, hc_tb⟩) :=
                  ReachableUpTo.symm hreach
                exact hinv.hub.mem_verts_of_reachable hts_lt hp_mem hv0_p hreach'
  refine hdeg.trans (le_trans ?_ hacc'_card)
  have hBsep_le : Bsep.card ≤ (varPart out.acc'.boundary).card + Baux.card := by
    have h1 := Finset.card_union_le ((varPart out.acc'.boundary).image Sum.inl) Baux
    rwa [Finset.card_image_of_injective _ Sum.inl_injective] at h1
  have hBaux_in_H : ∀ z ∈ Baux, ∃ b : AuxVar L, z = Sum.inr b ∧ b.1 ∈ hubPart out.acc'.boundary := by
    intro z hz
    simp only [Baux, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    cases z with
    | inl _ => simp at hz
    | inr b =>
      simp only [decide_eq_true_eq] at hz
      refine ⟨b, rfl, ?_⟩
      have hacc'_in : out.acc' ∈ (runRawEGLState I π policy (s.val + 1)).1 := by
        rw [hnext1]; dsimp only [out]; rw [hout]; dsimp only
        have hcond : out.acc'.boundary.Nonempty ∨ ∃ h, (out.acc'.sums h).isSome := Or.inr ⟨b.1, by rw [hz]; rfl⟩
        dsimp only [out] at hcond; rw [hout] at hcond; simp only [hcond, ↓reduceIte]; exact List.mem_cons_self
      exact mem_hubPart_iff.mpr ((hinv1.carry_iff out.acc' hacc'_in b.1).mpr (by rw [hz]; rfl))
  have hBaux_le : Baux.card ≤ (hubPart out.acc'.boundary).card := by
    have hsum := card_aux_le_sum_fiber Baux (hubPart out.acc'.boundary) (fun _ => 1) hBaux_in_H fun k _ => by
      refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ => ?_
      simp only [Baux, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      cases z₁ with
      | inl _ => simp at hz₁
      | inr b₁ =>
        cases z₂ with
        | inl _ => simp at hz₂
        | inr b₂ =>
          rcases b₁ with ⟨k₁, ⟨t₁, hn₁⟩⟩; rcases b₂ with ⟨k₂, ⟨t₂, hn₂⟩⟩
          simp only [decide_eq_true_eq] at hz₁ hz₂
          have hk1 : k₁ = k := hz₁.2; have hk2 : k₂ = k := hz₂.2; subst k₁; subst k₂
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext (Option.some.inj (hz₁.1.symm.trans hz₂.1))))))
    simpa using hsum
  have hacc_split := card_eq_card_varPart_add_hubPart out.acc'.boundary
  omega

/-! ### 5. Universal Degree Reduction (`buildEGL_elimWidth_le`) & Main Theorem 2a -/

/-- **Universal Degree Reduction Theorem:** for ANY `MergePolicy`, if every macro-step's merge
tree has `MergeTreeCostLe (varPart (rawUnelimNbrs I π s)) closeH B` (with `w ≤ B` and
`1 ≤ w → 1 ≤ |K| → w + 1 ≤ B`), then the lifted elimination width is `≤ B`. -/
theorem buildEGL_elimWidth_le {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (w B : ℕ)
    (hw : elimWidth (hubGraph I) π ≤ w)
    (hwB : w ≤ B)
    (hvar_em : 1 ≤ w → 1 ≤ Fintype.card K → w + 1 ≤ B)
    (hmerge : ∀ s : Fin (Fintype.card (V ⊕ K)),
      let prev := runRawEGLState I π policy s.val
      let adjPs := prev.1.filter (fun p => π s ∈ p.boundary)
      let closeH : Option K := match π s with
        | Sum.inr hc => if policy.closeAtHub then some hc else none
        | Sum.inl _ => none
      ∀ hne : adjPs ≠ [],
        MergeTreeCostLe (varPart (rawUnelimNbrs I π s)) closeH B
          (policy.buildTree (π s) adjPs hne)) :
    elimWidth (liftedGraph I (finalizeLifting I hI π policy))
      (finalizeOrdering I hI π policy) ≤ B := by
  classical
  let L := finalizeLifting I hI π policy
  let π' := finalizeOrdering I hI π policy
  have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
  refine Finset.sup_le fun i _ => ?_
  have hi_eq : i = π'.symm (π' i) := (π'.symm_apply_apply i).symm
  rw [hi_eq]
  set z := π' i
  have hz_mem : toRawItem z ∈ rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl := by
    rw [hinvF.em_mem]
    cases z with
    | inl v => exact (π.symm (Sum.inl v)).isLt
    | inr a =>
      rcases a with ⟨h, ⟨t, hne⟩⟩
      rcases (finalizeLifting_parent_of_ne_root I hI π policy h t hne).2.2 with ⟨e, _, he, _⟩
      exact ⟨t.isLt, by rw [he]; rfl⟩
  dsimp only [rawPrefixEmit] at hz_mem
  rw [List.mem_flatMap] at hz_mem
  rcases hz_mem with ⟨s_raw, hs_mem, hz_step⟩
  rcases List.mem_map.mp hs_mem with ⟨s, _, rfl⟩
  have hs_cast : Fin.castLE le_rfl s = s := rfl
  rw [hs_cast] at hz_step
  let prev := runRawEGLState I π policy s.val
  let adjPs := prev.1.filter (fun p => π s ∈ p.boundary)
  let mres := rawMergeRes I π policy s prev.1 prev.2
  let out := rawMacroStep I π policy s prev.1 prev.2
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hinv1 := runRawEGLState_inv I hI π policy (s.val + 1) s.isLt
  have hmono1F := runRawEGLState_mono I hI π policy s.isLt le_rfl
  have hnext : (runRawEGLState I π policy (s.val + 1)).2 = out.st' := by
    dsimp only [runRawEGLState, out, prev]; simp only [s.isLt, ↓reduceDIte, Fin.eta]
  have hms := rawMacroStep_mergeSummary I π policy s hinv
  have hrun_merge : ∀ (a : AuxVar L), (a.1, a.2.1.val) ∈ mres.2.1 →
      elimDegree (liftedGraph I L) π' (π'.symm (Sum.inr a)) ≤ B := by
    intro a ha_mem
    have hne : adjPs ≠ [] := by
      intro hnil; have : mres.2.1 = [] := by dsimp only [mres, rawMergeRes]; simp [adjPs, hnil]
      rw [this] at ha_mem; cases ha_mem
    let closeH : Option K := match π s with
      | Sum.inr hc => if policy.closeAtHub then some hc else none
      | Sum.inl _ => none
    set t_tree := policy.buildTree (π s) adjPs hne
    have hmres_eq : mres = evalMergeTree s.val closeH t_tree prev.2 := by
      exact rawMergeRes_eq_of_ne I π policy s prev.1 prev.2 hne
    have hperm := policy.leaves_perm (π s) adjPs hne
    have hmem_t : ∀ p ∈ t_tree.leaves, p ∈ prev.1 := fun p hp => (List.mem_filter.mp (hperm.subset hp)).1
    have hpost : PostStepProp I π policy s := by
      cases hv : π s with
      | inl x => exact rawMacroStep_post_inl I π policy s hinv x hv
      | inr hc => exact rawMacroStep_post_inr I hI π policy s hinv hc hv
    have hmres_le_out : ∀ k, mres.2.2.nextId k ≤ out.st'.nextId k := by
      intro k
      cases hv : π s with
      | inl x =>
        have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
        have hvspec := foldl_varNodeStep_spec I π s x mres.1.sums (Finset.univ : Finset K).toList
          (Finset.nodup_toList _) mres.1.sums [] mres.2.2
        have hvk := hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))
        dsimp only [out]; rw [hout]; dsimp only [varNodeStep]
        by_cases hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i
        · rw [(hvk.1 hact).2.1]; exact Nat.le_succ _
        · rw [(hvk.2 hact).2.1]
      | inr hc =>
        have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
        dsimp only [out]; rw [hout]; dsimp only
        change mres.2.2.nextId k ≤ _
        cases hm0 : mres.1.sums hc with
        | none =>
          dsimp only; split_ifs
          · exact le_rfl
          · by_cases hkh : k = hc
            · subst hkh; dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]; omega
            · dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hkh]
        | some na =>
          dsimp only
          by_cases hkh : k = hc
          · subst hkh; dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
          · dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hkh]
    have hem_mres_out : ∀ k u, u < mres.2.2.nextId k → (mres.2.2.emittedAt k u).isSome →
        out.st'.parentOf k u = mres.2.2.parentOf k u ∧ out.st'.emittedAt k u = mres.2.2.emittedAt k u := by
      intro k u hu hcs
      cases hv : π s with
      | inl x =>
        have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
        have hvspec := foldl_varNodeStep_spec I π s x mres.1.sums (Finset.univ : Finset K).toList
          (Finset.nodup_toList _) mres.1.sums [] mres.2.2
        have hvk := hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))
        dsimp only [out]; rw [hout]; dsimp only [varNodeStep]
        by_cases hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i
        · have hp := (hvk.1 hact).2.2.2.2.2
          cases hm0 : mres.1.sums k with
          | none => rw [hm0] at hp; exact ⟨congrFun hp.1 u, congrFun hp.2 u⟩
          | some na =>
            rw [hm0] at hp
            have hne_na : u ≠ na := fun hEq => by subst hEq; rw [(hms.out_sum_prop k u hm0).2.1] at hcs; simp at hcs
            exact ⟨hp.2.1 u hne_na, hp.2.2.2 u hne_na⟩
        · exact ⟨congrFun (hvk.2 hact).2.2.1 u, congrFun (hvk.2 hact).2.2.2.2.2 u⟩
      | inr hc =>
        have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
        dsimp only [out]; rw [hout]; dsimp only
        cases hm0 : (rawMergeRes I π policy s prev.1 prev.2).1.sums hc with
        | none =>
          dsimp only; split_ifs
          · exact ⟨rfl, rfl⟩
          · by_cases hkh : k = hc
            · subst hkh; have hne1 : u ≠ mres.2.2.nextId k := Nat.ne_of_lt hu
              have hne2 : u ≠ mres.2.2.nextId k + 1 := by omega
              dsimp only [mres] at hne1 hne2 ⊢
              simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hne1, hne2]
            · dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hkh]
        | some na =>
          dsimp only
          by_cases hkh : k = hc
          · subst hkh
            have hne_na : u ≠ na := fun hEq => by subst hEq; rw [(hms.out_sum_prop k u hm0).2.1] at hcs; simp at hcs
            have hne_rt : u ≠ mres.2.2.nextId k := Nat.ne_of_lt hu
            dsimp only [mres] at hne_rt ⊢
            simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hne_na, hne_rt]
          · dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hkh]
    have hcr_mres_out : ∀ k u, u < mres.2.2.nextId k → out.st'.createdAt k u = mres.2.2.createdAt k u := by
      intro k u hu
      cases hv : π s with
      | inl x =>
        have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
        have hvspec := foldl_varNodeStep_spec I π s x mres.1.sums (Finset.univ : Finset K).toList
          (Finset.nodup_toList _) mres.1.sums [] mres.2.2
        have hvk := hvspec.2.2.2 k (Finset.mem_toList.mpr (Finset.mem_univ k))
        dsimp only [out]; rw [hout]; dsimp only [varNodeStep]
        by_cases hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i
        · exact (hvk.1 hact).2.2.2.1 u (Nat.ne_of_lt hu)
        · exact congrFun (hvk.2 hact).2.2.2.2.1 u
      | inr hc =>
        have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
        dsimp only [out]; rw [hout]; dsimp only
        cases hm0 : (rawMergeRes I π policy s prev.1 prev.2).1.sums hc with
        | none =>
          dsimp only; split_ifs
          · rfl
          · by_cases hkh : k = hc
            · subst hkh; have hne1 : u ≠ mres.2.2.nextId k := Nat.ne_of_lt hu
              have hne2 : u ≠ mres.2.2.nextId k + 1 := by omega
              dsimp only [mres] at hne1 hne2 ⊢
              simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hne1, hne2]
            · dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hkh]
        | some na =>
          dsimp only
          by_cases hkh : k = hc
          · subst hkh; have hne_rt : u ≠ mres.2.2.nextId k := Nat.ne_of_lt hu
            dsimp only [mres] at hne_rt ⊢
            simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hne_rt]
          · dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hkh]
    obtain ⟨suf, hraw_step⟩ := rawPrefixEmit_split_step I π policy s
    have hraw_m : ∃ suf', rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl =
        rawPrefixEmit I π policy s.val (Nat.le_of_lt s.isLt) ++ [] ++
        (evalMergeTree s.val closeH t_tree prev.2).2.1.map Sum.inr ++ suf' := by
      cases hv : π s with
      | inl x =>
        have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
        refine ⟨out.emNode.map Sum.inr ++ [Sum.inl x] ++ suf, ?_⟩
        rw [hraw_step, show rawStepEmit I π policy s = (mres.2.1 ++ out.emNode).map Sum.inr ++ [Sum.inl x] from by
          dsimp only [rawStepEmit, out, mres]; rw [hout], hmres_eq]
        simp [List.append_assoc]
      | inr hc =>
        have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
        refine ⟨out.emNode.map Sum.inr ++ suf, ?_⟩
        rw [hraw_step, show rawStepEmit I π policy s = (mres.2.1 ++ out.emNode).map Sum.inr from by
          dsimp only [rawStepEmit, out, mres]; rw [hout]; dsimp only
          cases (rawMergeRes I π policy s prev.1 prev.2).1.sums hc with
          | none => split_ifs <;> simp
          | some _ => rfl, hmres_eq]
        simp [List.append_assoc]
    rcases hraw_m with ⟨suf', hraw'⟩
    refine evalMergeTree_elimDegree_le (I := I) (hI := hI) (π := π) (policy := policy) (s := s)
      t_tree (cH := closeH) (st₀ := prev.2) (B := B) (preMid := []) (suf := suf')
      hmem_t
      ((hperm.pairwise_iff (fun {_ _} h => h.symm)).mpr (hinv.hub.verts_disjoint.filter _))
      ((hperm.pairwise_iff (fun {_ _} h k n₁ n₂ h1 h2 => (h k n₂ n₁ h2 h1).symm)).mpr (hinv.sums_disjoint.filter _))
      (fun _ => le_rfl) (fun _ _ _ h => h)
      (fun p hp k n hn => ⟨(hinv.sums_prop p (hmem_t p hp) k n hn).1, (hinv.sums_prop p (hmem_t p hp) k n hn).2.1⟩)
      hinv.fresh ?_ (fun k => by rw [← hmres_eq])
      (fun k => by rw [← hmres_eq]; exact (hmres_le_out k).trans (by rw [← hnext]; exact hmono1F.nextId_le k))
      ?_ ?_ ?_ ?_ ?_ ?_ (fun _ h => by cases h) hraw' (hmerge s hne) (hmres_eq ▸ ha_mem) a rfl rfl
    · intro hc hcl
      have hv_hc : π s = Sum.inr hc := by
        cases hv : π s with
        | inl _ => simp [closeH, hv] at hcl
        | inr hc' => simp only [closeH, hv] at hcl; split_ifs at hcl; exact congrArg Sum.inr (Option.some.inj hcl)
      refine ⟨hv_hc, fun p hp => ?_⟩
      have hp_f := List.mem_filter.mp (hperm.subset hp)
      exact (hinv.carry_iff p hp_f.1 hc).mp (by simpa [hv_hc] using hp_f.2)
    · intro k u hu hcs; rw [← hmres_eq] at hu hcs ⊢
      have ho := hem_mres_out k u hu hcs
      have hF := hmono1F.emitted_eq k u (by rw [hnext]; exact lt_of_lt_of_le hu (hmres_le_out k)) (by rw [hnext, ho.2]; exact hcs)
      rw [hnext] at hF; exact ⟨hF.1.trans ho.1, hF.2.trans ho.2⟩
    · intro k u hu; rw [← hmres_eq] at hu ⊢
      have hF := hmono1F.createdAt_eq k u (by rw [hnext]; exact lt_of_lt_of_le hu (hmres_le_out k))
      rw [hnext] at hF; exact hF.trans (hcr_mres_out k u hu)
    · intro hc hcl hnl
      have hv_hc : π s = Sum.inr hc := by
        cases hv : π s with
        | inl _ => simp [closeH, hv] at hcl
        | inr hc' => simp only [closeH, hv] at hcl; split_ifs at hcl; exact congrArg Sum.inr (Option.some.inj hcl)
      have h2 : 2 ≤ adjPs.length := by rw [t_tree.isNonLeaf_eq_decide, hperm.length_eq] at hnl; exact of_decide_eq_true hnl
      have hsum_none : mres.1.sums hc = none := hms.sums_closed hc hcl (decide_eq_true h2)
      have hrt_out : out.st'.rootOf hc = mres.2.2.rootOf hc := by
        have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv_hc
        dsimp only [out]; rw [hout]; dsimp only
        have hm0' : (rawMergeRes I π policy s prev.1 prev.2).1.sums hc = none := hsum_none
        rw [hm0']; simp only [show 2 ≤ (prev.1.filter (fun p => π s ∈ p.boundary)).length from h2, ↓reduceIte]
        rfl
      have hF := (hmono1F.rootOf_eq hc (by rw [← hv_hc, π.symm_apply_apply]; omega)).1
      rw [hnext, hrt_out, hmres_eq] at hF; exact hF
    · intro k u hge hlt hnot_rt heq
      change u < (evalMergeTree s.val closeH t_tree prev.2).2.2.nextId k at hlt; rw [← hmres_eq] at hlt
      by_cases hks : π s = Sum.inr k
      · have hcr_u : (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.createdAt k u = s.val := by
          have hF := hmono1F.createdAt_eq k u (by rw [hnext]; exact lt_of_lt_of_le hlt (hmres_le_out k))
          rw [hnext] at hF; exact hF.trans (hpost.created_new k u hge (lt_of_lt_of_le hlt (hmres_le_out k)))
        have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 k hks
        have hF := (hmono1F.rootOf_eq k (by rw [← hks, π.symm_apply_apply]; omega)).1
        rw [hnext] at hF
        cases hm0 : mres.1.sums k with
        | some na =>
          have hrt_o : out.st'.rootOf k = mres.2.2.nextId k := by
            dsimp only [out]; rw [hout]; dsimp only
            have hm0' : (rawMergeRes I π policy s prev.1 prev.2).1.sums k = some na := hm0
            rw [hm0']; dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
          rw [hrt_o] at hF; omega
        | none =>
          by_cases h2 : 2 ≤ adjPs.length
          · have hcl_k : closeH = some k := by
              by_contra hnc
              have hp0 : ∃ p ∈ adjPs, (p.sums k).isSome := by
                cases hadj_eq : adjPs with
                | nil => exact absurd hadj_eq hne
                | cons p ps =>
                  have hp_adj : p ∈ adjPs := by rw [hadj_eq]; exact List.mem_cons_self
                  have hp_f := List.mem_filter.mp hp_adj
                  exact ⟨p, List.mem_cons_self, (hinv.carry_iff p hp_f.1 k).mp (by simpa [hks] using hp_f.2)⟩
              have hop := (hms.sums_open k (Or.inl hnc)).mpr hp0
              rw [hm0] at hop; simp at hop
            have hnl : t_tree.isNonLeaf = true := by
              rw [t_tree.isNonLeaf_eq_decide, hperm.length_eq]; exact decide_eq_true h2
            have hrt_o : out.st'.rootOf k = mres.2.2.rootOf k := by
              dsimp only [out]; rw [hout]; dsimp only
              have hm0' : (rawMergeRes I π policy s prev.1 prev.2).1.sums k = none := hm0
              rw [hm0']; simp only [show 2 ≤ (prev.1.filter (fun p => π s ∈ p.boundary)).length from h2, ↓reduceIte]; rfl
            rw [hrt_o, hmres_eq] at hF
            exact hnot_rt ⟨hcl_k, hnl, heq.trans hF⟩
          · have hrt_o : out.st'.rootOf k = mres.2.2.nextId k + 1 := by
              dsimp only [out]; rw [hout]; dsimp only
              have hm0' : (rawMergeRes I π policy s prev.1 prev.2).1.sums k = none := hm0
              rw [hm0']; simp only [show ¬ (2 ≤ (prev.1.filter (fun p => π s ∈ p.boundary)).length) from h2, ↓reduceIte]
              dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
            rw [hrt_o] at hF; omega
      · have hne_s : (π.symm (Sum.inr k)).val ≠ s.val := fun hEq => by
          have hfin : π.symm (Sum.inr k) = s := Fin.ext hEq
          exact hks (by rw [← hfin, π.apply_symm_apply])
        have hcr_rt := (hinvF.hub_done k (π.symm (Sum.inr k)).isLt).2.2.2
        have hcr_u : (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.createdAt k u = s.val := by
          have hF := hmono1F.createdAt_eq k u (by rw [hnext]; exact lt_of_lt_of_le hlt (hmres_le_out k))
          rw [hnext] at hF; exact hF.trans (hpost.created_new k u hge (lt_of_lt_of_le hlt (hmres_le_out k)))
        rw [← heq] at hcr_rt; omega
    · intro k u hnc hu heq
      change (evalMergeTree s.val closeH t_tree prev.2).1.sums k = some u at hu; rw [← hmres_eq] at hu
      have hlt : u < mres.2.2.nextId k := (hms.out_sum_prop k u hu).1
      by_cases hks : π s = Sum.inr k
      · have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 k hks
        have hF := (hmono1F.rootOf_eq k (by rw [← hks, π.symm_apply_apply]; omega)).1
        have hrt_o : out.st'.rootOf k = mres.2.2.nextId k := by
          dsimp only [out]; rw [hout]; dsimp only
          have hm0' : (rawMergeRes I π policy s prev.1 prev.2).1.sums k = some u := hu
          rw [hm0']; dsimp only [mres]; simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
        rw [hnext, hrt_o] at hF; omega
      · have hne_s : (π.symm (Sum.inr k)).val ≠ s.val := fun hEq => by
          have hfin : π.symm (Sum.inr k) = s := Fin.ext hEq
          exact hks (by rw [← hfin, π.apply_symm_apply])
        have hnot_lt : ¬ (π.symm (Sum.inr k)).val < s.val := by
          intro hlt_k
          have hnl_eq : decide (2 ≤ adjPs.length) = t_tree.isNonLeaf := by
            rw [t_tree.isNonLeaf_eq_decide, hperm.length_eq]
          rcases (hms.sums_open k (hnl_eq ▸ hnc)).mp (by rw [hu]; rfl) with ⟨p, hp, hps⟩
          have hpb := (hinv.carry_iff p (List.mem_filter.mp hp).1 k).mpr hps
          have := ((hinv.hub.boundary_iff p (List.mem_filter.mp hp).1 _).mp hpb).1; omega
        have hge_rt : out.st'.nextId k ≤ (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf k := by
          have hhd := hinvF.hub_done k (π.symm (Sum.inr k)).isLt
          by_contra hlt_rt
          have hcr := hmono1F.createdAt_eq k ((runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf k) (by rw [hnext]; omega)
          have hlt_c := hinv1.created_lt k ((runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf k) (by rw [hnext]; omega)
          rw [hnext] at hcr hlt_c; rw [hhd.2.2.2] at hcr; omega
        have hlt_out := lt_of_lt_of_le hlt (hmres_le_out k); omega
    · intro k p c hge hlt hcl hce hcp; rw [← hmres_eq] at hlt ⊢
      exact mres_child_of_new I hI π policy s k p c hge hlt hcl hce hcp
  cases hv : π s with
  | inr hc =>
    have hstep_em : rawStepEmit I π policy s = (mres.2.1 ++ out.emNode).map Sum.inr := by
      have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
      dsimp only [rawStepEmit, out, mres]; rw [hout]; dsimp only
      cases (rawMergeRes I π policy s prev.1 prev.2).1.sums hc with
      | none => split_ifs <;> simp
      | some _ => rfl
    rw [hstep_em, List.mem_map] at hz_step
    rcases hz_step with ⟨⟨k, u⟩, hku, heq⟩
    cases hz : z with
    | inl v => rw [hz] at heq; dsimp only [toRawItem] at heq; exact absurd heq Sum.inr_ne_inl
    | inr a =>
      rw [hz] at heq; dsimp only [toRawItem] at heq
      have ⟨hk, hu⟩ := Prod.mk.inj (Sum.inr.inj heq)
      rcases List.mem_append.mp hku with hm | hn
      · exact hrun_merge a (hk ▸ hu ▸ hm)
      · exact (hub_emNode_elimDegree_le hw hc hv hn a hk.symm hu.symm).trans hwB
  | inl x =>
    have hstep_em : rawStepEmit I π policy s = (mres.2.1 ++ out.emNode).map Sum.inr ++ [Sum.inl x] := by
      have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
      dsimp only [rawStepEmit, out, mres]; rw [hout]
    rw [hstep_em, List.mem_append, List.mem_singleton] at hz_step
    rcases hz_step with hm_or | hx_eq
    · rcases List.mem_map.mp hm_or with ⟨⟨k, u⟩, hku, heq⟩
      cases hz : z with
      | inl v => rw [hz] at heq; dsimp only [toRawItem] at heq; exact absurd heq Sum.inr_ne_inl
      | inr a =>
        rw [hz] at heq; dsimp only [toRawItem] at heq
        have ⟨hk, hu⟩ := Prod.mk.inj (Sum.inr.inj heq)
        rcases List.mem_append.mp hku with hm | hn
        · exact hrun_merge a (hk ▸ hu ▸ hm)
        · rcases var_emNode_elimDegree_le hw x hv hn a hk.symm hu.symm with ⟨hw1, hk1, hdeg⟩
          exact hdeg.trans (hvar_em hw1 hk1)
    · cases hz : z with
      | inr a => rw [hz] at hx_eq; dsimp only [toRawItem] at hx_eq; exact absurd hx_eq Sum.inr_ne_inl
      | inl v =>
        rw [hz] at hx_eq; dsimp only [toRawItem] at hx_eq
        have hvx : v = x := Sum.inl.inj hx_eq
        subst v; exact (var_vertex_elimDegree_le hw x hv).trans hwB

/-- Pure `Finset` cost bound for `foldLeftTree` when every leaf has `|B| ≤ w` and `B ⊆ insert v B_out`
with `|B_out| ≤ w`. -/
theorem foldLeftTree_cost_le {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    (M_bar : Finset V) (v : V ⊕ K) (B_out : Finset (V ⊕ K)) (w : ℕ)
    (hBout : B_out.card ≤ w) (p : RawPiece V K) (rest : List (RawPiece V K))
    (hcard : ∀ q ∈ p :: rest, q.boundary.card ≤ w)
    (hsub : ∀ q ∈ p :: rest, q.boundary ⊆ insert v B_out) :
    MergeTreeCostLe M_bar none (min (w + Fintype.card K) (2 * w)) (foldLeftTree p rest) := by
  suffices h : ∀ (acc : MergeTree (RawPiece V K)) (xs : List (RawPiece V K)),
      MergeTreeCostLe M_bar none (min (w + Fintype.card K) (2 * w)) acc →
      acc.boundary ⊆ insert v B_out →
      (∀ q ∈ xs, q.boundary.card ≤ w ∧ q.boundary ⊆ insert v B_out) →
      MergeTreeCostLe M_bar none (min (w + Fintype.card K) (2 * w))
        (xs.foldl (fun t q => MergeTree.node t (MergeTree.leaf q)) acc) by
    exact h (MergeTree.leaf p) rest trivial (hsub p List.mem_cons_self)
      (fun q hq => ⟨hcard q (List.mem_cons_of_mem _ hq), hsub q (List.mem_cons_of_mem _ hq)⟩)
  intro acc xs
  induction xs generalizing acc with
  | nil => intro hacc _ _; exact hacc
  | cons q xs ih =>
    intro hacc hacc_sub hxs
    rcases hxs q List.mem_cons_self with ⟨hq_card, hq_sub⟩
    refine ih (MergeTree.node acc (MergeTree.leaf q)) ⟨hacc, trivial, ?_⟩
      (Finset.union_subset hacc_sub hq_sub) (fun q' hq' => hxs q' (List.mem_cons_of_mem _ hq'))
    dsimp only [localMergeCost, MergeTree.boundary]
    split_ifs with hsh
    · exact Nat.zero_le _
    · obtain ⟨k₀, hk0⟩ := Finset.nonempty_iff_ne_empty.mpr hsh
      have hsh_pos : 1 ≤ (hubPart acc.boundary ∩ hubPart q.boundary).card := Finset.card_pos.mpr ⟨k₀, hk0⟩
      have hsh_le_K : (hubPart acc.boundary ∩ hubPart q.boundary).card ≤ Fintype.card K := Finset.card_le_univ _
      have hsh_le_q : (hubPart acc.boundary ∩ hubPart q.boundary).card ≤ q.boundary.card := by
        calc (hubPart acc.boundary ∩ hubPart q.boundary).card
            ≤ (hubPart q.boundary).card := Finset.card_le_card Finset.inter_subset_right
          _ ≤ q.boundary.card := by have := card_eq_card_varPart_add_hubPart q.boundary; omega
      have hu_card : (acc.boundary ∪ q.boundary).card ≤ w + 1 := by
        calc (acc.boundary ∪ q.boundary).card
            ≤ (insert v B_out).card := Finset.card_le_card (Finset.union_subset hacc_sub hq_sub)
          _ ≤ B_out.card + 1 := Finset.card_insert_le _ _
          _ ≤ w + 1 := Nat.add_le_add_right hBout 1
      omega

/-- **Main Theorem 2a (Algorithm 1 global bound):** `Alg1Execution` via `foldLeftPolicy` achieves
elimination width `≤ min (w + |K|) (2 * w)`. -/
theorem mainTheorem2a_alg1 {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (w : ℕ) (π : EliminationOrdering (V ⊕ K))
    (hI : I.Valid) (hw : elimWidth (hubGraph I) π ≤ w) :
    ∃ (L : PartialSumLifting I) (π' : EliminationOrdering (V ⊕ AuxVar L)),
      L.Valid ∧ Alg1Execution I π L π' ∧
      elimWidth (liftedGraph I L) π' ≤ min (w + Fintype.card K) (2 * w) := by
  let policy := foldLeftPolicy V K
  refine ⟨finalizeLifting I hI π policy, finalizeOrdering I hI π policy,
    finalizeLifting_valid I hI π policy, buildEGL_alg1 I hI π policy, ?_⟩
  refine buildEGL_elimWidth_le I hI π policy w (min (w + Fintype.card K) (2 * w)) hw
    (by omega) (fun hw1 hk1 => by omega) ?_
  intro s prev adjPs closeH hne
  have hcl_none : closeH = none := by
    dsimp only [closeH, policy, foldLeftPolicy]; cases π s <;> rfl
  rw [hcl_none]
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hacc'_card : (rawMacroStep I π policy s prev.1 prev.2).acc'.boundary.card ≤ w :=
    (rawMacroStep_acc'_boundary_card_le I hI π policy s).trans hw
  have hacc'_eq := rawMacroStep_acc'_boundary_eq I π policy s
  have hms := rawMacroStep_mergeSummary I π policy s hinv
  have htree_cost : ∀ (ps : List (RawPiece V K)) (hps : ps = adjPs) (hne' : ps ≠ []),
      MergeTreeCostLe (varPart (rawUnelimNbrs I π s)) none (min (w + Fintype.card K) (2 * w))
        (policy.buildTree (π s) ps hne') := by
    intro ps hps hne'
    cases ps with
    | nil => exact absurd rfl hne'
    | cons p rest =>
      dsimp only [policy, foldLeftPolicy]
      refine foldLeftTree_cost_le (varPart (rawUnelimNbrs I π s)) (π s)
        (rawMacroStep I π policy s prev.1 prev.2).acc'.boundary w hacc'_card p rest ?_ ?_
      · intro q hq
        have hq_adj : q ∈ adjPs := hps ▸ hq
        exact (hinv.hub.boundary_card_le (Nat.le_of_lt s.isLt) (List.mem_filter.mp hq_adj).1).trans hw
      · intro q hq u hu
        have hq_adj : q ∈ adjPs := hps ▸ hq
        by_cases huv : u = π s
        · exact huv ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          rw [hacc'_eq, Finset.mem_erase, Finset.mem_union]
          exact ⟨huv, Or.inl ((hms.boundary_iff u).mpr ⟨q, hq_adj, hu⟩)⟩
  exact htree_cost adjPs rfl hne

/-- **Main Theorem 2a (Treewidth form):** every valid coupling instance with `tw(G_hub) ≤ w`
admits a valid lifting with `tw(G_lift(L)) ≤ min (w + |K|) (2 * w)`. -/
theorem mainTheorem2a_treewidth {V K : Type*} [Fintype V] [Fintype K]
    (I : CouplingInstance V K) (w : ℕ)
    (hI : I.Valid) (htw : HasTreewidthLe (hubGraph I) w) :
    ∃ L : PartialSumLifting I,
      L.Valid ∧ HasTreewidthLe (liftedGraph I L) (min (w + Fintype.card K) (2 * w)) := by
  classical
  obtain ⟨π, hπ⟩ := exists_elimWidth_le_of_hasTreewidthLe htw
  obtain ⟨L, π', hL, _, hπ'⟩ := mainTheorem2a_alg1 I w π hI hπ
  exact ⟨L, hL, hasTreewidthLe_of_elimWidth_le (liftedGraph I L) π' hπ'⟩

end

end LiftedTreewidth
