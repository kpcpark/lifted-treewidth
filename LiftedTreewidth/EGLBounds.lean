module

public import LiftedTreewidth.EGLProof
/-!
# Module 3A-3: Lifted Treewidth EGL Finalization, Universal Degree Reduction & Main Theorem 2a

Completes the macro-step induction (`runRawEGLState_inv`, `runRawEGLState_mono`), constructs the
valid `PartialSumLifting` and `EliminationOrdering` (`finalizeLifting`, `finalizeOrdering`),
proves `buildEGL_alg1` / `buildEGL_gcl`, establishes the separator-based Universal Degree
Reduction Theorem (`buildEGL_elimWidth_le`), and proves **Main Theorem 2a** (`mainTheorem2a_alg1`,
`mainTheorem2a_treewidth`).
-/

namespace LiftedTreewidth

@[expose] public section

open SimpleGraph

/-! ### 1. Closing Macro-Step Invariant and Monotonicity -/

private theorem mergeOneKey_emitted_eq_or_old {V K : Type*} [DecidableEq K]
    {I : CouplingInstance V K} (s : ℕ) (closeH : Option K)
    (s₁ s₂ : K → Option ℕ) (k : K) (sums : K → Option ℕ) (em : List (K × ℕ)) (st : RawEGLState I)
    (h : K) (x e : ℕ)
    (he : (mergeOneKey s closeH s₁ s₂ k sums em st).2.2.emittedAt h x = some e) :
    st.emittedAt h x = some e ∨ e = s := by
  dsimp only [mergeOneKey] at he
  cases hs1 : s₁ k with
  | none => rw [hs1] at he; exact Or.inl he
  | some n₁ =>
    cases hs2 : s₂ k with
    | none => rw [hs1, hs2] at he; exact Or.inl he
    | some n₂ =>
      rw [hs1, hs2] at he
      dsimp only [RawEGLState.alloc, RawEGLState.setParent] at he
      by_cases hcl : closeH = some k
      · simp only [hcl, ↓reduceIte] at he
        split_ifs at he
        · exact Or.inr (Option.some.inj he).symm
        · exact Or.inr (Option.some.inj he).symm
        · exact Or.inl he
      · simp only [hcl, ↓reduceIte] at he
        split_ifs at he
        · exact Or.inr (Option.some.inj he).symm
        · exact Or.inr (Option.some.inj he).symm
        · exact Or.inl he

private theorem evalMergeTree_emitted_eq_or_old {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} (s : ℕ) (closeH : Option K)
    (t : MergeTree (RawPiece V K)) (st : RawEGLState I) :
    ∀ h x e, (evalMergeTree s closeH t st).2.2.emittedAt h x = some e →
      st.emittedAt h x = some e ∨ e = s := by
  induction t generalizing closeH st with
  | leaf p => intro h x e he; exact Or.inl he
  | node l r ihl ihr =>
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
        · exact mergeOneKey_emitted_eq_or_old s closeH _ _ k acc.1 acc.2.1 acc.2.2 h x e h1
        · exact Or.inr rfl
    rcases hfold (orderedKeys closeH) _ he with h2 | rfl
    · rcases ihr none _ h x e h2 with h1 | rfl
      · exact ihl none st h x e h1
      · exact Or.inr rfl
    · exact Or.inr rfl

theorem rawMacroStep_emitted_eq_or_old {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (pieces : List (RawPiece V K)) (st : RawEGLState I) :
    ∀ h x e, (rawMacroStep I π policy s pieces st).st'.emittedAt h x = some e →
      st.emittedAt h x = some e ∨ e = s.val := by
  have hmres : ∀ h x e, (rawMergeRes I π policy s pieces st).2.2.emittedAt h x = some e →
      st.emittedAt h x = some e ∨ e = s.val := by
    intro h x e he
    dsimp only [rawMergeRes] at he
    by_cases hemp : pieces.filter (fun p => π s ∈ p.boundary) = []
    · simp only [hemp, ne_eq, not_true_eq_false, ↓reduceDIte] at he
      exact Or.inl he
    · simp only [hemp, ne_eq, not_false_eq_true, ↓reduceDIte] at he
      exact evalMergeTree_emitted_eq_or_old s.val _ _ st h x e he
  intro h x e he
  cases hv : π s with
  | inl v =>
    rw [rawMacroStep_eq_inl I π policy s pieces st v hv] at he
    dsimp only [varNodeStep] at he
    have hfold : ∀ (ks : List K) (acc : (K → Option ℕ) × List (K × ℕ) × RawEGLState I),
        (ks.foldl (fun cur k => varNodeOneKey I π s v (rawMergeRes I π policy s pieces st).1.sums k cur)
          acc).2.2.emittedAt h x = some e →
        acc.2.2.emittedAt h x = some e ∨ e = s.val := by
      intro ks
      induction ks with
      | nil => intro acc h0; exact Or.inl h0
      | cons k ks ihk =>
        intro acc h0
        rcases ihk _ h0 with h1 | rfl
        · dsimp only [varNodeOneKey] at h1
          by_cases hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s v k i
          · simp only [hact, ↓reduceIte] at h1
            cases hm_k : (rawMergeRes I π policy s pieces st).1.sums k with
            | none => rw [hm_k] at h1; exact Or.inl h1
            | some na =>
              rw [hm_k] at h1
              dsimp only [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere] at h1
              split_ifs at h1
              · exact Or.inr (Option.some.inj h1).symm
              · exact Or.inl h1
          · simp only [hact, ↓reduceIte] at h1
            exact Or.inl h1
        · exact Or.inr rfl
    rcases hfold (Finset.univ : Finset K).toList _ he with h1 | rfl
    · exact hmres h x e h1
    · exact Or.inr rfl
  | inr hc =>
    rw [rawMacroStep_eq_inr I π policy s pieces st hc hv] at he
    dsimp only at he
    cases hm : (rawMergeRes I π policy s pieces st).1.sums hc with
    | none =>
      rw [hm] at he
      split_ifs at he
      · exact hmres h x e he
      · dsimp only [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere] at he
        split_ifs at he
        · exact Or.inr (Option.some.inj he).symm
        · exact hmres h x e he
    | some na =>
      rw [hm] at he
      dsimp only [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere] at he
      split_ifs at he
      · exact Or.inr (Option.some.inj he).symm
      · exact hmres h x e he

/-- Combined macro-step theorem: advances `StateInv s` to `StateInv (s + 1)` and yields `StateMono`. -/
theorem rawMacroStep_step {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (hinv : StateInv I π policy s.val (Nat.le_of_lt s.isLt)) :
    StateInv I π policy (s.val + 1) s.isLt ∧
    StateMono I π s.val (runRawEGLState I π policy s.val).2
      (runRawEGLState I π policy (s.val + 1)).2 := by
  let prev := runRawEGLState I π policy s.val
  let adjPs := prev.1.filter (fun p => π s ∈ p.boundary)
  let stayPs := prev.1.filter (fun p => π s ∉ p.boundary)
  let mres := rawMergeRes I π policy s prev.1 prev.2
  let out := rawMacroStep I π policy s prev.1 prev.2
  have hnext : runRawEGLState I π policy (s.val + 1) = (out.nextPieces, out.st') := by
    dsimp only [runRawEGLState]; simp only [s.isLt, ↓reduceDIte]; rfl
  have hpost : PostStepProp I π policy s := by
    cases hv : π s with
    | inl x => exact rawMacroStep_post_inl I π policy s hinv x hv
    | inr hc => exact rawMacroStep_post_inr I hI π policy s hinv hc hv
  have hcarry_acc' := rawMacroStep_carry_acc' I hI π policy s hinv
  have hms := rawMacroStep_mergeSummary I π policy s hinv
  have hacc_vb : out.acc'.verts = insert (π s) mres.1.verts ∧
      out.acc'.boundary = (mres.1.boundary ∪ rawUnelimNbrs I π s).erase (π s) ∧
      (letI := Classical.dec (out.acc'.boundary.Nonempty ∨ ∃ h, (out.acc'.sums h).isSome)
       out.nextPieces = if out.acc'.boundary.Nonempty ∨ ∃ h, (out.acc'.sums h).isSome
         then out.acc' :: stayPs else stayPs) := by
    cases hv : π s with
    | inl x =>
      have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [out]; rw [hout, hv]
      · dsimp only [out]; rw [hout, hv]
      · simp only [out, hout, stayPs]; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    | inr hc =>
      have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [out]; rw [hout, hv]
      · dsimp only [out]; rw [hout, hv]
      · simp only [out, hout, stayPs]
  have hhub := hubCompInv_step I π s prev.1 hinv.hub out.acc'
    (fun x => by rw [hacc_vb.1, Finset.mem_insert, hms.verts_iff])
    (by
      rw [hacc_vb.2.1]; congr 1; congr 1
      ext u; rw [hms.boundary_iff, mem_foldl_union RawPiece.boundary]; simp [prev])
    (fun hne ⟨h, hs⟩ => hne ⟨Sum.inr h, (hcarry_acc' h).mpr hs⟩)
  have hmem_next : ∀ p, p ∈ out.nextPieces → p = out.acc' ∨ p ∈ stayPs := by
    intro p hp
    rw [hacc_vb.2.2] at hp
    split_ifs at hp
    · exact List.mem_cons.mp hp
    · exact Or.inr hp
  have hnew_em_eq_s : ∀ h t e, t < out.st'.nextId h → out.st'.emittedAt h t = some e →
      (t < prev.2.nextId h → prev.2.emittedAt h t = none) → e = s.val := by
    intro h t e _ hem hnone0
    rcases rawMacroStep_emitted_eq_or_old I π policy s prev.1 prev.2 h t e hem with hold | rfl
    · exfalso
      by_cases ht0 : t < prev.2.nextId h
      · rw [hnone0 ht0] at hold; cases hold
      · rw [hinv.fresh h t (by dsimp only [prev] at ht0; omega)] at hold; cases hold
    · rfl
  refine ⟨?_, by rw [hnext]; exact hpost.mono⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hub
    rw [hnext]; dsimp only; rw [hacc_vb.2.2]; exact hhub.1
  · -- carry_iff
    rw [hnext]; dsimp only
    intro p hp h
    rcases hmem_next p hp with rfl | hps
    · exact hcarry_acc' h
    · exact hinv.carry_iff p (List.mem_filter.mp hps).1 h
  · -- sums_disjoint
    rw [hnext]; dsimp only; rw [hacc_vb.2.2]
    split_ifs
    · refine List.pairwise_cons.mpr ⟨fun q hq h n₁ n₂ hn₁ hn₂ => ?_, hinv.sums_disjoint.filter _⟩
      rcases (hpost.acc'_sums h n₁ hn₁).2.2.1 with hge | ⟨p, hp, hpn⟩
      · have := (hinv.sums_prop q (List.mem_filter.mp hq).1 h n₂ hn₂).1; omega
      · exact fun heq => stayPs_sums_outside_adjPs hinv hq hn₂ hp (heq ▸ hpn)
    · exact hinv.sums_disjoint.filter _
  · -- sums_prop
    rw [hnext]; dsimp only
    intro p hp h n hn
    rcases hmem_next p hp with rfl | hps
    · have ha := hpost.acc'_sums h n hn
      exact ⟨ha.1, ha.2.1, ha.2.2.2⟩
    · have hsp := hpost.stay_pres p hps h n hn
      have hp0 := hinv.sums_prop p (List.mem_filter.mp hps).1 h n hn
      rcases hp0.2.2 with ⟨hc0, hmv⟩
      have hcr := hpost.mono.createdAt_eq h n hp0.1
      have hc1 : out.st'.createdAt h n < Fintype.card (V ⊕ K) := by rw [hcr]; exact hc0
      refine ⟨hsp.1, hsp.2.1, hc1, ?_⟩
      have hfin : (⟨out.st'.createdAt h n, hc1⟩ : Fin (Fintype.card (V ⊕ K))) =
          ⟨prev.2.createdAt h n, hc0⟩ := Fin.ext hcr
      rw [hfin]; exact hmv
  · -- fresh
    rw [hnext]; dsimp only; exact hpost.fresh
  · -- created_lt
    rw [hnext]; dsimp only
    intro h t ht
    by_cases ht0 : t < prev.2.nextId h
    · rw [hpost.mono.createdAt_eq h t ht0]; exact Nat.lt_succ_of_lt (hinv.created_lt h t ht0)
    · rw [hpost.created_new h t (by dsimp only [prev] at ht0; omega) ht]; exact Nat.lt_succ_self _
  · -- unemitted_iff
    rw [hnext]; dsimp only
    intro h t ht
    have hun := hpost.unemitted_iff h t ht; dsimp only at hun
    rw [hun, hacc_vb.2.2]
    split_ifs with hcond
    · simp only [List.mem_cons, exists_eq_or_imp]; rfl
    · have hnone_acc : out.acc'.sums h = none := by
        cases hs : out.acc'.sums h with
        | none => rfl
        | some _ => exact absurd (Or.inr ⟨h, by simp [hs]⟩) hcond
      change (_ ∨ out.acc'.sums h = some t ∨ ∃ p ∈ stayPs, p.sums h = some t) ↔ _
      simp only [hnone_acc, reduceCtorEq, false_or]; rfl
  · -- emitted_prop
    rw [hnext]; dsimp only
    intro h t e ht hem
    by_cases hold : t < prev.2.nextId h ∧ (prev.2.emittedAt h t).isSome
    · have hp1 := hpost.mono.emitted_eq h t hold.1 hold.2
      have hem0 : prev.2.emittedAt h t = some e := hp1.2.symm.trans hem
      have he0 := hinv.emitted_prop h t e hold.1 hem0
      rcases he0.2.2.2.2 with ⟨hc0, he_lt, hreach⟩
      have hcr_t := hpost.mono.createdAt_eq h t hold.1
      have hcr_p := hpost.mono.createdAt_eq h (prev.2.parentOf h t) he0.2.2.1
      have hc1 : out.st'.createdAt h t < Fintype.card (V ⊕ K) := by rw [hcr_t]; exact hc0
      rw [hp1.1]
      refine ⟨Nat.lt_succ_of_lt he0.1, he0.2.1, lt_of_lt_of_le he0.2.2.1 (hpost.mono.nextId_le h),
        hcr_p.trans he0.2.2.2.1, hc1, he_lt, ?_⟩
      have hfin : (⟨out.st'.createdAt h t, hc1⟩ : Fin (Fintype.card (V ⊕ K))) =
          ⟨prev.2.createdAt h t, hc0⟩ := Fin.ext hcr_t
      rw [hfin]; exact hreach
    · have hnone0 : t < prev.2.nextId h → prev.2.emittedAt h t = none := by
        intro ht0
        cases h0 : prev.2.emittedAt h t with
        | none => rfl
        | some _ => exact absurd ⟨ht0, by simp [h0]⟩ hold
      have he_eq : e = s.val := hnew_em_eq_s h t e ht hem hnone0
      subst he_eq
      have hnp := hpost.newly_emitted_prop h t ht ⟨hem, hnone0⟩
      rcases hnp.2.2.2 with ⟨hc1, hreach⟩
      exact ⟨Nat.lt_succ_self _, hnp.1, hnp.2.1, hnp.2.2.1, hc1, s.isLt, hreach⟩
  · -- leaf_term
    rw [hnext]; dsimp only
    intro h t ht hleaf
    by_cases ht0 : t < prev.2.nextId h
    · have hleaf0 : ∀ c < prev.2.nextId h, (prev.2.emittedAt h c).isSome → prev.2.parentOf h c ≠ t := by
        intro c hc hcs hpar
        have hp1 := hpost.mono.emitted_eq h c hc hcs
        exact hleaf c (lt_of_lt_of_le hc (hpost.mono.nextId_le h)) (hp1.2 ▸ hcs) (hp1.1.trans hpar)
      rcases hinv.leaf_term h t ht0 hleaf0 with ⟨i, hi_as, hi_ts⟩
      have hlt_s : termStep I π h i < s.val := hi_ts.symm ▸ hinv.created_lt h t ht0
      exact ⟨i, (hpost.mono.assignOf_eq h i hlt_s).trans hi_as,
        hi_ts.trans (hpost.mono.createdAt_eq h t ht0).symm⟩
    · have hge0 : (runRawEGLState I π policy s.val).2.nextId h ≤ t := by dsimp only [prev] at ht0; omega
      rcases hpost.new_leaf_term h t hge0 ht hleaf with ⟨i, hi_as, hi_ts⟩
      exact ⟨i, hi_as, hi_ts.trans (hpost.created_new h t hge0 ht).symm⟩
  · -- hub_done
    rw [hnext]; dsimp only
    intro h hh
    by_cases hh0 : (π.symm (Sum.inr h)).val < s.val
    · have hd0 := hinv.hub_done h hh0
      have hrp := hpost.mono.rootOf_eq h hh0
      rw [hrp.1, hrp.2.1]
      exact ⟨le_trans hd0.1 (hpost.mono.nextId_le h),
        lt_of_lt_of_le hd0.2.1 (hpost.mono.nextId_le h), hd0.2.2.1,
        (hpost.mono.createdAt_eq h _ hd0.2.1).trans hd0.2.2.2⟩
    · have heq : (π.symm (Sum.inr h)).val = s.val := by omega
      have hvs : π s = Sum.inr h := by
        have hfin : s = π.symm (Sum.inr h) := Fin.ext heq.symm
        rw [hfin, π.apply_symm_apply]
      have hc := hpost.hub_created h hvs
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.trans heq.symm⟩
  · -- term_done
    rw [hnext]; dsimp only
    intro h i hts
    by_cases hlt0 : termStep I π h i < s.val
    · have td0 := hinv.term_done h i hlt0
      rw [hpost.mono.assignOf_eq h i hlt0]
      exact ⟨lt_of_lt_of_le td0.1 (hpost.mono.nextId_le h),
        (hpost.mono.createdAt_eq h _ td0.1).trans td0.2⟩
    · have heq : termStep I π h i = s.val := by omega
      have ta := hpost.term_assigned h i heq
      exact ⟨ta.1, ta.2.trans heq.symm⟩
  · -- em_nodup
    rw [rawPrefixEmit_succ]
    refine List.nodup_append.mpr ⟨hinv.em_nodup, hpost.emit_nodup, ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := (hinv.em_mem a).mp ha
    have h2 := (hpost.emit_mem a).mp hb
    cases a with
    | inl v =>
      dsimp only at h1 h2
      have : (π.symm (Sum.inl v)).val = s.val := by rw [← h2, π.symm_apply_apply]
      omega
    | inr p =>
      rcases p with ⟨h, t⟩
      dsimp only at h1 h2
      rw [h2.2.2 h1.1] at h1; simp at h1
  · -- em_mem
    intro z
    have hpm := hpost.emit_mem z
    dsimp only at hpm
    rw [rawPrefixEmit_succ, List.mem_append, hinv.em_mem, hnext]
    change _ ∨ z ∈ out.emitStep ↔ _
    rw [hpm]
    dsimp only
    cases z with
    | inl v =>
      constructor
      · rintro (hlt | heq)
        · exact Nat.lt_succ_of_lt hlt
        · have : (π.symm (Sum.inl v)).val = s.val := by rw [← heq, π.symm_apply_apply]
          omega
      · intro hlt
        by_cases h0 : (π.symm (Sum.inl v)).val < s.val
        · exact Or.inl h0
        · right
          have hfin : s = π.symm (Sum.inl v) := Fin.ext (by omega)
          rw [hfin, π.apply_symm_apply]
    | inr p =>
      rcases p with ⟨h, t⟩
      constructor
      · rintro (⟨ht0, hcs⟩ | ⟨ht1, hem, _⟩)
        · have hp1 := hpost.mono.emitted_eq h t ht0 hcs
          exact ⟨lt_of_lt_of_le ht0 (hpost.mono.nextId_le h), hp1.2 ▸ hcs⟩
        · exact ⟨ht1, by rw [hem]; rfl⟩
      · rintro ⟨ht1, hcs⟩
        by_cases hold : t < prev.2.nextId h ∧ (prev.2.emittedAt h t).isSome
        · exact Or.inl hold
        · right
          have hnone0 : t < prev.2.nextId h → prev.2.emittedAt h t = none := by
            intro ht0
            cases h0 : prev.2.emittedAt h t with
            | none => rfl
            | some _ => exact absurd ⟨ht0, by simp [h0]⟩ hold
          rcases Option.isSome_iff_exists.mp hcs with ⟨e, he⟩
          have heq := hnew_em_eq_s h t e ht1 he hnone0
          exact ⟨ht1, by rw [he, heq], hnone0⟩

/-- `StateInv` holds at every step `0 ≤ s ≤ n`. -/
theorem runRawEGLState_inv {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : ℕ) (hs : s ≤ Fintype.card (V ⊕ K)) :
    StateInv I π policy s hs := by
  induction s with
  | zero => exact stateInv_zero I π policy
  | succ k ih => exact (rawMacroStep_step I hI π policy ⟨k, hs⟩ (ih (Nat.le_of_lt hs))).1

/-- `StateMono` holds between any two steps `s₁ ≤ s₂ ≤ n`. -/
theorem runRawEGLState_mono {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) (hs₂ : s₂ ≤ Fintype.card (V ⊕ K)) :
    StateMono I π s₁ (runRawEGLState I π policy s₁).2 (runRawEGLState I π policy s₂).2 := by
  induction s₂ with
  | zero =>
    have h0 : s₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst h0; exact StateMono.refl _ _ _ _
  | succ k ih =>
    by_cases hlt : s₁ ≤ k
    · exact (ih hlt (Nat.le_of_lt hs₂)).trans hlt
        (rawMacroStep_step I hI π policy ⟨k, hs₂⟩ (runRawEGLState_inv I hI π policy k (Nat.le_of_lt hs₂))).2
    · have heq : s₁ = k + 1 := by omega
      subst heq; exact StateMono.refl _ _ _ _

/-! ### 2. Finalization (`finalizeLifting`, `finalizeOrdering`) and `MergeReduce` Lifting -/

theorem runRawEGLState_end_pieces_nil {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) :
    (runRawEGLState I π policy (Fintype.card (V ⊕ K))).1 = [] := by
  have hinv := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
  cases hp : (runRawEGLState I π policy (Fintype.card (V ⊕ K))).1 with
  | nil => rfl
  | cons p ps =>
    exfalso
    have hmem : p ∈ (runRawEGLState I π policy (Fintype.card (V ⊕ K))).1 := by
      rw [hp]; exact List.mem_cons_self
    obtain ⟨u, hu⟩ := hinv.hub.boundary_nonempty p hmem
    have hge := ((hinv.hub.boundary_iff p hmem u).mp hu).1
    have hlt := (π.symm u).isLt
    omega

/-- Finalized `PartialSumLifting` read off from the terminal raw EGL state at step `n`. -/
noncomputable def finalizeLifting {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) : PartialSumLifting I where
  tree h :=
    let n := Fintype.card (V ⊕ K)
    let stF := (runRawEGLState I π policy n).2
    let hinvF := runRawEGLState_inv I hI π policy n le_rfl
    let rt : Fin (stF.nextId h) := ⟨stF.rootOf h, (hinvF.hub_done h (π.symm (Sum.inr h)).isLt).2.1⟩
    { numNodes := stF.nextId h
      root := rt
      parent := fun t =>
        if ht : stF.parentOf h t.val < stF.nextId h then ⟨stF.parentOf h t.val, ht⟩ else rt
      assign := fun i => ⟨stF.assignOf h i, (hinvF.term_done h i (termStep_lt I π h i)).1⟩ }

theorem finalizeLifting_unemitted_iff {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (h : K) (t : ℕ)
    (ht : t < (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.nextId h) :
    (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.emittedAt h t = none ↔
      t = (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf h := by
  have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
  rw [hinvF.unemitted_iff h t ht, runRawEGLState_end_pieces_nil I hI π policy]
  simp only [List.not_mem_nil, false_and, exists_false, or_false, (π.symm (Sum.inr h)).isLt, true_and]

theorem finalizeLifting_parent_of_ne_root {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (h : K)
    (t : Fin ((finalizeLifting I hI π policy).tree h).numNodes)
    (hne : t ≠ ((finalizeLifting I hI π policy).tree h).root) :
    let stF := (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2
    (((finalizeLifting I hI π policy).tree h).parent t).val = stF.parentOf h t.val ∧
    t.val < (((finalizeLifting I hI π policy).tree h).parent t).val ∧
    ∃ e < Fintype.card (V ⊕ K), stF.emittedAt h t.val = some e ∧
      stF.createdAt h (stF.parentOf h t.val) = e := by
  have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
  have ht_ne : t.val ≠ (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf h :=
    fun heq => hne (Fin.ext heq)
  have hem_ne : (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.emittedAt h t.val ≠ none := by
    intro hnone
    exact ht_ne ((finalizeLifting_unemitted_iff I hI π policy h t.val t.isLt).mp hnone)
  cases he : (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.emittedAt h t.val with
  | none => exact absurd he hem_ne
  | some e =>
    have hep := hinvF.emitted_prop h t.val e t.isLt he
    have hpar_val : (((finalizeLifting I hI π policy).tree h).parent t).val =
        (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.parentOf h t.val := by
      dsimp only [finalizeLifting]
      simp only [hep.2.2.1, ↓reduceDIte]
    exact ⟨hpar_val, by rw [hpar_val]; exact hep.2.1, e, hep.1, he, hep.2.2.2.1⟩

/-- Every finalized EGL lifting is a valid `Def. 8` `PartialSumLifting`. -/
theorem finalizeLifting_valid {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) :
    (finalizeLifting I hI π policy).Valid := by
  intro h
  set n := Fintype.card (V ⊕ K)
  set stF := (runRawEGLState I π policy n).2
  have hinvF := runRawEGLState_inv I hI π policy n le_rfl
  have hhd := hinvF.hub_done h (π.symm (Sum.inr h)).isLt
  refine ⟨hhd.1, ?_, ?_, ?_⟩
  · -- parent root = root
    apply Fin.ext
    dsimp only [finalizeLifting]
    have hlt : (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.parentOf h
        ((runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf h) <
        (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.nextId h := by
      dsimp only [stF, n] at hhd; rw [hhd.2.2.1]; exact hhd.2.1
    simp only [hlt, ↓reduceDIte]
    exact hhd.2.2.1
  · -- every node reaches root in finite steps (strictly increasing IDs)
    suffices ∀ m (t : Fin ((finalizeLifting I hI π policy).tree h).numNodes),
        ((finalizeLifting I hI π policy).tree h).numNodes - t.val ≤ m →
        ∃ d, ((finalizeLifting I hI π policy).tree h).parent^[d] t =
          ((finalizeLifting I hI π policy).tree h).root by
      intro t; exact this _ t le_rfl
    intro m
    induction m with
    | zero =>
      intro t hm; exfalso; have := t.isLt; omega
    | succ m ih =>
      intro t hm
      by_cases hrt : t = ((finalizeLifting I hI π policy).tree h).root
      · exact ⟨0, hrt⟩
      · have hp := finalizeLifting_parent_of_ne_root I hI π policy h t hrt
        obtain ⟨d, hd⟩ := ih (((finalizeLifting I hI π policy).tree h).parent t) (by
          have := t.isLt; have := hp.2.1; omega)
        exact ⟨d + 1, by rw [Function.iterate_succ_apply]; exact hd⟩
  · -- every leaf carries at least one term
    intro t hleaf
    have hleaf' : ∀ c < stF.nextId h, (stF.emittedAt h c).isSome → stF.parentOf h c ≠ t.val := by
      intro c hc hcs hpar
      have hc_ne : (⟨c, hc⟩ : Fin ((finalizeLifting I hI π policy).tree h).numNodes) ≠
          ((finalizeLifting I hI π policy).tree h).root := by
        intro heq
        have hval : c = stF.rootOf h := congrArg Fin.val heq
        have hnone := (finalizeLifting_unemitted_iff I hI π policy h c hc).mpr hval
        rw [hnone] at hcs; simp at hcs
      have hp := finalizeLifting_parent_of_ne_root I hI π policy h ⟨c, hc⟩ hc_ne
      exact hleaf ⟨c, hc⟩ hc_ne (Fin.ext (hp.1.trans hpar))
    obtain ⟨i, hi, _⟩ := hinvF.leaf_term h t.val t.isLt hleaf'
    exact ⟨i, Fin.ext hi⟩

/-- Convert a raw `(h, t)` pair to `Option (AuxVar L)` for `L := finalizeLifting ...`. -/
noncomputable def toLiftedAux {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (p : K × ℕ) :
    Option (AuxVar (finalizeLifting I hI π policy)) :=
  let L := finalizeLifting I hI π policy
  if ht : p.2 < (L.tree p.1).numNodes then
    if hne : (⟨p.2, ht⟩ : Fin (L.tree p.1).numNodes) ≠ (L.tree p.1).root then
      some ⟨p.1, ⟨⟨p.2, ht⟩, hne⟩⟩
    else none
  else none

/-- Convert a raw emitted item `V ⊕ (K × ℕ)` to `Option (V ⊕ AuxVar L)`. -/
noncomputable def toLiftedItem {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) :
    V ⊕ (K × ℕ) → Option (V ⊕ AuxVar (finalizeLifting I hI π policy))
  | Sum.inl v => some (Sum.inl v)
  | Sum.inr p => (toLiftedAux I hI π policy p).map Sum.inr

theorem toLiftedAux_eq_some_iff {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (p : K × ℕ)
    (a : AuxVar (finalizeLifting I hI π policy)) :
    toLiftedAux I hI π policy p = some a ↔ p = (a.1, a.2.1.val) := by
  rcases p with ⟨h, t⟩
  rcases a with ⟨h', ⟨⟨t', ht'⟩, hne'⟩⟩
  dsimp only [toLiftedAux]
  constructor
  · intro heq
    split_ifs at heq with h1 h2
    have hsig := Option.some.inj heq
    cases hsig
    rfl
  · rintro ⟨rfl, rfl⟩
    simp only [ht', ↓reduceDIte]
    split_ifs with h2
    · rfl
    · exact absurd hne' h2

theorem toLiftedAux_of_emitted {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (h : K) (t : ℕ)
    (ht : t < (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.nextId h)
    (hem : ((runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.emittedAt h t).isSome) :
    ∃ (hne : (⟨t, ht⟩ : Fin ((finalizeLifting I hI π policy).tree h).numNodes) ≠
        ((finalizeLifting I hI π policy).tree h).root),
      toLiftedAux I hI π policy (h, t) = some ⟨h, ⟨⟨t, ht⟩, hne⟩⟩ := by
  have hne : (⟨t, ht⟩ : Fin ((finalizeLifting I hI π policy).tree h).numNodes) ≠
      ((finalizeLifting I hI π policy).tree h).root := by
    intro heq
    have hnone := (finalizeLifting_unemitted_iff I hI π policy h t ht).mpr (congrArg Fin.val heq)
    rw [hnone] at hem; simp at hem
  exact ⟨hne, (toLiftedAux_eq_some_iff I hI π policy (h, t) ⟨h, ⟨⟨t, ht⟩, hne⟩⟩).mpr rfl⟩

theorem toLiftedItem_inj {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) {z₁ z₂ : V ⊕ (K × ℕ)}
    {w : V ⊕ AuxVar (finalizeLifting I hI π policy)}
    (h1 : toLiftedItem I hI π policy z₁ = some w)
    (h2 : toLiftedItem I hI π policy z₂ = some w) : z₁ = z₂ := by
  cases z₁ with
  | inl v₁ =>
    cases z₂ with
    | inl v₂ =>
      dsimp only [toLiftedItem] at h1 h2
      have := Option.some.inj (h1.trans h2.symm)
      exact congrArg Sum.inl (Sum.inl.inj this)
    | inr p₂ =>
      dsimp only [toLiftedItem] at h1 h2
      cases ha : toLiftedAux I hI π policy p₂ <;> rw [ha] at h2
      · cases h2
      · have := Option.some.inj (h1.trans h2.symm); cases this
  | inr p₁ =>
    cases z₂ with
    | inl v₂ =>
      dsimp only [toLiftedItem] at h1 h2
      cases ha : toLiftedAux I hI π policy p₁ <;> rw [ha] at h1
      · cases h1
      · have := Option.some.inj (h1.trans h2.symm); cases this
    | inr p₂ =>
      dsimp only [toLiftedItem] at h1 h2
      cases ha₁ : toLiftedAux I hI π policy p₁ with
      | none => rw [ha₁] at h1; cases h1
      | some a₁ =>
        cases ha₂ : toLiftedAux I hI π policy p₂ with
        | none => rw [ha₂] at h2; cases h2
        | some a₂ =>
          rw [ha₁] at h1; rw [ha₂] at h2
          have ha_eq : a₁ = a₂ := Sum.inr.inj ((Option.some.inj h1).trans (Option.some.inj h2).symm)
          subst ha_eq
          have e1 := (toLiftedAux_eq_some_iff I hI π policy p₁ a₁).mp ha₁
          have e2 := (toLiftedAux_eq_some_iff I hI π policy p₂ a₁).mp ha₂
          exact congrArg Sum.inr (e1.trans e2.symm)

theorem filterMap_nodup_of_inj {α β : Type*} {f : α → Option β}
    (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂)
    {l : List α} (hnd : l.Nodup) : (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hl⟩
    dsimp only [List.filterMap_cons]
    cases hf : f a with
    | none => exact ih hl
    | some b =>
      refine List.nodup_cons.mpr ⟨?_, ih hl⟩
      intro hb
      rcases List.mem_filterMap.mp hb with ⟨a', ha', hfa'⟩
      exact ha (hinj a a' b hf hfa' ▸ ha')

/-- Full finalized emission list in `V ⊕ AuxVar L`. -/
noncomputable def liftedEmitList {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) :
    List (V ⊕ AuxVar (finalizeLifting I hI π policy)) :=
  (rawPrefixEmit I π policy (Fintype.card (V ⊕ K)) le_rfl).filterMap
    (toLiftedItem I hI π policy)

theorem liftedEmitList_nodup {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) :
    (liftedEmitList I hI π policy).Nodup :=
  filterMap_nodup_of_inj (fun _ _ _ h1 h2 => toLiftedItem_inj I hI π policy h1 h2)
    (runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl).em_nodup

theorem liftedEmitList_complete {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K)
    (w : V ⊕ AuxVar (finalizeLifting I hI π policy)) :
    w ∈ liftedEmitList I hI π policy := by
  have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
  rw [liftedEmitList, List.mem_filterMap]
  cases w with
  | inl v =>
    refine ⟨Sum.inl v, (hinvF.em_mem (Sum.inl v)).mpr (π.symm (Sum.inl v)).isLt, rfl⟩
  | inr a =>
    rcases a with ⟨h, ⟨t, hne⟩⟩
    have hp := finalizeLifting_parent_of_ne_root I hI π policy h t hne
    rcases hp.2.2 with ⟨e, _, he, _⟩
    refine ⟨Sum.inr (h, t.val), (hinvF.em_mem (Sum.inr (h, t.val))).mpr ⟨t.isLt, by rw [he]; rfl⟩, ?_⟩
    dsimp only [toLiftedItem]
    rw [(toLiftedAux_eq_some_iff I hI π policy (h, t.val) ⟨h, ⟨t, hne⟩⟩).mpr rfl]; rfl

/-- Finalized elimination ordering `π'` on `V ⊕ AuxVar L`. -/
noncomputable def finalizeOrdering {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) :
    EliminationOrdering (V ⊕ AuxVar (finalizeLifting I hI π policy)) :=
  equivOfNodupComplete (liftedEmitList I hI π policy)
    (liftedEmitList_nodup I hI π policy)
    (liftedEmitList_complete I hI π policy)

theorem map_finalizeOrdering {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) :
    (List.finRange (Fintype.card (V ⊕ AuxVar (finalizeLifting I hI π policy)))).map
      (finalizeOrdering I hI π policy) =
      (List.finRange (Fintype.card (V ⊕ K))).flatMap
        (fun s => (rawStepEmit I π policy s).filterMap (toLiftedItem I hI π policy)) := by
  rw [finalizeOrdering, map_equivOfNodupComplete, liftedEmitList, rawPrefixEmit, List.filterMap_flatMap]
  congr 1
  simp [List.map_id']

/-- Lift a raw piece into `PieceState I (finalizeLifting I hI π policy)`. -/
noncomputable def liftRawPiece {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (p : RawPiece V K) :
    PieceState I (finalizeLifting I hI π policy) where
  boundary := p.boundary
  sums h := match p.sums h with
    | none => none
    | some t =>
        let L := finalizeLifting I hI π policy
        if ht : t < (L.tree h).numNodes then
          if hne : (⟨t, ht⟩ : Fin (L.tree h).numNodes) ≠ (L.tree h).root then
            some ⟨⟨t, ht⟩, hne⟩
          else none
        else none

theorem liftRawPiece_sums_some {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (p : RawPiece V K) (h : K) (t : ℕ)
    (hp : p.sums h = some t)
    (ht : t < ((finalizeLifting I hI π policy).tree h).numNodes)
    (hne : (⟨t, ht⟩ : Fin ((finalizeLifting I hI π policy).tree h).numNodes) ≠
      ((finalizeLifting I hI π policy).tree h).root) :
    (liftRawPiece I hI π policy p).sums h = some ⟨⟨t, ht⟩, hne⟩ := by
  dsimp only [liftRawPiece]
  rw [hp]
  simp only [ht, ↓reduceDIte]
  split_ifs with h2
  · rfl
  · exact absurd hne h2

theorem liftRawPiece_sums_none {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (p : RawPiece V K) (h : K)
    (hp : p.sums h = none) :
    (liftRawPiece I hI π policy p).sums h = none := by
  dsimp only [liftRawPiece]; rw [hp]

theorem liftRawPiece_varBoundary {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (p : RawPiece V K) :
    (liftRawPiece I hI π policy p).varBoundary = varPart p.boundary := by
  ext v
  simp only [PieceState.varBoundary, liftRawPiece, varPart, Finset.mem_biUnion]
  rfl

theorem liftRawPiece_openConstraints {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (p : RawPiece V K)
    (hcarry : ∀ h : K, Sum.inr h ∈ p.boundary ↔ (p.sums h).isSome)
    (hvalid : ∀ h t, p.sums h = some t →
      t < ((finalizeLifting I hI π policy).tree h).numNodes ∧
      t ≠ ((finalizeLifting I hI π policy).tree h).root.val) :
    (liftRawPiece I hI π policy p).openConstraints = hubPart p.boundary := by
  ext h
  have hmem_hub : h ∈ hubPart p.boundary ↔ Sum.inr h ∈ p.boundary := by
    simp only [hubPart, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, hx, hxh⟩
      cases x with
      | inl _ => simp at hxh
      | inr k => simp only [Finset.mem_singleton] at hxh; subst hxh; exact hx
    · intro hx; exact ⟨Sum.inr h, hx, Finset.mem_singleton_self _⟩
  simp only [PieceState.openConstraints, Finset.mem_filter, Finset.mem_univ, true_and,
    hmem_hub, hcarry h]
  cases hs : p.sums h with
  | none => rw [liftRawPiece_sums_none I hI π policy p h hs]; simp
  | some t =>
    obtain ⟨ht, hne⟩ := hvalid h t hs
    rw [liftRawPiece_sums_some I hI π policy p h t hs ht (fun heq => hne (congrArg Fin.val heq))]
    simp

/-! ### 3. `MergeReduce` Tree Combinators & `evalMergeTree_mergeReduce` -/

theorem MergeReduce.singleton {V K : Type*} [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {L : PartialSumLifting I}
    (closeH : Option K) (p : PieceState I L) :
    MergeReduce I L closeH [p] p [] :=
  ⟨0, fun _ => [p], Fin.elim0, rfl, rfl, fun j => Fin.elim0 j, rfl⟩

private theorem finRange_flatMap_add {α : Type*} (k₁ k₂ : ℕ) (f : Fin (k₁ + k₂) → List α) :
    (List.finRange (k₁ + k₂)).flatMap f =
      (List.finRange k₁).flatMap (fun i => f ⟨i.val, by omega⟩) ++
      (List.finRange k₂).flatMap (fun i => f ⟨k₁ + i.val, by omega⟩) := by
  induction k₂ with
  | zero => simp
  | succ k₂ ih =>
    have hL : List.finRange (k₁ + (k₂ + 1)) =
        (List.finRange (k₁ + k₂)).map Fin.castSucc ++ [Fin.last (k₁ + k₂)] :=
      @List.finRange_succ_last (k₁ + k₂)
    have hR : List.finRange (k₂ + 1) =
        (List.finRange k₂).map Fin.castSucc ++ [Fin.last k₂] :=
      @List.finRange_succ_last k₂
    rw [hL, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_map, hR, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.flatMap_map, ← List.append_assoc]
    congr 1
    exact ih (fun i => f i.castSucc)

theorem MergeReduce.node {V K : Type*} [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {L : PartialSumLifting I}
    {closeH : Option K} {ps₁ ps₂ : List (PieceState I L)}
    {m₁ m₂ m₃ : PieceState I L} {em₁ em₂ em₃ : List (AuxVar L)}
    (h1 : MergeReduce I L none ps₁ m₁ em₁)
    (h2 : MergeReduce I L none ps₂ m₂ em₂)
    (hm : ValidMergeStep I L closeH m₁ m₂ m₃ em₃) :
    MergeReduce I L closeH (ps₁ ++ ps₂) m₃ (em₁ ++ em₂ ++ em₃) := by
  rcases h1 with ⟨k₁, st₁, e₁, hst1_0, hst1_end, hstep1, hem1⟩
  rcases h2 with ⟨k₂, st₂, e₂, hst2_0, hst2_end, hstep2, hem2⟩
  let steps := k₁ + k₂ + 1
  let state : Fin (steps + 1) → List (PieceState I L) := fun i =>
    if h1 : i.val ≤ k₁ then st₁ ⟨i.val, by omega⟩ ++ ps₂
    else if h2 : i.val ≤ k₁ + k₂ then m₁ :: st₂ ⟨i.val - k₁, by omega⟩
    else [m₃]
  let em : Fin steps → List (AuxVar L) := fun j =>
    if h1 : j.val < k₁ then e₁ ⟨j.val, h1⟩
    else if h2 : j.val < k₁ + k₂ then e₂ ⟨j.val - k₁, by omega⟩
    else em₃
  refine ⟨steps, state, em, ?_, ?_, ?_, ?_⟩
  · dsimp only [state]
    simp only [Nat.zero_le, ↓reduceDIte, hst1_0]
  · dsimp only [state, steps]
    have h1n : ¬ k₁ + k₂ + 1 ≤ k₁ := by omega
    have h2n : ¬ k₁ + k₂ + 1 ≤ k₁ + k₂ := by omega
    simp only [h1n, h2n, ↓reduceDIte]
  · intro j
    by_cases hj1 : j.val < k₁
    · rcases hstep1 ⟨j.val, hj1⟩ with ⟨p₁, p₂, m, rest, hp_pre, hp_post, hv⟩
      have hne_end : j.val + 1 ≠ steps := by omega
      have hv' : ValidMergeStep I L none p₁ p₂ m (e₁ ⟨j.val, hj1⟩) := by
        simpa using hv
      refine ⟨p₁, p₂, m, rest ++ ps₂, ?_, ?_, ?_⟩
      · dsimp only [state]
        simp only [Fin.val_castSucc, show j.val ≤ k₁ by omega, ↓reduceDIte]
        exact hp_pre.append_right ps₂
      · dsimp only [state]
        simp only [Fin.val_succ, show j.val + 1 ≤ k₁ by omega, ↓reduceDIte]
        exact hp_post.append_right ps₂
      · dsimp only [em]
        simp only [hne_end, ↓reduceIte, hj1, ↓reduceDIte]
        exact hv'
    · by_cases hj2 : j.val < k₁ + k₂
      · rcases hstep2 ⟨j.val - k₁, by omega⟩ with ⟨p₁, p₂, m, rest, hp_pre, hp_post, hv⟩
        have hne_end : j.val + 1 ≠ steps := by omega
        have hv' : ValidMergeStep I L none p₁ p₂ m (e₂ ⟨j.val - k₁, by omega⟩) := by
          simpa using hv
        have hpre_eq : state j.castSucc = m₁ :: st₂ ⟨j.val - k₁, by omega⟩ := by
          dsimp only [state]
          simp only [Fin.val_castSucc]
          by_cases hjeq : j.val = k₁
          · simp only [show j.val ≤ k₁ by omega, ↓reduceDIte]
            have hfin1 : (⟨j.val, by omega⟩ : Fin (k₁ + 1)) = ⟨k₁, Nat.lt_succ_self k₁⟩ := Fin.ext hjeq
            have hfin2 : (⟨j.val - k₁, by omega⟩ : Fin (k₂ + 1)) = ⟨0, Nat.zero_lt_succ k₂⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin1, hst1_end, hfin2, hst2_0]; rfl
          · simp only [show ¬ j.val ≤ k₁ by omega, show j.val ≤ k₁ + k₂ by omega, ↓reduceDIte]
        have hpost_eq : state j.succ = m₁ :: st₂ ⟨j.val - k₁ + 1, by omega⟩ := by
          dsimp only [state]
          simp only [Fin.val_succ, show ¬ j.val + 1 ≤ k₁ by omega, show j.val + 1 ≤ k₁ + k₂ by omega,
            ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp only; omega)
        refine ⟨p₁, p₂, m, m₁ :: rest, ?_, ?_, ?_⟩
        · rw [hpre_eq]
          have h1p : (m₁ :: st₂ ⟨j.val - k₁, by omega⟩).Perm (m₁ :: p₁ :: p₂ :: rest) :=
            hp_pre.cons m₁
          exact h1p.trans ((List.Perm.swap p₁ m₁ (p₂ :: rest)).trans
            ((List.Perm.swap p₂ m₁ rest).cons p₁))
        · rw [hpost_eq]
          exact (hp_post.cons m₁).trans (List.Perm.swap m m₁ rest)
        · dsimp only [em]
          simp only [hne_end, ↓reduceIte, hj1, hj2, ↓reduceDIte]
          exact hv'
      · have hj_eq : j.val = k₁ + k₂ := by omega
        have hpre_eq : state j.castSucc = [m₁, m₂] := by
          dsimp only [state]
          simp only [Fin.val_castSucc]
          by_cases hk2 : k₂ = 0
          · simp only [show j.val ≤ k₁ by omega, ↓reduceDIte]
            have hfin1 : (⟨j.val, by omega⟩ : Fin (k₁ + 1)) = ⟨k₁, Nat.lt_succ_self k₁⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin1, hst1_end]
            have hps2 : ps₂ = [m₂] := by
              rw [← hst2_0, ← hst2_end]; congr 1; exact Fin.ext (by dsimp only; omega)
            rw [hps2]; rfl
          · simp only [show ¬ j.val ≤ k₁ by omega, show j.val ≤ k₁ + k₂ by omega, ↓reduceDIte]
            have hfin2 : (⟨j.val - k₁, by omega⟩ : Fin (k₂ + 1)) = ⟨k₂, Nat.lt_succ_self k₂⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin2, hst2_end]
        have hpost_eq : state j.succ = [m₃] := by
          dsimp only [state]
          simp only [Fin.val_succ, show ¬ j.val + 1 ≤ k₁ by omega, show ¬ j.val + 1 ≤ k₁ + k₂ by omega,
            ↓reduceDIte]
        refine ⟨m₁, m₂, m₃, [], ?_, ?_, ?_⟩
        · rw [hpre_eq]
        · rw [hpost_eq]
        · dsimp only [em, steps]
          simp only [show j.val + 1 = k₁ + k₂ + 1 by omega, ↓reduceIte, hj1, hj2, ↓reduceDIte]
          exact hm
  · dsimp only [steps]
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.flatMap_map, finRange_flatMap_add k₁ k₂]
    have h1e : (List.finRange k₁).flatMap (fun i => em (⟨i.val, by omega⟩ : Fin (k₁ + k₂)).castSucc) = em₁ := by
      rw [hem1]; congr 1; funext i; dsimp only [em]
      simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
    have h2e : (List.finRange k₂).flatMap (fun i => em (⟨k₁ + i.val, by omega⟩ : Fin (k₁ + k₂)).castSucc) = em₂ := by
      rw [hem2]; congr 1; funext i; dsimp only [em]
      simp only [Fin.val_castSucc, show ¬ k₁ + i.val < k₁ by omega,
        show k₁ + i.val < k₁ + k₂ by omega, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    have h3e : em (Fin.last (k₁ + k₂)) = em₃ := by
      dsimp only [em]
      simp only [Fin.val_last, show ¬ k₁ + k₂ < k₁ by omega, show ¬ k₁ + k₂ < k₁ + k₂ by omega,
        ↓reduceDIte]
    rw [h1e, h2e, h3e]

theorem MergeTree.leaves_nonempty {α : Type*} (t : MergeTree α) : ∃ p, p ∈ t.leaves := by
  induction t with
  | leaf p => exact ⟨p, by simp [MergeTree.leaves]⟩
  | node l r ihl _ =>
    rcases ihl with ⟨p, hp⟩
    exact ⟨p, List.mem_append_left _ hp⟩

private structure EvalTreeHyp {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (closeH : Option K) (t : MergeTree (RawPiece V K)) (st : RawEGLState I) : Prop where
  hdisj : t.leaves.Pairwise (fun p₁ p₂ =>
    ∀ h n₁ n₂, p₁.sums h = some n₁ → p₂.sums h = some n₂ → n₁ ≠ n₂)
  hbounds : ∀ p ∈ t.leaves, ∀ h n, p.sums h = some n →
    n < st.nextId h ∧ st.emittedAt h n = none
  hfresh : ∀ h x, st.nextId h ≤ x → st.emittedAt h x = none
  hclose : ∀ hc, closeH = some hc → ∀ p ∈ t.leaves, (p.sums hc).isSome
  hleF : ∀ h, (evalMergeTree s.val closeH t st).2.2.nextId h ≤
    (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.nextId h
  hemF : ∀ h x, x < (evalMergeTree s.val closeH t st).2.2.nextId h →
    ((evalMergeTree s.val closeH t st).2.2.emittedAt h x).isSome →
    (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.parentOf h x =
      (evalMergeTree s.val closeH t st).2.2.parentOf h x ∧
    (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.emittedAt h x =
      (evalMergeTree s.val closeH t st).2.2.emittedAt h x
  hrtF : ∀ hc, closeH = some hc → t.isNonLeaf = true →
    (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf hc =
      (evalMergeTree s.val closeH t st).2.2.rootOf hc
  hout_ne_root : ∀ h x, (evalMergeTree s.val closeH t st).1.sums h = some x →
    x ≠ (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf h

private theorem evalMergeTree_node_decomp {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (closeH : Option K) (l r : MergeTree (RawPiece V K)) (st : RawEGLState I)
    (hyp : EvalTreeHyp I hI π policy s closeH (MergeTree.node l r) st) :
    let res₁ := evalMergeTree s.val none l st
    let res₂ := evalMergeTree s.val none r res₁.2.2
    let res₃ := mergeTwoRaw s.val closeH res₁.1 res₂.1 res₂.2.2
    EvalTreeHyp I hI π policy s none l st ∧
    EvalTreeHyp I hI π policy s none r res₁.2.2 ∧
    ValidMergeStep I (finalizeLifting I hI π policy) closeH
      (liftRawPiece I hI π policy res₁.1) (liftRawPiece I hI π policy res₂.1)
      (liftRawPiece I hI π policy res₃.1)
      (res₃.2.1.filterMap (toLiftedAux I hI π policy)) := by
  rcases hyp with ⟨hdisj, hbounds, hfresh, hclose, hleF, hemF, hrtF, hout_ne_root⟩
  let stF := (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2
  let L := finalizeLifting I hI π policy
  let res₁ := evalMergeTree s.val none l st
  let res₂ := evalMergeTree s.val none r res₁.2.2
  let res₃ := mergeTwoRaw s.val closeH res₁.1 res₂.1 res₂.2.2
  have hdisj_lr := List.pairwise_append.mp hdisj
  have hs₁ := evalMergeTree_summary s.val none l st hdisj_lr.1
    (fun p hp => hbounds p (List.mem_append_left _ hp)) hfresh (fun _ h => by cases h)
  have hbounds₂ : ∀ p ∈ r.leaves, ∀ h x, p.sums h = some x →
      x < res₁.2.2.nextId h ∧ res₁.2.2.emittedAt h x = none := by
    intro p hp h x hpx
    have hb := hbounds p (List.mem_append_right _ hp) h x hpx
    have hout : ∀ q ∈ l.leaves, q.sums h ≠ some x := fun q hq hqx =>
      hdisj_lr.2.2 q hq p hp h x x hqx hpx rfl
    exact ⟨lt_of_lt_of_le hb.1 (hs₁.nextId_le h), (hs₁.unemitted_outside h x hb.1 hb.2 hout).1⟩
  have hs₂ := evalMergeTree_summary s.val none r res₁.2.2 hdisj_lr.2.1
    hbounds₂ hs₁.fresh_after (fun _ h => by cases h)
  have hdisj₁₂ : ∀ h n₁ n₂, res₁.1.sums h = some n₁ → res₂.1.sums h = some n₂ → n₁ ≠ n₂ := by
    intro h n₁ n₂ h1 h2
    have op₁ := hs₁.out_sum_prop h n₁ h1
    have op₂ := hs₂.out_sum_prop h n₂ h2
    rcases op₂.2.2 with hge2 | ⟨q, hq, hq2⟩
    · exact Nat.ne_of_lt (lt_of_lt_of_le op₁.1 hge2)
    · rcases op₁.2.2 with hge1 | ⟨p, hp, hp1⟩
      · have := (hbounds q (List.mem_append_right _ hq) h n₂ hq2).1; omega
      · exact hdisj_lr.2.2 p hp q hq h n₁ n₂ hp1 hq2
  have hbounds₁₂ : ∀ p ∈ [res₁.1, res₂.1], ∀ h x, p.sums h = some x →
      x < res₂.2.2.nextId h ∧ res₂.2.2.emittedAt h x = none := by
    intro p hp h x hpx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have op₁ := hs₁.out_sum_prop h x hpx
      have hout : ∀ q ∈ r.leaves, q.sums h ≠ some x := by
        intro q hq hqx
        rcases op₁.2.2 with hge1 | ⟨p₀, hp₀, hp₀x⟩
        · have := (hbounds q (List.mem_append_right _ hq) h x hqx).1; omega
        · exact hdisj_lr.2.2 p₀ hp₀ q hq h x x hp₀x hqx rfl
      exact ⟨lt_of_lt_of_le op₁.1 (hs₂.nextId_le h), (hs₂.unemitted_outside h x op₁.1 op₁.2.1 hout).1⟩
    · have op₂ := hs₂.out_sum_prop h x hpx
      exact ⟨op₂.1, op₂.2.1⟩
  have hclose₁₂ : ∀ hc, closeH = some hc → (res₁.1.sums hc).isSome ∧ (res₂.1.sums hc).isSome := by
    intro hc hcl
    obtain ⟨p₁, hp₁⟩ := l.leaves_nonempty
    obtain ⟨p₂, hp₂⟩ := r.leaves_nonempty
    exact ⟨(hs₁.sums_open hc (Or.inl (by simp))).mpr ⟨p₁, hp₁, hclose hc hcl p₁ (List.mem_append_left _ hp₁)⟩,
      (hs₂.sums_open hc (Or.inl (by simp))).mpr ⟨p₂, hp₂, hclose hc hcl p₂ (List.mem_append_right _ hp₂)⟩⟩
  have hs₃ := mergeTwoRaw_summary s.val closeH res₁.1 res₂.1 res₂.2.2
    hdisj₁₂ hbounds₁₂ hs₂.fresh_after hclose₁₂
  have hleF₃ : ∀ h, res₃.2.2.nextId h ≤ stF.nextId h := fun h => hleF h
  have hemF₃ : ∀ h x, x < res₃.2.2.nextId h → (res₃.2.2.emittedAt h x).isSome →
      stF.parentOf h x = res₃.2.2.parentOf h x ∧ stF.emittedAt h x = res₃.2.2.emittedAt h x :=
    fun h x hx hcs => hemF h x hx hcs
  have hleF₂ : ∀ h, res₂.2.2.nextId h ≤ stF.nextId h := fun h => (hs₃.nextId_le h).trans (hleF₃ h)
  have hleF₁ : ∀ h, res₁.2.2.nextId h ≤ stF.nextId h := fun h => (hs₂.nextId_le h).trans (hleF₂ h)
  have hemF₂ : ∀ h x, x < res₂.2.2.nextId h → (res₂.2.2.emittedAt h x).isSome →
      stF.parentOf h x = res₂.2.2.parentOf h x ∧ stF.emittedAt h x = res₂.2.2.emittedAt h x := by
    intro h x hx hcs
    have p3 := hs₃.emitted_pres h x hx hcs
    have pF := hemF₃ h x (lt_of_lt_of_le hx (hs₃.nextId_le h)) (p3.2 ▸ hcs)
    exact ⟨pF.1.trans p3.1, pF.2.trans p3.2⟩
  have hemF₁ : ∀ h x, x < res₁.2.2.nextId h → (res₁.2.2.emittedAt h x).isSome →
      stF.parentOf h x = res₁.2.2.parentOf h x ∧ stF.emittedAt h x = res₁.2.2.emittedAt h x := by
    intro h x hx hcs
    have p2 := hs₂.emitted_pres h x hx hcs
    have pF := hemF₂ h x (lt_of_lt_of_le hx (hs₂.nextId_le h)) (p2.2 ▸ hcs)
    exact ⟨pF.1.trans p2.1, pF.2.trans p2.2⟩
  have h1_ne_rt : ∀ h x, res₁.1.sums h = some x → x ≠ stF.rootOf h := by
    intro h x hx heq
    rcases hs₃.old_leaf_consumed res₁.1 (by simp) h x hx with hem3 | hsum3
    · have hx3 : x < res₃.2.2.nextId h :=
        lt_of_lt_of_le (hbounds₁₂ res₁.1 (by simp) h x hx).1 (hs₃.nextId_le h)
      have hF := (hemF₃ h x hx3 (by rw [hem3]; rfl)).2
      have hnone := (finalizeLifting_unemitted_iff I hI π policy h x (lt_of_lt_of_le hx3 (hleF₃ h))).mpr heq
      rw [hnone, hem3] at hF; cases hF
    · exact hout_ne_root h x hsum3 heq
  have h2_ne_rt : ∀ h x, res₂.1.sums h = some x → x ≠ stF.rootOf h := by
    intro h x hx heq
    rcases hs₃.old_leaf_consumed res₂.1 (by simp) h x hx with hem3 | hsum3
    · have hx3 : x < res₃.2.2.nextId h :=
        lt_of_lt_of_le (hbounds₁₂ res₂.1 (by simp) h x hx).1 (hs₃.nextId_le h)
      have hF := (hemF₃ h x hx3 (by rw [hem3]; rfl)).2
      have hnone := (finalizeLifting_unemitted_iff I hI π policy h x (lt_of_lt_of_le hx3 (hleF₃ h))).mpr heq
      rw [hnone, hem3] at hF; cases hF
    · exact hout_ne_root h x hsum3 heq
  refine ⟨⟨hdisj_lr.1, fun p hp => hbounds p (List.mem_append_left _ hp), hfresh,
      (fun _ h => by cases h), hleF₁, hemF₁, (fun _ h => by cases h), h1_ne_rt⟩,
    ⟨hdisj_lr.2.1, hbounds₂, hs₁.fresh_after, (fun _ h => by cases h),
      hleF₂, hemF₂, (fun _ h => by cases h), h2_ne_rt⟩, ?_⟩
  have hfold_spec := foldl_mergeOneKey_spec s.val closeH res₁.1.sums res₂.1.sums
    (orderedKeys closeH) (orderedKeys_nodup closeH) (mergeBaseSums res₁.1 res₂.1) [] res₂.2.2
    (fun h _ => hdisj₁₂ h)
    (fun h _ n₁ n₂ h1 h2 => ⟨(hbounds₁₂ res₁.1 (by simp) h n₁ h1).1,
      (hbounds₁₂ res₂.1 (by simp) h n₂ h2).1⟩)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro h
    have hfh := hfold_spec.2.2.2 h (mem_orderedKeys closeH h)
    cases h1 : res₁.1.sums h with
    | none =>
      rw [liftRawPiece_sums_none I hI π policy res₁.1 h h1]
      cases h2 : res₂.1.sums h with
      | none =>
        rw [liftRawPiece_sums_none I hI π policy res₂.1 h h2]
        rw [h1, h2] at hfh
        have h3 : res₃.1.sums h = none := by
          simpa [res₃, mergeTwoRaw, mergeBaseSums, h1, h2] using hfh.1
        exact liftRawPiece_sums_none I hI π policy res₃.1 h h3
      | some n₂ =>
        rw [h1, h2] at hfh
        have h3 : res₃.1.sums h = some n₂ := by
          simpa [res₃, mergeTwoRaw, mergeBaseSums, h1, h2] using hfh.1
        have hn2_lt : n₂ < (L.tree h).numNodes :=
          lt_of_lt_of_le (hbounds₁₂ res₂.1 (by simp) h n₂ h2).1 (hleF₂ h)
        have hn2_ne : (⟨n₂, hn2_lt⟩ : Fin (L.tree h).numNodes) ≠ (L.tree h).root :=
          fun heq => h2_ne_rt h n₂ h2 (congrArg Fin.val heq)
        rw [liftRawPiece_sums_some I hI π policy res₂.1 h n₂ h2 hn2_lt hn2_ne,
          liftRawPiece_sums_some I hI π policy res₃.1 h n₂ h3 hn2_lt hn2_ne]
    | some n₁ =>
      have hn1_lt : n₁ < (L.tree h).numNodes :=
        lt_of_lt_of_le (hbounds₁₂ res₁.1 (by simp) h n₁ h1).1 (hleF₂ h)
      have hn1_ne : (⟨n₁, hn1_lt⟩ : Fin (L.tree h).numNodes) ≠ (L.tree h).root :=
        fun heq => h1_ne_rt h n₁ h1 (congrArg Fin.val heq)
      rw [liftRawPiece_sums_some I hI π policy res₁.1 h n₁ h1 hn1_lt hn1_ne]
      cases h2 : res₂.1.sums h with
      | none =>
        rw [liftRawPiece_sums_none I hI π policy res₂.1 h h2]
        rw [h1, h2] at hfh
        have h3 : res₃.1.sums h = some n₁ := by
          simpa [res₃, mergeTwoRaw, mergeBaseSums, h1, h2] using hfh.1
        exact liftRawPiece_sums_some I hI π policy res₃.1 h n₁ h3 hn1_lt hn1_ne
      | some n₂ =>
        have hn2_lt : n₂ < (L.tree h).numNodes :=
          lt_of_lt_of_le (hbounds₁₂ res₂.1 (by simp) h n₂ h2).1 (hleF₂ h)
        have hn2_ne : (⟨n₂, hn2_lt⟩ : Fin (L.tree h).numNodes) ≠ (L.tree h).root :=
          fun heq => h2_ne_rt h n₂ h2 (congrArg Fin.val heq)
        rw [liftRawPiece_sums_some I hI π policy res₂.1 h n₂ h2 hn2_lt hn2_ne]
        have hne12 : (⟨⟨n₁, hn1_lt⟩, hn1_ne⟩ : {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root}) ≠
            ⟨⟨n₂, hn2_lt⟩, hn2_ne⟩ := fun heq =>
          hdisj₁₂ h n₁ n₂ h1 h2 (congrArg (fun z => z.1.val) heq)
        refine ⟨hne12, ?_⟩
        rw [h1, h2] at hfh
        rcases hfh with ⟨hnx, _, _, hpar1, hpar2, hem1', hem2', _, hcl_branch⟩
        let m := res₂.2.2.nextId h
        have hm_lt : m < res₃.2.2.nextId h := by
          rw [show res₃.2.2.nextId h = m + 1 from hnx]; exact Nat.lt_succ_self _
        have hp1_F := (hemF₃ h n₁ (lt_of_lt_of_le (hbounds₁₂ res₁.1 (by simp) h n₁ h1).1 (hs₃.nextId_le h))
          (by rw [show res₃.2.2.emittedAt h n₁ = some s.val from hem1']; rfl)).1
        have hp2_F := (hemF₃ h n₂ (lt_of_lt_of_le (hbounds₁₂ res₂.1 (by simp) h n₂ h2).1 (hs₃.nextId_le h))
          (by rw [show res₃.2.2.emittedAt h n₂ = some s.val from hem2']; rfl)).1
        have hpar1_L := (finalizeLifting_parent_of_ne_root I hI π policy h ⟨n₁, hn1_lt⟩ hn1_ne).1
        have hpar2_L := (finalizeLifting_parent_of_ne_root I hI π policy h ⟨n₂, hn2_lt⟩ hn2_ne).1
        split_ifs with hcl
        · split_ifs at hcl_branch
          have h3_none : res₃.1.sums h = none := hcl_branch.1
          have hrt_m : stF.rootOf h = m := (hrtF h hcl rfl).trans hcl_branch.2.1
          refine ⟨liftRawPiece_sums_none I hI π policy res₃.1 h h3_none,
            Fin.ext (hpar1_L.trans (hp1_F.trans (hpar1.trans hrt_m.symm))),
            Fin.ext (hpar2_L.trans (hp2_F.trans (hpar2.trans hrt_m.symm)))⟩
        · split_ifs at hcl_branch
          have h3_some : res₃.1.sums h = some m := hcl_branch.1
          have hm_ltF : m < (L.tree h).numNodes := lt_of_lt_of_le hm_lt (hleF₃ h)
          have hm_ne : (⟨m, hm_ltF⟩ : Fin (L.tree h).numNodes) ≠ (L.tree h).root :=
            fun heq => hout_ne_root h m h3_some (congrArg Fin.val heq)
          refine ⟨⟨⟨m, hm_ltF⟩, hm_ne⟩,
            liftRawPiece_sums_some I hI π policy res₃.1 h m h3_some hm_ltF hm_ne,
            Fin.ext (hpar1_L.trans (hp1_F.trans hpar1)),
            Fin.ext (hpar2_L.trans (hp2_F.trans hpar2))⟩
  · intro a
    rcases a with ⟨h, ⟨⟨t, ht⟩, hne⟩⟩
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨p, hp_mem, hto⟩
      have hp_eq := (toLiftedAux_eq_some_iff I hI π policy p ⟨h, ⟨⟨t, ht⟩, hne⟩⟩).mp hto
      subst hp_eq
      have hmem_em : (h, t) ∈ (mergeTwoRaw s.val closeH res₁.1 res₂.1 res₂.2.2).2.1 := hp_mem
      rw [mergeTwoRaw, hfold_spec.1, List.nil_append, List.mem_flatMap] at hmem_em
      rcases hmem_em with ⟨k, _, hk⟩
      cases h1 : res₁.1.sums k with
      | none => simp [h1] at hk
      | some n₁ =>
        cases h2 : res₂.1.sums k with
        | none => simp [h1, h2] at hk
        | some n₂ =>
          simp only [h1, h2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
          rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hn1_lt : n₁ < (L.tree h).numNodes :=
              lt_of_lt_of_le (hbounds₁₂ res₁.1 (by simp) h n₁ h1).1 (hleF₂ h)
            have hn1_ne : (⟨n₁, hn1_lt⟩ : Fin (L.tree h).numNodes) ≠ (L.tree h).root :=
              fun heq => h1_ne_rt h n₁ h1 (congrArg Fin.val heq)
            exact ⟨⟨⟨n₁, hn1_lt⟩, hn1_ne⟩, ⟨⟨t, ht⟩, hne⟩,
              liftRawPiece_sums_some I hI π policy res₁.1 h n₁ h1 hn1_lt hn1_ne,
              liftRawPiece_sums_some I hI π policy res₂.1 h t h2 ht hne, Or.inr rfl⟩
          · have hn2_lt : n₂ < (L.tree h).numNodes :=
              lt_of_lt_of_le (hbounds₁₂ res₂.1 (by simp) h n₂ h2).1 (hleF₂ h)
            have hn2_ne : (⟨n₂, hn2_lt⟩ : Fin (L.tree h).numNodes) ≠ (L.tree h).root :=
              fun heq => h2_ne_rt h n₂ h2 (congrArg Fin.val heq)
            exact ⟨⟨⟨t, ht⟩, hne⟩, ⟨⟨n₂, hn2_lt⟩, hn2_ne⟩,
              liftRawPiece_sums_some I hI π policy res₁.1 h t h1 ht hne,
              liftRawPiece_sums_some I hI π policy res₂.1 h n₂ h2 hn2_lt hn2_ne, Or.inl rfl⟩
    · rintro ⟨n₁, n₂, h1, h2, hteq⟩
      have hr1 : res₁.1.sums h = some n₁.1.val := by
        dsimp only [liftRawPiece] at h1
        cases h0 : res₁.1.sums h with
        | none => rw [h0] at h1; cases h1
        | some v =>
          rw [h0] at h1; dsimp only at h1; split_ifs at h1
          exact congrArg some (congrArg (fun z => z.1.val) (Option.some.inj h1))
      have hr2 : res₂.1.sums h = some n₂.1.val := by
        dsimp only [liftRawPiece] at h2
        cases h0 : res₂.1.sums h with
        | none => rw [h0] at h2; cases h2
        | some v =>
          rw [h0] at h2; dsimp only at h2; split_ifs at h2
          exact congrArg some (congrArg (fun z => z.1.val) (Option.some.inj h2))
      refine ⟨(h, t), ?_, (toLiftedAux_eq_some_iff I hI π policy (h, t) ⟨h, ⟨⟨t, ht⟩, hne⟩⟩).mpr rfl⟩
      show (h, t) ∈ (mergeTwoRaw s.val closeH res₁.1 res₂.1 res₂.2.2).2.1
      rw [mergeTwoRaw, hfold_spec.1, List.nil_append, List.mem_flatMap]
      refine ⟨h, mem_orderedKeys closeH h, ?_⟩
      simp only [hr1, hr2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
      rcases hteq with hEq | hEq
      · exact Or.inr (congrArg (fun z => z.1.val) hEq)
      · exact Or.inl (congrArg (fun z => z.1.val) hEq)
  · exact filterMap_nodup_of_inj
      (fun p₁ p₂ b h1 h2 =>
        ((toLiftedAux_eq_some_iff I hI π policy p₁ b).mp h1).trans
          ((toLiftedAux_eq_some_iff I hI π policy p₂ b).mp h2).symm)
      hs₃.em_nodup

private theorem evalMergeTree_mergeReduce_of_hyp {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (closeH : Option K) (t : MergeTree (RawPiece V K)) (st : RawEGLState I)
    (hyp : EvalTreeHyp I hI π policy s closeH t st) :
    MergeReduce I (finalizeLifting I hI π policy) closeH
      (t.leaves.map (liftRawPiece I hI π policy))
      (liftRawPiece I hI π policy (evalMergeTree s.val closeH t st).1)
      ((evalMergeTree s.val closeH t st).2.1.filterMap (toLiftedAux I hI π policy)) := by
  induction t generalizing closeH st with
  | leaf p => exact MergeReduce.singleton closeH (liftRawPiece I hI π policy p)
  | node l r ihl ihr =>
    obtain ⟨hypl, hypr, hvm⟩ := evalMergeTree_node_decomp I hI π policy s closeH l r st hyp
    rw [MergeTree.leaves, List.map_append]
    change MergeReduce _ _ _ _ _ (((evalMergeTree s.val none l st).2.1 ++
      (evalMergeTree s.val none r (evalMergeTree s.val none l st).2.2).2.1 ++ _).filterMap _)
    rw [List.filterMap_append, List.filterMap_append]
    exact MergeReduce.node (ihl none st hypl) (ihr none _ hypr) hvm

theorem evalMergeTree_mergeReduce {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (closeH : Option K) (t : MergeTree (RawPiece V K)) (st : RawEGLState I)
    (hdisj : t.leaves.Pairwise (fun p₁ p₂ =>
      ∀ h n₁ n₂, p₁.sums h = some n₁ → p₂.sums h = some n₂ → n₁ ≠ n₂))
    (hbounds : ∀ p ∈ t.leaves, ∀ h n, p.sums h = some n →
      n < st.nextId h ∧ st.emittedAt h n = none)
    (hfresh : ∀ h x, st.nextId h ≤ x → st.emittedAt h x = none)
    (hclose : ∀ hc, closeH = some hc → ∀ p ∈ t.leaves, (p.sums hc).isSome)
    (hleF : ∀ h, (evalMergeTree s.val closeH t st).2.2.nextId h ≤
      (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.nextId h)
    (hemF : ∀ h x, x < (evalMergeTree s.val closeH t st).2.2.nextId h →
      ((evalMergeTree s.val closeH t st).2.2.emittedAt h x).isSome →
      (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.parentOf h x =
        (evalMergeTree s.val closeH t st).2.2.parentOf h x ∧
      (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.emittedAt h x =
        (evalMergeTree s.val closeH t st).2.2.emittedAt h x)
    (hrtF : ∀ hc, closeH = some hc → t.isNonLeaf = true →
      (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf hc =
        (evalMergeTree s.val closeH t st).2.2.rootOf hc)
    (hout_ne_root : ∀ h x, (evalMergeTree s.val closeH t st).1.sums h = some x →
      x ≠ (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf h) :
    MergeReduce I (finalizeLifting I hI π policy) closeH
      (t.leaves.map (liftRawPiece I hI π policy))
      (liftRawPiece I hI π policy (evalMergeTree s.val closeH t st).1)
      ((evalMergeTree s.val closeH t st).2.1.filterMap (toLiftedAux I hI π policy)) :=
  evalMergeTree_mergeReduce_of_hyp I hI π policy s closeH t st
    ⟨hdisj, hbounds, hfresh, hclose, hleF, hemF, hrtF, hout_ne_root⟩

private theorem evalMergeTree_foldl_bucketLeftFoldFrom {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (us : List (MergeTree (RawPiece V K))) (accT : MergeTree (RawPiece V K)) (st : RawEGLState I)
    (hyp : EvalTreeHyp I hI π policy s none (us.foldl MergeTree.node accT) st) :
    EvalTreeHyp I hI π policy s none accT st ∧
    ∃ emRest : List (AuxVar (finalizeLifting I hI π policy)),
      BucketLeftFoldFrom I (finalizeLifting I hI π policy)
        (liftRawPiece I hI π policy (evalMergeTree s.val none accT st).1)
        (us.map fun u => u.leaves.map (liftRawPiece I hI π policy))
        (liftRawPiece I hI π policy (evalMergeTree s.val none (us.foldl MergeTree.node accT) st).1)
        emRest ∧
      ((evalMergeTree s.val none (us.foldl MergeTree.node accT) st).2.1.filterMap
        (toLiftedAux I hI π policy)) =
        ((evalMergeTree s.val none accT st).2.1.filterMap (toLiftedAux I hI π policy)) ++ emRest := by
  induction us generalizing accT st with
  | nil =>
    exact ⟨hyp, [], ⟨rfl, rfl⟩, (List.append_nil _).symm⟩
  | cons u us ih =>
    simp only [List.foldl_cons, List.map_cons] at hyp ⊢
    obtain ⟨hyp_node, emRest', hbf', hem'⟩ := ih (MergeTree.node accT u) st hyp
    obtain ⟨hyp_acc, hyp_u, hvm⟩ := evalMergeTree_node_decomp I hI π policy s none accT u st hyp_node
    have hmr_u := evalMergeTree_mergeReduce_of_hyp I hI π policy s none u _ hyp_u
    let emU := (evalMergeTree s.val none u (evalMergeTree s.val none accT st).2.2).2.1.filterMap
      (toLiftedAux I hI π policy)
    let emStep := (mergeTwoRaw s.val none (evalMergeTree s.val none accT st).1
      (evalMergeTree s.val none u (evalMergeTree s.val none accT st).2.2).1
      (evalMergeTree s.val none u (evalMergeTree s.val none accT st).2.2).2.2).2.1.filterMap
      (toLiftedAux I hI π policy)
    refine ⟨hyp_acc, emU ++ emStep ++ emRest',
      ⟨_, _, emU, emStep, emRest', hmr_u, hvm, hbf', rfl⟩, ?_⟩
    rw [hem']
    have hsplit_em : (evalMergeTree s.val none (MergeTree.node accT u) st).2.1 =
        (evalMergeTree s.val none accT st).2.1 ++
        (evalMergeTree s.val none u (evalMergeTree s.val none accT st).2.2).2.1 ++
        (mergeTwoRaw s.val none (evalMergeTree s.val none accT st).1
          (evalMergeTree s.val none u (evalMergeTree s.val none accT st).2.2).1
          (evalMergeTree s.val none u (evalMergeTree s.val none accT st).2.2).2.2).2.1 := rfl
    rw [hsplit_em, List.filterMap_append, List.filterMap_append]
    simp only [emU, emStep, List.append_assoc]

private theorem evalMergeTree_foldl_bucketLeftFold {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (t₀ : MergeTree (RawPiece V K)) (us : List (MergeTree (RawPiece V K))) (st : RawEGLState I)
    (hyp : EvalTreeHyp I hI π policy s none (us.foldl MergeTree.node t₀) st) :
    BucketLeftFold I (finalizeLifting I hI π policy)
      ((t₀ :: us).map fun u => u.leaves.map (liftRawPiece I hI π policy))
      (liftRawPiece I hI π policy (evalMergeTree s.val none (us.foldl MergeTree.node t₀) st).1)
      ((evalMergeTree s.val none (us.foldl MergeTree.node t₀) st).2.1.filterMap
        (toLiftedAux I hI π policy)) := by
  obtain ⟨hyp₀, emRest, hbf, hem⟩ := evalMergeTree_foldl_bucketLeftFoldFrom I hI π policy s us t₀ st hyp
  exact ⟨_, _, emRest, evalMergeTree_mergeReduce_of_hyp I hI π policy s none t₀ st hyp₀, hbf, hem⟩

theorem MergeReduce.of_perm {V K : Type*} [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {L : PartialSumLifting I}
    {closeH : Option K} {ps ps' : List (PieceState I L)}
    {m : PieceState I L} {em : List (AuxVar L)}
    (hperm : ps'.Perm ps) (hmr : MergeReduce I L closeH ps m em) :
    MergeReduce I L closeH ps' m em := by
  rcases hmr with ⟨steps, state, e, h0, hend, hstep, hem⟩
  cases steps with
  | zero =>
    have heq : ps = [m] := h0.symm.trans hend
    have hps' : ps' = [m] := List.Perm.eq_singleton (heq ▸ hperm)
    exact ⟨0, fun _ => [m], e, hps'.symm, rfl, fun j => Fin.elim0 j, hem⟩
  | succ k =>
    let state' : Fin (k + 2) → List (PieceState I L) := fun i =>
      if i.val = 0 then ps' else state i
    refine ⟨k + 1, state', e, by simp [state'], by simp [state', hend], ?_, hem⟩
    intro j
    rcases hstep j with ⟨p₁, p₂, m', rest, hpre, hpost, hv⟩
    refine ⟨p₁, p₂, m', rest, ?_, ?_, hv⟩
    · dsimp only [state']
      by_cases hj0 : j.val = 0
      · simp only [Fin.val_castSucc, hj0, ↓reduceIte]
        have hfin : j.castSucc = ⟨0, Nat.zero_lt_succ (k + 1)⟩ := Fin.ext hj0
        rw [hfin, h0] at hpre
        exact hperm.trans hpre
      · simp only [Fin.val_castSucc, hj0, ↓reduceIte]; exact hpre
    · dsimp only [state']
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]; exact hpost

/-! ### 4. Constructing `EGLExecution` (`buildEGL_alg1` & `buildEGL_gcl`) -/

private theorem filterMap_map_inr {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (l : List (K × ℕ)) :
    (l.map (Sum.inr : K × ℕ → V ⊕ (K × ℕ))).filterMap (toLiftedItem I hI π policy) =
      (l.filterMap (toLiftedAux I hI π policy)).map Sum.inr := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.filterMap_cons, toLiftedItem]
    cases h : toLiftedAux I hI π policy a with
    | none => simpa [h] using ih
    | some b => simpa [h] using congrArg (List.cons (Sum.inr b)) ih

private theorem raw_carried_ne_root {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : ℕ) (hs : s ≤ Fintype.card (V ⊕ K))
    {p : RawPiece V K} (hp : p ∈ (runRawEGLState I π policy s).1) {h : K} {t : ℕ}
    (hpt : p.sums h = some t) :
    t < (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.nextId h ∧
    t ≠ (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.rootOf h := by
  have hinv := runRawEGLState_inv I hI π policy s hs
  have hinvF := runRawEGLState_inv I hI π policy (Fintype.card (V ⊕ K)) le_rfl
  have hmono := runRawEGLState_mono I hI π policy hs le_rfl
  have hsp := hinv.sums_prop p hp h t hpt
  have hlt_s := hinv.created_lt h t hsp.1
  have hrb : Sum.inr h ∈ p.boundary := (hinv.carry_iff p hp h).mpr (by simp [hpt])
  have hge_s := ((hinv.hub.boundary_iff p hp (Sum.inr h)).mp hrb).1
  have hrt_cr := (hinvF.hub_done h (π.symm (Sum.inr h)).isLt).2.2.2
  refine ⟨lt_of_lt_of_le hsp.1 (hmono.nextId_le h), fun heq => ?_⟩
  have hcr_eq : (runRawEGLState I π policy (Fintype.card (V ⊕ K))).2.createdAt h t =
      (π.symm (Sum.inr h)).val := by rw [heq]; exact hrt_cr
  have hcr_eq2 := hmono.createdAt_eq h t hsp.1
  omega

/-- General `EGLExecution` constructor for any `MergePolicy` (yields `Alg1Execution` when
`gclMode = false` and tightened `GCLExecution` when `gclMode = true` given a two-phase bucket-tree
decomposition matching `IsGCLMerge`). -/
theorem buildEGL_execution {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (gclMode : Bool)
    (hclose_gcl : gclMode = true → policy.closeAtHub = true)
    (hgcl_trees : gclMode = true → ∀ s : Fin (Fintype.card (V ⊕ K)),
      let adjPs := (runRawEGLState I π policy s.val).1.filter (fun p => π s ∈ p.boundary)
      (hne : adjPs ≠ []) →
      ∃ bts : List (RawPiece V K × MergeTree (RawPiece V K)),
        let supers := bts.map Prod.fst
        bts ≠ [] ∧
        (bts.flatMap fun sb => sb.2.leaves).Perm adjPs ∧
        supers.Pairwise (fun a b => (hubPart b.boundary).card ≤ (hubPart a.boundary).card) ∧
        (∀ sb ∈ bts, sb.1 ∈ sb.2.leaves ∧
          ∀ p ∈ sb.2.leaves, varPart p.boundary ⊆ varPart sb.1.boundary ∧
            hubPart p.boundary ⊆ hubPart sb.1.boundary) ∧
        (2 ≤ supers.length → supers.Pairwise (fun a b =>
          ¬ (varPart a.boundary ⊆ varPart b.boundary ∧ hubPart a.boundary ⊆ hubPart b.boundary) ∧
          ¬ (varPart b.boundary ⊆ varPart a.boundary ∧ hubPart b.boundary ⊆ hubPart a.boundary))) ∧
        match bts with
        | [] => False
        | [(_, t₀)] => policy.buildTree (π s) adjPs hne = t₀
        | (_, t₀) :: (_, t₁) :: rest =>
            match π s with
            | Sum.inl _ => policy.buildTree (π s) adjPs hne =
                (rest.map Prod.snd).foldl MergeTree.node (MergeTree.node t₀ t₁)
            | Sum.inr _ => policy.buildTree (π s) adjPs hne =
                MergeTree.node ((rest.map Prod.snd).foldl MergeTree.node t₁) t₀) :
    EGLExecution I π (finalizeLifting I hI π policy) (finalizeOrdering I hI π policy) gclMode := by
  let n := Fintype.card (V ⊕ K)
  let L := finalizeLifting I hI π policy
  let π' := finalizeOrdering I hI π policy
  let stF := (runRawEGLState I π policy n).2
  let hinvF := runRawEGLState_inv I hI π policy n le_rfl
  let pieces : Fin (n + 1) → List (PieceState I L) := fun i =>
    (runRawEGLState I π policy i.val).1.map (liftRawPiece I hI π policy)
  let stepEmit : Fin n → List (V ⊕ AuxVar L) := fun s =>
    (rawStepEmit I π policy s).filterMap (toLiftedItem I hI π policy)
  refine ⟨pieces, stepEmit, rfl, ?_, (map_finalizeOrdering I hI π policy).symm⟩
  intro s
  let prev := runRawEGLState I π policy s.val
  let adjPs_raw := prev.1.filter (fun p => π s ∈ p.boundary)
  let stayPs_raw := prev.1.filter (fun p => π s ∉ p.boundary)
  let mres := rawMergeRes I π policy s prev.1 prev.2
  let out := rawMacroStep I π policy s prev.1 prev.2
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hstep := rawMacroStep_step I hI π policy s hinv
  have hinv1 := hstep.1
  have hnext : runRawEGLState I π policy (s.val + 1) = (out.nextPieces, out.st') := by
    dsimp only [runRawEGLState]; simp only [s.isLt, ↓reduceDIte]; rfl
  have hmono1F := runRawEGLState_mono I hI π policy s.isLt le_rfl
  have hms := rawMacroStep_mergeSummary I π policy s hinv
  have hcarry_acc' := rawMacroStep_carry_acc' I hI π policy s hinv
  have hadj_map : (pieces s.castSucc).filter (fun p => π s ∈ p.boundary) =
      adjPs_raw.map (liftRawPiece I hI π policy) := by
    dsimp only [pieces, adjPs_raw, prev]
    rw [List.filter_map]; rfl
  have hstay_map : (pieces s.castSucc).filter (fun p => π s ∉ p.boundary) =
      stayPs_raw.map (liftRawPiece I hI π policy) := by
    dsimp only [pieces, stayPs_raw, prev]
    rw [List.filter_map]; rfl
  have hacc'_valid : ∀ h t, out.acc'.sums h = some t → t < stF.nextId h ∧ t ≠ stF.rootOf h := by
    intro h t ht
    have hnext_st : (runRawEGLState I π policy (s.val + 1)).2 = out.st' := congrArg Prod.snd hnext
    have hpost : PostStepProp I π policy s := by
      cases hv : π s with
      | inl x => exact rawMacroStep_post_inl I π policy s hinv x hv
      | inr hc => exact rawMacroStep_post_inr I hI π policy s hinv hc hv
    have ha := hpost.acc'_sums h t ht
    have hrb : Sum.inr h ∈ out.acc'.boundary := (hcarry_acc' h).mpr (by change (out.acc'.sums h).isSome; rw [ht]; rfl)
    have hge1 : s.val + 1 ≤ (π.symm (Sum.inr h)).val := by
      have hmem_n : out.acc' ∈ (runRawEGLState I π policy (s.val + 1)).1 := by
        rw [hnext]; dsimp only
        have hvb : (letI := Classical.dec (out.acc'.boundary.Nonempty ∨ ∃ h, (out.acc'.sums h).isSome)
            out.nextPieces = if out.acc'.boundary.Nonempty ∨ ∃ h, (out.acc'.sums h).isSome
              then out.acc' :: stayPs_raw else stayPs_raw) := by
          cases hv : π s with
          | inl x =>
            have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
            simp only [out, hout, stayPs_raw]; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
          | inr hc =>
            have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
            simp only [out, hout, stayPs_raw]
        rw [hvb]; simp only [show out.acc'.boundary.Nonempty ∨ ∃ h, (out.acc'.sums h).isSome from
          Or.inl ⟨Sum.inr h, hrb⟩, ↓reduceIte]; exact List.mem_cons_self
      exact ((hinv1.hub.boundary_iff out.acc' hmem_n (Sum.inr h)).mp hrb).1
    have hlt1 : t < (runRawEGLState I π policy (s.val + 1)).2.nextId h := hnext_st.symm ▸ ha.1
    have hcr1 := hinv1.created_lt h t hlt1
    have hcrF := hmono1F.createdAt_eq h t hlt1
    have hrt_cr := (hinvF.hub_done h (π.symm (Sum.inr h)).isLt).2.2.2
    refine ⟨lt_of_lt_of_le hlt1 (hmono1F.nextId_le h), fun heq => ?_⟩
    dsimp only [stF, n] at heq hrt_cr
    have hcr_eq : (runRawEGLState I π policy (s.val + 1)).2.createdAt h t = (π.symm (Sum.inr h)).val :=
      (Nat.succ_eq_add_one s.val ▸ hcrF).symm.trans (heq ▸ hrt_cr)
    omega
  have hmres_le_out : ∀ h, mres.2.2.nextId h ≤ out.st'.nextId h ∧
      (∀ t < mres.2.2.nextId h, (mres.2.2.emittedAt h t).isSome →
        out.st'.parentOf h t = mres.2.2.parentOf h t ∧ out.st'.emittedAt h t = mres.2.2.emittedAt h t) ∧
      (∀ t, mres.1.sums h = some t → t ≠ stF.rootOf h) := by
    intro h
    have hnext_st : (runRawEGLState I π policy (s.val + 1)).2 = out.st' := congrArg Prod.snd hnext
    cases hv : π s with
    | inl x =>
      have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
      have hvspec := foldl_varNodeStep_spec I π s x mres.1.sums (Finset.univ : Finset K).toList
        (Finset.nodup_toList _) mres.1.sums [] mres.2.2
      have hvh := hvspec.2.2.2 h (Finset.mem_toList.mpr (Finset.mem_univ h))
      have hout_eq : out.st' = (varNodeStep I π s x mres.1.sums mres.2.2).2.2 ∧
          out.acc'.sums = (varNodeStep I π s x mres.1.sums mres.2.2).1 := by
        dsimp only [out]; rw [hout]; exact ⟨rfl, rfl⟩
      rw [hout_eq.1]; dsimp only [varNodeStep]
      by_cases hact : ∃ i, isActiveTermAt I π s x h i
      · have h1 := hvh.1 hact
        have hpart := h1.2.2.2.2.2
        refine ⟨by rw [h1.2.1]; exact Nat.le_succ _, fun t ht hcs => ?_, fun t ht => ?_⟩
        · cases hm_h : mres.1.sums h with
          | none =>
            rw [hm_h] at hpart
            exact ⟨congrFun hpart.1 t, congrFun hpart.2 t⟩
          | some na =>
            rw [hm_h] at hpart
            have hne : t ≠ na := fun heq => by
              subst heq; rw [(hms.out_sum_prop h t hm_h).2.1] at hcs; cases hcs
            exact ⟨hpart.2.1 t hne, hpart.2.2.2 t hne⟩
        · rw [ht] at hpart
          have hlt1 : t < (runRawEGLState I π policy (s.val + 1)).2.nextId h := by
            rw [hnext_st, hout_eq.1]; dsimp only [varNodeStep]; rw [h1.2.1]
            exact Nat.lt_succ_of_lt (hms.out_sum_prop h t ht).1
          have hem1 : (runRawEGLState I π policy (s.val + 1)).2.emittedAt h t = some s.val := by
            rw [hnext_st, hout_eq.1]; exact hpart.2.2.1
          have hemF := (hmono1F.emitted_eq h t hlt1 (by rw [hem1]; rfl)).2
          intro heq
          have hnone := (finalizeLifting_unemitted_iff I hI π policy h t
            (lt_of_lt_of_le hlt1 (hmono1F.nextId_le h))).mpr heq
          rw [hnone, hem1] at hemF; cases hemF
      · have h2 := hvh.2 hact
        refine ⟨by rw [h2.2.1], fun t _ _ => ⟨congrFun h2.2.2.1 t, congrFun h2.2.2.2.2.2 t⟩,
          fun t ht => (hacc'_valid h t (by rw [hout_eq.2]; dsimp only [varNodeStep]; rw [h2.1, ht])).2⟩
    | inr hc =>
      have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
      have hmres_id : rawMergeRes I π policy s prev.1 prev.2 = mres := rfl
      have hadj_id : prev.1.filter (fun p => π s ∈ p.boundary) = adjPs_raw := rfl
      by_cases hhh : h = hc
      · subst hhh
        dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id]
        cases hm_h : mres.1.sums h with
        | none =>
          by_cases h2 : 2 ≤ adjPs_raw.length
          · simp only [h2, ↓reduceIte, RawEGLState.assignWhere]
            exact ⟨le_rfl, fun _ _ _ => ⟨trivial, trivial⟩, fun _ ht => by cases ht⟩
          · simp only [h2, ↓reduceIte, RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
            refine ⟨by omega, fun t ht _ => by
              have h1 : t ≠ mres.2.2.nextId h + 1 := by omega
              have h2' : t ≠ mres.2.2.nextId h := by omega
              simp [h1, h2'], fun _ ht => by cases ht⟩
        | some na =>
          have hna := hms.out_sum_prop h na hm_h
          simp only [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, ↓reduceIte]
          refine ⟨by omega, fun t ht hcs => ?_, fun t ht => ?_⟩
          · have hne1 : t ≠ mres.2.2.nextId h := Nat.ne_of_lt ht
            have hne2 : t ≠ na := fun heq => by subst heq; rw [hna.2.1] at hcs; cases hcs
            simp [hne1, hne2]
          · have hteq : t = na := (Option.some.inj ht).symm
            subst hteq
            have hlt1 : t < (runRawEGLState I π policy (s.val + 1)).2.nextId h := by
              rw [hnext_st]; dsimp only [out]; rw [hout]; dsimp only
              rw [hmres_id, hm_h]; dsimp only [RawEGLState.alloc, RawEGLState.setParent,
                RawEGLState.assignWhere]; simp only [↓reduceIte]
              exact Nat.lt_succ_of_lt hna.1
            have hem1 : (runRawEGLState I π policy (s.val + 1)).2.emittedAt h t = some s.val := by
              rw [hnext_st]; dsimp only [out]; rw [hout]; dsimp only
              rw [hmres_id, hm_h]; simp [RawEGLState.alloc, RawEGLState.setParent,
                RawEGLState.assignWhere]
            have hemF := (hmono1F.emitted_eq h t hlt1 (by rw [hem1]; rfl)).2
            intro heq
            have hnone := (finalizeLifting_unemitted_iff I hI π policy h t
              (lt_of_lt_of_le hlt1 (hmono1F.nextId_le h))).mpr heq
            rw [hnone, hem1] at hemF; cases hemF
      · have hother_h : out.acc'.sums h = mres.1.sums h ∧ out.st'.nextId h = mres.2.2.nextId h ∧
            out.st'.parentOf h = mres.2.2.parentOf h ∧ out.st'.emittedAt h = mres.2.2.emittedAt h := by
          dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id]
          cases mres.1.sums hc with
          | none =>
            by_cases h2 : 2 ≤ adjPs_raw.length
            · simp [h2, RawEGLState.assignWhere]
            · simp [h2, RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hhh]
          | some na =>
            simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hhh]
        refine ⟨by rw [hother_h.2.1], fun t _ _ => ⟨congrFun hother_h.2.2.1 t, congrFun hother_h.2.2.2 t⟩,
          fun t ht => (hacc'_valid h t (hother_h.1.trans ht)).2⟩
  refine ⟨liftRawPiece I hI π policy mres.1, liftRawPiece I hI π policy out.acc',
    mres.2.1.filterMap (toLiftedAux I hI π policy),
    out.emNode.filterMap (toLiftedAux I hI π policy), ?_, ?_, ?_, ?_⟩
  · -- MergeReduce / IsGCLMerge
    rw [hadj_map]
    cases hadj : adjPs_raw with
    | nil =>
      have hm_nil : mres = (⟨∅, ∅, fun _ => none⟩, [], prev.2) := by
        dsimp only [mres, rawMergeRes]
        change (if hne : adjPs_raw ≠ [] then _ else _) = _
        simp [hadj]
      rw [hm_nil]; dsimp only [liftRawPiece]
      exact ⟨rfl, rfl⟩
    | cons p₀ ps₀ =>
      have hne : adjPs_raw ≠ [] := by rw [hadj]; exact List.cons_ne_nil _ _
      let cH : Option K := match π s with
        | Sum.inr hc => if policy.closeAtHub then some hc else none
        | Sum.inl _ => none
      let t := policy.buildTree (π s) adjPs_raw hne
      have hperm : t.leaves.Perm adjPs_raw := policy.leaves_perm (π s) adjPs_raw hne
      have hmres_t : mres = evalMergeTree s.val cH t prev.2 := by
        dsimp only [mres, rawMergeRes, cH, t]
        split_ifs <;> rfl
      have hnext_st : (runRawEGLState I π policy (s.val + 1)).2 = out.st' := congrArg Prod.snd hnext
      have hleF_t : ∀ h, (evalMergeTree s.val cH t prev.2).2.2.nextId h ≤ stF.nextId h := by
        intro h; rw [← hmres_t]
        exact (hmres_le_out h).1.trans (hnext_st ▸ hmono1F.nextId_le h)
      have hemF_t : ∀ h x, x < (evalMergeTree s.val cH t prev.2).2.2.nextId h →
          ((evalMergeTree s.val cH t prev.2).2.2.emittedAt h x).isSome →
          stF.parentOf h x = (evalMergeTree s.val cH t prev.2).2.2.parentOf h x ∧
          stF.emittedAt h x = (evalMergeTree s.val cH t prev.2).2.2.emittedAt h x := by
        intro h x hx hcs
        rw [← hmres_t] at hx hcs ⊢
        have p1 := (hmres_le_out h).2.1 x hx hcs
        have hx1 : x < (runRawEGLState I π policy (s.val + 1)).2.nextId h :=
          hnext_st.symm ▸ lt_of_lt_of_le hx (hmres_le_out h).1
        have p2 := hmono1F.emitted_eq h x hx1 (hnext_st.symm ▸ (p1.2 ▸ hcs))
        rw [hnext_st] at p2
        exact ⟨p2.1.trans p1.1, p2.2.trans p1.2⟩
      have hrtF_t : ∀ hc, cH = some hc → t.isNonLeaf = true →
          stF.rootOf hc = (evalMergeTree s.val cH t prev.2).2.2.rootOf hc := by
        intro hc hcl hnl
        have hv_hc : π s = Sum.inr hc := by
          cases hv : π s with
          | inl _ => simp [cH, hv] at hcl
          | inr hc' => simp [cH, hv] at hcl; exact congrArg Sum.inr hcl.2
        have h2 : 2 ≤ adjPs_raw.length := by
          have hlt : 2 ≤ t.leaves.length := of_decide_eq_true (t.isNonLeaf_eq_decide.symm.trans hnl)
          exact hperm.length_eq ▸ hlt
        have hsum_none : mres.1.sums hc = none := by
          have := hms.sums_closed hc hcl (decide_eq_true h2)
          exact this
        have hrt_out : out.st'.rootOf hc = mres.2.2.rootOf hc := by
          have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv_hc
          dsimp only [out]; rw [hout]; dsimp only
          rw [show rawMergeRes I π policy s prev.1 prev.2 = mres from rfl,
            show prev.1.filter (fun p => π s ∈ p.boundary) = adjPs_raw from rfl, hsum_none]
          simp [h2, RawEGLState.assignWhere]
        have hs_hc : (π.symm (Sum.inr hc)).val < s.val + 1 := by
          have : (π.symm (Sum.inr hc)).val = s.val := by rw [← hv_hc, π.symm_apply_apply]
          omega
        have hrtF := (hmono1F.rootOf_eq hc hs_hc).1
        rw [hnext_st, hrt_out, hmres_t] at hrtF
        exact hrtF
      have hhyp_t : EvalTreeHyp I hI π policy s cH t prev.2 :=
        ⟨(hperm.pairwise_iff (fun {_ _} hr h n₁ n₂ h1 h2 => (hr h n₂ n₁ h2 h1).symm)).mpr
            (hinv.sums_disjoint.filter _),
          fun p hp h x hpx => by
            have hp' := (List.mem_filter.mp (hperm.subset hp)).1
            exact ⟨(hinv.sums_prop p hp' h x hpx).1, (hinv.sums_prop p hp' h x hpx).2.1⟩,
          hinv.fresh,
          fun hc hcl p hp => by
            have hp_adj := hperm.subset hp
            have hv_hc : π s = Sum.inr hc := by
              cases hv : π s with
              | inl _ => simp [cH, hv] at hcl
              | inr hc' => simp [cH, hv] at hcl; exact congrArg Sum.inr hcl.2
            exact (hinv.carry_iff p (List.mem_filter.mp hp_adj).1 hc).mp
              (by rw [← hv_hc]; simpa using (List.mem_filter.mp hp_adj).2),
          hleF_t, hemF_t, hrtF_t,
          fun h x hx => (hmres_le_out h).2.2 x (hmres_t.symm ▸ hx)⟩
      have hmr_core : MergeReduce I L cH (adjPs_raw.map (liftRawPiece I hI π policy))
          (liftRawPiece I hI π policy mres.1) (mres.2.1.filterMap (toLiftedAux I hI π policy)) := by
        rw [hmres_t]
        exact (evalMergeTree_mergeReduce_of_hyp I hI π policy s cH t prev.2 hhyp_t).of_perm
          (hperm.symm.map _)
      have hmr_core' : MergeReduce I L cH ((p₀ :: ps₀).map (liftRawPiece I hI π policy))
          (liftRawPiece I hI π policy mres.1) (mres.2.1.filterMap (toLiftedAux I hI π policy)) :=
        hadj ▸ hmr_core
      cases gclMode with
      | false =>
        simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte]
        rw [← List.map_cons]
        refine ⟨cH, fun hc hcl => ?_, hmr_core'⟩
        cases hv : π s with
        | inl _ => simp [cH, hv] at hcl
        | inr hc' => simp [cH, hv] at hcl; exact congrArg Sum.inr hcl.2
      | true =>
        simp only [List.map_cons, ↓reduceIte]
        rw [← List.map_cons]
        have hpol_c : policy.closeAtHub = true := hclose_gcl rfl
        suffices IsGCLMerge I L cH ((p₀ :: ps₀).map (liftRawPiece I hI π policy))
            (liftRawPiece I hI π policy mres.1)
            (mres.2.1.filterMap (toLiftedAux I hI π policy)) by
          cases hv : π s <;> simpa [cH, hv, hpol_c] using this
        refine ⟨hmr_core', fun hc hcl hlen => ?_, ?_⟩
        · have hlen_raw : 2 ≤ adjPs_raw.length := by
            rw [hadj]; simpa [List.length_map] using hlen
          exact liftRawPiece_sums_none I hI π policy mres.1 hc
            (hms.sums_closed hc hcl (decide_eq_true hlen_raw))
        · obtain ⟨bts, hbts_ne, hflat_perm, hsort, hbuck, hanti, hbuild_eq⟩ := hgcl_trees rfl s hne
          have hopen_adj : ∀ p ∈ adjPs_raw, (liftRawPiece I hI π policy p).openConstraints =
              hubPart p.boundary := by
            intro p hp
            have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp).1
            exact liftRawPiece_openConstraints I hI π policy p (hinv.carry_iff p hp_mem)
              (fun h t hpt => raw_carried_ne_root I hI π policy s.val (Nat.le_of_lt s.isLt) hp_mem hpt)
          have hsub_adj : ∀ sb ∈ bts, ∀ p ∈ sb.2.leaves, p ∈ adjPs_raw := fun sb hsb p hp =>
            hflat_perm.subset (List.mem_flatMap.mpr ⟨sb, hsb, hp⟩)
          have hsup_adj : ∀ q ∈ bts.map Prod.fst, q ∈ adjPs_raw := fun q hq => by
            rcases List.mem_map.mp hq with ⟨sb, hsb, rfl⟩
            exact hsub_adj sb hsb sb.1 (hbuck sb hsb).1
          let liftB : RawPiece V K × MergeTree (RawPiece V K) →
              PieceState I L × List (PieceState I L) :=
            fun sb => (liftRawPiece I hI π policy sb.1, sb.2.leaves.map (liftRawPiece I hI π policy))
          let liftedBuckets := bts.map liftB
          have hsupers_eq : liftedBuckets.map Prod.fst = (bts.map Prod.fst).map (liftRawPiece I hI π policy) := by
            simp [liftedBuckets, liftB, List.map_map, Function.comp_def]
          have hflat_lifted : (liftedBuckets.flatMap Prod.snd).Perm
              ((p₀ :: ps₀).map (liftRawPiece I hI π policy)) := by
            rw [← hadj]
            have h1 : liftedBuckets.flatMap Prod.snd =
                (bts.flatMap fun sb => sb.2.leaves).map (liftRawPiece I hI π policy) := by
              simp [liftedBuckets, liftB, List.flatMap_map, List.map_flatMap]
            rw [h1]
            exact hflat_perm.map _
          refine ⟨liftedBuckets, by simp [liftedBuckets, hbts_ne], hflat_lifted, ?_, ?_, ?_, ?_⟩
          · rw [hsupers_eq, List.pairwise_map]
            exact hsort.imp_of_mem (fun {a b} ha hb hab => by
              rw [hopen_adj a (hsup_adj a ha), hopen_adj b (hsup_adj b hb)]; exact hab)
          · intro sb hsb
            rcases List.mem_map.mp hsb with ⟨rawSb, hraw, rfl⟩
            refine ⟨List.mem_map.mpr ⟨rawSb.1, (hbuck rawSb hraw).1, rfl⟩, fun p hp => ?_⟩
            rcases List.mem_map.mp hp with ⟨p_r, hp_r, rfl⟩
            have hdom := (hbuck rawSb hraw).2 p_r hp_r
            refine ⟨by rw [liftRawPiece_varBoundary, liftRawPiece_varBoundary]; exact hdom.1, ?_⟩
            rw [hopen_adj p_r (hsub_adj rawSb hraw p_r hp_r),
              hopen_adj rawSb.1 (hsub_adj rawSb hraw rawSb.1 (hbuck rawSb hraw).1)]
            exact hdom.2
          · intro hlen2
            rw [hsupers_eq, List.length_map] at hlen2
            rw [hsupers_eq, List.pairwise_map]
            exact (hanti hlen2).imp_of_mem (fun {a b} ha hb hab => by
              rw [liftRawPiece_varBoundary, liftRawPiece_varBoundary,
                hopen_adj a (hsup_adj a ha), hopen_adj b (hsup_adj b hb)]
              exact hab)
          · cases hbts : bts with
            | nil => exact absurd hbts hbts_ne
            | cons sb₀ rest =>
              cases rest with
              | nil =>
                simp only [hbts] at hbuild_eq
                dsimp only [liftedBuckets]
                rw [hbts]
                dsimp only [liftB, List.map_cons, List.map_nil]
                have ht_eq : t = sb₀.2 := hbuild_eq
                rw [hmres_t, ht_eq]
                exact evalMergeTree_mergeReduce_of_hyp I hI π policy s cH sb₀.2 prev.2
                  (ht_eq ▸ hhyp_t)
              | cons sb₁ tail =>
                simp only [hbts] at hbuild_eq
                dsimp only [liftedBuckets]
                rw [hbts]
                dsimp only [liftB, List.map_cons]
                split at hbuild_eq
                · rename_i x hv
                  have hcH_none : cH = none := by simp [cH, hv]
                  have ht_eq : t = (sb₁.2 :: tail.map Prod.snd).foldl MergeTree.node sb₀.2 := by
                    simpa [List.foldl_cons] using hbuild_eq
                  have hbf := evalMergeTree_foldl_bucketLeftFold I hI π policy s sb₀.2
                    (sb₁.2 :: tail.map Prod.snd) prev.2 (hcH_none ▸ ht_eq ▸ hhyp_t)
                  simpa [hcH_none, hmres_t, ht_eq, List.map_cons, List.map_map, Function.comp_def] using hbf
                · rename_i hc hv
                  have hcH_some : cH = some hc := by simp [cH, hv, hpol_c]
                  let tailT := (tail.map Prod.snd).foldl MergeTree.node sb₁.2
                  have ht_eq : t = MergeTree.node tailT sb₀.2 := hbuild_eq
                  have hhyp_node : EvalTreeHyp I hI π policy s (some hc) (MergeTree.node tailT sb₀.2) prev.2 := by
                    simpa [hcH_some, ht_eq] using hhyp_t
                  obtain ⟨hyp_tail, hyp_0, hvm⟩ :=
                    evalMergeTree_node_decomp I hI π policy s (some hc) tailT sb₀.2 prev.2 hhyp_node
                  have hbf_tail := evalMergeTree_foldl_bucketLeftFold I hI π policy s sb₁.2
                    (tail.map Prod.snd) prev.2 hyp_tail
                  have hmr_0 := evalMergeTree_mergeReduce_of_hyp I hI π policy s none sb₀.2 _ hyp_0
                  have hmres_eval : mres = evalMergeTree s.val (some hc) (MergeTree.node tailT sb₀.2) prev.2 := by
                    rw [hmres_t, hcH_some, ht_eq]
                  simp only [hcH_some]
                  refine ⟨liftRawPiece I hI π policy (evalMergeTree s.val none tailT prev.2).1,
                    liftRawPiece I hI π policy (evalMergeTree s.val none sb₀.2 (evalMergeTree s.val none tailT prev.2).2.2).1,
                    (evalMergeTree s.val none tailT prev.2).2.1.filterMap (toLiftedAux I hI π policy),
                    (evalMergeTree s.val none sb₀.2 (evalMergeTree s.val none tailT prev.2).2.2).2.1.filterMap
                      (toLiftedAux I hI π policy),
                    (mergeTwoRaw s.val (some hc) (evalMergeTree s.val none tailT prev.2).1
                      (evalMergeTree s.val none sb₀.2 (evalMergeTree s.val none tailT prev.2).2.2).1
                      (evalMergeTree s.val none sb₀.2 (evalMergeTree s.val none tailT prev.2).2.2).2.2).2.1.filterMap
                      (toLiftedAux I hI π policy),
                    ?_, hmr_0, ?_, ?_⟩
                  · simpa [tailT, List.map_cons, List.map_map, Function.comp_def] using hbf_tail
                  · simpa [hmres_eval, evalMergeTree] using hvm
                  · rw [hmres_eval]
                    change (((evalMergeTree s.val none tailT prev.2).2.1 ++
                      (evalMergeTree s.val none sb₀.2 (evalMergeTree s.val none tailT prev.2).2.2).2.1 ++
                      _).filterMap _) = _
                    rw [List.filterMap_append, List.filterMap_append]
                    rfl
  · -- Node emission & update (`Sum.inr hc` vs `Sum.inl x`)
    have hnext_st : (runRawEGLState I π policy (s.val + 1)).2 = out.st' := congrArg Prod.snd hnext
    cases hv : π s with
    | inr hc =>
      have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
      have hmres_id : rawMergeRes I π policy s prev.1 prev.2 = mres := rfl
      have hadj_id : prev.1.filter (fun p => π s ∈ p.boundary) = adjPs_raw := rfl
      have hpost_inr := rawMacroStep_post_inr I hI π policy s hinv hc hv
      have hs_hc : (π.symm (Sum.inr hc)).val = s.val := by rw [← hv, π.symm_apply_apply]
      have hrtF_eq : stF.rootOf hc = out.st'.rootOf hc := by
        have h := (hmono1F.rootOf_eq hc (by omega)).1; rw [hnext_st] at h; exact h
      have hstep_em : stepEmit s = ((mres.2.1.filterMap (toLiftedAux I hI π policy)) ++
          (out.emNode.filterMap (toLiftedAux I hI π policy))).map Sum.inr := by
        dsimp only [stepEmit, rawStepEmit]
        change out.emitStep.filterMap (toLiftedItem I hI π policy) = _
        have heq_e : out.emitStep = (mres.2.1 ++ out.emNode).map Sum.inr := by
          dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id]
          cases mres.1.sums hc with
          | none => by_cases h2 : 2 ≤ adjPs_raw.length <;> simp [h2]
          | some _ => simp
        rw [heq_e, filterMap_map_inr, List.filterMap_append]
      have hother_sums : ∀ h, h ≠ hc →
          (liftRawPiece I hI π policy out.acc').sums h = (liftRawPiece I hI π policy mres.1).sums h := by
        intro h hne
        have heq_s : out.acc'.sums h = mres.1.sums h := by
          dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id]
          cases mres.1.sums hc with
          | none => by_cases h2 : 2 ≤ adjPs_raw.length <;> simp [h2, hne]
          | some _ => simp [hne]
        dsimp only [liftRawPiece]; rw [heq_s]
      have hhc_none : (liftRawPiece I hI π policy out.acc').sums hc = none := by
        have h0 : out.acc'.sums hc = none := by
          dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id]
          cases hm0 : mres.1.sums hc with
          | none => by_cases h2 : 2 ≤ adjPs_raw.length <;> simp [h2, hm0]
          | some _ => simp
        exact liftRawPiece_sums_none I hI π policy out.acc' hc h0
      refine ⟨hstep_em, hother_sums, hhc_none, ?_, ?_⟩
      · -- 3 hub-closing subcases
        cases hm0 : mres.1.sums hc with
        | none =>
          by_cases h2 : 2 ≤ adjPs_raw.length
          · left
            refine ⟨by rw [← hv, hadj_map, List.length_map]; exact h2,
              liftRawPiece_sums_none I hI π policy mres.1 hc hm0, ?_⟩
            have hemn : out.emNode = [] := by
              dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id, hm0]; simp [h2]
            rw [hemn]; rfl
          · right; right
            have hadj_nil : adjPs_raw = [] := by
              by_contra hne_a
              obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil adjPs_raw hne_a
              have hp_mem := (List.mem_filter.mp hp).1
              have hvb : Sum.inr hc ∈ p.boundary := by rw [← hv]; simpa using (List.mem_filter.mp hp).2
              have hsome := (hms.sums_open hc (Or.inr (decide_eq_false h2))).mpr
                ⟨p, hp, (hinv.carry_iff p hp_mem hc).mp hvb⟩
              rw [hm0] at hsome; simp at hsome
            let lf_n := mres.2.2.nextId hc
            have hlf_lt_out : lf_n < out.st'.nextId hc := by
              dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id, hm0]
              simp only [h2, ↓reduceIte, RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
              omega
            have hlf_ltF : lf_n < (L.tree hc).numNodes :=
              lt_of_lt_of_le (hnext_st.symm ▸ hlf_lt_out) (hmono1F.nextId_le hc)
            have hlf_em_out : out.st'.emittedAt hc lf_n = some s.val := by
              dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id, hm0]
              simp [h2, lf_n, RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
            have hlf_par_out : out.st'.parentOf hc lf_n = out.st'.rootOf hc := by
              dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id, hm0]
              simp [h2, lf_n, RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
            have hlf_m := hmono1F.emitted_eq hc lf_n (hnext_st.symm ▸ hlf_lt_out)
              (by rw [hnext_st, hlf_em_out]; rfl)
            have hlf_ne : (⟨lf_n, hlf_ltF⟩ : Fin (L.tree hc).numNodes) ≠ (L.tree hc).root := by
              intro heq
              have hnone := (finalizeLifting_unemitted_iff I hI π policy hc lf_n hlf_ltF).mpr
                (congrArg Fin.val heq)
              rw [hnone, hnext_st, hlf_em_out] at hlf_m; cases hlf_m.2
            have hemn : out.emNode = [(hc, lf_n)] := by
              dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id, hm0]
              simp [h2, lf_n, RawEGLState.alloc]
            have hlen_pos : 0 < (I.terms hc).length := List.length_pos_of_ne_nil (hI.1 hc)
            have hts0 : termStep I π hc ⟨0, hlen_pos⟩ = s.val := by
              have hle := termStep_le_hub I π hc ⟨0, hlen_pos⟩
              by_contra hne0
              have hlt0 : termStep I π hc ⟨0, hlen_pos⟩ < s.val := by omega
              have hne_s : ((I.terms hc).get ⟨0, hlen_pos⟩).supp.Nonempty := by
                by_contra hemp; dsimp only [termStep] at hlt0; simp only [hemp, ↓reduceDIte] at hlt0; omega
              obtain ⟨u0, hu0, hmin0⟩ :=
                Finset.exists_mem_eq_inf' hne_s (fun u => (π.symm (Sum.inl u)).val)
              have hu0_lt : (π.symm (Sum.inl u0)).val < s.val := by
                dsimp only [termStep] at hlt0; simp only [hne_s, ↓reduceDIte] at hlt0; omega
              have hadj_h : (hubGraph I).Adj (Sum.inl u0) (Sum.inr hc) :=
                ⟨(I.terms hc).get ⟨0, hlen_pos⟩, List.get_mem _ _, hu0⟩
              obtain ⟨p, hp_mem, hv0_p⟩ := hinv.hub.complete_unelim (Sum.inl u0) (Sum.inr hc)
                hu0_lt (le_of_eq hs_hc.symm) hadj_h
              have hvb : π s ∈ p.boundary := by
                rw [hv]; exact (hinv.hub.boundary_iff p hp_mem (Sum.inr hc)).mpr
                  ⟨le_of_eq hs_hc.symm, Sum.inl u0, hv0_p, hadj_h⟩
              have hp_adj : p ∈ adjPs_raw := List.mem_filter.mpr ⟨hp_mem, by simpa using hvb⟩
              rw [hadj_nil] at hp_adj; cases hp_adj
            have hasg0 : out.st'.assignOf hc ⟨0, hlen_pos⟩ = lf_n := by
              dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id, hm0]
              simp [h2, lf_n, RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
            have hasg0F : stF.assignOf hc ⟨0, hlen_pos⟩ = lf_n := by
              have h := hmono1F.assignOf_eq hc ⟨0, hlen_pos⟩ (by omega)
              rw [hnext_st, hasg0] at h; exact h
            refine ⟨by rw [← hv, hadj_map, hadj_nil]; rfl, ⟨⟨lf_n, hlf_ltF⟩, hlf_ne⟩, ?_, ?_,
              ⟨0, hlen_pos⟩, Fin.ext hasg0F⟩
            · apply Fin.ext
              rw [(finalizeLifting_parent_of_ne_root I hI π policy hc ⟨lf_n, hlf_ltF⟩ hlf_ne).1,
                hlf_m.1, hnext_st, hlf_par_out, show ((L.tree hc).root).val = stF.rootOf hc from rfl, hrtF_eq]
            · rw [hemn, List.filterMap_cons, List.filterMap_nil,
                (toLiftedAux_eq_some_iff I hI π policy (hc, lf_n) ⟨hc, ⟨⟨lf_n, hlf_ltF⟩, hlf_ne⟩⟩).mpr rfl]
        | some na =>
          right; left
          have hna := hms.out_sum_prop hc na hm0
          have hna_lt_out : na < out.st'.nextId hc := lt_of_lt_of_le hna.1 (hmres_le_out hc).1
          have hna_ltF : na < (L.tree hc).numNodes :=
            lt_of_lt_of_le (hnext_st.symm ▸ hna_lt_out) (hmono1F.nextId_le hc)
          have hna_ne : (⟨na, hna_ltF⟩ : Fin (L.tree hc).numNodes) ≠ (L.tree hc).root :=
            fun heq => (hmres_le_out hc).2.2 na hm0 (congrArg Fin.val heq)
          have hna_em_out : out.st'.emittedAt hc na = some s.val := by
            dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hm0]
            simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
          have hna_par_out : out.st'.parentOf hc na = out.st'.rootOf hc := by
            dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hm0]
            have hne_na : na ≠ mres.2.2.nextId hc := Nat.ne_of_lt hna.1
            simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hne_na]
          have hna_m := hmono1F.emitted_eq hc na (hnext_st.symm ▸ hna_lt_out)
            (by rw [hnext_st, hna_em_out]; rfl)
          have hemn : out.emNode = [(hc, na)] := by
            dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hm0]
          refine ⟨⟨⟨na, hna_ltF⟩, hna_ne⟩,
            liftRawPiece_sums_some I hI π policy mres.1 hc na hm0 hna_ltF hna_ne, ?_, ?_⟩
          · apply Fin.ext
            rw [(finalizeLifting_parent_of_ne_root I hI π policy hc ⟨na, hna_ltF⟩ hna_ne).1,
              hna_m.1, hnext_st, hna_par_out, show ((L.tree hc).root).val = stF.rootOf hc from rfl, hrtF_eq]
          · rw [hemn, List.filterMap_cons, List.filterMap_nil,
              (toLiftedAux_eq_some_iff I hI π policy (hc, na) ⟨hc, ⟨⟨na, hna_ltF⟩, hna_ne⟩⟩).mpr rfl]
      · -- root term assignment
        intro i hi_root
        have hrt_i : isRootTermAt I π s hc i := hi_root
        have hts_i : termStep I π hc i = s.val :=
          (isRootTermAt_iff_termStep I π s hc i hv).mp hrt_i
        have hasgF : stF.assignOf hc i = out.st'.assignOf hc i := by
          have h := hmono1F.assignOf_eq hc i (by omega); rw [hnext_st] at h; exact h
        cases hm0 : mres.1.sums hc with
        | none =>
          by_cases h2 : 2 ≤ adjPs_raw.length
          · left; apply Fin.ext; rw [show ((L.tree hc).assign i).val = stF.assignOf hc i from rfl,
              hasgF, show ((L.tree hc).root).val = stF.rootOf hc from rfl, hrtF_eq]
            dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id, hm0]
            simp only [h2, ↓reduceIte, RawEGLState.assignWhere, ↓reduceDIte, hrt_i]
          · by_cases hi0 : i.val = 0
            · right
              have hadj_nil : adjPs_raw = [] := by
                by_contra hne_a
                obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil adjPs_raw hne_a
                have hp_mem := (List.mem_filter.mp hp).1
                have hvb : Sum.inr hc ∈ p.boundary := by rw [← hv]; simpa using (List.mem_filter.mp hp).2
                have hsome := (hms.sums_open hc (Or.inr (decide_eq_false h2))).mpr
                  ⟨p, hp, (hinv.carry_iff p hp_mem hc).mp hvb⟩
                rw [hm0] at hsome; simp at hsome
              let lf_n := mres.2.2.nextId hc
              have hlf_lt_out : lf_n < out.st'.nextId hc := by
                dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id, hm0]
                simp only [h2, ↓reduceIte, RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
                omega
              have hlf_ltF : lf_n < (L.tree hc).numNodes :=
                lt_of_lt_of_le (hnext_st.symm ▸ hlf_lt_out) (hmono1F.nextId_le hc)
              have hlf_em_out : out.st'.emittedAt hc lf_n = some s.val := by
                dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id, hm0]
                simp [h2, lf_n, RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
              have hlf_m := hmono1F.emitted_eq hc lf_n (hnext_st.symm ▸ hlf_lt_out)
                (by rw [hnext_st, hlf_em_out]; rfl)
              have hlf_ne : (⟨lf_n, hlf_ltF⟩ : Fin (L.tree hc).numNodes) ≠ (L.tree hc).root := by
                intro heq
                have hnone := (finalizeLifting_unemitted_iff I hI π policy hc lf_n hlf_ltF).mpr
                  (congrArg Fin.val heq)
                rw [hnone, hnext_st, hlf_em_out] at hlf_m; cases hlf_m.2
              have hemn : out.emNode = [(hc, lf_n)] := by
                dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id, hm0]
                simp [h2, lf_n, RawEGLState.alloc]
              refine ⟨by rw [← hv, hadj_map, hadj_nil]; rfl, ⟨⟨lf_n, hlf_ltF⟩, hlf_ne⟩, ?_, ?_⟩
              · rw [hemn, List.filterMap_cons, List.filterMap_nil,
                  (toLiftedAux_eq_some_iff I hI π policy (hc, lf_n) ⟨hc, ⟨⟨lf_n, hlf_ltF⟩, hlf_ne⟩⟩).mpr rfl]
              · apply Fin.ext
                rw [show ((L.tree hc).assign i).val = stF.assignOf hc i from rfl, hasgF]
                dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id, hm0]
                simp [h2, lf_n, hi0, RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
            · left; apply Fin.ext
              rw [show ((L.tree hc).assign i).val = stF.assignOf hc i from rfl,
                hasgF, show ((L.tree hc).root).val = stF.rootOf hc from rfl, hrtF_eq]
              dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id, hm0]
              simp [h2, hi0, hrt_i, RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
        | some na =>
          left; apply Fin.ext
          rw [show ((L.tree hc).assign i).val = stF.assignOf hc i from rfl,
            hasgF, show ((L.tree hc).root).val = stF.rootOf hc from rfl, hrtF_eq]
          dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hm0]
          simp only [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere,
            ↓reduceDIte, hrt_i, ↓reduceIte]
    | inl x =>
      have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
      have hmres_id : rawMergeRes I π policy s prev.1 prev.2 = mres := rfl
      have hvspec := foldl_varNodeStep_spec I π s x mres.1.sums (Finset.univ : Finset K).toList
        (Finset.nodup_toList _) mres.1.sums [] mres.2.2
      have hout_f : out.acc'.sums = (varNodeStep I π s x mres.1.sums mres.2.2).1 ∧
          out.emNode = (varNodeStep I π s x mres.1.sums mres.2.2).2.1 ∧
          out.emitStep = (mres.2.1 ++ out.emNode).map Sum.inr ++ [Sum.inl x] ∧
          out.st' = (varNodeStep I π s x mres.1.sums mres.2.2).2.2 := by
        dsimp only [out]; rw [hout]; exact ⟨rfl, rfl, rfl, rfl⟩
      have hstep_em : stepEmit s = ((mres.2.1.filterMap (toLiftedAux I hI π policy)) ++
          (out.emNode.filterMap (toLiftedAux I hI π policy))).map Sum.inr ++ [Sum.inl x] := by
        dsimp only [stepEmit, rawStepEmit]
        change out.emitStep.filterMap (toLiftedItem I hI π policy) = _
        rw [hout_f.2.2.1, List.filterMap_append, filterMap_map_inr, List.filterMap_append]
        rfl
      refine ⟨hstep_em, ?_, ?_, ?_⟩
      · intro h
        have hvh := hvspec.2.2.2 h (Finset.mem_toList.mpr (Finset.mem_univ h))
        constructor
        · intro hact
          have h1 := hvh.1 hact
          have hpart := h1.2.2.2.2.2
          have hm_sum : out.acc'.sums h = some (mres.2.2.nextId h) := by
            rw [hout_f.1]; exact h1.1
          obtain ⟨hm_ltF, hm_ne_val⟩ := hacc'_valid h (mres.2.2.nextId h) hm_sum
          have hm_ne : (⟨mres.2.2.nextId h, hm_ltF⟩ : Fin (L.tree h).numNodes) ≠ (L.tree h).root :=
            fun heq => hm_ne_val (congrArg Fin.val heq)
          have hlt_hub : s.val < (π.symm (Sum.inr h)).val := by
            rcases hact with ⟨_, _, hlt, _⟩; exact hlt
          have hasg_all : ∀ i : Fin (I.terms h).length,
              x ∈ ((I.terms h).get i).supp →
              (∀ u ∈ ((I.terms h).get i).supp, s.val ≤ (π.symm (Sum.inl u)).val) →
              (L.tree h).assign i = ⟨mres.2.2.nextId h, hm_ltF⟩ := by
            intro i hxi hmin
            have hact_i : isActiveTermAt I π s x h i := ⟨hxi, hlt_hub, hmin⟩
            have hts_i : termStep I π h i = s.val := (isActiveTermAt_iff_termStep I π s x h i hv).mp hact_i
            have hasgF : stF.assignOf h i = out.st'.assignOf h i := by
              have h' := hmono1F.assignOf_eq h i (by omega); rw [hnext_st] at h'; exact h'
            apply Fin.ext
            rw [show ((L.tree h).assign i).val = stF.assignOf h i from rfl, hasgF, hout_f.2.2.2]
            exact (h1.2.2.2.2.1 i).1 hact_i
          cases hm0 : mres.1.sums h with
          | none =>
            rw [liftRawPiece_sums_none I hI π policy mres.1 h hm0]
            exact ⟨⟨⟨mres.2.2.nextId h, hm_ltF⟩, hm_ne⟩,
              liftRawPiece_sums_some I hI π policy out.acc' h _ hm_sum hm_ltF hm_ne, hasg_all⟩
          | some na =>
            have hna := hms.out_sum_prop h na hm0
            have hna_lt_out : na < out.st'.nextId h := lt_of_lt_of_le hna.1 (hmres_le_out h).1
            have hna_ltF : na < (L.tree h).numNodes :=
              lt_of_lt_of_le (hnext_st.symm ▸ hna_lt_out) (hmono1F.nextId_le h)
            have hna_ne : (⟨na, hna_ltF⟩ : Fin (L.tree h).numNodes) ≠ (L.tree h).root :=
              fun heq => (hmres_le_out h).2.2 na hm0 (congrArg Fin.val heq)
            rw [liftRawPiece_sums_some I hI π policy mres.1 h na hm0 hna_ltF hna_ne]
            rw [hm0] at hpart
            have hna_m := hmono1F.emitted_eq h na (hnext_st.symm ▸ hna_lt_out)
              (by rw [hnext_st, hout_f.2.2.2]; dsimp only [varNodeStep]; rw [hpart.2.2.1]; rfl)
            have hmem_em : (h, na) ∈ out.emNode := by
              rw [hout_f.2.1]; dsimp only [varNodeStep]
              rw [hvspec.1, List.nil_append, List.mem_flatMap]
              refine ⟨h, Finset.mem_toList.mpr (Finset.mem_univ h), ?_⟩
              have hact' : ∃ i, isActiveTermAt I π s x h i := hact
              simp [hact', hm0]
            refine ⟨⟨⟨mres.2.2.nextId h, hm_ltF⟩, hm_ne⟩,
              liftRawPiece_sums_some I hI π policy out.acc' h _ hm_sum hm_ltF hm_ne, ?_, ?_, hasg_all⟩
            · apply Fin.ext
              rw [(finalizeLifting_parent_of_ne_root I hI π policy h ⟨na, hna_ltF⟩ hna_ne).1,
                hna_m.1, hnext_st, hout_f.2.2.2]; exact hpart.1
            · exact List.mem_filterMap.mpr ⟨(h, na), hmem_em,
                (toLiftedAux_eq_some_iff I hI π policy (h, na) ⟨h, ⟨⟨na, hna_ltF⟩, hna_ne⟩⟩).mpr rfl⟩
        · intro hnact
          have h2 := hvh.2 hnact
          dsimp only [liftRawPiece]; rw [hout_f.1]; dsimp only [varNodeStep]; rw [h2.1]
      · intro a ha
        rcases List.mem_filterMap.mp ha with ⟨p, hp_mem, hto⟩
        rcases a with ⟨h, ⟨⟨t, ht⟩, hne⟩⟩
        have hp_eq := (toLiftedAux_eq_some_iff I hI π policy p ⟨h, ⟨⟨t, ht⟩, hne⟩⟩).mp hto
        subst hp_eq
        rw [hout_f.2.1] at hp_mem; dsimp only [varNodeStep] at hp_mem
        rw [hvspec.1, List.nil_append, List.mem_flatMap] at hp_mem
        rcases hp_mem with ⟨k, _, hk⟩
        split_ifs at hk with hact_k
        · cases hm0 : mres.1.sums k with
          | none => simp [hm0] at hk
          | some na =>
            simp only [hm0, List.mem_singleton, Prod.mk.injEq] at hk
            rcases hk with ⟨rfl, rfl⟩
            exact ⟨⟨⟨t, ht⟩, hne⟩,
              liftRawPiece_sums_some I hI π policy mres.1 h t hm0 ht hne, rfl⟩
        · simp at hk
      · have hnd_raw : out.emNode.Nodup := by
          rw [hout_f.2.1]; dsimp only [varNodeStep]; rw [hvspec.1, List.nil_append]
          refine (List.nodup_flatMap.mpr ⟨fun k _ => ?_, ?_⟩)
          · split_ifs
            · cases mres.1.sums k <;> simp
            · exact List.nodup_nil
          · exact (Finset.nodup_toList _).imp_of_mem (fun {a b} _ _ hab => by
              intro x hx1 hx2
              dsimp only at hx1 hx2
              split_ifs at hx1 hx2
              · cases h1 : mres.1.sums a <;> cases h2 : mres.1.sums b <;> simp_all
              · simp at hx2
              · simp at hx1
              · simp at hx1)
        exact filterMap_nodup_of_inj
          (fun p₁ p₂ b h1 h2 =>
            ((toLiftedAux_eq_some_iff I hI π policy p₁ b).mp h1).trans
              ((toLiftedAux_eq_some_iff I hI π policy p₂ b).mp h2).symm)
          hnd_raw
  · -- acc'.boundary = (acc.boundary ∪ unelimNbrs).erase v
    cases hv : π s with
    | inl x =>
      have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
      dsimp only [liftRawPiece, out]; rw [hout, hv]
      ext u; simp [rawUnelimNbrs, hv, mres]
    | inr hc =>
      have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
      dsimp only [liftRawPiece, out]; rw [hout, hv]
      ext u; simp [rawUnelimNbrs, hv, mres]
  · -- pieces s.succ
    dsimp only [pieces]
    rw [show s.succ.val = s.val + 1 from rfl, hnext]
    dsimp only
    rw [hstay_map]
    have hvb : (letI := Classical.dec (out.acc'.boundary.Nonempty ∨ ∃ h, (out.acc'.sums h).isSome)
        out.nextPieces = if out.acc'.boundary.Nonempty ∨ ∃ h, (out.acc'.sums h).isSome
          then out.acc' :: stayPs_raw else stayPs_raw) := by
      cases hv : π s with
      | inl x =>
        have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
        simp only [out, hout, stayPs_raw]; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
      | inr hc =>
        have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
        simp only [out, hout, stayPs_raw]
    rw [hvb]
    have hcond_iff : (out.acc'.boundary.Nonempty ∨ ∃ h, (out.acc'.sums h).isSome) ↔
        ((liftRawPiece I hI π policy out.acc').boundary.Nonempty ∨
          ∃ h, ((liftRawPiece I hI π policy out.acc').sums h).isSome) := by
      refine or_congr Iff.rfl (exists_congr fun h => ?_)
      cases hs0 : out.acc'.sums h with
      | none => rw [liftRawPiece_sums_none I hI π policy out.acc' h hs0]; simp
      | some t =>
        obtain ⟨ht, hne⟩ := hacc'_valid h t hs0
        rw [liftRawPiece_sums_some I hI π policy out.acc' h t hs0 ht (fun heq => hne (congrArg Fin.val heq))]
        simp
    by_cases hcond : out.acc'.boundary.Nonempty ∨ ∃ h, (out.acc'.sums h).isSome
    · simp only [hcond, hcond_iff.mp hcond, ↓reduceIte, List.map_cons]
    · simp only [hcond, show ¬ ((liftRawPiece I hI π policy out.acc').boundary.Nonempty ∨
        ∃ h, ((liftRawPiece I hI π policy out.acc').sums h).isSome) from fun h => hcond (hcond_iff.mpr h),
        ↓reduceIte]

theorem buildEGL_alg1 {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) :
    Alg1Execution I π (finalizeLifting I hI π policy) (finalizeOrdering I hI π policy) :=
  buildEGL_execution I hI π policy false (fun h => by cases h) (fun h => by cases h)

theorem buildEGL_gcl {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (hclose : policy.closeAtHub = true)
    (hgcl_trees : ∀ s : Fin (Fintype.card (V ⊕ K)),
      let adjPs := (runRawEGLState I π policy s.val).1.filter (fun p => π s ∈ p.boundary)
      (hne : adjPs ≠ []) →
      ∃ bts : List (RawPiece V K × MergeTree (RawPiece V K)),
        let supers := bts.map Prod.fst
        bts ≠ [] ∧
        (bts.flatMap fun sb => sb.2.leaves).Perm adjPs ∧
        supers.Pairwise (fun a b => (hubPart b.boundary).card ≤ (hubPart a.boundary).card) ∧
        (∀ sb ∈ bts, sb.1 ∈ sb.2.leaves ∧
          ∀ p ∈ sb.2.leaves, varPart p.boundary ⊆ varPart sb.1.boundary ∧
            hubPart p.boundary ⊆ hubPart sb.1.boundary) ∧
        (2 ≤ supers.length → supers.Pairwise (fun a b =>
          ¬ (varPart a.boundary ⊆ varPart b.boundary ∧ hubPart a.boundary ⊆ hubPart b.boundary) ∧
          ¬ (varPart b.boundary ⊆ varPart a.boundary ∧ hubPart b.boundary ⊆ hubPart a.boundary))) ∧
        match bts with
        | [] => False
        | [(_, t₀)] => policy.buildTree (π s) adjPs hne = t₀
        | (_, t₀) :: (_, t₁) :: rest =>
            match π s with
            | Sum.inl _ => policy.buildTree (π s) adjPs hne =
                (rest.map Prod.snd).foldl MergeTree.node (MergeTree.node t₀ t₁)
            | Sum.inr _ => policy.buildTree (π s) adjPs hne =
                MergeTree.node ((rest.map Prod.snd).foldl MergeTree.node t₁) t₀) :
    GCLExecution I π (finalizeLifting I hI π policy) (finalizeOrdering I hI π policy) :=
  buildEGL_execution I hI π policy true (fun _ => hclose) (fun _ => hgcl_trees)

end

end LiftedTreewidth
