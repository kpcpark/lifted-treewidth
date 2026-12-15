module

public import LiftedTreewidth.EGLCore
/-!
# Module 3A (Part 2): Macro-Step Invariants, Finalization, Universal Degree Bound & Main Theorem 2a
(`LiftedTreewidth/EGLProof.lean`)

Completes the parameterized Elimination-Guided Lifting proof on top of `LiftedTreewidth/EGLCore.lean`:
1. Full macro-step invariant `StateInv` (`HubCompInv`, exact carry `(I1)`, node/parent/root/term
   allocation `(I0)`, duplicate-free complete emission tracking) and stability across macro-steps.
2. Finalization `finalizeLifting` (`L.Valid`), `finalizeOrdering` (`π'`), `evalMergeTree_mergeReduce`,
   `buildEGL_alg1`, and `buildEGL_gcl` (reused directly by Module 3B).
3. Separator-based `PieceClosed` boundary closure and the **Universal Degree Reduction Theorem**
   (`buildEGL_elimWidth_le`) reducing `elimWidth (liftedGraph I L) π' ≤ B` to pure `MergeTreeCostLe`.
4. **Main Theorem 2a:** Global `min (w + |S|) (2 * w)` upper bound for `Algorithm 1` and
   `HasTreewidthLe` for all `w ≥ 0`.
-/

namespace LiftedTreewidth

@[expose] public section

open Finset SimpleGraph

/-! ### 1. Monotonicity & Full Macro-Step Invariant `StateInv` -/

/-- Stability relation between an earlier raw state `st₁` (at step `s₁`) and a later raw state
`st₂` (at step `s₂ ≥ s₁`): all already-created, emitted, rooted, and assigned data is frozen. -/
structure StateMono {V K : Type*} {n : ℕ} (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K))
    (s₁ : ℕ) (st₁ st₂ : RawEGLState I) : Prop where
  nextId_le : ∀ h, st₁.nextId h ≤ st₂.nextId h
  createdAt_eq : ∀ h t, t < st₁.nextId h → st₂.createdAt h t = st₁.createdAt h t
  emitted_eq : ∀ h t, t < st₁.nextId h → (st₁.emittedAt h t).isSome →
    st₂.parentOf h t = st₁.parentOf h t ∧ st₂.emittedAt h t = st₁.emittedAt h t
  rootOf_eq : ∀ h, (π.symm (Sum.inr h)).val < s₁ →
    st₂.rootOf h = st₁.rootOf h ∧ st₂.parentOf h (st₁.rootOf h) = st₁.parentOf h (st₁.rootOf h) ∧
    st₂.emittedAt h (st₁.rootOf h) = st₁.emittedAt h (st₁.rootOf h)
  assignOf_eq : ∀ h i, termStep I π h i < s₁ → st₂.assignOf h i = st₁.assignOf h i

theorem StateMono.refl {V K : Type*} {n : ℕ} (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K))
    (s : ℕ) (st : RawEGLState I) : StateMono I π s st st :=
  ⟨fun _ => le_rfl, fun _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩,
   fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩

theorem StateMono.trans {V K : Type*} {n : ℕ} {I : CouplingInstance V K} {π : Fin n ≃ (V ⊕ K)}
    {s₁ s₂ : ℕ} {st₁ st₂ st₃ : RawEGLState I} (hle : s₁ ≤ s₂)
    (h12 : StateMono I π s₁ st₁ st₂) (h23 : StateMono I π s₂ st₂ st₃) :
    StateMono I π s₁ st₁ st₃ := by
  refine ⟨fun h => (h12.nextId_le h).trans (h23.nextId_le h),
    fun h t ht => (h23.createdAt_eq h t (lt_of_lt_of_le ht (h12.nextId_le h))).trans
      (h12.createdAt_eq h t ht),
    fun h t ht hem => ?_,
    fun h hh => ?_,
    fun h i hi => (h23.assignOf_eq h i (lt_of_lt_of_le hi hle)).trans (h12.assignOf_eq h i hi)⟩
  · have p1 := h12.emitted_eq h t ht hem
    have p2 := h23.emitted_eq h t (lt_of_lt_of_le ht (h12.nextId_le h)) (p1.2 ▸ hem)
    exact ⟨p2.1.trans p1.1, p2.2.trans p1.2⟩
  · have r1 := h12.rootOf_eq h hh
    have r2 := h23.rootOf_eq h (lt_of_lt_of_le hh hle)
    rw [r1.1] at r2
    exact ⟨r2.1, r2.2.1.trans r1.2.1, r2.2.2.trans r1.2.2⟩

/-- Full prefix emission list across macro-steps `0 .. s - 1`. -/
noncomputable def rawPrefixEmit {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : ℕ) (hs : s ≤ Fintype.card (V ⊕ K)) :
    List (V ⊕ (K × ℕ)) :=
  ((List.finRange s).map (fun j : Fin s => Fin.castLE hs j)).flatMap (rawStepEmit I π policy)

theorem rawPrefixEmit_zero {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) :
    rawPrefixEmit I π policy 0 (Nat.zero_le _) = [] := rfl

theorem rawPrefixEmit_succ {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : ℕ) (hs : s < Fintype.card (V ⊕ K)) :
    rawPrefixEmit I π policy (s + 1) hs =
      rawPrefixEmit I π policy s (Nat.le_of_lt hs) ++ rawStepEmit I π policy ⟨s, hs⟩ := by
  dsimp only [rawPrefixEmit]
  rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 1
  rw [List.map_map]
  rfl

/-- Complete macro-step invariant `StateInv` holding at every `s ≤ n` of `runRawEGLState`. -/
structure StateInv {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : ℕ) (hs : s ≤ Fintype.card (V ⊕ K)) : Prop where
  hub : HubCompInv I π s (runRawEGLState I π policy s).1
  carry_iff : ∀ p ∈ (runRawEGLState I π policy s).1, ∀ h : K,
    Sum.inr h ∈ p.boundary ↔ (p.sums h).isSome
  sums_disjoint : (runRawEGLState I π policy s).1.Pairwise
    (fun p₁ p₂ => ∀ h n₁ n₂, p₁.sums h = some n₁ → p₂.sums h = some n₂ → n₁ ≠ n₂)
  sums_prop : ∀ p ∈ (runRawEGLState I π policy s).1, ∀ h n, p.sums h = some n →
    n < (runRawEGLState I π policy s).2.nextId h ∧
    (runRawEGLState I π policy s).2.emittedAt h n = none ∧
    ∃ hc : (runRawEGLState I π policy s).2.createdAt h n < Fintype.card (V ⊕ K),
      π ⟨(runRawEGLState I π policy s).2.createdAt h n, hc⟩ ∈ p.verts
  fresh : ∀ h t, (runRawEGLState I π policy s).2.nextId h ≤ t →
    (runRawEGLState I π policy s).2.emittedAt h t = none
  created_lt : ∀ h t, t < (runRawEGLState I π policy s).2.nextId h →
    (runRawEGLState I π policy s).2.createdAt h t < s
  unemitted_iff : ∀ h t, t < (runRawEGLState I π policy s).2.nextId h →
    ((runRawEGLState I π policy s).2.emittedAt h t = none ↔
      ((π.symm (Sum.inr h)).val < s ∧ t = (runRawEGLState I π policy s).2.rootOf h) ∨
      ∃ p ∈ (runRawEGLState I π policy s).1, p.sums h = some t)
  emitted_prop : ∀ h t e, t < (runRawEGLState I π policy s).2.nextId h →
    (runRawEGLState I π policy s).2.emittedAt h t = some e →
    e < s ∧
    t < (runRawEGLState I π policy s).2.parentOf h t ∧
    (runRawEGLState I π policy s).2.parentOf h t < (runRawEGLState I π policy s).2.nextId h ∧
    (runRawEGLState I π policy s).2.createdAt h ((runRawEGLState I π policy s).2.parentOf h t) = e ∧
    ∃ (hc : (runRawEGLState I π policy s).2.createdAt h t < Fintype.card (V ⊕ K))
      (he : e < Fintype.card (V ⊕ K)),
      ReachableUpTo I π e
        (π ⟨(runRawEGLState I π policy s).2.createdAt h t, hc⟩) (π ⟨e, he⟩)
  leaf_term : ∀ h t, t < (runRawEGLState I π policy s).2.nextId h →
    (∀ c, c < (runRawEGLState I π policy s).2.nextId h →
      ((runRawEGLState I π policy s).2.emittedAt h c).isSome →
      (runRawEGLState I π policy s).2.parentOf h c ≠ t) →
    ∃ i : Fin (I.terms h).length,
      (runRawEGLState I π policy s).2.assignOf h i = t ∧
      termStep I π h i = (runRawEGLState I π policy s).2.createdAt h t
  hub_done : ∀ h, (π.symm (Sum.inr h)).val < s →
    2 ≤ (runRawEGLState I π policy s).2.nextId h ∧
    (runRawEGLState I π policy s).2.rootOf h < (runRawEGLState I π policy s).2.nextId h ∧
    (runRawEGLState I π policy s).2.parentOf h ((runRawEGLState I π policy s).2.rootOf h) =
      (runRawEGLState I π policy s).2.rootOf h ∧
    (runRawEGLState I π policy s).2.createdAt h ((runRawEGLState I π policy s).2.rootOf h) =
      (π.symm (Sum.inr h)).val
  term_done : ∀ h i, termStep I π h i < s →
    (runRawEGLState I π policy s).2.assignOf h i < (runRawEGLState I π policy s).2.nextId h ∧
    (runRawEGLState I π policy s).2.createdAt h ((runRawEGLState I π policy s).2.assignOf h i) =
      termStep I π h i
  em_nodup : (rawPrefixEmit I π policy s hs).Nodup
  em_mem : ∀ z, z ∈ rawPrefixEmit I π policy s hs ↔
    match z with
    | Sum.inl v => (π.symm (Sum.inl v)).val < s
    | Sum.inr (h, t) =>
        t < (runRawEGLState I π policy s).2.nextId h ∧
        ((runRawEGLState I π policy s).2.emittedAt h t).isSome

theorem stateInv_zero {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K)) (policy : MergePolicy V K) :
    StateInv I π policy 0 (Nat.zero_le _) := by
  refine ⟨⟨by simp [runRawEGLState], by simp [runRawEGLState], by simp [runRawEGLState],
    by simp [runRawEGLState], by simp [runRawEGLState], by simp [runRawEGLState],
    List.Pairwise.nil, by intro x _ hx; omega⟩,
    by simp [runRawEGLState], List.Pairwise.nil, by simp [runRawEGLState],
    fun _ _ _ => rfl, by intro _ _ h; simp [runRawEGLState, RawEGLState.init] at h,
    by intro _ _ h; simp [runRawEGLState, RawEGLState.init] at h,
    by intro _ _ _ h; simp [runRawEGLState, RawEGLState.init] at h,
    by intro _ _ h; simp [runRawEGLState, RawEGLState.init] at h,
    by intro _ h; omega, by intro _ _ h; omega,
    by rw [rawPrefixEmit_zero]; exact List.nodup_nil, ?_⟩
  intro z
  rw [rawPrefixEmit_zero]
  cases z with
  | inl v => simp
  | inr p => simp [runRawEGLState, RawEGLState.init]

theorem mem_foldl_union {α β : Type*} [DecidableEq β] (f : α → Finset β)
    (acc : Finset β) (qs : List α) (z : β) :
    z ∈ qs.foldl (fun a x => a ∪ f x) acc ↔ z ∈ acc ∨ ∃ x ∈ qs, z ∈ f x := by
  induction qs generalizing acc with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((ha | hq) | ⟨x, hx, hzx⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨q, Or.inl rfl, hq⟩
      · exact Or.inr ⟨x, Or.inr hx, hzx⟩
    · rintro (ha | ⟨x, rfl | hx, hzx⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr hzx)
      · exact Or.inr ⟨x, hx, hzx⟩

theorem mem_foldl_union_self {β : Type*} [DecidableEq β]
    (acc : Finset β) (qs : List (Finset β)) (z : β) :
    z ∈ qs.foldl (fun a x => a ∪ x) acc ↔ z ∈ acc ∨ ∃ x ∈ qs, z ∈ x :=
  mem_foldl_union (fun x => x) acc qs z

/-- Helper: a piece's connected vertex set plus a new neighbor `v` gives a connected induced subgraph. -/
theorem connected_insert_union_pieces {W : Type*} [DecidableEq W]
    (G : SimpleGraph W) (v : W) (ps : List (Finset W))
    (hconn : ∀ S ∈ ps, (G.induce (S : Set W)).Connected)
    (hadj : ∀ S ∈ ps, ∃ x ∈ S, G.Adj x v) :
    let U : Finset W := insert v (ps.foldl (fun acc S => acc ∪ S) ∅)
    (G.induce (U : Set W)).Connected := by
  intro U
  have hU_mem : ∀ z, z ∈ U ↔ z = v ∨ ∃ S ∈ ps, z ∈ S := by
    intro z
    simp only [U, Finset.mem_insert, mem_foldl_union_self, Finset.notMem_empty, false_or]
  have hv_mem : v ∈ U := (hU_mem v).mpr (Or.inl rfl)
  have : Nonempty (U : Set W) := ⟨⟨v, hv_mem⟩⟩
  refine ⟨fun a b => ?_⟩
  have hto_v : ∀ u : (U : Set W), (G.induce (U : Set W)).Reachable u ⟨v, hv_mem⟩ := by
    rintro ⟨u, hu⟩
    rcases (hU_mem u).mp hu with rfl | ⟨S, hS, huS⟩
    · exact Reachable.refl _
    · rcases hadj S hS with ⟨x, hxS, hxv⟩
      obtain ⟨w⟩ := (hconn S hS) ⟨u, huS⟩ ⟨x, hxS⟩
      have hsub : ∀ z : (S : Set W), z.1 ∈ U := fun z => (hU_mem z.1).mpr (Or.inr ⟨S, hS, z.2⟩)
      let f : G.induce (S : Set W) →g G.induce (U : Set W) :=
        ⟨fun z => ⟨z.1, hsub z⟩, fun hadj' => hadj'⟩
      have h1 : (G.induce (U : Set W)).Reachable ⟨u, hu⟩ ⟨x, hsub ⟨x, hxS⟩⟩ :=
        ⟨w.map f⟩
      have h2 : (G.induce (U : Set W)).Adj ⟨x, hsub ⟨x, hxS⟩⟩ ⟨v, hv_mem⟩ := hxv
      exact h1.trans h2.reachable
  exact (hto_v a).trans (hto_v b).symm

/-- Helper: preserving pairwise disjointness of `verts` when replacing `adjPs` by `acc'`. -/
theorem hubCompInv_step {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (s : Fin (Fintype.card (V ⊕ K)))
    (pieces : List (RawPiece V K)) (hinv : HubCompInv I π s.val pieces)
    (acc' : RawPiece V K)
    (hverts : ∀ x, x ∈ acc'.verts ↔
      x = π s ∨ ∃ p ∈ pieces.filter (fun p => π s ∈ p.boundary), x ∈ p.verts)
    (hbound : acc'.boundary =
      ((pieces.filter (fun p => π s ∈ p.boundary)).foldl (fun a p => a ∪ p.boundary) ∅ ∪
        (letI := Classical.decRel (hubGraph I).Adj
         Finset.univ.filter (fun u => s.val < (π.symm u).val ∧ (hubGraph I).Adj (π s) u))).erase (π s))
    (hdrop : ¬ acc'.boundary.Nonempty → ¬ ∃ h, (acc'.sums h).isSome) :
    let stayPs := pieces.filter (fun p => π s ∉ p.boundary)
    letI := Classical.dec (acc'.boundary.Nonempty ∨ ∃ h, (acc'.sums h).isSome)
    let nextPieces := if acc'.boundary.Nonempty ∨ ∃ h, (acc'.sums h).isSome then acc' :: stayPs else stayPs
    HubCompInv I π (s.val + 1) nextPieces ∧
    (∀ u : V ⊕ K, u ∈ acc'.boundary ↔
      s.val + 1 ≤ (π.symm u).val ∧ ∃ x ∈ acc'.verts, (hubGraph I).Adj x u) ∧
    (∀ x ∈ acc'.verts, (π.symm x).val ≤ s.val) ∧
    ((hubGraph I).induce (acc'.verts : Set (V ⊕ K))).Connected ∧
    (∀ x ∈ acc'.verts, ∀ y : V ⊕ K, (π.symm y).val ≤ s.val →
      (hubGraph I).Adj x y → y ∈ acc'.verts) ∧
    acc'.boundary.card ≤ elimDegree (hubGraph I) π s := by
  classical
  set v := π s
  set adjPs := pieces.filter (fun p => v ∈ p.boundary)
  set stayPs := pieces.filter (fun p => v ∉ p.boundary)
  have hv_pos : (π.symm v).val = s.val := by simp [v]
  have hacc_lt : ∀ x ∈ acc'.verts, (π.symm x).val ≤ s.val := by
    intro x hx
    rcases (hverts x).mp hx with rfl | ⟨p, hp, hxp⟩
    · exact le_of_eq hv_pos
    · have hp' : p ∈ pieces := (List.mem_filter.mp hp).1
      exact le_of_lt (hinv.verts_lt p hp' x hxp)
  have hacc_biff : ∀ u : V ⊕ K, u ∈ acc'.boundary ↔
      s.val + 1 ≤ (π.symm u).val ∧ ∃ x ∈ acc'.verts, (hubGraph I).Adj x u := by
    intro u
    rw [hbound]
    simp only [Finset.mem_erase, Finset.mem_union, mem_foldl_union RawPiece.boundary,
      Finset.notMem_empty, false_or, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨huv, (⟨p, hp, hup⟩ | ⟨hsu, hvu⟩)⟩
      · have hp_mem : p ∈ pieces := (List.mem_filter.mp hp).1
        rcases (hinv.boundary_iff p hp_mem u).mp hup with ⟨hu_ge, x, hxp, hxu⟩
        have hne_s : (π.symm u).val ≠ s.val := fun heq =>
          huv (by rw [← π.apply_symm_apply u, Fin.ext heq])
        exact ⟨by omega, x, (hverts x).mpr (Or.inr ⟨p, hp, hxp⟩), hxu⟩
      · exact ⟨by omega, v, (hverts v).mpr (Or.inl rfl), hvu⟩
    · rintro ⟨hu_ge, x, hx, hxu⟩
      have huv : u ≠ v := fun heq => by subst heq; omega
      refine ⟨huv, ?_⟩
      rcases (hverts x).mp hx with rfl | ⟨p, hp, hxp⟩
      · exact Or.inr ⟨by omega, hxu⟩
      · have hp_mem : p ∈ pieces := (List.mem_filter.mp hp).1
        exact Or.inl ⟨p, hp, (hinv.boundary_iff p hp_mem u).mpr ⟨by omega, x, hxp, hxu⟩⟩
  have hacc_conn : ((hubGraph I).induce (acc'.verts : Set (V ⊕ K))).Connected := by
    have hverts_eq : acc'.verts = insert v ((adjPs.map RawPiece.verts).foldl (fun a S => a ∪ S) ∅) := by
      ext x
      rw [hverts x, Finset.mem_insert, mem_foldl_union_self]
      simp only [Finset.notMem_empty, false_or, List.mem_map]
      constructor
      · rintro (rfl | ⟨p, hp, hxp⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨p.verts, ⟨p, hp, rfl⟩, hxp⟩
      · rintro (rfl | ⟨S, ⟨p, hp, rfl⟩, hxp⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨p, hp, hxp⟩
    rw [hverts_eq]
    refine connected_insert_union_pieces (hubGraph I) v (adjPs.map RawPiece.verts) ?_ ?_
    · intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      exact hinv.verts_conn p (List.mem_filter.mp hp).1
    · intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      rcases List.mem_filter.mp hp with ⟨hp_mem, hv_b⟩
      exact ((hinv.boundary_iff p hp_mem v).mp (by simpa using hv_b)).2
  have hacc_closed : ∀ x ∈ acc'.verts, ∀ y : V ⊕ K, (π.symm y).val ≤ s.val →
      (hubGraph I).Adj x y → y ∈ acc'.verts := by
    intro x hx y hy_le hxy
    by_cases hyv : y = v
    · exact (hverts y).mpr (Or.inl hyv)
    · have hy_lt : (π.symm y).val < s.val := by
        have hne : (π.symm y).val ≠ s.val := fun heq =>
          hyv (by rw [← π.apply_symm_apply y, Fin.ext heq])
        omega
      rcases (hverts x).mp hx with rfl | ⟨p, hp, hxp⟩
      · -- `v` adjacent to `y` with `y < s`: by `complete_unelim`, `y ∈ p.verts` for some `p ∈ pieces`
        obtain ⟨p, hp_mem, hyp⟩ := hinv.complete_unelim y v hy_lt (le_of_eq hv_pos.symm) hxy.symm
        have hvb : v ∈ p.boundary := (hinv.boundary_iff p hp_mem v).mpr ⟨le_of_eq hv_pos.symm, y, hyp, hxy.symm⟩
        have hp_adj : p ∈ adjPs := List.mem_filter.mpr ⟨hp_mem, by simpa using hvb⟩
        exact (hverts y).mpr (Or.inr ⟨p, hp_adj, hyp⟩)
      · have hp_mem : p ∈ pieces := (List.mem_filter.mp hp).1
        exact (hverts y).mpr (Or.inr ⟨p, hp, hinv.verts_closed p hp_mem x hxp y hy_lt hxy⟩)
  have hacc_card : acc'.boundary.card ≤ elimDegree (hubGraph I) π s := by
    dsimp only [elimDegree]
    refine Finset.card_le_card ?_
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [elimGraph_adj_iff_walk (hubGraph I) π (Nat.le_of_lt s.isLt)]
    rcases (hacc_biff u).mp hu with ⟨hu_ge, x, hx, hxu⟩
    have huv : v ≠ u := fun heq => by subst heq; omega
    refine ⟨le_of_eq hv_pos.symm, by omega, huv, ?_⟩
    obtain ⟨w⟩ := hacc_conn ⟨v, (hverts v).mpr (Or.inl rfl)⟩ ⟨x, hx⟩
    let w' : (hubGraph I).Walk v x := w.map (Embedding.induce _).toHom
    refine ⟨w'.append (Walk.cons hxu Walk.nil), ?_⟩
    intro z hz
    rw [Walk.support_append] at hz
    rcases List.mem_append.mp hz with h1 | h2
    · have hmap : w'.support = w.support.map Subtype.val := Walk.support_map _ w
      rw [hmap] at h1
      rcases List.mem_map.mp h1 with ⟨⟨a, ha⟩, _, rfl⟩
      by_cases hav : a = v
      · exact Or.inl hav
      · right; right
        have hle := hacc_lt a ha
        have hne : (π.symm a).val ≠ s.val := fun heq =>
          hav (by rw [← π.apply_symm_apply a, Fin.ext heq])
        change (π.symm a).val < s.val
        omega
    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
      exact Or.inr (Or.inl h2)
  have hstay_biff : ∀ p ∈ stayPs, ∀ u : V ⊕ K,
      u ∈ p.boundary ↔ s.val + 1 ≤ (π.symm u).val ∧ ∃ x ∈ p.verts, (hubGraph I).Adj x u := by
    intro p hp u
    rcases List.mem_filter.mp hp with ⟨hp_mem, hnot_v⟩
    have hv_not : v ∉ p.boundary := by simpa using hnot_v
    rw [hinv.boundary_iff p hp_mem u]
    constructor
    · rintro ⟨hu_ge, x, hxp, hxu⟩
      have huv : u ≠ v := fun heq => hv_not (heq ▸ (hinv.boundary_iff p hp_mem u).mpr ⟨hu_ge, x, hxp, hxu⟩)
      have hne : (π.symm u).val ≠ s.val := fun heq =>
        huv (by rw [← π.apply_symm_apply u, Fin.ext heq])
      exact ⟨by omega, x, hxp, hxu⟩
    · rintro ⟨hu_ge, x, hxp, hxu⟩
      exact ⟨by omega, x, hxp, hxu⟩
  have hstay_closed : ∀ p ∈ stayPs, ∀ x ∈ p.verts, ∀ y : V ⊕ K,
      (π.symm y).val < s.val + 1 → (hubGraph I).Adj x y → y ∈ p.verts := by
    intro p hp x hxp y hy_lt hxy
    rcases List.mem_filter.mp hp with ⟨hp_mem, hnot_v⟩
    have hv_not : v ∉ p.boundary := by simpa using hnot_v
    by_cases hyv : y = v
    · subst hyv
      exact absurd ((hinv.boundary_iff p hp_mem v).mpr ⟨le_of_eq hv_pos.symm, x, hxp, hxy⟩) hv_not
    · have hne : (π.symm y).val ≠ s.val := fun heq =>
        hyv (by rw [← π.apply_symm_apply y, Fin.ext heq])
      exact hinv.verts_closed p hp_mem x hxp y (by omega) hxy
  have hstay_disj_acc : ∀ p ∈ stayPs, Disjoint acc'.verts p.verts := by
    intro p hp
    rcases List.mem_filter.mp hp with ⟨hp_mem, hnot_v⟩
    have hv_not : v ∉ p.boundary := by simpa using hnot_v
    rw [Finset.disjoint_left]
    intro x hxa hxp
    rcases (hverts x).mp hxa with rfl | ⟨q, hq, hxq⟩
    · have := hinv.verts_lt p hp_mem v hxp; omega
    · rcases List.mem_filter.mp hq with ⟨hq_mem, hqv⟩
      have hne : q ≠ p := fun heq => by subst heq; exact hv_not (by simpa using hqv)
      have hdisj : Disjoint q.verts p.verts := by
        have hpw := hinv.verts_disjoint
        rcases List.pairwise_iff_getElem.mp hpw with hpw'
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq_mem
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp_mem
        by_cases hij : i < j
        · exact hpw' i j hi hj hij
        · have hji : j < i := by
            have hneij : i ≠ j := fun h => hne (by congr 1)
            omega
          exact (hpw' j i hj hi hji).symm
      exact Finset.disjoint_left.mp hdisj hxq hxp
  have hkeep_iff : (acc'.boundary.Nonempty ∨ ∃ h, (acc'.sums h).isSome) ↔ acc'.boundary.Nonempty :=
    ⟨fun h => h.elim id (fun h2 => Classical.byContradiction fun hne => hdrop hne h2), Or.inl⟩
  have hcomplete : ∀ x y : V ⊕ K, (π.symm x).val < s.val + 1 → s.val + 1 ≤ (π.symm y).val →
      (hubGraph I).Adj x y →
      (x ∈ acc'.verts ∧ acc'.boundary.Nonempty) ∨ ∃ p ∈ stayPs, x ∈ p.verts := by
    intro x y hx_lt hy_ge hxy
    by_cases hxv : x = v
    · subst hxv
      have hmem_v : v ∈ acc'.verts := (hverts v).mpr (Or.inl rfl)
      have hy_b : y ∈ acc'.boundary := (hacc_biff y).mpr ⟨hy_ge, v, hmem_v, hxy⟩
      exact Or.inl ⟨hmem_v, ⟨y, hy_b⟩⟩
    · have hx_lt' : (π.symm x).val < s.val := by
        have hne : (π.symm x).val ≠ s.val := fun heq =>
          hxv (by rw [← π.apply_symm_apply x, Fin.ext heq])
        omega
      obtain ⟨p, hp_mem, hxp⟩ := hinv.complete_unelim x y hx_lt' (by omega) hxy
      by_cases hvb : v ∈ p.boundary
      · have hp_adj : p ∈ adjPs := List.mem_filter.mpr ⟨hp_mem, by simpa using hvb⟩
        have hxa : x ∈ acc'.verts := (hverts x).mpr (Or.inr ⟨p, hp_adj, hxp⟩)
        have hy_b : y ∈ acc'.boundary := (hacc_biff y).mpr ⟨hy_ge, x, hxa, hxy⟩
        exact Or.inl ⟨hxa, ⟨y, hy_b⟩⟩
      · exact Or.inr ⟨p, List.mem_filter.mpr ⟨hp_mem, by simpa using hvb⟩, hxp⟩
  refine ⟨?_, hacc_biff, hacc_lt, hacc_conn, hacc_closed, hacc_card⟩
  split_ifs with hkeep
  · have hacc_bne : acc'.boundary.Nonempty := hkeep_iff.mp hkeep
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hps
      · exact ⟨v, (hverts v).mpr (Or.inl rfl)⟩
      · exact hinv.verts_nonempty p (List.mem_filter.mp hps).1
    · intro p hp x hxp
      rcases List.mem_cons.mp hp with rfl | hps
      · have := hacc_lt x hxp; omega
      · exact Nat.lt_succ_of_lt (hinv.verts_lt p (List.mem_filter.mp hps).1 x hxp)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hps
      · exact hacc_conn
      · exact hinv.verts_conn p (List.mem_filter.mp hps).1
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hps
      · exact hacc_biff
      · exact hstay_biff p hps
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hps
      · exact hacc_bne
      · exact hinv.boundary_nonempty p (List.mem_filter.mp hps).1
    · intro p hp x hxp y hy hxy
      rcases List.mem_cons.mp hp with rfl | hps
      · exact hacc_closed x hxp y (by omega) hxy
      · exact hstay_closed p hps x hxp y hy hxy
    · exact List.pairwise_cons.mpr ⟨hstay_disj_acc, hinv.verts_disjoint.filter _⟩
    · intro x y hx hy hxy
      rcases hcomplete x y hx hy hxy with ⟨hxa, _⟩ | ⟨p, hp, hxp⟩
      · exact ⟨acc', List.mem_cons_self, hxa⟩
      · exact ⟨p, List.mem_cons_of_mem _ hp, hxp⟩
  · have hacc_bemp : ¬ acc'.boundary.Nonempty := fun h => hkeep (Or.inl h)
    refine ⟨fun p hp => hinv.verts_nonempty p (List.mem_filter.mp hp).1,
      fun p hp x hxp => Nat.lt_succ_of_lt (hinv.verts_lt p (List.mem_filter.mp hp).1 x hxp),
      fun p hp => hinv.verts_conn p (List.mem_filter.mp hp).1,
      hstay_biff,
      fun p hp => hinv.boundary_nonempty p (List.mem_filter.mp hp).1,
      hstay_closed,
      hinv.verts_disjoint.filter _,
      fun x y hx hy hxy => (hcomplete x y hx hy hxy).elim (fun ⟨_, hne⟩ => absurd hne hacc_bemp) id⟩

/-! ### 2. Inductive Preservation of `StateInv` & `StateMono` -/

/-- Helper: `t.isNonLeaf = true ↔ 2 ≤ t.leaves.length`. -/
theorem MergeTree.isNonLeaf_eq_decide {α : Type*} (t : MergeTree α) :
    t.isNonLeaf = decide (2 ≤ t.leaves.length) := by
  cases t with
  | leaf _ => rfl
  | node l r =>
    have hl : 1 ≤ l.leaves.length := by rw [l.leaves_length]; omega
    have hr : 1 ≤ r.leaves.length := by rw [r.leaves_length]; omega
    simp only [MergeTree.isNonLeaf, MergeTree.leaves, List.length_append]
    symm; rw [decide_eq_true_iff]; omega

/-- Clean projection of the merge phase of `rawMacroStep`. -/
noncomputable def rawMergeRes {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (pieces : List (RawPiece V K)) (st : RawEGLState I) :
    RawPiece V K × List (K × ℕ) × RawEGLState I :=
  let v := π s
  let adjPs := pieces.filter (fun p => v ∈ p.boundary)
  let closeH : Option K := match v with
    | Sum.inr hc => if policy.closeAtHub then some hc else none
    | Sum.inl _ => none
  if hne : adjPs ≠ [] then
    evalMergeTree s.val closeH (policy.buildTree v adjPs hne) st
  else (⟨∅, ∅, fun _ => none⟩, [], st)

/-- Clean projection of `unelimNbrs` at step `s`. -/
noncomputable def rawUnelimNbrs {V K : Type*} [Fintype V] [Fintype K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (s : Fin (Fintype.card (V ⊕ K))) : Finset (V ⊕ K) :=
  letI := Classical.decRel (hubGraph I).Adj
  Finset.univ.filter (fun u => s.val < (π.symm u).val ∧ (hubGraph I).Adj (π s) u)

/-- Unfolding equation for `rawMacroStep` at a variable step `π s = Sum.inl x`. -/
theorem rawMacroStep_eq_inl {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (pieces : List (RawPiece V K)) (st : RawEGLState I)
    (x : V) (hv : π s = Sum.inl x) :
    let mres := rawMergeRes I π policy s pieces st
    let vres := varNodeStep I π s x mres.1.sums mres.2.2
    let acc' : RawPiece V K :=
      ⟨insert (Sum.inl x) mres.1.verts, (mres.1.boundary ∪ rawUnelimNbrs I π s).erase (Sum.inl x), vres.1⟩
    let stayPs := pieces.filter (fun p => π s ∉ p.boundary)
    letI := Classical.dec (acc'.boundary.Nonempty ∨ ∃ h, (acc'.sums h).isSome)
    rawMacroStep I π policy s pieces st =
      ⟨mres.1, acc', mres.2.1, vres.2.1,
        (mres.2.1 ++ vres.2.1).map Sum.inr ++ [Sum.inl x],
        if acc'.boundary.Nonempty ∨ ∃ h, (acc'.sums h).isSome then acc' :: stayPs else stayPs,
        vres.2.2⟩ := by
  dsimp only [rawMacroStep, rawMergeRes, rawUnelimNbrs]
  generalize hm : (if hne : pieces.filter (fun p => π s ∈ p.boundary) ≠ [] then
      evalMergeTree s.val
        (match π s with
         | Sum.inr hc => if policy.closeAtHub then some hc else none
         | Sum.inl _ => none)
        (policy.buildTree (π s) (pieces.filter (fun p => π s ∈ p.boundary)) hne) st
    else (⟨∅, ∅, fun _ => none⟩, [], st)) = mres
  rcases mres with ⟨acc, emMerge, st1⟩
  simp only [hv]

/-- Unfolding equation for `rawMacroStep` at a hub step `π s = Sum.inr hc`. -/
theorem rawMacroStep_eq_inr {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (pieces : List (RawPiece V K)) (st : RawEGLState I)
    (hc : K) (hv : π s = Sum.inr hc) :
    let mres := rawMergeRes I π policy s pieces st
    let adjPs := pieces.filter (fun p => π s ∈ p.boundary)
    let stayPs := pieces.filter (fun p => π s ∉ p.boundary)
    let quad : (K → Option ℕ) × List (K × ℕ) × List (V ⊕ (K × ℕ)) × RawEGLState I :=
      match mres.1.sums hc with
      | none =>
          if 2 ≤ adjPs.length then
            let stR := mres.2.2.assignWhere hc (isRootTermAt I π s hc) (mres.2.2.rootOf hc)
            (mres.1.sums, [], mres.2.1.map Sum.inr, stR)
          else
            let (lf, stA) := mres.2.2.alloc hc s.val
            let (rt, stB) := stA.alloc hc s.val
            let stC := stB.setParent hc lf rt s.val
            let stD : RawEGLState I := { stC with
              rootOf := fun k => if k = hc then rt else stC.rootOf k
              parentOf := fun k t => if k = hc ∧ t = rt then rt else stC.parentOf k t }
            let stE := stD.assignWhere hc (fun i => i.val = 0) lf
            let stF := stE.assignWhere hc (fun i => i.val ≠ 0 ∧ isRootTermAt I π s hc i) rt
            (fun k => if k = hc then none else mres.1.sums k,
              [(hc, lf)], (mres.2.1 ++ [(hc, lf)]).map Sum.inr, stF)
      | some na =>
          let (rt, stA) := mres.2.2.alloc hc s.val
          let stB := stA.setParent hc na rt s.val
          let stC : RawEGLState I := { stB with
            rootOf := fun k => if k = hc then rt else stB.rootOf k
            parentOf := fun k t => if k = hc ∧ t = rt then rt else stB.parentOf k t }
          let stD := stC.assignWhere hc (isRootTermAt I π s hc) rt
          (fun k => if k = hc then none else mres.1.sums k,
            [(hc, na)], (mres.2.1 ++ [(hc, na)]).map Sum.inr, stD)
    let acc' : RawPiece V K :=
      ⟨insert (Sum.inr hc) mres.1.verts,
        (mres.1.boundary ∪ rawUnelimNbrs I π s).erase (Sum.inr hc), quad.1⟩
    letI := Classical.dec (acc'.boundary.Nonempty ∨ ∃ h, (acc'.sums h).isSome)
    rawMacroStep I π policy s pieces st =
      ⟨mres.1, acc', mres.2.1, quad.2.1, quad.2.2.1,
        if acc'.boundary.Nonempty ∨ ∃ h, (acc'.sums h).isSome then acc' :: stayPs else stayPs,
        quad.2.2.2⟩ := by
  dsimp only [rawMacroStep, rawMergeRes, rawUnelimNbrs]
  generalize hm : (if hne : pieces.filter (fun p => π s ∈ p.boundary) ≠ [] then
      evalMergeTree s.val
        (match π s with
         | Sum.inr hc => if policy.closeAtHub then some hc else none
         | Sum.inl _ => none)
        (policy.buildTree (π s) (pieces.filter (fun p => π s ∈ p.boundary)) hne) st
    else (⟨∅, ∅, fun _ => none⟩, [], st)) = mres
  rcases mres with ⟨acc, emMerge, st1⟩
  simp only [hv]
  cases acc.sums hc with
  | none =>
    split_ifs <;> rfl
  | some na => rfl

/-- Unified merge summary for `rawMergeRes` (handles both empty and nonempty `adjPs`). -/
theorem rawMacroStep_mergeSummary {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (hinv : StateInv I π policy s.val (Nat.le_of_lt s.isLt)) :
    let prev := runRawEGLState I π policy s.val
    let adjPs := prev.1.filter (fun p => π s ∈ p.boundary)
    let closeH : Option K := match π s with
      | Sum.inr hc => if policy.closeAtHub then some hc else none
      | Sum.inl _ => none
    let mres := rawMergeRes I π policy s prev.1 prev.2
    MergeSummary s.val closeH (decide (2 ≤ adjPs.length)) adjPs prev.2 mres.2.2 mres.1 mres.2.1 := by
  dsimp only [rawMergeRes]
  set prev := runRawEGLState I π policy s.val
  set adjPs := prev.1.filter (fun p => π s ∈ p.boundary)
  set closeH : Option K := match π s with
    | Sum.inr hc => if policy.closeAtHub then some hc else none
    | Sum.inl _ => none
  split_ifs with hne
  · set t := policy.buildTree (π s) adjPs hne
    have hperm : t.leaves.Perm adjPs := policy.leaves_perm (π s) adjPs hne
    have hlen : t.leaves.length = adjPs.length := hperm.length_eq
    have hnl : t.isNonLeaf = decide (2 ≤ adjPs.length) := by
      rw [t.isNonLeaf_eq_decide, hlen]
    have hdisj : t.leaves.Pairwise (fun p₁ p₂ =>
        ∀ h n₁ n₂, p₁.sums h = some n₁ → p₂.sums h = some n₂ → n₁ ≠ n₂) :=
      (hperm.pairwise_iff (fun {_ _} hrel h n₁ n₂ h1 h2 =>
        (hrel h n₂ n₁ h2 h1).symm)).mpr (hinv.sums_disjoint.filter _)
    have hbounds : ∀ p ∈ t.leaves, ∀ h n, p.sums h = some n →
        n < prev.2.nextId h ∧ prev.2.emittedAt h n = none := by
      intro p hp h n hn
      have hp' : p ∈ prev.1 := (List.mem_filter.mp (hperm.subset hp)).1
      exact ⟨(hinv.sums_prop p hp' h n hn).1, (hinv.sums_prop p hp' h n hn).2.1⟩
    have hclose : ∀ hc, closeH = some hc → ∀ p ∈ t.leaves, (p.sums hc).isSome := by
      intro hc hcl p hp
      have hp_adj : p ∈ adjPs := hperm.subset hp
      rcases List.mem_filter.mp hp_adj with ⟨hp_mem, hv_b⟩
      have hv_eq : π s = Sum.inr hc := by
        cases hv : π s with
        | inl x => simp [closeH, hv] at hcl
        | inr hc' =>
          simp only [closeH, hv] at hcl
          split_ifs at hcl
          exact congrArg Sum.inr (Option.some.inj hcl)
      rw [← hinv.carry_iff p hp_mem hc, ← hv_eq]
      simpa using hv_b
    have hsum := evalMergeTree_summary s.val closeH t prev.2 hdisj hbounds hinv.fresh hclose
    rw [hnl] at hsum
    refine ⟨fun x => by simp [hsum.verts_iff, hperm.mem_iff],
      fun u => by simp [hsum.boundary_iff, hperm.mem_iff],
      hsum.sums_closed,
      fun h hnc => by simp [hsum.sums_open h hnc, hperm.mem_iff],
      hsum.assign_eq, hsum.nextId_le, hsum.createdAt_old, hsum.createdAt_new,
      hsum.emitted_pres,
      fun h t' ht' hnone hout =>
        hsum.unemitted_outside h t' ht' hnone (fun p hp => hout p (hperm.subset hp)),
      fun h n hn => by
        rcases hsum.out_sum_prop h n hn with ⟨h1, h2, h3 | ⟨p, hp, hpn⟩⟩
        · exact ⟨h1, h2, Or.inl h3⟩
        · exact ⟨h1, h2, Or.inr ⟨p, hperm.subset hp, hpn⟩⟩,
      hsum.newly_emitted,
      fun h t' ht' => by
        rcases hsum.em_parent h t' ht' with ⟨h1, h2, h3, h4 | ⟨p, hp, hpt⟩⟩
        · exact ⟨h1, h2, h3, Or.inl h4⟩
        · exact ⟨h1, h2, h3, Or.inr ⟨p, hperm.subset hp, hpt⟩⟩,
      hsum.em_nodup, hsum.new_has_children, hsum.root_closed, hsum.root_unclosed,
      hsum.new_unemitted_is_out_or_root,
      fun p hp => hsum.old_leaf_consumed p (hperm.symm.subset hp),
      hsum.fresh_after⟩
  · have hnil : adjPs = [] := not_not.mp hne
    simp only [hnil, List.length_nil]
    refine ⟨(by intro x; simp), (by intro u; simp), (by intro _ _ h; simp at h),
      (by intro h _; simp), rfl, (fun _ => le_rfl), (fun _ _ _ => rfl),
      (fun _ _ h1 h2 => by omega), (fun _ _ _ _ => ⟨rfl, rfl⟩),
      (fun _ _ _ hnone _ => ⟨hnone, rfl⟩), (by intro _ _ h; cases h),
      (fun h t' ht' => by
        refine ⟨fun ⟨h1, h2⟩ => ?_, by simp⟩
        rw [h2 ht'] at h1; cases h1),
      (by simp), List.nodup_nil, (fun _ _ h1 h2 => by omega),
      (by intro _ _ h; simp at h), (fun _ _ => rfl), (fun _ _ h1 h2 _ => by omega),
      (by simp), hinv.fresh⟩

/-- Exact carry equivalence `(I1)` holds for `out.acc'` at step `s`. -/
theorem rawMacroStep_carry_acc' {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (hinv : StateInv I π policy s.val (Nat.le_of_lt s.isLt)) :
    let prev := runRawEGLState I π policy s.val
    let out := rawMacroStep I π policy s prev.1 prev.2
    ∀ h : K, Sum.inr h ∈ out.acc'.boundary ↔ (out.acc'.sums h).isSome := by
  intro prev out h
  have hms := rawMacroStep_mergeSummary I π policy s hinv
  set adjPs := prev.1.filter (fun p => π s ∈ p.boundary)
  set mres := rawMergeRes I π policy s prev.1 prev.2
  cases hv : π s with
  | inr hc =>
    have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
    have hno_unelim : Sum.inr h ∉ rawUnelimNbrs I π s := by
      intro hu
      dsimp only [rawUnelimNbrs] at hu
      let _ := Classical.decRel (hubGraph I).Adj
      rcases Finset.mem_filter.mp hu with ⟨_, _, hadj⟩
      rw [hv] at hadj
      exact hadj
    dsimp only [out]
    rw [hout]
    dsimp only
    rw [show rawMergeRes I π policy s prev.1 prev.2 = mres from rfl,
      show prev.1.filter (fun p => π s ∈ p.boundary) = adjPs from rfl]
    by_cases hhh : h = hc
    · subst hhh
      refine ⟨fun hmem => absurd hmem (Finset.notMem_erase _ _), fun hsome => ?_⟩
      exfalso
      cases hm : mres.1.sums h with
      | none =>
        rw [hm] at hsome
        by_cases h2 : 2 ≤ adjPs.length
        · simp [h2, hm] at hsome
        · simp [h2] at hsome
      | some na =>
        rw [hm] at hsome; simp at hsome
    · have hclose_ne : (match π s with
          | Sum.inr hc => if policy.closeAtHub then some hc else none
          | Sum.inl _ => none) ≠ some h := by
        rw [hv]; dsimp only
        split_ifs
        · exact fun heq => hhh (Option.some.inj heq).symm
        · simp
      have hopen : (mres.1.sums h).isSome ↔ ∃ p ∈ adjPs, (p.sums h).isSome :=
        hms.sums_open h (Or.inl hclose_ne)
      have hmem_l : Sum.inr h ∈ (mres.1.boundary ∪ rawUnelimNbrs I π s).erase (Sum.inr hc) ↔
          Sum.inr h ∈ mres.1.boundary := by
        simp [hhh, hno_unelim]
      rw [hmem_l, hms.boundary_iff]
      cases hm : mres.1.sums hc with
      | none =>
        by_cases h2 : 2 ≤ adjPs.length
        · simp only [h2, ↓reduceIte]
          rw [hopen]
          exact ⟨fun ⟨p, hp, hpb⟩ => ⟨p, hp, (hinv.carry_iff p (List.mem_filter.mp hp).1 h).mp hpb⟩,
            fun ⟨p, hp, hps⟩ => ⟨p, hp, (hinv.carry_iff p (List.mem_filter.mp hp).1 h).mpr hps⟩⟩
        · simp only [h2, ↓reduceIte, hhh]
          rw [hopen]
          exact ⟨fun ⟨p, hp, hpb⟩ => ⟨p, hp, (hinv.carry_iff p (List.mem_filter.mp hp).1 h).mp hpb⟩,
            fun ⟨p, hp, hps⟩ => ⟨p, hp, (hinv.carry_iff p (List.mem_filter.mp hp).1 h).mpr hps⟩⟩
      | some _ =>
        simp only [hhh, ↓reduceIte]
        rw [hopen]
        exact ⟨fun ⟨p, hp, hpb⟩ => ⟨p, hp, (hinv.carry_iff p (List.mem_filter.mp hp).1 h).mp hpb⟩,
          fun ⟨p, hp, hps⟩ => ⟨p, hp, (hinv.carry_iff p (List.mem_filter.mp hp).1 h).mpr hps⟩⟩
  | inl x =>
    have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
    dsimp only [out]
    rw [hout]
    dsimp only
    have hvspec := foldl_varNodeStep_spec I π s x mres.1.sums (Finset.univ : Finset K).toList
      (Finset.nodup_toList _) mres.1.sums [] mres.2.2
    have hvh := hvspec.2.2.2 h (Finset.mem_toList.mpr (Finset.mem_univ h))
    have hopen : (mres.1.sums h).isSome ↔ ∃ p ∈ adjPs, (p.sums h).isSome :=
      hms.sums_open h (Or.inl (by rw [hv]; simp))
    have hmem_l : Sum.inr h ∈ (mres.1.boundary ∪ rawUnelimNbrs I π s).erase (Sum.inl x) ↔
        Sum.inr h ∈ mres.1.boundary ∨ Sum.inr h ∈ rawUnelimNbrs I π s := by
      simp
    rw [hmem_l, hms.boundary_iff]
    dsimp only [varNodeStep]
    constructor
    · rintro (⟨p, hp, hpb⟩ | hun)
      · have hacc_some : (mres.1.sums h).isSome :=
          hopen.mpr ⟨p, hp, (hinv.carry_iff p (List.mem_filter.mp hp).1 h).mp hpb⟩
        by_cases hact : ∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i
        · rw [(hvh.1 hact).1]; rfl
        · rw [(hvh.2 hact).1]; exact hacc_some
      · simp only [rawUnelimNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hv] at hun
        rcases hun with ⟨hlt_hub, ⟨t, ht_mem, hxt⟩⟩
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht_mem
        have hx_pos : (π.symm (Sum.inl x)).val = s.val := by rw [← hv, π.symm_apply_apply]
        have hle_s : termStep I π h i ≤ s.val := by
          have := termStep_le_var I π h i hxt; omega
        by_cases heq : termStep I π h i = s.val
        · have hact : ∃ i' : Fin (I.terms h).length, isActiveTermAt I π s x h i' :=
            ⟨i, (isActiveTermAt_iff_termStep I π s x h i hv).mpr heq⟩
          rw [(hvh.1 hact).1]; rfl
        · have hlt_s : termStep I π h i < s.val := by omega
          let t0 : Fin (Fintype.card (V ⊕ K)) := ⟨termStep I π h i, termStep_lt I π h i⟩
          let v0 := π t0
          have hv0_pos : (π.symm v0).val = termStep I π h i := by simp [v0, t0]
          have hv0_ne : v0 ≠ Sum.inl x := fun hEq => by
            have := congrArg (fun z => (π.symm z).val) hEq; omega
          have hadj_x : (hubGraph I).Adj v0 (Sum.inl x) :=
            (termStep_eq_or_adj I hI π h i hxt).resolve_left hv0_ne
          obtain ⟨p, hp_mem, hv0_p⟩ := hinv.hub.complete_unelim v0 (Sum.inl x)
            (by omega) (le_of_eq hx_pos.symm) hadj_x
          have hp_adj : p ∈ adjPs := List.mem_filter.mpr ⟨hp_mem, by
            have : Sum.inl x ∈ p.boundary :=
              (hinv.hub.boundary_iff p hp_mem (Sum.inl x)).mpr ⟨le_of_eq hx_pos.symm, v0, hv0_p, hadj_x⟩
            simpa [hv] using this⟩
          have hadj_h : (hubGraph I).Adj v0 (Sum.inr h) := by
            cases hv0_eq : v0 with
            | inr hc' =>
              exfalso
              have hc'_eq : (π.symm (Sum.inr hc')).val = termStep I π h i := by
                rw [← hv0_eq]; exact hv0_pos
              dsimp only [termStep] at hlt_s hc'_eq
              have hne_s : ((I.terms h).get i).supp.Nonempty := ⟨x, hxt⟩
              simp only [hne_s, ↓reduceDIte] at hlt_s hc'_eq
              have hinf : ((I.terms h).get i).supp.inf' hne_s (fun u => (π.symm (Sum.inl u)).val) =
                  (π.symm (Sum.inr hc')).val := by omega
              obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' hne_s (fun u => (π.symm (Sum.inl u)).val)
              exact Sum.inl_ne_inr (π.symm.injective (Fin.ext (hu₀.symm.trans hinf)))
            | inl u0 =>
              have hact0 := (isActiveTermAt_iff_termStep I π t0 u0 h i hv0_eq).mpr rfl
              exact ⟨(I.terms h).get i, List.get_mem _ _, hact0.1⟩
          have hrh : Sum.inr h ∈ p.boundary :=
            (hinv.hub.boundary_iff p hp_mem (Sum.inr h)).mpr ⟨by omega, v0, hv0_p, hadj_h⟩
          have hacc_some : (mres.1.sums h).isSome :=
            hopen.mpr ⟨p, hp_adj, (hinv.carry_iff p hp_mem h).mp hrh⟩
          by_cases hact : ∃ i' : Fin (I.terms h).length, isActiveTermAt I π s x h i'
          · rw [(hvh.1 hact).1]; rfl
          · rw [(hvh.2 hact).1]; exact hacc_some
    · intro hsome
      by_cases hact : ∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i
      · right
        rcases hact with ⟨i, hxi, hlt_hub, _⟩
        simp only [rawUnelimNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hv]
        exact ⟨hlt_hub, ⟨(I.terms h).get i, List.get_mem _ _, hxi⟩⟩
      · left
        rw [(hvh.2 hact).1] at hsome
        rcases hopen.mp hsome with ⟨p, hp, hps⟩
        exact ⟨p, hp, (hinv.carry_iff p (List.mem_filter.mp hp).1 h).mpr hps⟩

/-- Any vertex `a ∈ p.verts` of an adjacent piece `p ∈ adjPs` reaches `π s` within `{u | π⁻¹ u ≤ s}`. -/
theorem reachableUpTo_of_adj_piece {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {π : EliminationOrdering (V ⊕ K)}
    {s : Fin (Fintype.card (V ⊕ K))} {pieces : List (RawPiece V K)}
    (hinv : HubCompInv I π s.val pieces)
    {p : RawPiece V K} (hp : p ∈ pieces) (hvb : π s ∈ p.boundary)
    {a : V ⊕ K} (ha : a ∈ p.verts) :
    ReachableUpTo I π s.val a (π s) := by
  rcases ((hinv.boundary_iff p hp (π s)).mp hvb).2 with ⟨y, hy, hys⟩
  obtain ⟨w⟩ := (hinv.verts_conn p hp) ⟨a, ha⟩ ⟨y, hy⟩
  let w' : (hubGraph I).Walk a y := w.map (Embedding.induce _).toHom
  refine ⟨w'.append (Walk.cons hys Walk.nil), ?_⟩
  intro z hz
  rw [Walk.support_append] at hz
  rcases List.mem_append.mp hz with h1 | h2
  · have hmap : w'.support = w.support.map Subtype.val := Walk.support_map _ w
    rw [hmap] at h1
    rcases List.mem_map.mp h1 with ⟨⟨b, hb⟩, _, rfl⟩
    exact le_of_lt (hinv.verts_lt p hp b hb)
  · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
    subst h2; simp

/-- Helper: every key `h` has its carried node's creation step inside `mres.1.verts` or `= s.val`,
and reaches `π s` within `≤ s.val`. -/
theorem reachableUpTo_of_merge_sum {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {s : Fin (Fintype.card (V ⊕ K))}
    (hinv : StateInv I π policy s.val (Nat.le_of_lt s.isLt))
    {h : K} {t : ℕ}
    (ht : (runRawEGLState I π policy s.val).2.nextId h ≤ t ∨
      ∃ p ∈ (runRawEGLState I π policy s.val).1.filter (fun p => π s ∈ p.boundary), p.sums h = some t)
    (ht_lt : t < (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
      (runRawEGLState I π policy s.val).2).2.2.nextId h) :
    ∃ (hc : (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
        (runRawEGLState I π policy s.val).2).2.2.createdAt h t < Fintype.card (V ⊕ K)),
      ReachableUpTo I π s.val
        (π ⟨(rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
          (runRawEGLState I π policy s.val).2).2.2.createdAt h t, hc⟩) (π s) ∧
      (π ⟨(rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
        (runRawEGLState I π policy s.val).2).2.2.createdAt h t, hc⟩ = π s ∨
       π ⟨(rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
        (runRawEGLState I π policy s.val).2).2.2.createdAt h t, hc⟩ ∈
        (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
          (runRawEGLState I π policy s.val).2).1.verts) := by
  have hms := rawMacroStep_mergeSummary I π policy s hinv
  rcases ht with hge | ⟨p, hp, hpt⟩
  · have hcr := hms.createdAt_new h t hge ht_lt
    have hc' : (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
        (runRawEGLState I π policy s.val).2).2.2.createdAt h t < Fintype.card (V ⊕ K) := by
      rw [hcr]; exact s.isLt
    have hfin : (⟨_, hc'⟩ : Fin (Fintype.card (V ⊕ K))) = s := Fin.ext hcr
    refine ⟨hc', ?_, Or.inl (congrArg π hfin)⟩
    rw [hfin]
    exact ReachableUpTo.refl (by simp)
  · rcases List.mem_filter.mp hp with ⟨hp_mem, hvb⟩
    have hvb' : π s ∈ p.boundary := by simpa using hvb
    rcases hinv.sums_prop p hp_mem h t hpt with ⟨ht_old, _, hc_old, hmem_v⟩
    have hcr := hms.createdAt_old h t ht_old
    have hc' : (rawMergeRes I π policy s (runRawEGLState I π policy s.val).1
        (runRawEGLState I π policy s.val).2).2.2.createdAt h t < Fintype.card (V ⊕ K) := by
      rw [hcr]; exact hc_old
    have hfin : (⟨_, hc'⟩ : Fin (Fintype.card (V ⊕ K))) =
        ⟨(runRawEGLState I π policy s.val).2.createdAt h t, hc_old⟩ := Fin.ext hcr
    refine ⟨hc', ?_, Or.inr ?_⟩
    · rw [hfin]
      exact reachableUpTo_of_adj_piece hinv.hub hp_mem hvb' hmem_v
    · rw [hfin]
      exact (hms.verts_iff _).mpr ⟨p, hp, hmem_v⟩

/-- Unified post-merge summary for one macro-step `s`, used to close `StateInv (s + 1)` and
`StateMono s` without duplicating logic across variable vs. hub branches. -/
structure PostStepProp {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K))) : Prop where
  mono : StateMono I π s.val (runRawEGLState I π policy s.val).2
    (rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2).st'
  acc'_sums : ∀ h n,
    (rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2).acc'.sums h = some n →
    let out := rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2
    n < out.st'.nextId h ∧ out.st'.emittedAt h n = none ∧
    ((runRawEGLState I π policy s.val).2.nextId h ≤ n ∨
      ∃ p ∈ (runRawEGLState I π policy s.val).1.filter (fun p => π s ∈ p.boundary), p.sums h = some n) ∧
    ∃ hc : out.st'.createdAt h n < Fintype.card (V ⊕ K),
      π ⟨out.st'.createdAt h n, hc⟩ ∈ out.acc'.verts
  stay_pres : ∀ p ∈ (runRawEGLState I π policy s.val).1.filter (fun p => π s ∉ p.boundary),
    ∀ h n, p.sums h = some n →
    let out := rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2
    n < out.st'.nextId h ∧ out.st'.emittedAt h n = none ∧
    out.st'.parentOf h n = (runRawEGLState I π policy s.val).2.parentOf h n
  fresh : ∀ h t,
    (rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2).st'.nextId h ≤ t →
    (rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2).st'.emittedAt h t = none
  created_new : ∀ h t, (runRawEGLState I π policy s.val).2.nextId h ≤ t →
    t < (rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2).st'.nextId h →
    (rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2).st'.createdAt h t = s.val
  unemitted_iff : ∀ h t,
    t < (rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2).st'.nextId h →
    let out := rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2
    (out.st'.emittedAt h t = none ↔
      ((π.symm (Sum.inr h)).val < s.val + 1 ∧ t = out.st'.rootOf h) ∨
      out.acc'.sums h = some t ∨
      ∃ p ∈ (runRawEGLState I π policy s.val).1.filter (fun p => π s ∉ p.boundary), p.sums h = some t)
  newly_emitted_prop : ∀ h t,
    let out := rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2
    t < out.st'.nextId h →
    (out.st'.emittedAt h t = some s.val ∧
      (t < (runRawEGLState I π policy s.val).2.nextId h → (runRawEGLState I π policy s.val).2.emittedAt h t = none)) →
    t < out.st'.parentOf h t ∧ out.st'.parentOf h t < out.st'.nextId h ∧
    out.st'.createdAt h (out.st'.parentOf h t) = s.val ∧
    ∃ hc : out.st'.createdAt h t < Fintype.card (V ⊕ K),
      ReachableUpTo I π s.val (π ⟨out.st'.createdAt h t, hc⟩) (π s)
  new_leaf_term : ∀ h t,
    let out := rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2
    (runRawEGLState I π policy s.val).2.nextId h ≤ t → t < out.st'.nextId h →
    (∀ c, c < out.st'.nextId h → (out.st'.emittedAt h c).isSome → out.st'.parentOf h c ≠ t) →
    ∃ i : Fin (I.terms h).length, out.st'.assignOf h i = t ∧ termStep I π h i = s.val
  hub_created : ∀ hc, π s = Sum.inr hc →
    let out := rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2
    2 ≤ out.st'.nextId hc ∧ out.st'.rootOf hc < out.st'.nextId hc ∧
    out.st'.parentOf hc (out.st'.rootOf hc) = out.st'.rootOf hc ∧
    out.st'.createdAt hc (out.st'.rootOf hc) = s.val
  term_assigned : ∀ h i, termStep I π h i = s.val →
    let out := rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2
    out.st'.assignOf h i < out.st'.nextId h ∧ out.st'.createdAt h (out.st'.assignOf h i) = s.val
  emit_nodup :
    (rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2).emitStep.Nodup
  emit_mem : ∀ z,
    let out := rawMacroStep I π policy s (runRawEGLState I π policy s.val).1 (runRawEGLState I π policy s.val).2
    z ∈ out.emitStep ↔
      match z with
      | Sum.inl v => π s = Sum.inl v
      | Sum.inr (h, t) =>
          t < out.st'.nextId h ∧ out.st'.emittedAt h t = some s.val ∧
          (t < (runRawEGLState I π policy s.val).2.nextId h → (runRawEGLState I π policy s.val).2.emittedAt h t = none)

/-- Helper: pieces in `stayPs` carry node IDs disjoint from all pieces in `adjPs`. -/
theorem stayPs_sums_outside_adjPs {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {π : EliminationOrdering (V ⊕ K)}
    {policy : MergePolicy V K} {s : Fin (Fintype.card (V ⊕ K))}
    (hinv : StateInv I π policy s.val (Nat.le_of_lt s.isLt))
    {p : RawPiece V K} (hp : p ∈ (runRawEGLState I π policy s.val).1.filter (fun p => π s ∉ p.boundary))
    {h : K} {n : ℕ} (hn : p.sums h = some n)
    {q : RawPiece V K} (hq : q ∈ (runRawEGLState I π policy s.val).1.filter (fun p => π s ∈ p.boundary)) :
    q.sums h ≠ some n := by
  intro hqn
  have hp_mem : p ∈ (runRawEGLState I π policy s.val).1 := (List.mem_filter.mp hp).1
  have hq_mem : q ∈ (runRawEGLState I π policy s.val).1 := (List.mem_filter.mp hq).1
  have hp_not : π s ∉ p.boundary := by simpa using (List.mem_filter.mp hp).2
  have hq_in : π s ∈ q.boundary := by simpa using (List.mem_filter.mp hq).2
  have hne_pq : p ≠ q := fun hEq => hp_not (hEq ▸ hq_in)
  have hpw := List.pairwise_iff_getElem.mp hinv.sums_disjoint
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp_mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq_mem
  by_cases hij : i < j
  · exact hpw i j hi hj hij h n n hn hqn rfl
  · have hji : j < i := by
      have : i ≠ j := fun hEq => hne_pq (by congr 1)
      omega
    exact hpw j i hj hi hji h n n hqn hn rfl

/-- Clean wrapper of `foldl_varNodeStep_spec` stated directly on `varNodeStep`. -/
theorem varNodeStep_spec {V K : Type*} [Fintype K] [DecidableEq K] {n : ℕ}
    (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K)) (s : Fin n) (x : V)
    (accSums : K → Option ℕ) (st : RawEGLState I) :
    let res := varNodeStep I π s x accSums st
    res.2.1 = (Finset.univ : Finset K).toList.flatMap (fun h =>
      letI := Classical.dec (∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i)
      if ∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i then
        match accSums h with | some na => [(h, na)] | none => []
      else []) ∧
    res.2.2.rootOf = st.rootOf ∧
    (∀ h : K,
      ((∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i) →
        let nid := st.nextId h
        res.1 h = some nid ∧
        res.2.2.nextId h = nid + 1 ∧
        res.2.2.createdAt h nid = s.val ∧
        (∀ t ≠ nid, res.2.2.createdAt h t = st.createdAt h t) ∧
        (∀ i : Fin (I.terms h).length,
          (isActiveTermAt I π s x h i → res.2.2.assignOf h i = nid) ∧
          (¬ isActiveTermAt I π s x h i → res.2.2.assignOf h i = st.assignOf h i)) ∧
        match accSums h with
        | some na =>
            res.2.2.parentOf h na = nid ∧
            (∀ t ≠ na, res.2.2.parentOf h t = st.parentOf h t) ∧
            res.2.2.emittedAt h na = some s.val ∧
            (∀ t ≠ na, res.2.2.emittedAt h t = st.emittedAt h t)
        | none =>
            res.2.2.parentOf h = st.parentOf h ∧
            res.2.2.emittedAt h = st.emittedAt h) ∧
      (¬ (∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i) →
        res.1 h = accSums h ∧
        res.2.2.nextId h = st.nextId h ∧
        res.2.2.parentOf h = st.parentOf h ∧
        res.2.2.assignOf h = st.assignOf h ∧
        res.2.2.createdAt h = st.createdAt h ∧
        res.2.2.emittedAt h = st.emittedAt h)) := by
  have hsp := foldl_varNodeStep_spec I π s x accSums (Finset.univ : Finset K).toList
    (Finset.nodup_toList _) accSums [] st
  exact ⟨by convert (show (varNodeStep I π s x accSums st).2.1 = _ from by
        simpa [varNodeStep] using hsp.1),
    hsp.2.1, fun h => hsp.2.2.2 h (Finset.mem_toList.mpr (Finset.mem_univ h))⟩

/-- `PostStepProp` for a variable elimination step `π s = Sum.inl x`. -/
theorem rawMacroStep_post_inl {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (hinv : StateInv I π policy s.val (Nat.le_of_lt s.isLt))
    (x : V) (hv : π s = Sum.inl x) :
    PostStepProp I π policy s := by
  let prev := runRawEGLState I π policy s.val
  let adjPs := prev.1.filter (fun p => π s ∈ p.boundary)
  let stayPs := prev.1.filter (fun p => π s ∉ p.boundary)
  let mres := rawMergeRes I π policy s prev.1 prev.2
  have hms : MergeSummary s.val
      (match π s with | Sum.inr hc => if policy.closeAtHub then some hc else none | Sum.inl _ => none)
      (decide (2 ≤ adjPs.length)) adjPs prev.2 mres.2.2 mres.1 mres.2.1 :=
    rawMacroStep_mergeSummary I π policy s hinv
  have hcl_none : (match π s with
      | Sum.inr hc => if policy.closeAtHub then some hc else none
      | Sum.inl _ => none) = none := by rw [hv]
  have hout := rawMacroStep_eq_inl I π policy s prev.1 prev.2 x hv
  let vres := varNodeStep I π s x mres.1.sums mres.2.2
  have hvspec := varNodeStep_spec I π s x mres.1.sums mres.2.2
  have hv_em : vres.2.1 = (Finset.univ : Finset K).toList.flatMap (fun h =>
      letI := Classical.dec (∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i)
      if ∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i then
        match mres.1.sums h with | some na => [(h, na)] | none => []
      else []) := hvspec.1
  have hv_root : vres.2.2.rootOf = mres.2.2.rootOf := hvspec.2.1
  have hv_key := hvspec.2.2
  have hv_next_le : ∀ h, mres.2.2.nextId h ≤ vres.2.2.nextId h := by
    intro h
    by_cases hact : ∃ i, isActiveTermAt I π s x h i
    · rw [((hv_key h).1 hact).2.1]; exact Nat.le_succ _
    · rw [((hv_key h).2 hact).2.1]
  have hv_cr_old : ∀ h t, t < mres.2.2.nextId h → vres.2.2.createdAt h t = mres.2.2.createdAt h t := by
    intro h t ht
    by_cases hact : ∃ i, isActiveTermAt I π s x h i
    · exact ((hv_key h).1 hact).2.2.2.1 t (Nat.ne_of_lt ht)
    · exact congrFun ((hv_key h).2 hact).2.2.2.2.1 t
  have hv_cr_new : ∀ h t, mres.2.2.nextId h ≤ t → t < vres.2.2.nextId h → vres.2.2.createdAt h t = s.val := by
    intro h t hge hlt
    by_cases hact : ∃ i, isActiveTermAt I π s x h i
    · rw [((hv_key h).1 hact).2.1] at hlt
      have heq : t = mres.2.2.nextId h := by omega
      subst heq; exact ((hv_key h).1 hact).2.2.1
    · rw [((hv_key h).2 hact).2.1] at hlt; omega
  have hv_em_pres : ∀ h t, t < mres.2.2.nextId h → (mres.2.2.emittedAt h t).isSome →
      vres.2.2.parentOf h t = mres.2.2.parentOf h t ∧ vres.2.2.emittedAt h t = mres.2.2.emittedAt h t := by
    intro h t ht hsome
    by_cases hact : ∃ i, isActiveTermAt I π s x h i
    · have hpart := ((hv_key h).1 hact).2.2.2.2.2
      cases ha : mres.1.sums h with
      | none =>
        rw [ha] at hpart; exact ⟨congrFun hpart.1 t, congrFun hpart.2 t⟩
      | some na =>
        rw [ha] at hpart
        have hne : t ≠ na := fun heq => by
          subst heq
          have hno := (hms.out_sum_prop h t ha).2.1
          rw [hno] at hsome; cases hsome
        exact ⟨hpart.2.1 t hne, hpart.2.2.2 t hne⟩
    · exact ⟨congrFun ((hv_key h).2 hact).2.2.1 t, congrFun ((hv_key h).2 hact).2.2.2.2.2 t⟩
  have hv_unem_other : ∀ h t, t < mres.2.2.nextId h → mres.2.2.emittedAt h t = none →
      mres.1.sums h ≠ some t →
      vres.2.2.emittedAt h t = none ∧ vres.2.2.parentOf h t = mres.2.2.parentOf h t := by
    intro h t _ hnone hne_sum
    by_cases hact : ∃ i, isActiveTermAt I π s x h i
    · have hpart := ((hv_key h).1 hact).2.2.2.2.2
      cases ha : mres.1.sums h with
      | none =>
        rw [ha] at hpart; exact ⟨(congrFun hpart.2 t).trans hnone, congrFun hpart.1 t⟩
      | some na =>
        rw [ha] at hpart
        have hne : t ≠ na := fun heq => hne_sum (heq ▸ ha)
        exact ⟨(hpart.2.2.2 t hne).trans hnone, hpart.2.1 t hne⟩
    · exact ⟨(congrFun ((hv_key h).2 hact).2.2.2.2.2 t).trans hnone,
        congrFun ((hv_key h).2 hact).2.2.1 t⟩
  have hv_fresh : ∀ h t, vres.2.2.nextId h ≤ t → vres.2.2.emittedAt h t = none := by
    intro h t ht
    by_cases hact : ∃ i, isActiveTermAt I π s x h i
    · rw [((hv_key h).1 hact).2.1] at ht
      have hpart := ((hv_key h).1 hact).2.2.2.2.2
      cases ha : mres.1.sums h with
      | none =>
        rw [ha] at hpart
        exact (congrFun hpart.2 t).trans (hms.fresh_after h t (by omega))
      | some na =>
        rw [ha] at hpart
        have hne : t ≠ na := Nat.ne_of_gt (lt_of_lt_of_le (hms.out_sum_prop h na ha).1 (by omega))
        exact (hpart.2.2.2 t hne).trans (hms.fresh_after h t (by omega))
    · rw [((hv_key h).2 hact).2.1] at ht
      exact (congrFun ((hv_key h).2 hact).2.2.2.2.2 t).trans (hms.fresh_after h t ht)
  have hv_em_iff : ∀ h t, (h, t) ∈ vres.2.1 ↔
      (∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i) ∧ mres.1.sums h = some t := by
    intro h t
    rw [hv_em, List.mem_flatMap]
    constructor
    · rintro ⟨k, _, hk⟩
      by_cases hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i
      · simp only [hact, ↓reduceIte] at hk
        cases ha : mres.1.sums k with
        | none => rw [ha] at hk; simp at hk
        | some na =>
          rw [ha] at hk; simp only [List.mem_singleton, Prod.mk.injEq] at hk
          rcases hk with ⟨rfl, rfl⟩
          exact ⟨hact, ha⟩
      · simp only [hact, ↓reduceIte] at hk; simp at hk
    · rintro ⟨hact, ha⟩
      refine ⟨h, Finset.mem_toList.mpr (Finset.mem_univ h), ?_⟩
      simp [hact, ha]
  have hv_em_nodup : vres.2.1.Nodup := by
    rw [hv_em, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro k _
      by_cases hact : ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i
      · simp only [hact, ↓reduceIte]; cases mres.1.sums k <;> simp
      · simp only [hact, ↓reduceIte]; exact List.nodup_nil
    · exact (Finset.nodup_toList _).imp (fun {a b} hab z hz1 hz2 => by
        by_cases ha1 : ∃ i : Fin (I.terms a).length, isActiveTermAt I π s x a i
        · simp only [ha1, ↓reduceIte] at hz1
          cases ha : mres.1.sums a with
          | none => rw [ha] at hz1; simp at hz1
          | some na =>
            rw [ha] at hz1; simp only [List.mem_singleton] at hz1; subst hz1
            by_cases hb1 : ∃ i : Fin (I.terms b).length, isActiveTermAt I π s x b i
            · simp only [hb1, ↓reduceIte] at hz2
              cases hb : mres.1.sums b with
              | none => rw [hb] at hz2; simp at hz2
              | some nb =>
                rw [hb] at hz2; simp only [List.mem_singleton, Prod.mk.injEq] at hz2
                exact hab hz2.1
            · simp only [hb1, ↓reduceIte] at hz2; simp at hz2
        · simp only [ha1, ↓reduceIte] at hz1; simp at hz1)
  have hroot_eq : ∀ h, vres.2.2.rootOf h = prev.2.rootOf h := by
    intro h
    rw [congrFun hv_root h, hms.root_unclosed h (Or.inl (by rw [hcl_none]; simp))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- mono
    change StateMono I π s.val prev.2 (rawMacroStep I π policy s prev.1 prev.2).st'
    rw [hout]; dsimp only
    refine ⟨fun h => (hms.nextId_le h).trans (hv_next_le h),
      fun h t ht => (hv_cr_old h t (lt_of_lt_of_le ht (hms.nextId_le h))).trans (hms.createdAt_old h t ht),
      fun h t ht hem => ?_, fun h hh => ?_, fun h i hi => ?_⟩
    · have p1 := hms.emitted_pres h t ht hem
      have p2 := hv_em_pres h t (lt_of_lt_of_le ht (hms.nextId_le h)) (p1.2 ▸ hem)
      exact ⟨p2.1.trans p1.1, p2.2.trans p1.2⟩
    · have hrd := hinv.hub_done h hh
      have hnone0 : prev.2.emittedAt h (prev.2.rootOf h) = none :=
        (hinv.unemitted_iff h (prev.2.rootOf h) hrd.2.1).mpr (Or.inl ⟨hh, rfl⟩)
      have hout_r : ∀ p ∈ adjPs, p.sums h ≠ some (prev.2.rootOf h) := by
        intro p hp hpr
        have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp).1
        have hrh : Sum.inr h ∈ p.boundary := (hinv.carry_iff p hp_mem h).mpr (by simp [hpr])
        have := ((hinv.hub.boundary_iff p hp_mem (Sum.inr h)).mp hrh).1
        omega
      have p1 := hms.unemitted_outside h (prev.2.rootOf h) hrd.2.1 hnone0 hout_r
      have hne_acc : mres.1.sums h ≠ some (prev.2.rootOf h) := by
        intro hmr
        have hsome : (mres.1.sums h).isSome := by simp [hmr]
        rcases (hms.sums_open h (Or.inl (by rw [hcl_none]; simp))).mp hsome with ⟨p, hp, hps⟩
        have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp).1
        have hrh : Sum.inr h ∈ p.boundary := (hinv.carry_iff p hp_mem h).mpr hps
        have := ((hinv.hub.boundary_iff p hp_mem (Sum.inr h)).mp hrh).1
        omega
      have p2 := hv_unem_other h (prev.2.rootOf h) (lt_of_lt_of_le hrd.2.1 (hms.nextId_le h)) p1.1 hne_acc
      exact ⟨hroot_eq h, p2.2.trans p1.2, p2.1.trans hnone0.symm⟩
    · by_cases hact : ∃ j, isActiveTermAt I π s x h j
      · have hnot_i : ¬ isActiveTermAt I π s x h i := fun hia => by
          have := (isActiveTermAt_iff_termStep I π s x h i hv).mp hia; omega
        exact (((hv_key h).1 hact).2.2.2.2.1 i).2 hnot_i |>.trans (congrFun (congrFun hms.assign_eq h) i)
      · exact (congrFun ((hv_key h).2 hact).2.2.2.1 i).trans (congrFun (congrFun hms.assign_eq h) i)
  · -- acc'_sums
    intro h n hn
    change n < _ ∧ _
    rw [hout] at hn ⊢; dsimp only at hn ⊢
    by_cases hact : ∃ i, isActiveTermAt I π s x h i
    · have h1 := (hv_key h).1 hact
      rw [h1.1] at hn; cases hn
      have hge0 : prev.2.nextId h ≤ mres.2.2.nextId h := hms.nextId_le h
      have hlt_v : mres.2.2.nextId h < vres.2.2.nextId h := by rw [h1.2.1]; exact Nat.lt_succ_self _
      have hcr_v : vres.2.2.createdAt h (mres.2.2.nextId h) = s.val := h1.2.2.1
      have hnone_v : vres.2.2.emittedAt h (mres.2.2.nextId h) = none := by
        have hpart := h1.2.2.2.2.2
        cases ha : mres.1.sums h with
        | none =>
          rw [ha] at hpart
          exact (congrFun hpart.2 _).trans (hms.fresh_after h _ le_rfl)
        | some na =>
          rw [ha] at hpart
          have hne : mres.2.2.nextId h ≠ na := Nat.ne_of_gt (hms.out_sum_prop h na ha).1
          exact (hpart.2.2.2 _ hne).trans (hms.fresh_after h _ le_rfl)
      have hc' : vres.2.2.createdAt h (mres.2.2.nextId h) < Fintype.card (V ⊕ K) := by
        rw [hcr_v]; exact s.isLt
      refine ⟨hlt_v, hnone_v, Or.inl hge0, hc', ?_⟩
      have hfin : (⟨vres.2.2.createdAt h (mres.2.2.nextId h), hc'⟩ :
          Fin (Fintype.card (V ⊕ K))) = s := Fin.ext hcr_v
      rw [hfin, hv]; exact Finset.mem_insert_self _ _
    · have h2 := (hv_key h).2 hact
      rw [h2.1] at hn
      have hp := hms.out_sum_prop h n hn
      have hlt_v : n < vres.2.2.nextId h := by rw [h2.2.1]; exact hp.1
      have hnone_v : vres.2.2.emittedAt h n = none := (congrFun h2.2.2.2.2.2 n).trans hp.2.1
      have hcr_eq : vres.2.2.createdAt h n = mres.2.2.createdAt h n := congrFun h2.2.2.2.2.1 n
      obtain ⟨hc, _, hmem⟩ := reachableUpTo_of_merge_sum hinv hp.2.2 hp.1
      have hc' : vres.2.2.createdAt h n < Fintype.card (V ⊕ K) := by rw [hcr_eq]; exact hc
      refine ⟨hlt_v, hnone_v, hp.2.2, hc', ?_⟩
      have hfin : (⟨vres.2.2.createdAt h n, hc'⟩ :
          Fin (Fintype.card (V ⊕ K))) = ⟨mres.2.2.createdAt h n, hc⟩ := Fin.ext hcr_eq
      rw [hfin]
      rcases hmem with heq | hmv
      · rw [heq, hv]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hmv
  · -- stay_pres
    intro p hp h n hn
    change n < _ ∧ _
    rw [hout]; dsimp only
    have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp).1
    have hsp := hinv.sums_prop p hp_mem h n hn
    have hout_adj : ∀ q ∈ adjPs, q.sums h ≠ some n := fun q hq =>
      stayPs_sums_outside_adjPs hinv hp hn hq
    have p1 := hms.unemitted_outside h n hsp.1 hsp.2.1 hout_adj
    have hne_acc : mres.1.sums h ≠ some n := by
      intro hmr
      rcases (hms.out_sum_prop h n hmr).2.2 with hge | ⟨q, hq, hqn⟩
      · exact absurd hsp.1 (not_lt_of_ge hge)
      · exact hout_adj q hq hqn
    have p2 := hv_unem_other h n (lt_of_lt_of_le hsp.1 (hms.nextId_le h)) p1.1 hne_acc
    exact ⟨lt_of_lt_of_le hsp.1 ((hms.nextId_le h).trans (hv_next_le h)), p2.1, p2.2.trans p1.2⟩
  · -- fresh
    intro h t ht
    change (rawMacroStep I π policy s prev.1 prev.2).st'.emittedAt h t = none
    rw [hout] at ht ⊢; exact hv_fresh h t ht
  · -- created_new
    intro h t hge hlt
    change (rawMacroStep I π policy s prev.1 prev.2).st'.createdAt h t = s.val
    rw [hout] at hlt ⊢; dsimp only at hlt ⊢
    by_cases hm : t < mres.2.2.nextId h
    · exact (hv_cr_old h t hm).trans (hms.createdAt_new h t hge hm)
    · exact hv_cr_new h t (by omega) hlt
  · -- unemitted_iff
    intro h t ht
    change ((rawMacroStep I π policy s prev.1 prev.2).st'.emittedAt h t = none ↔ _)
    rw [hout] at ht ⊢; dsimp only at ht ⊢
    have hhub_ne : (π.symm (Sum.inr h)).val ≠ s.val := by
      intro heq
      have : π s = Sum.inr h := by rw [← π.apply_symm_apply (Sum.inr h)]; congr 1; exact Fin.ext heq.symm
      rw [hv] at this; exact Sum.inl_ne_inr this
    have hhub_lt_iff : (π.symm (Sum.inr h)).val < s.val + 1 ↔ (π.symm (Sum.inr h)).val < s.val := by omega
    rw [hhub_lt_iff, hroot_eq h]
    constructor
    · intro hnone_v
      by_cases hge_m : mres.2.2.nextId h ≤ t
      · by_cases hact : ∃ i, isActiveTermAt I π s x h i
        · have h1 := (hv_key h).1 hact
          rw [h1.2.1] at ht
          have ht_eq : t = mres.2.2.nextId h := by omega
          subst ht_eq
          exact Or.inr (Or.inl h1.1)
        · rw [((hv_key h).2 hact).2.1] at ht; omega
      · have ht_m : t < mres.2.2.nextId h := by omega
        have hnone_m : mres.2.2.emittedAt h t = none := by
          cases hm : mres.2.2.emittedAt h t with
          | none => rfl
          | some e =>
            have p2 := hv_em_pres h t ht_m (by simp [hm])
            rw [hnone_v, hm] at p2; cases p2.2
        by_cases hge_0 : prev.2.nextId h ≤ t
        · rcases hms.new_unemitted_is_out_or_root h t hge_0 ht_m hnone_m with hacc_t | ⟨hcl, _, _⟩
          · by_cases hact : ∃ i, isActiveTermAt I π s x h i
            · have hpart := ((hv_key h).1 hact).2.2.2.2.2
              rw [hacc_t] at hpart
              rw [hpart.2.2.1] at hnone_v; cases hnone_v
            · exact Or.inr (Or.inl (((hv_key h).2 hact).1.trans hacc_t))
          · rw [hcl_none] at hcl; cases hcl
        · have ht_0 : t < prev.2.nextId h := by omega
          have hnone_0 : prev.2.emittedAt h t = none := by
            cases h0 : prev.2.emittedAt h t with
            | none => rfl
            | some e =>
              have p1 := hms.emitted_pres h t ht_0 (by simp [h0])
              rw [hnone_m, h0] at p1; cases p1.2
          rcases (hinv.unemitted_iff h t ht_0).mp hnone_0 with hrt | ⟨p, hp_mem, hpt⟩
          · exact Or.inl hrt
          · by_cases hvb : π s ∈ p.boundary
            · have hp_adj : p ∈ adjPs := List.mem_filter.mpr ⟨hp_mem, by simpa using hvb⟩
              rcases hms.old_leaf_consumed p hp_adj h t hpt with hem_m | hacc_t
              · rw [hnone_m] at hem_m; cases hem_m
              · by_cases hact : ∃ i, isActiveTermAt I π s x h i
                · have hpart := ((hv_key h).1 hact).2.2.2.2.2
                  rw [hacc_t] at hpart; rw [hpart.2.2.1] at hnone_v; cases hnone_v
                · exact Or.inr (Or.inl (((hv_key h).2 hact).1.trans hacc_t))
            · exact Or.inr (Or.inr ⟨p, List.mem_filter.mpr ⟨hp_mem, by simpa using hvb⟩, hpt⟩)
    · rintro (⟨hh, rfl⟩ | hacc' | ⟨p, hp, hpt⟩)
      · have hrd := hinv.hub_done h hh
        have hnone0 : prev.2.emittedAt h (prev.2.rootOf h) = none :=
          (hinv.unemitted_iff h (prev.2.rootOf h) hrd.2.1).mpr (Or.inl ⟨hh, rfl⟩)
        have hout_r : ∀ p ∈ adjPs, p.sums h ≠ some (prev.2.rootOf h) := by
          intro p hp hpr
          have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp).1
          have hrh : Sum.inr h ∈ p.boundary := (hinv.carry_iff p hp_mem h).mpr (by simp [hpr])
          have := ((hinv.hub.boundary_iff p hp_mem (Sum.inr h)).mp hrh).1; omega
        have p1 := hms.unemitted_outside h (prev.2.rootOf h) hrd.2.1 hnone0 hout_r
        have hne_acc : mres.1.sums h ≠ some (prev.2.rootOf h) := by
          intro hmr
          rcases (hms.sums_open h (Or.inl (by rw [hcl_none]; simp))).mp (by simp [hmr]) with ⟨p, hp, hps⟩
          have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp).1
          have hrh : Sum.inr h ∈ p.boundary := (hinv.carry_iff p hp_mem h).mpr hps
          have := ((hinv.hub.boundary_iff p hp_mem (Sum.inr h)).mp hrh).1; omega
        exact (hv_unem_other h (prev.2.rootOf h) (lt_of_lt_of_le hrd.2.1 (hms.nextId_le h)) p1.1 hne_acc).1
      · by_cases hact : ∃ i, isActiveTermAt I π s x h i
        · have h1 := (hv_key h).1 hact
          rw [h1.1] at hacc'; cases hacc'
          have hpart := h1.2.2.2.2.2
          cases ha : mres.1.sums h with
          | none =>
            rw [ha] at hpart; exact (congrFun hpart.2 _).trans (hms.fresh_after h _ le_rfl)
          | some na =>
            rw [ha] at hpart
            have hne : mres.2.2.nextId h ≠ na := Nat.ne_of_gt (hms.out_sum_prop h na ha).1
            exact (hpart.2.2.2 _ hne).trans (hms.fresh_after h _ le_rfl)
        · have h2 := (hv_key h).2 hact
          rw [h2.1] at hacc'
          exact (congrFun h2.2.2.2.2.2 t).trans (hms.out_sum_prop h t hacc').2.1
      · have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp).1
        have hsp := hinv.sums_prop p hp_mem h t hpt
        have hout_adj : ∀ q ∈ adjPs, q.sums h ≠ some t := fun q hq =>
          stayPs_sums_outside_adjPs hinv hp hpt hq
        have p1 := hms.unemitted_outside h t hsp.1 hsp.2.1 hout_adj
        have hne_acc : mres.1.sums h ≠ some t := by
          intro hmr
          rcases (hms.out_sum_prop h t hmr).2.2 with hge | ⟨q, hq, hqn⟩
          · exact absurd hsp.1 (not_lt_of_ge hge)
          · exact hout_adj q hq hqn
        exact (hv_unem_other h t (lt_of_lt_of_le hsp.1 (hms.nextId_le h)) p1.1 hne_acc).1
  · -- newly_emitted_prop
    dsimp only
    intro h t ht ⟨hem_v, hnone0⟩
    rw [hout] at ht hem_v ⊢; dsimp only at ht hem_v ⊢
    by_cases hm_em : t < mres.2.2.nextId h ∧ mres.2.2.emittedAt h t = some s.val
    · have hm_mem : (h, t) ∈ mres.2.1 := (hms.newly_emitted h t hm_em.1).mp ⟨hm_em.2, hnone0⟩
      have hmp := hms.em_parent h t hm_mem
      have p2 := hv_em_pres h t hm_em.1 (by simp [hm_em.2])
      have hcr_par : vres.2.2.createdAt h (mres.2.2.parentOf h t) = s.val :=
        (hv_cr_old h _ hmp.2.1).trans hmp.2.2.1
      obtain ⟨hc, hreach, _⟩ := reachableUpTo_of_merge_sum hinv hmp.2.2.2 hm_em.1
      have hcr_t : vres.2.2.createdAt h t = mres.2.2.createdAt h t := hv_cr_old h t hm_em.1
      have hc' : vres.2.2.createdAt h t < Fintype.card (V ⊕ K) := by rw [hcr_t]; exact hc
      rw [p2.1]
      refine ⟨hmp.1, lt_of_lt_of_le hmp.2.1 (hv_next_le h), hcr_par, hc', ?_⟩
      have hfin : (⟨vres.2.2.createdAt h t, hc'⟩ :
          Fin (Fintype.card (V ⊕ K))) = ⟨mres.2.2.createdAt h t, hc⟩ := Fin.ext hcr_t
      rw [hfin]; exact hreach
    · have hact : ∃ i, isActiveTermAt I π s x h i := by
        by_contra hnact
        have h2 := (hv_key h).2 hnact
        have ht_m : t < mres.2.2.nextId h := by rw [← h2.2.1]; exact ht
        have heq_m : mres.2.2.emittedAt h t = some s.val := (congrFun h2.2.2.2.2.2 t).symm.trans hem_v
        exact hm_em ⟨ht_m, heq_m⟩
      have h1 := (hv_key h).1 hact
      have hpart := h1.2.2.2.2.2
      cases ha : mres.1.sums h with
      | none =>
        rw [ha] at hpart
        have hmt : mres.2.2.emittedAt h t = some s.val := (congrFun hpart.2 t).symm.trans hem_v
        by_cases ht_m : t < mres.2.2.nextId h
        · exact absurd ⟨ht_m, hmt⟩ hm_em
        · rw [hms.fresh_after h t (by omega)] at hmt; cases hmt
      | some na =>
        rw [ha] at hpart
        have ht_eq : t = na := by
          by_contra hne
          have hmt : mres.2.2.emittedAt h t = some s.val := (hpart.2.2.2 t hne).symm.trans hem_v
          by_cases ht_m : t < mres.2.2.nextId h
          · exact absurd ⟨ht_m, hmt⟩ hm_em
          · rw [hms.fresh_after h t (by omega)] at hmt; cases hmt
        subst ht_eq
        have hop := hms.out_sum_prop h t ha
        obtain ⟨hc, hreach, _⟩ := reachableUpTo_of_merge_sum hinv hop.2.2 hop.1
        have hcr_t : vres.2.2.createdAt h t = mres.2.2.createdAt h t := hv_cr_old h t hop.1
        have hc' : vres.2.2.createdAt h t < Fintype.card (V ⊕ K) := by rw [hcr_t]; exact hc
        rw [hpart.1]
        refine ⟨hop.1, by rw [h1.2.1]; exact Nat.lt_succ_self _, h1.2.2.1, hc', ?_⟩
        have hfin : (⟨vres.2.2.createdAt h t, hc'⟩ :
            Fin (Fintype.card (V ⊕ K))) = ⟨mres.2.2.createdAt h t, hc⟩ := Fin.ext hcr_t
        rw [hfin]; exact hreach
  · -- new_leaf_term
    dsimp only
    intro h t hge hlt hleaf
    rw [hout] at hlt hleaf ⊢; dsimp only at hlt hleaf ⊢
    by_cases hm : t < mres.2.2.nextId h
    · exfalso
      rcases hms.new_has_children h t hge hm with ⟨c₁, _, hc1, _, _, he1, _, hp1, _⟩
      have p2 := hv_em_pres h c₁ (lt_trans hc1 hm) (by simp [he1])
      exact hleaf c₁ (lt_of_lt_of_le (lt_trans hc1 hm) (hv_next_le h))
        (by rw [p2.2, he1]; simp) (p2.1.trans hp1)
    · have hact : ∃ i, isActiveTermAt I π s x h i := by
        by_contra hnact
        rw [((hv_key h).2 hnact).2.1] at hlt; omega
      rcases hact with ⟨i, hi⟩
      have h1 := (hv_key h).1 ⟨i, hi⟩
      rw [h1.2.1] at hlt
      have ht_eq : t = mres.2.2.nextId h := by omega
      subst ht_eq
      exact ⟨i, (h1.2.2.2.2.1 i).1 hi, (isActiveTermAt_iff_termStep I π s x h i hv).mp hi⟩
  · -- hub_created
    intro hc hhc; rw [hv] at hhc; exact absurd hhc Sum.inl_ne_inr
  · -- term_assigned
    dsimp only
    intro h i hts
    rw [hout]; dsimp only
    have hi : isActiveTermAt I π s x h i := (isActiveTermAt_iff_termStep I π s x h i hv).mpr hts
    have h1 := (hv_key h).1 ⟨i, hi⟩
    rw [(h1.2.2.2.2.1 i).1 hi]
    exact ⟨by rw [h1.2.1]; exact Nat.lt_succ_self _, h1.2.2.1⟩
  · -- emit_nodup
    change (rawMacroStep I π policy s prev.1 prev.2).emitStep.Nodup
    rw [hout]; dsimp only
    rw [List.nodup_append]
    refine ⟨(List.nodup_append.mpr ⟨hms.em_nodup, hv_em_nodup, ?_⟩).map Sum.inr_injective,
      List.nodup_singleton _, ?_⟩
    · intro a ha b hb hab
      subst hab
      rcases (hv_em_iff a.1 a.2).mp hb with ⟨_, hacc_a⟩
      have hmp := hms.em_parent a.1 a.2 ha
      have hne := (hms.newly_emitted a.1 a.2 (lt_trans hmp.1 hmp.2.1)).mpr ha
      rw [(hms.out_sum_prop a.1 a.2 hacc_a).2.1] at hne; cases hne.1
    · intro a ha b hb heq
      subst heq
      simp only [List.mem_map] at ha
      rcases ha with ⟨_, _, h1⟩
      simp only [List.mem_singleton] at hb
      rw [hb] at h1; exact Sum.inr_ne_inl h1
  · -- emit_mem
    dsimp only
    intro z
    rw [hout]; dsimp only
    cases z with
    | inl v =>
      simp only [List.mem_append, List.mem_map, List.mem_singleton, hv, Sum.inl.injEq]
      constructor
      · rintro (⟨_, _, h1⟩ | rfl)
        · exact absurd h1 Sum.inr_ne_inl
        · rfl
      · rintro rfl; exact Or.inr rfl
    | inr p =>
      rcases p with ⟨h, t⟩
      have hmem_simp : Sum.inr (h, t) ∈ List.map Sum.inr (mres.2.1 ++ vres.2.1) ++ [Sum.inl x] ↔
          (h, t) ∈ mres.2.1 ∨ (h, t) ∈ vres.2.1 := by
        simp only [List.mem_append, List.mem_map, List.mem_singleton, Sum.inr.injEq,
          exists_eq_right, reduceCtorEq, or_false]
      rw [hmem_simp]
      constructor
      · rintro (hm | hvn)
        · have hmp := hms.em_parent h t hm
          have ht_m : t < mres.2.2.nextId h := lt_trans hmp.1 hmp.2.1
          have hne := (hms.newly_emitted h t ht_m).mpr hm
          have p2 := hv_em_pres h t ht_m (by simp [hne.1])
          exact ⟨lt_of_lt_of_le ht_m (hv_next_le h), p2.2.trans hne.1, hne.2⟩
        · rcases (hv_em_iff h t).mp hvn with ⟨hact, hacc_t⟩
          have hop := hms.out_sum_prop h t hacc_t
          have h1 := (hv_key h).1 hact
          have hpart := h1.2.2.2.2.2
          rw [hacc_t] at hpart
          refine ⟨lt_of_lt_of_le hop.1 (hv_next_le h), hpart.2.2.1, fun ht0 => ?_⟩
          cases h0 : prev.2.emittedAt h t with
          | none => rfl
          | some e =>
            have p1 := hms.emitted_pres h t ht0 (by simp [h0])
            rw [hop.2.1, h0] at p1; cases p1.2
      · rintro ⟨ht_v, hem_v, hnone0⟩
        by_cases hm_em : t < mres.2.2.nextId h ∧ mres.2.2.emittedAt h t = some s.val
        · exact Or.inl ((hms.newly_emitted h t hm_em.1).mp ⟨hm_em.2, hnone0⟩)
        · right
          have hact : ∃ i, isActiveTermAt I π s x h i := by
            by_contra hnact
            have h2 := (hv_key h).2 hnact
            have ht_m : t < mres.2.2.nextId h := by rw [← h2.2.1]; exact ht_v
            have heq_m : mres.2.2.emittedAt h t = some s.val := (congrFun h2.2.2.2.2.2 t).symm.trans hem_v
            exact hm_em ⟨ht_m, heq_m⟩
          have h1 := (hv_key h).1 hact
          have hpart := h1.2.2.2.2.2
          cases ha : mres.1.sums h with
          | none =>
            rw [ha] at hpart
            have hmt : mres.2.2.emittedAt h t = some s.val := (congrFun hpart.2 t).symm.trans hem_v
            by_cases ht_m : t < mres.2.2.nextId h
            · exact absurd ⟨ht_m, hmt⟩ hm_em
            · rw [hms.fresh_after h t (by omega)] at hmt; cases hmt
          | some na =>
            rw [ha] at hpart
            have ht_eq : t = na := by
              by_contra hne
              have hmt : mres.2.2.emittedAt h t = some s.val := (hpart.2.2.2 t hne).symm.trans hem_v
              by_cases ht_m : t < mres.2.2.nextId h
              · exact absurd ⟨ht_m, hmt⟩ hm_em
              · rw [hms.fresh_after h t (by omega)] at hmt; cases hmt
            subst ht_eq
            exact (hv_em_iff h t).mpr ⟨hact, ha⟩

/-- `PostStepProp` for a hub elimination step `π s = Sum.inr hc`. -/
theorem rawMacroStep_post_inr {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (hinv : StateInv I π policy s.val (Nat.le_of_lt s.isLt))
    (hc : K) (hv : π s = Sum.inr hc) :
    PostStepProp I π policy s := by
  let prev := runRawEGLState I π policy s.val
  let adjPs := prev.1.filter (fun p => π s ∈ p.boundary)
  let stayPs := prev.1.filter (fun p => π s ∉ p.boundary)
  let mres := rawMergeRes I π policy s prev.1 prev.2
  let out := rawMacroStep I π policy s prev.1 prev.2
  have hms : MergeSummary s.val
      (match π s with | Sum.inr hc => if policy.closeAtHub then some hc else none | Sum.inl _ => none)
      (decide (2 ≤ adjPs.length)) adjPs prev.2 mres.2.2 mres.1 mres.2.1 :=
    rawMacroStep_mergeSummary I π policy s hinv
  have hout := rawMacroStep_eq_inr I π policy s prev.1 prev.2 hc hv
  have hmres_id : rawMergeRes I π policy s prev.1 prev.2 = mres := rfl
  have hadj_id : prev.1.filter (fun p => π s ∈ p.boundary) = adjPs := rfl
  have hs_hc : (π.symm (Sum.inr hc)).val = s.val := by rw [← hv, π.symm_apply_apply]
  have hstay_no_hc : ∀ p ∈ stayPs, p.sums hc = none := by
    intro p hp
    rcases List.mem_filter.mp hp with ⟨hp_mem, hp_not⟩
    have hnot_b : Sum.inr hc ∉ p.boundary := by simpa [hv] using hp_not
    cases hs : p.sums hc with
    | none => rfl
    | some n => exact absurd ((hinv.carry_iff p hp_mem hc).mpr (by simp [hs])) hnot_b
  have hterm_eq_s : ∀ h i, termStep I π h i = s.val → h = hc := by
    intro h i hts
    have hle := termStep_le_hub I π h i
    by_cases hlt : termStep I π h i < (π.symm (Sum.inr h)).val
    · exfalso
      dsimp only [termStep] at hts hlt
      split_ifs at hts hlt with hne
      · have hinf : ((I.terms h).get i).supp.inf' hne (fun u => (π.symm (Sum.inl u)).val) = s.val := by omega
        obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' hne (fun u => (π.symm (Sum.inl u)).val)
        have hfin : π.symm (Sum.inl u₀) = s := Fin.ext (hu₀.symm.trans hinf)
        have : Sum.inl u₀ = π s := π.symm_apply_eq.mp hfin
        rw [hv] at this; exact Sum.inl_ne_inr this
      · omega
    · have heq : (π.symm (Sum.inr h)).val = s.val := by omega
      have hfin : π.symm (Sum.inr h) = s := Fin.ext heq
      have : Sum.inr h = π s := π.symm_apply_eq.mp hfin
      rw [hv] at this; exact Sum.inr.inj this
  have hclose_ne : ∀ k, k ≠ hc →
      (match π s with | Sum.inr hc' => if policy.closeAtHub then some hc' else none | Sum.inl _ => none) ≠ some k := by
    intro k hk; rw [hv]; dsimp only
    split_ifs
    · exact fun heq => hk (Option.some.inj heq).symm
    · simp
  -- Extract uniform post-merge facts for `k ≠ hc` and `k = hc` across the 3 subcases!
  have hother : ∀ k, k ≠ hc →
      out.acc'.sums k = mres.1.sums k ∧
      out.st'.nextId k = mres.2.2.nextId k ∧
      out.st'.parentOf k = mres.2.2.parentOf k ∧
      out.st'.rootOf k = mres.2.2.rootOf k ∧
      out.st'.assignOf k = mres.2.2.assignOf k ∧
      out.st'.createdAt k = mres.2.2.createdAt k ∧
      out.st'.emittedAt k = mres.2.2.emittedAt k := by
    intro k hk
    dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id]
    cases hm : mres.1.sums hc with
    | none =>
      by_cases h2 : 2 ≤ adjPs.length
      · simp [h2, RawEGLState.assignWhere, hk]
      · simp [h2, RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hk]
    | some na =>
      simp [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, hk]
  have hhc_unem_old : ∀ t, t < prev.2.nextId hc → prev.2.emittedAt hc t = none →
      ∃ p ∈ adjPs, p.sums hc = some t := by
    intro t ht hnone
    rcases (hinv.unemitted_iff hc t ht).mp hnone with ⟨hh, _⟩ | ⟨p, hp_mem, hpt⟩
    · omega
    · have hvb : π s ∈ p.boundary := by
        rw [hv]; exact (hinv.carry_iff p hp_mem hc).mpr (by simp [hpt])
      exact ⟨p, List.mem_filter.mpr ⟨hp_mem, by simpa using hvb⟩, hpt⟩
  have hhc :
      out.acc'.sums hc = none ∧
      mres.2.2.nextId hc ≤ out.st'.nextId hc ∧
      2 ≤ out.st'.nextId hc ∧
      prev.2.nextId hc ≤ out.st'.rootOf hc ∧
      out.st'.rootOf hc < out.st'.nextId hc ∧
      out.st'.parentOf hc (out.st'.rootOf hc) = out.st'.rootOf hc ∧
      out.st'.emittedAt hc (out.st'.rootOf hc) = none ∧
      out.st'.createdAt hc (out.st'.rootOf hc) = s.val ∧
      (∀ t < mres.2.2.nextId hc, out.st'.createdAt hc t = mres.2.2.createdAt hc t) ∧
      (∀ t, mres.2.2.nextId hc ≤ t → t < out.st'.nextId hc → out.st'.createdAt hc t = s.val) ∧
      (∀ t < mres.2.2.nextId hc, (mres.2.2.emittedAt hc t).isSome →
        out.st'.parentOf hc t = mres.2.2.parentOf hc t ∧ out.st'.emittedAt hc t = mres.2.2.emittedAt hc t) ∧
      (∀ t, out.st'.nextId hc ≤ t → out.st'.emittedAt hc t = none) ∧
      (∀ t < out.st'.nextId hc, out.st'.emittedAt hc t = none ↔ t = out.st'.rootOf hc) ∧
      (∀ t < out.st'.nextId hc,
        ((out.st'.emittedAt hc t = some s.val ∧
          (t < mres.2.2.nextId hc → mres.2.2.emittedAt hc t = none)) ↔ (hc, t) ∈ out.emNode)) ∧
      (∀ t, (hc, t) ∈ out.emNode →
        t < out.st'.parentOf hc t ∧ out.st'.parentOf hc t = out.st'.rootOf hc ∧
        (mres.2.2.nextId hc ≤ t ∨ mres.1.sums hc = some t)) ∧
      (∀ a ∈ out.emNode, a.1 = hc) ∧
      out.emNode.Nodup ∧
      out.emitStep = (mres.2.1 ++ out.emNode).map Sum.inr ∧
      (∀ t, mres.2.2.nextId hc ≤ t → t < out.st'.nextId hc →
        (∀ c < out.st'.nextId hc, (out.st'.emittedAt hc c).isSome → out.st'.parentOf hc c ≠ t) →
        ∃ i : Fin (I.terms hc).length, out.st'.assignOf hc i = t ∧ termStep I π hc i = s.val) ∧
      (∀ i : Fin (I.terms hc).length,
        (termStep I π hc i = s.val →
          out.st'.assignOf hc i < out.st'.nextId hc ∧
          out.st'.createdAt hc (out.st'.assignOf hc i) = s.val) ∧
        (termStep I π hc i < s.val → out.st'.assignOf hc i = mres.2.2.assignOf hc i)) := by
    dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id, hadj_id]
    cases hm : mres.1.sums hc with
    | none =>
      by_cases h2 : 2 ≤ adjPs.length
      · -- Subcase 1: closed at root during final merge
        have hclose_hc : (match π s with | Sum.inr hc' => if policy.closeAtHub then some hc' else none | Sum.inl _ => none) = some hc := by
          rw [hv]; dsimp only
          by_cases hpol : policy.closeAtHub = true
          · simp [hpol]
          · exfalso
            have hne_c : (match π s with | Sum.inr hc' => if policy.closeAtHub then some hc' else none | Sum.inl _ => none) ≠ some hc := by
              rw [hv]; simp [hpol]
            obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil adjPs (by intro h; rw [h] at h2; simp at h2)
            have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp).1
            have hvb : Sum.inr hc ∈ p.boundary := by rw [← hv]; simpa using (List.mem_filter.mp hp).2
            have hsome := (hms.sums_open hc (Or.inl hne_c)).mpr ⟨p, hp, (hinv.carry_iff p hp_mem hc).mp hvb⟩
            rw [hm] at hsome; simp at hsome
        have hrc := hms.root_closed hc hclose_hc (decide_eq_true h2)
        have hge2 : 2 ≤ mres.2.2.nextId hc := by
          obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil adjPs (by intro h; rw [h] at h2; simp at h2)
          have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp).1
          have hvb : Sum.inr hc ∈ p.boundary := by rw [← hv]; simpa using (List.mem_filter.mp hp).2
          rcases Option.isSome_iff_exists.mp ((hinv.carry_iff p hp_mem hc).mp hvb) with ⟨n, hn⟩
          have hlt0 : n < prev.2.nextId hc := (hinv.sums_prop p hp_mem hc n hn).1
          have hrt_ge := hrc.1
          have hrt_lt := hrc.2.1
          omega
        simp only [h2, ↓reduceIte, RawEGLState.assignWhere]
        refine ⟨hm, le_rfl, hge2, hrc.1, hrc.2.1, hrc.2.2.1, hrc.2.2.2,
          hms.createdAt_new hc _ hrc.1 hrc.2.1,
          by simp, fun _ h1 h2' => by omega, by simp,
          hms.fresh_after hc, ?_, ?_, by simp, by simp, List.nodup_nil, by simp,
          fun _ h1 h2' _ => by omega, ?_⟩
        · intro t ht
          constructor
          · intro hnone
            by_cases hge0 : prev.2.nextId hc ≤ t
            · rcases hms.new_unemitted_is_out_or_root hc t hge0 ht hnone with hsum | ⟨_, _, hrt⟩
              · rw [hm] at hsum; cases hsum
              · exact hrt
            · have ht0 : t < prev.2.nextId hc := by omega
              have hnone0 : prev.2.emittedAt hc t = none := by
                cases h0 : prev.2.emittedAt hc t with
                | none => rfl
                | some e =>
                  have p1 := hms.emitted_pres hc t ht0 (by simp [h0])
                  rw [hnone, h0] at p1; cases p1.2
              rcases hhc_unem_old t ht0 hnone0 with ⟨p, hp, hpt⟩
              rcases hms.old_leaf_consumed p hp hc t hpt with hem | hsum
              · rw [hnone] at hem; cases hem
              · rw [hm] at hsum; cases hsum
          · rintro rfl; exact hrc.2.2.2
        · intro t ht
          refine ⟨fun ⟨h1, h2'⟩ => ?_, by simp⟩
          rw [h2' ht] at h1; cases h1
        · intro i
          constructor
          · intro hts
            have hrt_i := (isRootTermAt_iff_termStep I π s hc i hv).mpr hts
            simp only [↓reduceDIte, hrt_i, ↓reduceIte]
            exact ⟨hrc.2.1, hms.createdAt_new hc _ hrc.1 hrc.2.1⟩
          · intro hlt
            have hnot : ¬ isRootTermAt I π s hc i := fun hr => by
              have := (isRootTermAt_iff_termStep I π s hc i hv).mp hr; omega
            simp [hnot]
      · -- Subcase 2: `adjPs = []`, create leaf `lf` (term 0) and root `rt`
        have hadj_nil : adjPs = [] := by
          by_contra hne
          have hnl : decide (2 ≤ adjPs.length) = false := decide_eq_false h2
          obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil adjPs hne
          have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp).1
          have hvb : Sum.inr hc ∈ p.boundary := by rw [← hv]; simpa using (List.mem_filter.mp hp).2
          have hsome := (hms.sums_open hc (Or.inr hnl)).mpr ⟨p, hp, (hinv.carry_iff p hp_mem hc).mp hvb⟩
          rw [hm] at hsome; simp at hsome
        have hlen_pos : 0 < (I.terms hc).length := List.length_pos_of_ne_nil (hI.1 hc)
        have hall_root : ∀ i : Fin (I.terms hc).length, termStep I π hc i = s.val := by
          intro i
          have hle := termStep_le_hub I π hc i
          by_contra hne
          have hlt : termStep I π hc i < s.val := by omega
          let t0 : Fin (Fintype.card (V ⊕ K)) := ⟨termStep I π hc i, termStep_lt I π hc i⟩
          let v0 := π t0
          have hv0_pos : (π.symm v0).val = termStep I π hc i := by simp [v0, t0]
          have hne_s : ((I.terms hc).get i).supp.Nonempty := by
            by_contra hemp
            dsimp only [termStep] at hlt
            simp only [hemp, ↓reduceDIte] at hlt; omega
          obtain ⟨u0, hu0, hmin0⟩ := Finset.exists_mem_eq_inf' hne_s (fun u => (π.symm (Sum.inl u)).val)
          have hv0_eq : v0 = Sum.inl u0 := by
            dsimp only [termStep] at hlt hv0_pos
            simp only [hne_s, ↓reduceDIte] at hlt hv0_pos
            have hfin : π.symm v0 = π.symm (Sum.inl u0) := Fin.ext (by omega)
            exact π.symm.injective hfin
          have hadj_h : (hubGraph I).Adj v0 (Sum.inr hc) := by
            rw [hv0_eq]; exact ⟨(I.terms hc).get i, List.get_mem _ _, hu0⟩
          obtain ⟨p, hp_mem, hv0_p⟩ := hinv.hub.complete_unelim v0 (Sum.inr hc)
            (by omega) (le_of_eq hs_hc.symm) hadj_h
          have hvb : π s ∈ p.boundary := by
            rw [hv]; exact (hinv.hub.boundary_iff p hp_mem (Sum.inr hc)).mpr
              ⟨le_of_eq hs_hc.symm, v0, hv0_p, hadj_h⟩
          have hp_adj : p ∈ adjPs := List.mem_filter.mpr ⟨hp_mem, by simpa using hvb⟩
          rw [hadj_nil] at hp_adj; cases hp_adj
        have hst1_em_all : ∀ t < mres.2.2.nextId hc, (mres.2.2.emittedAt hc t).isSome := by
          intro t ht
          cases he : mres.2.2.emittedAt hc t with
          | some _ => rfl
          | none =>
            exfalso
            by_cases hge0 : prev.2.nextId hc ≤ t
            · rcases hms.new_unemitted_is_out_or_root hc t hge0 ht he with hsum | ⟨_, hnl, _⟩
              · rw [hm] at hsum; cases hsum
              · rw [decide_eq_false h2] at hnl; cases hnl
            · have ht0 : t < prev.2.nextId hc := by omega
              have hnone0 : prev.2.emittedAt hc t = none := by
                cases h0 : prev.2.emittedAt hc t with
                | none => rfl
                | some e =>
                  have p1 := hms.emitted_pres hc t ht0 (by simp [h0])
                  rw [he, h0] at p1; cases p1.2
              rcases hhc_unem_old t ht0 hnone0 with ⟨p, hp, _⟩
              rw [hadj_nil] at hp; cases hp
        simp only [h2, ↓reduceIte, RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere]
        have hle0 := hms.nextId_le hc
        refine ⟨by simp, by omega, by omega, by omega, by omega, by simp,
          by simp only [show mres.2.2.nextId hc + 1 ≠ mres.2.2.nextId hc by omega, and_false, ↓reduceIte]
             exact hms.fresh_after hc _ (by omega),
          by simp,
          fun t ht => by
            have h1 : t ≠ mres.2.2.nextId hc + 1 := by omega
            have h2' : t ≠ mres.2.2.nextId hc := by omega
            simp [h1, h2'],
          fun t hge hlt => by
            by_cases h1 : t = mres.2.2.nextId hc + 1
            · simp [h1]
            · have h2' : t = mres.2.2.nextId hc := by omega
              simp [h2'],
          fun t ht _ => by
            have h1 : t ≠ mres.2.2.nextId hc + 1 := by omega
            have h2' : t ≠ mres.2.2.nextId hc := by omega
            simp [h1, h2'],
          fun t ht => by
            have h1 : t ≠ mres.2.2.nextId hc := by omega
            simp [h1]; exact hms.fresh_after hc t (by omega),
          ?_, ?_, ?_, by simp, List.nodup_singleton _, trivial, ?_, ?_⟩
        · intro t ht
          by_cases h1 : t = mres.2.2.nextId hc + 1
          · subst h1
            simp only [show mres.2.2.nextId hc + 1 ≠ mres.2.2.nextId hc by omega, and_false, ↓reduceIte,
              iff_true]
            exact hms.fresh_after hc _ (by omega)
          · by_cases h2' : t = mres.2.2.nextId hc
            · subst h2'; simp
            · have ht_m : t < mres.2.2.nextId hc := by omega
              simp only [h2', and_false, ↓reduceIte, h1, iff_false]
              intro hnone; have := hst1_em_all t ht_m; rw [hnone] at this; cases this
        · intro t ht
          simp only [List.mem_singleton, Prod.mk.injEq, true_and]
          by_cases h2' : t = mres.2.2.nextId hc
          · subst h2'; simp
          · simp only [h2', ↓reduceIte, iff_false]
            rintro ⟨hem, hnone⟩
            by_cases ht_m : t < mres.2.2.nextId hc
            · rw [hnone ht_m] at hem; cases hem
            · rw [hms.fresh_after hc t (by omega)] at hem; cases hem
        · intro t ht
          simp only [List.mem_singleton, Prod.mk.injEq, true_and] at ht
          subst ht
          simp only [show mres.2.2.nextId hc ≠ mres.2.2.nextId hc + 1 by omega, and_false, ↓reduceIte,
            and_self, true_and]
          exact ⟨Nat.lt_succ_self _, Or.inl le_rfl⟩
        · intro t hge hlt hleaf
          by_cases h1 : t = mres.2.2.nextId hc + 1
          · exfalso
            have hlf := hleaf (mres.2.2.nextId hc) (by omega) (by simp)
            simp [h1] at hlf
          · have h2' : t = mres.2.2.nextId hc := by omega
            subst h2'
            refine ⟨⟨0, hlen_pos⟩, ?_, hall_root ⟨0, hlen_pos⟩⟩
            simp
        · intro i
          refine ⟨fun hts => ?_, fun hlt => absurd (hall_root i) (Nat.ne_of_lt hlt)⟩
          have hrt_i := (isRootTermAt_iff_termStep I π s hc i hv).mpr hts
          by_cases hi0 : i.val = 0
          · simp [hi0]
          · simp [hi0, hrt_i]
    | some na =>
      -- Subcase 3: single surviving carried sum `na`, allocate root `rt`
      have hna := hms.out_sum_prop hc na hm
      have hle0 := hms.nextId_le hc
      simp only [RawEGLState.alloc, RawEGLState.setParent, RawEGLState.assignWhere, ↓reduceIte]
      refine ⟨by simp, by omega, by omega, by omega, by omega, by simp,
        by simp only [show mres.2.2.nextId hc ≠ na by omega, and_false, ↓reduceIte]
           exact hms.fresh_after hc _ le_rfl,
        by simp,
        fun t ht => by simp [Nat.ne_of_lt ht],
        fun t hge hlt => by have heq : t = mres.2.2.nextId hc := (by omega); simp [heq],
        fun t ht hsome => by
          have hne_rt : t ≠ mres.2.2.nextId hc := Nat.ne_of_lt ht
          have hne_na : t ≠ na := fun hEq => by subst hEq; rw [hna.2.1] at hsome; cases hsome
          simp [hne_rt, hne_na],
        fun t ht => by
          have hne_na : t ≠ na := by omega
          simp [hne_na]; exact hms.fresh_after hc t (by omega),
        ?_, ?_, ?_, by simp, List.nodup_singleton _, trivial, ?_, ?_⟩
      · intro t ht
        by_cases hrt : t = mres.2.2.nextId hc
        · subst hrt
          simp only [show mres.2.2.nextId hc ≠ na by omega, and_false, ↓reduceIte, iff_true]
          exact hms.fresh_after hc _ le_rfl
        · by_cases hna' : t = na
          · subst hna'; simp [hrt]
          · have ht_m : t < mres.2.2.nextId hc := by omega
            simp only [hna', and_false, ↓reduceIte, hrt, iff_false]
            intro hnone
            by_cases hge0 : prev.2.nextId hc ≤ t
            · rcases hms.new_unemitted_is_out_or_root hc t hge0 ht_m hnone with hsum | ⟨hcl, hnl, _⟩
              · rw [hm] at hsum; exact hna' (Option.some.inj hsum).symm
              · have := hms.sums_closed hc hcl hnl; rw [hm] at this; cases this
            · have ht0 : t < prev.2.nextId hc := by omega
              have hnone0 : prev.2.emittedAt hc t = none := by
                cases h0 : prev.2.emittedAt hc t with
                | none => rfl
                | some e =>
                  have p1 := hms.emitted_pres hc t ht0 (by simp [h0])
                  rw [hnone, h0] at p1; cases p1.2
              rcases hhc_unem_old t ht0 hnone0 with ⟨p, hp, hpt⟩
              rcases hms.old_leaf_consumed p hp hc t hpt with hem | hsum
              · rw [hnone] at hem; cases hem
              · rw [hm] at hsum; exact hna' (Option.some.inj hsum).symm
      · intro t ht
        simp only [List.mem_singleton, Prod.mk.injEq, true_and]
        by_cases hna' : t = na
        · subst hna'; simp [hna.2.1]
        · simp only [hna', ↓reduceIte, iff_false]
          rintro ⟨hem, hnone⟩
          by_cases ht_m : t < mres.2.2.nextId hc
          · rw [hnone ht_m] at hem; cases hem
          · rw [hms.fresh_after hc t (by omega)] at hem; cases hem
      · intro t ht
        simp only [List.mem_singleton, Prod.mk.injEq, true_and] at ht
        subst ht
        simp only [show t ≠ mres.2.2.nextId hc by omega, and_false, ↓reduceIte, and_self, true_and]
        exact ⟨hna.1, Or.inr trivial⟩
      · intro t hge hlt hleaf
        exfalso
        have hteq : t = mres.2.2.nextId hc := by omega
        subst hteq
        have hch := hleaf na (by omega) (by simp)
        simp [show na ≠ mres.2.2.nextId hc by omega] at hch
      · intro i
        constructor
        · intro hts
          have hrt_i := (isRootTermAt_iff_termStep I π s hc i hv).mpr hts
          simp only [↓reduceDIte, hrt_i, ↓reduceIte]
          exact ⟨Nat.lt_succ_self _, by simp⟩
        · intro hlt
          have hnot : ¬ isRootTermAt I π s hc i := fun hr => by
            have := (isRootTermAt_iff_termStep I π s hc i hv).mp hr; omega
          simp [hnot]
  -- Assemble all 12 fields of `PostStepProp` cleanly from `hother` and `hhc`!
  rcases hhc with ⟨hhc_sum, hhc_nx_le, hhc_ge2, hhc_rt_ge, hhc_rt_lt, hhc_rt_par, hhc_rt_unem,
    hhc_rt_cr, hhc_cr_old, hhc_cr_new, hhc_em_pres, hhc_fresh, hhc_unem_iff, hhc_emNode_iff,
    hhc_emNode_par, hhc_emNode_key, hhc_emNode_nd, hhc_emit_eq, hhc_leaf, hhc_term⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- mono
    refine ⟨fun h => ?_, fun h t ht => ?_, fun h t ht hem => ?_, fun h hh => ?_, fun h i hi => ?_⟩
    · by_cases hk : h = hc
      · subst hk; exact (hms.nextId_le h).trans hhc_nx_le
      · rw [(hother h hk).2.1]; exact hms.nextId_le h
    · by_cases hk : h = hc
      · subst hk
        exact (hhc_cr_old t (lt_of_lt_of_le ht (hms.nextId_le h))).trans (hms.createdAt_old h t ht)
      · rw [(hother h hk).2.2.2.2.2.1]; exact hms.createdAt_old h t ht
    · by_cases hk : h = hc
      · subst hk
        have p1 := hms.emitted_pres h t ht hem
        have p2 := hhc_em_pres t (lt_of_lt_of_le ht (hms.nextId_le h)) (p1.2 ▸ hem)
        exact ⟨p2.1.trans p1.1, p2.2.trans p1.2⟩
      · rw [(hother h hk).2.2.1, (hother h hk).2.2.2.2.2.2]; exact hms.emitted_pres h t ht hem
    · have hne : h ≠ hc := fun heq => by subst heq; omega
      have hrd := hinv.hub_done h hh
      have hnone0 : prev.2.emittedAt h (prev.2.rootOf h) = none :=
        (hinv.unemitted_iff h (prev.2.rootOf h) hrd.2.1).mpr (Or.inl ⟨hh, rfl⟩)
      have hout_r : ∀ p ∈ adjPs, p.sums h ≠ some (prev.2.rootOf h) := by
        intro p hp hpr
        have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp).1
        have hrh : Sum.inr h ∈ p.boundary := (hinv.carry_iff p hp_mem h).mpr (by simp [hpr])
        have := ((hinv.hub.boundary_iff p hp_mem (Sum.inr h)).mp hrh).1; omega
      have p1 := hms.unemitted_outside h (prev.2.rootOf h) hrd.2.1 hnone0 hout_r
      rw [(hother h hne).2.2.2.1, (hother h hne).2.2.1, (hother h hne).2.2.2.2.2.2]
      exact ⟨hms.root_unclosed h (Or.inl (hclose_ne h hne)), p1.2, p1.1.trans hnone0.symm⟩
    · by_cases hk : h = hc
      · subst hk; exact ((hhc_term i).2 hi).trans (congrFun (congrFun hms.assign_eq h) i)
      · rw [(hother h hk).2.2.2.2.1]; exact congrFun (congrFun hms.assign_eq h) i
  · -- acc'_sums
    intro h n hn
    change n < out.st'.nextId h ∧ out.st'.emittedAt h n = none ∧
      (prev.2.nextId h ≤ n ∨ ∃ p ∈ adjPs, p.sums h = some n) ∧
      ∃ hc : out.st'.createdAt h n < Fintype.card (V ⊕ K), π ⟨out.st'.createdAt h n, hc⟩ ∈ out.acc'.verts
    change out.acc'.sums h = some n at hn
    by_cases hk : h = hc
    · subst hk; rw [hhc_sum] at hn; cases hn
    · have ho := hother h hk
      rw [ho.1] at hn
      have hp := hms.out_sum_prop h n hn
      obtain ⟨hcr_lt, _, hmv⟩ := reachableUpTo_of_merge_sum hinv hp.2.2 hp.1
      have hc' : out.st'.createdAt h n < Fintype.card (V ⊕ K) := by rw [ho.2.2.2.2.2.1]; exact hcr_lt
      refine ⟨by rw [ho.2.1]; exact hp.1, by rw [ho.2.2.2.2.2.2]; exact hp.2.1, hp.2.2, hc', ?_⟩
      have hfin : (⟨out.st'.createdAt h n, hc'⟩ : Fin (Fintype.card (V ⊕ K))) =
          ⟨mres.2.2.createdAt h n, hcr_lt⟩ := Fin.ext (congrFun ho.2.2.2.2.2.1 n)
      rw [hfin]
      dsimp only [out]; rw [hout]; dsimp only; rw [hmres_id]
      rcases hmv with heq | hmem
      · rw [heq, hv]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hmem
  · -- stay_pres
    intro p hp h n hn
    change n < out.st'.nextId h ∧ out.st'.emittedAt h n = none ∧ out.st'.parentOf h n = prev.2.parentOf h n
    have hne : h ≠ hc := fun heq => by subst heq; rw [hstay_no_hc p hp] at hn; cases hn
    have ho := hother h hne
    have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp).1
    have hsp := hinv.sums_prop p hp_mem h n hn
    have p1 := hms.unemitted_outside h n hsp.1 hsp.2.1 (fun q hq => stayPs_sums_outside_adjPs hinv hp hn hq)
    rw [ho.2.1, ho.2.2.1, ho.2.2.2.2.2.2]
    exact ⟨lt_of_lt_of_le hsp.1 (hms.nextId_le h), p1.1, p1.2⟩
  · -- fresh
    intro h t ht
    change out.st'.nextId h ≤ t at ht
    change out.st'.emittedAt h t = none
    by_cases hk : h = hc
    · subst hk; exact hhc_fresh t ht
    · have ho := hother h hk; rw [ho.2.1] at ht; rw [ho.2.2.2.2.2.2]; exact hms.fresh_after h t ht
  · -- created_new
    intro h t hge hlt
    change prev.2.nextId h ≤ t at hge
    change t < out.st'.nextId h at hlt
    change out.st'.createdAt h t = s.val
    by_cases hk : h = hc
    · subst hk
      by_cases hm : t < mres.2.2.nextId h
      · exact (hhc_cr_old t hm).trans (hms.createdAt_new h t hge hm)
      · exact hhc_cr_new t (by omega) hlt
    · have ho := hother h hk; rw [ho.2.1] at hlt; rw [ho.2.2.2.2.2.1]; exact hms.createdAt_new h t hge hlt
  · -- unemitted_iff
    intro h t ht
    change t < out.st'.nextId h at ht
    change out.st'.emittedAt h t = none ↔
      ((π.symm (Sum.inr h)).val < s.val + 1 ∧ t = out.st'.rootOf h) ∨
      out.acc'.sums h = some t ∨
      ∃ p ∈ stayPs, p.sums h = some t
    by_cases hk : h = hc
    · subst hk
      rw [hhc_unem_iff t ht]
      simp only [hs_hc, Nat.lt_succ_self, true_and, hhc_sum, reduceCtorEq, false_or]
      constructor
      · intro hrt; exact Or.inl hrt
      · rintro (hrt | ⟨p, hp, hpt⟩)
        · exact hrt
        · rw [hstay_no_hc p hp] at hpt; cases hpt
    · have ho := hother h hk
      have hhub_ne : (π.symm (Sum.inr h)).val ≠ s.val := fun heq => by
        have hfin : π.symm (Sum.inr h) = s := Fin.ext heq
        have : Sum.inr h = π s := π.symm_apply_eq.mp hfin
        rw [hv] at this; exact hk (Sum.inr.inj this)
      have hhub_iff : (π.symm (Sum.inr h)).val < s.val + 1 ↔ (π.symm (Sum.inr h)).val < s.val := by omega
      rw [ho.2.1] at ht
      rw [ho.1, ho.2.2.2.1, ho.2.2.2.2.2.2, hhub_iff, hms.root_unclosed h (Or.inl (hclose_ne h hk))]
      constructor
      · intro hnone
        by_cases hge0 : prev.2.nextId h ≤ t
        · rcases hms.new_unemitted_is_out_or_root h t hge0 ht hnone with hacc | ⟨hcl, _, _⟩
          · exact Or.inr (Or.inl hacc)
          · exact absurd hcl (hclose_ne h hk)
        · have ht0 : t < prev.2.nextId h := by omega
          have hnone0 : prev.2.emittedAt h t = none := by
            cases h0 : prev.2.emittedAt h t with
            | none => rfl
            | some e =>
              have p1 := hms.emitted_pres h t ht0 (by simp [h0])
              rw [hnone, h0] at p1; cases p1.2
          rcases (hinv.unemitted_iff h t ht0).mp hnone0 with hrt | ⟨p, hp_mem, hpt⟩
          · exact Or.inl hrt
          · by_cases hvb : π s ∈ p.boundary
            · have hp_adj : p ∈ adjPs := List.mem_filter.mpr ⟨hp_mem, by simpa using hvb⟩
              rcases hms.old_leaf_consumed p hp_adj h t hpt with hem | hacc
              · rw [hnone] at hem; cases hem
              · exact Or.inr (Or.inl hacc)
            · exact Or.inr (Or.inr ⟨p, List.mem_filter.mpr ⟨hp_mem, by simpa using hvb⟩, hpt⟩)
      · rintro (⟨hh, rfl⟩ | hacc | ⟨p, hp, hpt⟩)
        · have hrd := hinv.hub_done h hh
          have hnone0 : prev.2.emittedAt h (prev.2.rootOf h) = none :=
            (hinv.unemitted_iff h (prev.2.rootOf h) hrd.2.1).mpr (Or.inl ⟨hh, rfl⟩)
          have hout_r : ∀ p ∈ adjPs, p.sums h ≠ some (prev.2.rootOf h) := by
            intro p hp hpr
            have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp).1
            have hrh : Sum.inr h ∈ p.boundary := (hinv.carry_iff p hp_mem h).mpr (by simp [hpr])
            have := ((hinv.hub.boundary_iff p hp_mem (Sum.inr h)).mp hrh).1; omega
          exact (hms.unemitted_outside h (prev.2.rootOf h) hrd.2.1 hnone0 hout_r).1
        · exact (hms.out_sum_prop h t hacc).2.1
        · have hp_mem : p ∈ prev.1 := (List.mem_filter.mp hp).1
          have hsp := hinv.sums_prop p hp_mem h t hpt
          exact (hms.unemitted_outside h t hsp.1 hsp.2.1 (fun q hq => stayPs_sums_outside_adjPs hinv hp hpt hq)).1
  · -- newly_emitted_prop
    dsimp only
    intro h t ht ⟨hem, hnone0⟩
    change t < out.st'.nextId h at ht
    change out.st'.emittedAt h t = some s.val at hem
    change t < prev.2.nextId h → prev.2.emittedAt h t = none at hnone0
    change t < out.st'.parentOf h t ∧ out.st'.parentOf h t < out.st'.nextId h ∧
      out.st'.createdAt h (out.st'.parentOf h t) = s.val ∧
      ∃ hc : out.st'.createdAt h t < Fintype.card (V ⊕ K),
        ReachableUpTo I π s.val (π ⟨out.st'.createdAt h t, hc⟩) (π s)
    by_cases hk : h = hc
    · subst hk
      by_cases hm_em : t < mres.2.2.nextId h ∧ mres.2.2.emittedAt h t = some s.val
      · have hm_mem := (hms.newly_emitted h t hm_em.1).mp ⟨hm_em.2, hnone0⟩
        have hmp := hms.em_parent h t hm_mem
        have p2 := hhc_em_pres t hm_em.1 (by simp [hm_em.2])
        obtain ⟨hcr_lt, hreach, _⟩ := reachableUpTo_of_merge_sum hinv hmp.2.2.2 hm_em.1
        have hcr_t := hhc_cr_old t hm_em.1
        have hc' : out.st'.createdAt h t < Fintype.card (V ⊕ K) := by rw [hcr_t]; exact hcr_lt
        rw [p2.1]
        refine ⟨hmp.1, lt_of_lt_of_le hmp.2.1 hhc_nx_le,
          (hhc_cr_old _ hmp.2.1).trans hmp.2.2.1, hc', ?_⟩
        have hfin : (⟨out.st'.createdAt h t, hc'⟩ : Fin (Fintype.card (V ⊕ K))) =
            ⟨mres.2.2.createdAt h t, hcr_lt⟩ := Fin.ext hcr_t
        rw [hfin]; exact hreach
      · have hnone1 : t < mres.2.2.nextId h → mres.2.2.emittedAt h t = none := by
          intro ht1
          cases he1 : mres.2.2.emittedAt h t with
          | none => rfl
          | some e =>
            have p2 := hhc_em_pres t ht1 (by simp [he1])
            have heq : e = s.val := Option.some.inj (he1.symm.trans (p2.2.symm.trans hem))
            exact absurd ⟨ht1, heq ▸ he1⟩ hm_em
        have hmem := (hhc_emNode_iff t ht).mp ⟨hem, hnone1⟩
        rcases hhc_emNode_par t hmem with ⟨hpar_gt, hpar_rt, hge_or⟩
        rw [hpar_rt]
        refine ⟨hpar_rt ▸ hpar_gt, hhc_rt_lt, hhc_rt_cr, ?_⟩
        rcases hge_or with hge1 | hacc_t
        · have hcr_t := hhc_cr_new t hge1 ht
          have hc' : out.st'.createdAt h t < Fintype.card (V ⊕ K) := by rw [hcr_t]; exact s.isLt
          have hfin : (⟨out.st'.createdAt h t, hc'⟩ : Fin (Fintype.card (V ⊕ K))) = s := Fin.ext hcr_t
          exact ⟨hc', by rw [hfin]; exact ReachableUpTo.refl (by simp)⟩
        · have hop := hms.out_sum_prop h t hacc_t
          obtain ⟨hcr_lt, hreach, _⟩ := reachableUpTo_of_merge_sum hinv hop.2.2 hop.1
          have hcr_t := hhc_cr_old t hop.1
          have hc' : out.st'.createdAt h t < Fintype.card (V ⊕ K) := by rw [hcr_t]; exact hcr_lt
          have hfin : (⟨out.st'.createdAt h t, hc'⟩ : Fin (Fintype.card (V ⊕ K))) =
              ⟨mres.2.2.createdAt h t, hcr_lt⟩ := Fin.ext hcr_t
          exact ⟨hc', by rw [hfin]; exact hreach⟩
    · have ho := hother h hk
      rw [ho.2.1] at ht; rw [ho.2.2.2.2.2.2] at hem
      have hm_mem := (hms.newly_emitted h t ht).mp ⟨hem, hnone0⟩
      have hmp := hms.em_parent h t hm_mem
      obtain ⟨hcr_lt, hreach, _⟩ := reachableUpTo_of_merge_sum hinv hmp.2.2.2 ht
      have hcr_t : out.st'.createdAt h t = mres.2.2.createdAt h t := congrFun ho.2.2.2.2.2.1 t
      have hc' : out.st'.createdAt h t < Fintype.card (V ⊕ K) := by rw [hcr_t]; exact hcr_lt
      refine ⟨by rw [ho.2.2.1]; exact hmp.1, by rw [ho.2.2.1, ho.2.1]; exact hmp.2.1,
        by rw [ho.2.2.1, ho.2.2.2.2.2.1]; exact hmp.2.2.1, hc', ?_⟩
      have hfin : (⟨out.st'.createdAt h t, hc'⟩ : Fin (Fintype.card (V ⊕ K))) =
          ⟨mres.2.2.createdAt h t, hcr_lt⟩ := Fin.ext hcr_t
      rw [hfin]; exact hreach
  · -- new_leaf_term
    dsimp only
    intro h t hge hlt hleaf
    change prev.2.nextId h ≤ t at hge
    change t < out.st'.nextId h at hlt
    change ∀ c, c < out.st'.nextId h → (out.st'.emittedAt h c).isSome → out.st'.parentOf h c ≠ t at hleaf
    change ∃ i : Fin (I.terms h).length, out.st'.assignOf h i = t ∧ termStep I π h i = s.val
    by_cases hk : h = hc
    · subst hk
      by_cases hm : t < mres.2.2.nextId h
      · exfalso
        rcases hms.new_has_children h t hge hm with ⟨c₁, _, hc1, _, _, he1, _, hp1, _⟩
        have p2 := hhc_em_pres c₁ (lt_trans hc1 hm) (by simp [he1])
        exact hleaf c₁ (lt_of_lt_of_le (lt_trans hc1 hm) hhc_nx_le)
          (by rw [p2.2, he1]; simp) (p2.1.trans hp1)
      · exact hhc_leaf t (by omega) hlt hleaf
    · exfalso
      have ho := hother h hk
      rw [ho.2.1] at hlt
      rcases hms.new_has_children h t hge hlt with ⟨c₁, _, hc1, _, _, he1, _, hp1, _⟩
      exact hleaf c₁ (by rw [ho.2.1]; exact lt_trans hc1 hlt)
        (by rw [ho.2.2.2.2.2.2, he1]; simp) (by rw [ho.2.2.1]; exact hp1)
  · -- hub_created
    intro hc' hhc'
    rw [hv] at hhc'
    have heq := Sum.inr.inj hhc'
    subst heq
    exact ⟨hhc_ge2, hhc_rt_lt, hhc_rt_par, hhc_rt_cr⟩
  · -- term_assigned
    intro h i hts
    have hh_eq := hterm_eq_s h i hts
    subst hh_eq
    exact (hhc_term i).1 hts
  · -- emit_nodup
    change out.emitStep.Nodup
    rw [hhc_emit_eq]
    refine (List.nodup_append.mpr ⟨hms.em_nodup, hhc_emNode_nd, ?_⟩).map Sum.inr_injective
    intro a ha b hb hab
    subst hab
    have ha1 := hhc_emNode_key a hb
    rcases a with ⟨h, t⟩
    dsimp only at ha1; subst ha1
    have hmp := hms.em_parent h t ha
    have ht1 : t < mres.2.2.nextId h := lt_trans hmp.1 hmp.2.1
    have hne := (hms.newly_emitted h t ht1).mpr ha
    have hno := ((hhc_emNode_iff t (lt_of_lt_of_le ht1 hhc_nx_le)).mpr hb).2 ht1
    rw [hno] at hne; cases hne.1
  · -- emit_mem
    dsimp only
    intro z
    change z ∈ out.emitStep ↔ _
    rw [hhc_emit_eq]
    cases z with
    | inl v =>
      simp only [List.mem_map, hv, reduceCtorEq, iff_false]
      rintro ⟨_, _, h1⟩; exact h1
    | inr p =>
      rcases p with ⟨h, t⟩
      change (Sum.inr (h, t) : V ⊕ (K × ℕ)) ∈ (mres.2.1 ++ out.emNode).map Sum.inr ↔
        t < out.st'.nextId h ∧ out.st'.emittedAt h t = some s.val ∧
        (t < prev.2.nextId h → prev.2.emittedAt h t = none)
      simp only [List.mem_map, List.mem_append, Sum.inr.injEq, exists_eq_right]
      constructor
      · rintro (hm | hnd)
        · have hmp := hms.em_parent h t hm
          have ht1 : t < mres.2.2.nextId h := lt_trans hmp.1 hmp.2.1
          have hne := (hms.newly_emitted h t ht1).mpr hm
          by_cases hk : h = hc
          · subst hk
            have p2 := hhc_em_pres t ht1 (by simp [hne.1])
            exact ⟨lt_of_lt_of_le ht1 hhc_nx_le, p2.2.trans hne.1, hne.2⟩
          · have ho := hother h hk
            rw [ho.2.1, ho.2.2.2.2.2.2]
            exact ⟨ht1, hne.1, hne.2⟩
        · have hh_eq : h = hc := hhc_emNode_key (h, t) hnd
          subst hh_eq
          have hpar := hhc_emNode_par t hnd
          have ht2 : t < out.st'.nextId h := lt_trans (hpar.2.1 ▸ hpar.1) hhc_rt_lt
          have hne := (hhc_emNode_iff t ht2).mpr hnd
          refine ⟨ht2, hne.1, fun ht0 => ?_⟩
          have h1 := hne.2 (lt_of_lt_of_le ht0 (hms.nextId_le h))
          cases h0 : prev.2.emittedAt h t with
          | none => rfl
          | some e =>
            have p1 := hms.emitted_pres h t ht0 (by simp [h0])
            rw [h1, h0] at p1; cases p1.2
      · rintro ⟨ht2, hem, hnone0⟩
        by_cases hk : h = hc
        · subst hk
          by_cases hm_em : t < mres.2.2.nextId h ∧ mres.2.2.emittedAt h t = some s.val
          · exact Or.inl ((hms.newly_emitted h t hm_em.1).mp ⟨hm_em.2, hnone0⟩)
          · right
            refine (hhc_emNode_iff t ht2).mp ⟨hem, fun ht1 => ?_⟩
            cases he1 : mres.2.2.emittedAt h t with
            | none => rfl
            | some e =>
              have p2 := hhc_em_pres t ht1 (by simp [he1])
              have heq : e = s.val := Option.some.inj (he1.symm.trans (p2.2.symm.trans hem))
              exact absurd ⟨ht1, heq ▸ he1⟩ hm_em
        · left
          have ho := hother h hk
          rw [ho.2.1] at ht2; rw [ho.2.2.2.2.2.2] at hem
          exact (hms.newly_emitted h t ht2).mp ⟨hem, hnone0⟩

end

end LiftedTreewidth
