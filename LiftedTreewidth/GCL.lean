module

public import LiftedTreewidth.EGLMain2a
public import LiftedTreewidth.Attainment
/-!
# Module 3B: Static-Sort GCL Policy, Main Theorems 2b–2d & `MainTheorem2Spec`

Implements the static-sort grouped subset-absorption close-last merge policy (`gclPolicy`,
holding the largest-`|J|` super-piece for the final closing merge at hub steps), verifies
`GCLExecution` via `buildEGL_gcl`, and proves:
- **Main Theorem 2b (`mainTheorem2b_gcl`):** exact small-`w` and lower-regime `GCL` bounds;
- **Main Theorem 2c (`mainTheorem2c_ge2`, `mainTheorem2c_one`):** complete attainment
  phase-transition dichotomy (`w ≥ k + 2` for `k ≥ 2`, `w ≥ 1` for `k = 1`);
- **Main Theorem 2d (`mainTheorem2d_barrier`):** exact `TreewidthEq localBarrierGraph 8`,
  `critHubStepInstance.Valid`, `elimWidth = 4`, universal `Alg1Execution` lower bound `≥ 8`,
  and `GCLExecution` upper bound `= 8`;
- **`mainTheorem2_proof : MainTheorem2Spec`.**
-/

namespace LiftedTreewidth

@[expose] public section

open SimpleGraph

/-! ### 1. Static-Sort Grouped Subset-Absorption Close-Last Policy (`gclPolicy`) -/

/-- Boundary inclusion is equivalent to simultaneous variable-part and hub-part inclusion. -/
theorem boundary_subset_iff_parts {V K : Type*} [DecidableEq V] [DecidableEq K]
    (B₁ B₂ : Finset (V ⊕ K)) :
    B₁ ⊆ B₂ ↔ varPart B₁ ⊆ varPart B₂ ∧ hubPart B₁ ⊆ hubPart B₂ := by
  constructor
  · intro h
    exact ⟨fun v hv => mem_varPart_iff.mpr (h (mem_varPart_iff.mp hv)),
      fun k hk => mem_hubPart_iff.mpr (h (mem_hubPart_iff.mp hk))⟩
  · rintro ⟨hv, hh⟩ x hx
    cases x with
    | inl v => exact mem_varPart_iff.mp (hv (mem_varPart_iff.mpr hx))
    | inr k => exact mem_hubPart_iff.mp (hh (mem_hubPart_iff.mpr hx))

/-- Deduplicate a list of pieces by `.boundary` (retaining the last occurrence of each boundary). -/
def dedupByBoundary {V K : Type*} [DecidableEq V] [DecidableEq K] :
    List (RawPiece V K) → List (RawPiece V K)
  | [] => []
  | p :: rest =>
      if rest.any (fun q => decide (q.boundary = p.boundary)) then dedupByBoundary rest
      else p :: dedupByBoundary rest

theorem dedupByBoundary_subset {V K : Type*} [DecidableEq V] [DecidableEq K]
    (l : List (RawPiece V K)) : ∀ q ∈ dedupByBoundary l, q ∈ l := by
  induction l with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    intro q hq
    dsimp only [dedupByBoundary] at hq
    split_ifs at hq
    · exact List.mem_cons_of_mem _ (ih q hq)
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih q hq')

theorem dedupByBoundary_exists_eq {V K : Type*} [DecidableEq V] [DecidableEq K]
    (l : List (RawPiece V K)) : ∀ p ∈ l, ∃ q ∈ dedupByBoundary l, q.boundary = p.boundary := by
  induction l with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    intro x hx
    dsimp only [dedupByBoundary]
    rcases List.mem_cons.mp hx with rfl | hx'
    · split_ifs with hany
      · rcases List.any_eq_true.mp hany with ⟨q₀, hq₀, hbeq⟩
        rcases ih q₀ hq₀ with ⟨q, hq, hbq⟩
        exact ⟨q, hq, hbq.trans (of_decide_eq_true hbeq)⟩
      · exact ⟨x, List.mem_cons_self, rfl⟩
    · split_ifs
      · exact ih x hx'
      · rcases ih x hx' with ⟨q, hq, hbq⟩
        exact ⟨q, List.mem_cons_of_mem _ hq, hbq⟩

theorem dedupByBoundary_pairwise_ne {V K : Type*} [DecidableEq V] [DecidableEq K]
    (l : List (RawPiece V K)) : (dedupByBoundary l).Pairwise (fun a b => a.boundary ≠ b.boundary) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons p rest ih =>
    dsimp only [dedupByBoundary]
    split_ifs with hany
    · exact ih
    · refine List.pairwise_cons.mpr ⟨fun q hq hEq => ?_, ih⟩
      have hq_rest : q ∈ rest := dedupByBoundary_subset rest q hq
      have htrue : rest.any (fun r => decide (r.boundary = p.boundary)) = true :=
        List.any_eq_true.mpr ⟨q, hq_rest, decide_eq_true hEq.symm⟩
      exact hany htrue

/-- Insertion sort descending by `(hubPart p.boundary).card`. -/
def insertByHubDesc {V K : Type*} [DecidableEq V] [DecidableEq K]
    (x : RawPiece V K) : List (RawPiece V K) → List (RawPiece V K)
  | [] => [x]
  | y :: ys =>
      if (hubPart y.boundary).card ≤ (hubPart x.boundary).card then x :: y :: ys
      else y :: insertByHubDesc x ys

def sortByHubDesc {V K : Type*} [DecidableEq V] [DecidableEq K] :
    List (RawPiece V K) → List (RawPiece V K)
  | [] => []
  | x :: xs => insertByHubDesc x (sortByHubDesc xs)

theorem insertByHubDesc_perm {V K : Type*} [DecidableEq V] [DecidableEq K]
    (x : RawPiece V K) (ys : List (RawPiece V K)) : (insertByHubDesc x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    dsimp only [insertByHubDesc]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem sortByHubDesc_perm {V K : Type*} [DecidableEq V] [DecidableEq K]
    (xs : List (RawPiece V K)) : (sortByHubDesc xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertByHubDesc_perm x _).trans (ih.cons x)

theorem insertByHubDesc_pairwise {V K : Type*} [DecidableEq V] [DecidableEq K]
    (x : RawPiece V K) {ys : List (RawPiece V K)}
    (hys : ys.Pairwise (fun a b => (hubPart b.boundary).card ≤ (hubPart a.boundary).card)) :
    (insertByHubDesc x ys).Pairwise (fun a b => (hubPart b.boundary).card ≤ (hubPart a.boundary).card) := by
  induction ys with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    rcases List.pairwise_cons.mp hys with ⟨hy, hys'⟩
    dsimp only [insertByHubDesc]
    split_ifs with hle
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy, hys'⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hle
      · exact (hy z hz').trans hle
    · refine List.pairwise_cons.mpr ⟨?_, ih hys'⟩
      intro z hz
      have hz' := (insertByHubDesc_perm x ys).subset hz
      rcases List.mem_cons.mp hz' with rfl | hzm
      · omega
      · exact hy z hzm

theorem sortByHubDesc_pairwise {V K : Type*} [DecidableEq V] [DecidableEq K]
    (xs : List (RawPiece V K)) :
    (sortByHubDesc xs).Pairwise (fun a b => (hubPart b.boundary).card ≤ (hubPart a.boundary).card) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertByHubDesc_pairwise x ih

/-- Maximal boundary-distinct super-pieces of `adjPs`, statically sorted descending by `|hubPart|`. -/
def gclSupers {V K : Type*} [DecidableEq V] [DecidableEq K]
    (adjPs : List (RawPiece V K)) : List (RawPiece V K) :=
  let maxAll := adjPs.filter (fun p =>
    decide (∀ q ∈ adjPs, p.boundary ⊆ q.boundary → q.boundary ⊆ p.boundary))
  sortByHubDesc (dedupByBoundary maxAll)

/-- Complete specification of `gclSupers adjPs`. -/
theorem gclSupers_spec {V K : Type*} [DecidableEq V] [DecidableEq K]
    (adjPs : List (RawPiece V K)) :
    let supers := gclSupers adjPs
    (∀ s ∈ supers, s ∈ adjPs) ∧
    supers.Pairwise (fun a b => (hubPart b.boundary).card ≤ (hubPart a.boundary).card) ∧
    (∀ p ∈ adjPs, ∃ s ∈ supers, p.boundary ⊆ s.boundary) ∧
    supers.Pairwise (fun a b => ¬ (a.boundary ⊆ b.boundary) ∧ ¬ (b.boundary ⊆ a.boundary)) := by
  classical
  let maxAll := adjPs.filter (fun p =>
    decide (∀ q ∈ adjPs, p.boundary ⊆ q.boundary → q.boundary ⊆ p.boundary))
  have hperm : (gclSupers adjPs).Perm (dedupByBoundary maxAll) := sortByHubDesc_perm _
  have hmem_max : ∀ s ∈ gclSupers adjPs, s ∈ maxAll := fun s hs =>
    dedupByBoundary_subset maxAll s (hperm.subset hs)
  refine ⟨fun s hs => (List.mem_filter.mp (hmem_max s hs)).1,
    sortByHubDesc_pairwise _, ?_, ?_⟩
  · intro p hp
    let S : Finset (Finset (V ⊕ K)) := (adjPs.map RawPiece.boundary).toFinset.filter (fun B => p.boundary ⊆ B)
    have hS : S.Nonempty := ⟨p.boundary, Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩), Finset.Subset.rfl⟩⟩
    obtain ⟨Bmax, hBmax, hmax_card⟩ := S.exists_max_image Finset.card hS
    rcases Finset.mem_filter.mp hBmax with ⟨hB_in, hp_sub⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hB_in) with ⟨q₀, hq₀_adj, hq₀_eq⟩
    have hq₀_max : q₀ ∈ maxAll := by
      refine List.mem_filter.mpr ⟨hq₀_adj, decide_eq_true (fun q hq hsub => ?_)⟩
      have hq_S : q.boundary ∈ S := Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩), hp_sub.trans (hq₀_eq ▸ hsub)⟩
      have hle : q.boundary.card ≤ q₀.boundary.card := hq₀_eq ▸ hmax_card q.boundary hq_S
      exact (Finset.eq_of_subset_of_card_le hsub hle).symm.subset
    rcases dedupByBoundary_exists_eq maxAll q₀ hq₀_max with ⟨s, hs_dd, hs_eq⟩
    exact ⟨s, hperm.symm.subset hs_dd, hs_eq.symm ▸ (hq₀_eq ▸ hp_sub)⟩
  · have hpw_ne : (gclSupers adjPs).Pairwise (fun a b => a.boundary ≠ b.boundary) :=
      (hperm.pairwise_iff (fun {_ _} h => h.symm)).mpr (dedupByBoundary_pairwise_ne maxAll)
    refine hpw_ne.imp_of_mem fun {a b} ha hb hne => ?_
    have hma := of_decide_eq_true (List.mem_filter.mp (hmem_max a ha)).2
    have hmb := of_decide_eq_true (List.mem_filter.mp (hmem_max b hb)).2
    have ha_adj := (List.mem_filter.mp (hmem_max a ha)).1
    have hb_adj := (List.mem_filter.mp (hmem_max b hb)).1
    exact ⟨fun hab => hne (Finset.Subset.antisymm hab (hma b hb_adj hab)),
      fun hba => hne (Finset.Subset.antisymm (hmb a ha_adj hba) hba)⟩

/-- Partition `rem` into disjoint buckets assigned to the first containing super-piece in `supers`. -/
def partitionBySupers {V K : Type*} [DecidableEq V] [DecidableEq K] :
    List (RawPiece V K) → List (RawPiece V K) → List (RawPiece V K × List (RawPiece V K))
  | [], _ => []
  | [s], rem => [(s, rem)]
  | s :: s' :: ss, rem =>
      (s, rem.filter (fun p => decide (p.boundary ⊆ s.boundary))) ::
      partitionBySupers (s' :: ss) (rem.filter (fun p => decide (¬ p.boundary ⊆ s.boundary)))

theorem filter_append_filter_not_perm {α : Type*} (p : α → Prop) [DecidablePred p] (l : List α) :
    (l.filter (fun x => decide (p x)) ++ l.filter (fun x => decide (¬ p x))).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    by_cases hx : p x
    · simp only [List.filter_cons, decide_eq_true hx, ↓reduceIte, decide_eq_false (not_not.mpr hx),
        Bool.false_eq_true, List.cons_append]
      exact ih.cons x
    · simp only [List.filter_cons, decide_eq_false hx, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true hx]
      exact List.perm_middle.trans (ih.cons x)

theorem partitionBySupers_flatten_perm {V K : Type*} [DecidableEq V] [DecidableEq K]
    (supers rem : List (RawPiece V K)) (hne : supers ≠ []) :
    ((partitionBySupers supers rem).flatMap Prod.snd).Perm rem := by
  induction supers generalizing rem with
  | nil => exact absurd rfl hne
  | cons s ss ih =>
    cases ss with
    | nil => simp [partitionBySupers]
    | cons s' ss' =>
      simp only [partitionBySupers, List.flatMap_cons]
      have hih := ih (rem.filter (fun p => decide (¬ p.boundary ⊆ s.boundary))) (List.cons_ne_nil _ _)
      exact (hih.append_left _).trans (filter_append_filter_not_perm (fun p => p.boundary ⊆ s.boundary) rem)

theorem partitionBySupers_spec {V K : Type*} [DecidableEq V] [DecidableEq K]
    (supers rem : List (RawPiece V K))
    (hsub : ∀ s ∈ supers, s ∈ rem)
    (hcov : ∀ p ∈ rem, ∃ s ∈ supers, p.boundary ⊆ s.boundary)
    (hanti : supers.Pairwise (fun a b => ¬ (a.boundary ⊆ b.boundary) ∧ ¬ (b.boundary ⊆ a.boundary))) :
    (partitionBySupers supers rem).map Prod.fst = supers ∧
    ∀ sb ∈ partitionBySupers supers rem, sb.1 ∈ sb.2 ∧ ∀ p ∈ sb.2, p.boundary ⊆ sb.1.boundary := by
  induction supers generalizing rem with
  | nil => simp [partitionBySupers]
  | cons s ss ih =>
    cases ss with
    | nil =>
      refine ⟨rfl, fun sb hsb => ?_⟩
      simp only [partitionBySupers, List.mem_singleton] at hsb; subst hsb
      refine ⟨hsub s List.mem_cons_self, fun p hp => ?_⟩
      rcases hcov p hp with ⟨s', hs', hps'⟩
      rw [List.mem_singleton] at hs'; exact hs' ▸ hps'
    | cons s' ss' =>
      rcases List.pairwise_cons.mp hanti with ⟨hs_anti, hss_anti⟩
      let rem' := rem.filter (fun p => decide (¬ p.boundary ⊆ s.boundary))
      have hsub' : ∀ t ∈ s' :: ss', t ∈ rem' := fun t ht =>
        List.mem_filter.mpr ⟨hsub t (List.mem_cons_of_mem _ ht), decide_eq_true (hs_anti t ht).2⟩
      have hcov' : ∀ p ∈ rem', ∃ t ∈ s' :: ss', p.boundary ⊆ t.boundary := by
        intro p hp
        rcases List.mem_filter.mp hp with ⟨hp_rem, hnot⟩
        rcases hcov p hp_rem with ⟨t, ht, hpt⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact absurd hpt (of_decide_eq_true hnot)
        · exact ⟨t, ht', hpt⟩
      rcases ih rem' hsub' hcov' hss_anti with ⟨hfst, hmem⟩
      refine ⟨by dsimp only [partitionBySupers, List.map_cons]; exact congrArg (List.cons s) hfst, fun sb hsb => ?_⟩
      simp only [partitionBySupers, List.mem_cons] at hsb
      rcases hsb with rfl | hsb'
      · refine ⟨List.mem_filter.mpr ⟨hsub s List.mem_cons_self, decide_eq_true Finset.Subset.rfl⟩,
          fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2⟩
      · exact hmem sb hsb'

/-- Build a subset-absorption left-fold tree rooted at super-piece `s` over bucket `bs`. -/
noncomputable def buildBucketTree {V K : Type*} [DecidableEq V] [DecidableEq K]
    (s : RawPiece V K) (bs : List (RawPiece V K)) (hne : bs ≠ []) : MergeTree (RawPiece V K) := by
  classical
  exact if s ∈ bs then foldLeftTree s (bs.erase s)
    else match bs, hne with | p :: rest, _ => foldLeftTree p rest

theorem buildBucketTree_leaves_perm {V K : Type*} [DecidableEq V] [DecidableEq K]
    (s : RawPiece V K) (bs : List (RawPiece V K)) (hne : bs ≠ []) :
    (buildBucketTree s bs hne).leaves.Perm bs := by
  classical
  dsimp only [buildBucketTree]
  split_ifs with hs
  · rw [foldLeftTree_leaves]; exact (List.perm_cons_erase hs).symm
  · cases bs with
    | nil => exact absurd rfl hne
    | cons p rest => rw [foldLeftTree_leaves]

/-- Left-fold binary combination of nonempty `MergeTree`s. -/
def foldMergeTrees {α : Type*} (t : MergeTree α) (rest : List (MergeTree α)) : MergeTree α :=
  rest.foldl MergeTree.node t

theorem foldMergeTrees_leaves {α : Type*} (t : MergeTree α) (rest : List (MergeTree α)) :
    (foldMergeTrees t rest).leaves = t.leaves ++ rest.flatMap MergeTree.leaves := by
  induction rest generalizing t with
  | nil => simp [foldMergeTrees]
  | cons u us ih =>
    simp only [foldMergeTrees, List.foldl_cons, List.flatMap_cons]
    have := ih (MergeTree.node t u)
    simpa [foldMergeTrees, MergeTree.leaves, List.append_assoc] using this

/-- Combine bucket trees: standard left-fold at variable steps; hold largest-`|J|` bucket `t₀`
for the VERY LAST closing merge at hub steps. -/
def combineGCLTrees {V K : Type*} (v : V ⊕ K) :
    List (MergeTree (RawPiece V K)) → MergeTree (RawPiece V K) → MergeTree (RawPiece V K)
  | [], fallback => fallback
  | [t₀], _ => t₀
  | t₀ :: t₁ :: rest, _ =>
      match v with
      | Sum.inl _ => foldMergeTrees (MergeTree.node t₀ t₁) rest
      | Sum.inr _ => MergeTree.node (foldMergeTrees t₁ rest) t₀

theorem combineGCLTrees_leaves_perm {V K : Type*} (v : V ⊕ K)
    (ts : List (MergeTree (RawPiece V K))) (fallback : MergeTree (RawPiece V K)) (hne : ts ≠ []) :
    (combineGCLTrees v ts fallback).leaves.Perm (ts.flatMap MergeTree.leaves) := by
  cases ts with
  | nil => exact absurd rfl hne
  | cons t₀ ts' =>
    cases ts' with
    | nil => simp [combineGCLTrees]
    | cons t₁ rest =>
      cases v with
      | inl _ => simp [combineGCLTrees, foldMergeTrees_leaves, MergeTree.leaves, List.append_assoc]
      | inr _ =>
        simp only [combineGCLTrees, MergeTree.leaves, foldMergeTrees_leaves, List.flatMap_cons]
        exact List.perm_append_comm

/-- Bucket trees produced from `gclSupers adjPs` and `partitionBySupers`. -/
noncomputable def gclBucketTrees {V K : Type*} [DecidableEq V] [DecidableEq K]
    (adjPs : List (RawPiece V K)) : List (MergeTree (RawPiece V K)) :=
  (partitionBySupers (gclSupers adjPs) adjPs).filterMap fun sb =>
    match sb.2 with
    | [] => none
    | p :: rest => some (buildBucketTree sb.1 (p :: rest) (List.cons_ne_nil p rest))

/-- **Static-sort grouped subset-absorption close-last `MergePolicy` (`gclPolicy`).** -/
noncomputable def gclPolicy (V K : Type*) [DecidableEq V] [DecidableEq K] : MergePolicy V K where
  closeAtHub := true
  buildTree := fun v adjPs hne =>
    let fallback := match adjPs, hne with | p :: rest, _ => foldLeftTree p rest
    combineGCLTrees v (gclBucketTrees adjPs) fallback
  leaves_perm := fun v adjPs hne => by
    have hsp := gclSupers_spec adjPs
    have hsup_ne : gclSupers adjPs ≠ [] := by
      cases adjPs with
      | nil => exact absurd rfl hne
      | cons p _ =>
        rcases hsp.2.2.1 p List.mem_cons_self with ⟨s, hs, _⟩
        intro hnil; rw [hnil] at hs; cases hs
    have hpart := partitionBySupers_spec (gclSupers adjPs) adjPs hsp.1 hsp.2.2.1 hsp.2.2.2
    have hnon : ∀ sb ∈ partitionBySupers (gclSupers adjPs) adjPs, sb.2 ≠ [] := fun sb hsb hnil => by
      have hs := (hpart.2 sb hsb).1; rw [hnil] at hs; cases hs
    have hbt_ne : gclBucketTrees adjPs ≠ [] := by
      cases hp : partitionBySupers (gclSupers adjPs) adjPs with
      | nil =>
        have := hpart.1; rw [hp] at this; exact absurd this.symm hsup_ne
      | cons sb rest =>
        have hne_sb := hnon sb (hp ▸ List.mem_cons_self)
        cases hbs : sb.2 with
        | nil => exact absurd hbs hne_sb
        | cons p ps =>
          dsimp only [gclBucketTrees]; rw [hp, List.filterMap_cons]
          simp only [hbs, ne_eq, reduceCtorEq, not_false_eq_true]
    have hflat_perm : ((gclBucketTrees adjPs).flatMap MergeTree.leaves).Perm
        ((partitionBySupers (gclSupers adjPs) adjPs).flatMap Prod.snd) := by
      suffices h : ∀ l : List (RawPiece V K × List (RawPiece V K)), (∀ sb ∈ l, sb.2 ≠ []) →
          ((l.filterMap fun sb => match sb.2 with
            | [] => none | p :: rest => some (buildBucketTree sb.1 (p :: rest) (List.cons_ne_nil p rest))).flatMap
            MergeTree.leaves).Perm (l.flatMap Prod.snd) from h _ hnon
      intro l hl
      induction l with
      | nil => exact List.Perm.refl _
      | cons sb rest ih =>
        have hne_sb := hl sb List.mem_cons_self
        have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        rcases sb with ⟨s, bs⟩
        cases bs with
        | nil => exact absurd rfl hne_sb
        | cons p ps =>
          simp only [List.filterMap_cons, List.flatMap_cons]
          exact (buildBucketTree_leaves_perm s (p :: ps) (List.cons_ne_nil p ps)).append ih'
    exact (combineGCLTrees_leaves_perm v _ _ hbt_ne).trans
      (hflat_perm.trans (partitionBySupers_flatten_perm _ _ hsup_ne))

/-- Super-piece paired bucket trees matching `gclBucketTrees`. -/
noncomputable def gclSuperBucketTrees {V K : Type*} [DecidableEq V] [DecidableEq K]
    (adjPs : List (RawPiece V K)) : List (RawPiece V K × MergeTree (RawPiece V K)) :=
  (partitionBySupers (gclSupers adjPs) adjPs).filterMap fun sb =>
    match sb.2 with
    | [] => none
    | p :: rest => some (sb.1, buildBucketTree sb.1 (p :: rest) (List.cons_ne_nil p rest))

/-- `gclPolicy` produces a certified `GCLExecution` on every valid instance and ordering `π`. -/
theorem gclPolicy_exec {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K)) :
    GCLExecution I π (finalizeLifting I hI π (gclPolicy V K))
      (finalizeOrdering I hI π (gclPolicy V K)) := by
  refine buildEGL_gcl I hI π (gclPolicy V K) rfl fun s hne => ?_
  let adjPs := (runRawEGLState I π (gclPolicy V K) s.val).1.filter (fun p => π s ∈ p.boundary)
  have hsp := gclSupers_spec adjPs
  have hsup_ne : gclSupers adjPs ≠ [] := by
    cases hadj : adjPs with
    | nil => exact absurd hadj hne
    | cons p _ =>
      rcases hsp.2.2.1 p (hadj ▸ List.mem_cons_self) with ⟨q, hq, _⟩
      intro hnil; rw [hadj, hnil] at hq; cases hq
  have hpart := partitionBySupers_spec (gclSupers adjPs) adjPs hsp.1 hsp.2.2.1 hsp.2.2.2
  have hnon : ∀ sb ∈ partitionBySupers (gclSupers adjPs) adjPs, sb.2 ≠ [] := fun sb hsb hnil => by
    have hs := (hpart.2 sb hsb).1; rw [hnil] at hs; cases hs
  have hfst : ∀ l : List (RawPiece V K × List (RawPiece V K)), (∀ sb ∈ l, sb.2 ≠ []) →
      (l.filterMap fun sb => match sb.2 with
        | [] => none
        | p :: rest => some (sb.1, buildBucketTree sb.1 (p :: rest) (List.cons_ne_nil p rest))).map
        Prod.fst = l.map Prod.fst := by
    intro l hl
    induction l with
    | nil => rfl
    | cons sb rest ih =>
      have hne_sb := hl sb List.mem_cons_self
      rcases sb with ⟨q, bs⟩
      cases bs with
      | nil => exact absurd rfl hne_sb
      | cons p ps =>
        simp only [List.filterMap_cons, List.map_cons]
        exact congrArg (List.cons q) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
  have hsnd : ∀ l : List (RawPiece V K × List (RawPiece V K)),
      (l.filterMap fun sb => match sb.2 with
        | [] => none
        | p :: rest => some (sb.1, buildBucketTree sb.1 (p :: rest) (List.cons_ne_nil p rest))).map
        Prod.snd =
      l.filterMap fun sb => match sb.2 with
        | [] => none
        | p :: rest => some (buildBucketTree sb.1 (p :: rest) (List.cons_ne_nil p rest)) := by
    intro l
    induction l with
    | nil => rfl
    | cons sb rest ih =>
      rcases sb with ⟨q, bs⟩
      cases bs with
      | nil => simpa [List.filterMap_cons] using ih
      | cons p ps => simp only [List.filterMap_cons, List.map_cons, ih]
  have hflat : ∀ l : List (RawPiece V K × List (RawPiece V K)), (∀ sb ∈ l, sb.2 ≠ []) →
      ((l.filterMap fun sb => match sb.2 with
        | [] => none
        | p :: rest => some (sb.1, buildBucketTree sb.1 (p :: rest) (List.cons_ne_nil p rest))).flatMap
        fun sb => sb.2.leaves).Perm (l.flatMap Prod.snd) := by
    intro l hl
    induction l with
    | nil => exact List.Perm.refl _
    | cons sb rest ih =>
      have hne_sb := hl sb List.mem_cons_self
      rcases sb with ⟨q, bs⟩
      cases bs with
      | nil => exact absurd rfl hne_sb
      | cons p ps =>
        simp only [List.filterMap_cons, List.flatMap_cons]
        exact (buildBucketTree_leaves_perm q (p :: ps) (List.cons_ne_nil p ps)).append
          (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
  have hmap_fst : (gclSuperBucketTrees adjPs).map Prod.fst = gclSupers adjPs :=
    (hfst _ hnon).trans hpart.1
  have hmap_snd : (gclSuperBucketTrees adjPs).map Prod.snd = gclBucketTrees adjPs := hsnd _
  have hbts_ne : gclSuperBucketTrees adjPs ≠ [] := fun hnil => by
    have := hmap_fst; rw [hnil, List.map_nil] at this; exact hsup_ne this.symm
  refine ⟨gclSuperBucketTrees adjPs, hbts_ne,
    (hflat _ hnon).trans (partitionBySupers_flatten_perm _ _ hsup_ne),
    hmap_fst ▸ hsp.2.1, ?_, ?_, ?_⟩
  · intro sb hsb
    rcases List.mem_filterMap.mp hsb with ⟨raw, hraw, hsome⟩
    rcases raw with ⟨q, bs⟩
    cases bs with
    | nil => cases hsome
    | cons p ps =>
      have hsb_eq : (q, buildBucketTree q (p :: ps) (List.cons_ne_nil p ps)) = sb :=
        Option.some.inj hsome
      subst hsb_eq
      have hperm_b := buildBucketTree_leaves_perm q (p :: ps) (List.cons_ne_nil p ps)
      have hspec_b := hpart.2 (q, p :: ps) hraw
      exact ⟨hperm_b.mem_iff.mpr hspec_b.1, fun x hx =>
        (boundary_subset_iff_parts x.boundary q.boundary).mp (hspec_b.2 x (hperm_b.subset hx))⟩
  · intro _
    rw [hmap_fst]
    exact hsp.2.2.2.imp fun {a b} ⟨hab, hba⟩ =>
      ⟨fun h => hab ((boundary_subset_iff_parts a.boundary b.boundary).mpr h),
       fun h => hba ((boundary_subset_iff_parts b.boundary a.boundary).mpr h)⟩
  · cases hbts : gclSuperBucketTrees adjPs with
    | nil => exact absurd hbts hbts_ne
    | cons sb₀ rest =>
      cases rest with
      | nil =>
        have hbt_eq : gclBucketTrees adjPs = [sb₀.2] := by
          rw [← hmap_snd, hbts]; rfl
        have hcomb : ∀ (v : V ⊕ K) (fb : MergeTree (RawPiece V K)),
            combineGCLTrees v (gclBucketTrees adjPs) fb = sb₀.2 := fun v fb => by rw [hbt_eq]; rfl
        exact hcomb (π s) _
      | cons sb₁ tail =>
        have hbt_eq : gclBucketTrees adjPs = sb₀.2 :: sb₁.2 :: tail.map Prod.snd := by
          rw [← hmap_snd, hbts]; rfl
        have hcomb : ∀ (v : V ⊕ K) (fb : MergeTree (RawPiece V K)),
            match v with
            | Sum.inl _ => combineGCLTrees v (gclBucketTrees adjPs) fb =
                (tail.map Prod.snd).foldl MergeTree.node (MergeTree.node sb₀.2 sb₁.2)
            | Sum.inr _ => combineGCLTrees v (gclBucketTrees adjPs) fb =
                MergeTree.node ((tail.map Prod.snd).foldl MergeTree.node sb₁.2) sb₀.2 := by
          intro v fb; rw [hbt_eq]; cases v <;> rfl
        exact hcomb (π s) _

/-! ### 2. Antichain Combinatorics & Main Theorem 2b (`GCL` Bounds) -/

/-- No `3` pairwise incomparable subsets exist inside a set of size `≤ 2`. -/
theorem no_three_incomparable_of_card_le_two {α : Type*} [DecidableEq α]
    {S : Finset α} (hS : S.card ≤ 2) {A : Fin 3 → Finset α}
    (hsub : ∀ i, A i ⊆ S) (hanti : ∀ i j, i ≠ j → ¬ A i ⊆ A j) : False := by
  have hcard1 : ∀ i : Fin 3, (A i).card = 1 := by
    intro i
    have hlt : (A i).card < S.card := by
      have hle := Finset.card_le_card (hsub i)
      by_contra hge
      have heq : A i = S := Finset.eq_of_subset_of_card_le (hsub i) (by omega)
      let j : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
      have hne : j ≠ i := fun h => by have := congrArg Fin.val h; dsimp only [j] at this; omega
      exact hanti j i hne (heq ▸ hsub j)
    have hpos : 0 < (A i).card := by
      by_contra h0
      have heq : A i = ∅ := Finset.card_eq_zero.mp (by omega)
      let j : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
      have hne : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [j] at this; omega
      exact hanti i j hne (heq ▸ Finset.empty_subset _)
    omega
  have hex : ∀ i : Fin 3, ∃ x ∈ S, A i = {x} := fun i => by
    rcases Finset.card_eq_one.mp (hcard1 i) with ⟨x, hx⟩
    exact ⟨x, hsub i (hx ▸ Finset.mem_singleton_self x), hx⟩
  let f : Fin 3 → α := fun i => (hex i).choose
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    have h1 := (hex i).choose_spec.2
    have h2 := (hex j).choose_spec.2
    have heq : A i = A j := h1.trans ((congrArg singleton hij).trans h2.symm)
    exact hanti i j hne (heq ▸ Finset.Subset.rfl)
  have hle : 3 ≤ S.card := by
    have := Finset.card_le_card (show Finset.univ.image f ⊆ S from fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact (hex i).choose_spec.1)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at this; exact this
  omega

/-- **3-Chain Sperner Lemma:** no `4` pairwise incomparable subsets exist inside a set of size `≤ 3`. -/
theorem no_four_incomparable_of_card_le_three {α : Type*} [DecidableEq α]
    {S : Finset α} (hS : S.card ≤ 3) {A : Fin 4 → Finset α}
    (hsub : ∀ i, A i ⊆ S) (hanti : ∀ i j, i ≠ j → ¬ A i ⊆ A j) : False := by
  have hcard12 : ∀ i : Fin 4, (A i).card = 1 ∨ (A i).card = 2 := by
    intro i
    have hlt : (A i).card < S.card := by
      have hle := Finset.card_le_card (hsub i)
      by_contra hge
      have heq : A i = S := Finset.eq_of_subset_of_card_le (hsub i) (by omega)
      let j : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
      have hne : j ≠ i := fun h => by have := congrArg Fin.val h; dsimp only [j] at this; omega
      exact hanti j i hne (heq ▸ hsub j)
    have hpos : 0 < (A i).card := by
      by_contra h0
      have heq : A i = ∅ := Finset.card_eq_zero.mp (by omega)
      let j : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
      have hne : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [j] at this; omega
      exact hanti i j hne (heq ▸ Finset.empty_subset _)
    omega
  have herase_of_2 : ∀ i : Fin 4, (A i).card = 2 → ∃ y ∈ S, A i = S.erase y := by
    intro i hc2
    have hS3 : S.card = 3 := by
      have hle := Finset.card_le_card (hsub i)
      by_contra hne3
      have hS2 : S.card = 2 := by omega
      have heq : A i = S := Finset.eq_of_subset_of_card_le (hsub i) (by omega)
      let j : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
      have hne : j ≠ i := fun h => by have := congrArg Fin.val h; dsimp only [j] at this; omega
      exact hanti j i hne (heq ▸ hsub j)
    have hdiff : (S \ A i).card = 1 := by
      rw [Finset.card_sdiff_of_subset (hsub i)]; omega
    rcases Finset.card_eq_one.mp hdiff with ⟨y, hy⟩
    have hyS : y ∈ S := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).1
    refine ⟨y, hyS, ?_⟩
    ext z; simp only [Finset.mem_erase]
    constructor
    · intro hz
      refine ⟨fun hzy => ?_, hsub i hz⟩
      subst hzy; exact (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self z)).2 hz
    · rintro ⟨hne, hzS⟩
      by_contra hnz
      have hz_d : z ∈ S \ A i := Finset.mem_sdiff.mpr ⟨hzS, hnz⟩
      rw [hy, Finset.mem_singleton] at hz_d; exact hne hz_d
  by_cases hmix : ∃ i j : Fin 4, (A i).card = 1 ∧ (A j).card = 2
  · rcases hmix with ⟨i, j, hi1, hj2⟩
    rcases Finset.card_eq_one.mp hi1 with ⟨x, hx⟩
    rcases herase_of_2 j hj2 with ⟨y, hyS, hy⟩
    have hij : i ≠ j := fun h => by subst h; omega
    have hxy : x = y := by
      by_contra hne
      apply hanti i j hij
      rw [hx, hy]; intro z hz; rw [Finset.mem_singleton] at hz; subst hz
      exact Finset.mem_erase.mpr ⟨hne, hsub i (hx ▸ Finset.mem_singleton_self z)⟩
    subst hxy
    have hm_ex : ∃ m : Fin 4, m ≠ i ∧ m ≠ j := by
      have : ({i, j} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
      have hne_u : (Finset.univ \ {i, j} : Finset (Fin 4)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]; omega
      rcases hne_u with ⟨m, hm⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hm
      exact ⟨m, hm.1, hm.2⟩
    rcases hm_ex with ⟨m, hmi, hmj⟩
    rcases hcard12 m with hm1 | hm2
    · rcases Finset.card_eq_one.mp hm1 with ⟨x', hx'⟩
      have hx'x : x' = x := by
        by_contra hne
        apply hanti m j hmj
        rw [hx', hy]; intro z hz; rw [Finset.mem_singleton] at hz; subst hz
        exact Finset.mem_erase.mpr ⟨hne, hsub m (hx' ▸ Finset.mem_singleton_self z)⟩
      exact hanti m i hmi (by rw [hx', hx, hx'x])
    · rcases herase_of_2 m hm2 with ⟨y', _, hy'⟩
      have hy'x : y' = x := by
        by_contra hne
        apply hanti i m hmi.symm
        rw [hx, hy']; intro z hz; rw [Finset.mem_singleton] at hz; subst hz
        exact Finset.mem_erase.mpr ⟨Ne.symm hne, hsub i (hx ▸ Finset.mem_singleton_self z)⟩
      exact hanti m j hmj (by rw [hy', hy, hy'x])
  · by_cases hall1 : ∀ i : Fin 4, (A i).card = 1
    · have hex : ∀ i : Fin 4, ∃ x ∈ S, A i = {x} := fun i => by
        rcases Finset.card_eq_one.mp (hall1 i) with ⟨x, hx⟩
        exact ⟨x, hsub i (hx ▸ Finset.mem_singleton_self x), hx⟩
      let f : Fin 4 → α := fun i => (hex i).choose
      have hinj : Function.Injective f := fun i j hij => by
        dsimp only [f] at hij
        by_contra hne
        exact hanti i j hne (by rw [(hex i).choose_spec.2, (hex j).choose_spec.2, hij])
      have hle : 4 ≤ S.card := by
        have := Finset.card_le_card (show Finset.univ.image f ⊆ S from fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact (hex i).choose_spec.1)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at this; exact this
      omega
    · push Not at hall1
      rcases hall1 with ⟨j₀, hj0⟩
      have hj0_2 : (A j₀).card = 2 := (hcard12 j₀).resolve_left hj0
      have hall2 : ∀ i : Fin 4, (A i).card = 2 := fun i =>
        (hcard12 i).resolve_left fun hi1 => hmix ⟨i, j₀, hi1, hj0_2⟩
      let f : Fin 4 → α := fun i => (herase_of_2 i (hall2 i)).choose
      have hinj : Function.Injective f := fun i j hij => by
        dsimp only [f] at hij
        by_contra hne
        exact hanti i j hne (by rw [(herase_of_2 i (hall2 i)).choose_spec.2,
          (herase_of_2 j (hall2 j)).choose_spec.2, hij])
      have hle : 4 ≤ S.card := by
        have := Finset.card_le_card (show Finset.univ.image f ⊆ S from fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact (herase_of_2 i (hall2 i)).choose_spec.1)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at this; exact this
      omega

/-- Unified `GCL` regime predicate covering all bounds of Main Theorem 2b and Main Theorem 2d. -/
def GCLRegime (kCard w B : ℕ) : Prop :=
  (w = 1 ∧ B = 2) ∨
  (w = 2 ∧ B = 3) ∨
  (w = 3 ∧ B = 5) ∨
  (∃ k : ℕ, kCard = k + 2 ∧ w = k + 2 ∧ B = 2 * k + 3) ∨
  (∃ k : ℕ, kCard = k + 2 ∧ w = k + 3 ∧ B = 2 * k + 4) ∨
  (1 ≤ w ∧ B = 2 * w)

theorem buildBucketTree_cost_and_boundary {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    (M_bar : Finset V) (closeH : Option K) (B w : ℕ) (B_out : Finset (V ⊕ K))
    (s : RawPiece V K) (bs : List (RawPiece V K)) (hne : bs ≠ [])
    (hreg : GCLRegime (Fintype.card K) w B) (hBout : B_out.card ≤ w)
    (hM_sub : ∀ hc, closeH = some hc → M_bar ⊆ varPart B_out ∧
      ∀ k ∈ hubPart s.boundary, k ≠ hc → k ∈ hubPart B_out)
    (hs_in : s ∈ bs) (hs_card : s.boundary.card ≤ w) (hs_sub : ∀ p ∈ bs, p.boundary ⊆ s.boundary)
    (hclose_in : ∀ hc, closeH = some hc → ∀ p ∈ bs, Sum.inr hc ∈ p.boundary)
    (hvar_sub : ∀ hc, closeH = some hc → varPart s.boundary ⊆ varPart B_out) :
    (buildBucketTree s bs hne).boundary = s.boundary ∧
    MergeTreeCostLe M_bar closeH B (buildBucketTree s bs hne) := by
  classical
  have hbt_eq : buildBucketTree s bs hne = foldLeftTree s (bs.erase s) := by
    dsimp only [buildBucketTree]; simp only [hs_in, ↓reduceIte]
  rw [hbt_eq]
  have hsub_er : ∀ q ∈ bs.erase s, q.boundary ⊆ s.boundary :=
    fun q hq => hs_sub q (List.mem_of_mem_erase hq)
  have hcl_er : ∀ hc, closeH = some hc → ∀ q ∈ bs.erase s, Sum.inr hc ∈ q.boundary :=
    fun hc hcl q hq => hclose_in hc hcl q (List.mem_of_mem_erase hq)
  have hstep_none : ∀ (q : RawPiece V K), q.boundary ⊆ s.boundary →
      localMergeCost s.boundary q.boundary M_bar none ≤ B := by
    intro q hqs
    dsimp only [localMergeCost]
    split_ifs with hsh
    · exact Nat.zero_le _
    · have hq_le : q.boundary.card ≤ w := (Finset.card_le_card hqs).trans hs_card
      have hu_eq : s.boundary ∪ q.boundary = s.boundary := Finset.union_eq_left.mpr hqs
      have hsh_le_K : (hubPart s.boundary ∩ hubPart q.boundary).card ≤ Fintype.card K := Finset.card_le_univ _
      have hsh_le_w : (hubPart s.boundary ∩ hubPart q.boundary).card ≤ w := by
        calc (hubPart s.boundary ∩ hubPart q.boundary).card
            ≤ (hubPart q.boundary).card := Finset.card_le_card Finset.inter_subset_right
          _ ≤ q.boundary.card := by have := card_eq_card_varPart_add_hubPart q.boundary; omega
          _ ≤ w := hq_le
      rw [hu_eq]
      rcases hreg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hK, rfl, rfl⟩ | ⟨k, hK, rfl, rfl⟩ | ⟨hw1, rfl⟩ <;> omega
  have hstep_some : ∀ (hc : K) (q : RawPiece V K), closeH = some hc →
      q.boundary ⊆ s.boundary → Sum.inr hc ∈ q.boundary →
      localMergeCost s.boundary q.boundary M_bar (some hc) ≤ B := by
    intro hc q hcl hqs hhc_q
    dsimp only [localMergeCost]
    have hhc_sh : hc ∈ hubPart s.boundary ∩ hubPart q.boundary :=
      Finset.mem_inter.mpr ⟨mem_hubPart_iff.mpr (hqs hhc_q), mem_hubPart_iff.mpr hhc_q⟩
    have hsh_ne : hubPart s.boundary ∩ hubPart q.boundary ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨hc, hhc_sh⟩
    simp only [hsh_ne, ↓reduceIte, hhc_sh]
    have hQ12_sub : varPart s.boundary ∪ varPart q.boundary ∪ M_bar ⊆ varPart B_out :=
      Finset.union_subset (Finset.union_subset (hvar_sub hc hcl)
        (((boundary_subset_iff_parts _ _).mp hqs).1.trans (hvar_sub hc hcl))) (hM_sub hc hcl).1
    have hQ2_sub : varPart q.boundary ∪ M_bar ⊆ varPart B_out :=
      Finset.union_subset (((boundary_subset_iff_parts _ _).mp hqs).1.trans (hvar_sub hc hcl)) (hM_sub hc hcl).1
    have hJ12_sub : (hubPart s.boundary ∪ hubPart q.boundary).erase hc ⊆ hubPart B_out := by
      intro k hk
      rcases Finset.mem_erase.mp hk with ⟨hne_hc, hk_u⟩
      have hk_s : k ∈ hubPart s.boundary := by
        rcases Finset.mem_union.mp hk_u with h1 | h2
        · exact h1
        · exact ((boundary_subset_iff_parts _ _).mp hqs).2 h2
      exact (hM_sub hc hcl).2 k hk_s hne_hc
    have hJ2_sub : (hubPart q.boundary).erase hc ⊆ hubPart B_out :=
      (Finset.erase_subset_erase hc ((boundary_subset_iff_parts _ _).mp hqs).2).trans
        (Finset.erase_subset_erase hc Finset.subset_union_left |>.trans hJ12_sub)
    have hB_split := card_eq_card_varPart_add_hubPart B_out
    have h1 : (varPart q.boundary ∪ M_bar).card + ((hubPart q.boundary).erase hc).card ≤ w := by
      have := Finset.card_le_card hQ2_sub; have := Finset.card_le_card hJ2_sub; omega
    have h2 : (varPart s.boundary ∪ varPart q.boundary ∪ M_bar).card +
        ((hubPart s.boundary ∪ hubPart q.boundary).erase hc).card ≤ w := by
      have := Finset.card_le_card hQ12_sub; have := Finset.card_le_card hJ12_sub; omega
    have hsh_er_K : ((hubPart s.boundary ∩ hubPart q.boundary).erase hc).card ≤ Fintype.card K - 1 := by
      have hc1 := Finset.card_erase_of_mem hhc_sh
      have hc2 : (hubPart s.boundary ∩ hubPart q.boundary).card ≤ Fintype.card K := Finset.card_le_univ _
      omega
    have hsh_er_w : ((hubPart s.boundary ∩ hubPart q.boundary).erase hc).card ≤ w - 1 := by
      have hc1 := Finset.card_erase_of_mem hhc_sh
      have hc2 : (hubPart s.boundary ∩ hubPart q.boundary).card ≤ w := by
        calc (hubPart s.boundary ∩ hubPart q.boundary).card
            ≤ (hubPart q.boundary).card := Finset.card_le_card Finset.inter_subset_right
          _ ≤ q.boundary.card := by have := card_eq_card_varPart_add_hubPart q.boundary; omega
          _ ≤ w := (Finset.card_le_card hqs).trans hs_card
      omega
    rcases hreg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hK, rfl, rfl⟩ | ⟨k, hK, rfl, rfl⟩ | ⟨hw1, rfl⟩ <;> omega
  suffices h : ∀ (acc : MergeTree (RawPiece V K)) (xs : List (RawPiece V K)),
      acc.boundary = s.boundary → MergeTreeCostLe M_bar none B acc →
      (∀ q ∈ xs, q.boundary ⊆ s.boundary) →
      (∀ hc, closeH = some hc → ∀ q ∈ xs, Sum.inr hc ∈ q.boundary) →
      (xs.foldl (fun t q => MergeTree.node t (MergeTree.leaf q)) acc).boundary = s.boundary ∧
      MergeTreeCostLe M_bar (if xs = [] then none else closeH) B
        (xs.foldl (fun t q => MergeTree.node t (MergeTree.leaf q)) acc) by
    rcases h (MergeTree.leaf s) (bs.erase s) rfl trivial hsub_er hcl_er with ⟨hbd, hcost⟩
    refine ⟨hbd, ?_⟩
    cases hxs : bs.erase s with
    | nil => exact trivial
    | cons q qs => rw [hxs] at hcost; simpa [foldLeftTree, hxs] using hcost
  intro acc xs
  induction xs generalizing acc with
  | nil => intro hbd hcost _ _; exact ⟨hbd, hcost⟩
  | cons q qs ih =>
    intro hbd hcost hqs hcl_xs
    have hbd' : (MergeTree.node acc (MergeTree.leaf q)).boundary = s.boundary := by
      simp [MergeTree.boundary, hbd, Finset.union_eq_left.mpr (hqs q List.mem_cons_self)]
    cases qs with
    | nil =>
      refine ⟨hbd', hcost, trivial, ?_⟩
      simp only [hbd, MergeTree.boundary]
      cases hcl_eq : closeH with
      | none => exact hstep_none q (hqs q List.mem_cons_self)
      | some hc => exact hstep_some hc q hcl_eq (hqs q List.mem_cons_self) (hcl_xs hc hcl_eq q List.mem_cons_self)
    | cons q' qs' =>
      have hnode_cost : MergeTreeCostLe M_bar none B (MergeTree.node acc (MergeTree.leaf q)) :=
        ⟨hcost, trivial, by simp only [hbd, MergeTree.boundary]; exact hstep_none q (hqs q List.mem_cons_self)⟩
      exact ih (MergeTree.node acc (MergeTree.leaf q)) hbd' hnode_cost
        (fun x hx => hqs x (List.mem_cons_of_mem _ hx))
        (fun hc hcl x hx => hcl_xs hc hcl x (List.mem_cons_of_mem _ hx))

private theorem gcl_close_cost {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    (M_bar : Finset V) (B_out : Finset (V ⊕ K)) (B w : ℕ) (hc : K)
    (hreg : GCLRegime (Fintype.card K) w B) (hBout_card : B_out.card ≤ w)
    (hM_sub_var : M_bar ⊆ varPart B_out)
    (B₁ B₂ : Finset (V ⊕ K))
    (hB1 : B₁ ⊆ insert (Sum.inr hc) B_out) (hB2 : B₂ ⊆ insert (Sum.inr hc) B_out)
    (hB2c : B₂.card ≤ w) (h1h : Sum.inr hc ∈ B₁) (h2h : Sum.inr hc ∈ B₂) :
    localMergeCost B₁ B₂ M_bar (some hc) ≤ B := by
  dsimp only [localMergeCost]
  have hhc_sh : hc ∈ hubPart B₁ ∩ hubPart B₂ := Finset.mem_inter.mpr ⟨mem_hubPart_iff.mpr h1h, mem_hubPart_iff.mpr h2h⟩
  have hsh_ne : hubPart B₁ ∩ hubPart B₂ ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨hc, hhc_sh⟩
  simp only [hsh_ne, ↓reduceIte, hhc_sh]
  have hQ1 : varPart B₁ ⊆ varPart B_out := fun v hv1 => by
    have := hB1 (mem_varPart_iff.mp hv1); simp only [Finset.mem_insert, reduceCtorEq, false_or] at this
    exact mem_varPart_iff.mpr this
  have hQ2 : varPart B₂ ⊆ varPart B_out := fun v hv2 => by
    have := hB2 (mem_varPart_iff.mp hv2); simp only [Finset.mem_insert, reduceCtorEq, false_or] at this
    exact mem_varPart_iff.mpr this
  have hJ12 : (hubPart B₁ ∪ hubPart B₂).erase hc ⊆ hubPart B_out := fun k hk => by
    rcases Finset.mem_erase.mp hk with ⟨hne_hc, hku⟩
    have hk_in : Sum.inr k ∈ insert (Sum.inr hc) B_out := by
      rcases Finset.mem_union.mp hku with h | h
      · exact hB1 (mem_hubPart_iff.mp h)
      · exact hB2 (mem_hubPart_iff.mp h)
    simp only [Finset.mem_insert, Sum.inr.injEq, hne_hc, false_or] at hk_in
    exact mem_hubPart_iff.mpr hk_in
  have hJ2 : (hubPart B₂).erase hc ⊆ hubPart B_out :=
    (Finset.erase_subset_erase hc Finset.subset_union_right).trans hJ12
  have hB_split := card_eq_card_varPart_add_hubPart B_out
  have hc1 : (varPart B₂ ∪ M_bar).card + ((hubPart B₂).erase hc).card ≤ w := by
    have := Finset.card_le_card (Finset.union_subset hQ2 hM_sub_var)
    have := Finset.card_le_card hJ2; omega
  have hc2 : (varPart B₁ ∪ varPart B₂ ∪ M_bar).card + ((hubPart B₁ ∪ hubPart B₂).erase hc).card ≤ w := by
    have := Finset.card_le_card (Finset.union_subset (Finset.union_subset hQ1 hQ2) hM_sub_var)
    have := Finset.card_le_card hJ12; omega
  have hsh_er_K : ((hubPart B₁ ∩ hubPart B₂).erase hc).card ≤ Fintype.card K - 1 := by
    have := Finset.card_erase_of_mem hhc_sh
    have : (hubPart B₁ ∩ hubPart B₂).card ≤ Fintype.card K := Finset.card_le_univ _; omega
  have hsh_er_w : ((hubPart B₁ ∩ hubPart B₂).erase hc).card ≤ w - 1 := by
    have := Finset.card_erase_of_mem hhc_sh
    have : (hubPart B₁ ∩ hubPart B₂).card ≤ w := by
      calc (hubPart B₁ ∩ hubPart B₂).card ≤ (hubPart B₂).card := Finset.card_le_card Finset.inter_subset_right
        _ ≤ B₂.card := by have := card_eq_card_varPart_add_hubPart B₂; omega
        _ ≤ w := hB2c
    omega
  rcases hreg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hK, rfl, rfl⟩ | ⟨k, hK, rfl, rfl⟩ | ⟨hw1, rfl⟩ <;> omega

private theorem gcl_var_super_cost {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    (M_bar : Finset V) (B_out : Finset (V ⊕ K)) (B w : ℕ) (x : V)
    (s₀ s₁ : RawPiece V K) (srest : List (RawPiece V K))
    (hreg : GCLRegime (Fintype.card K) w B) (hBout_card : B_out.card ≤ w)
    (hx_s0 : Sum.inl x ∈ s₀.boundary)
    (hpw_ord : (s₀ :: s₁ :: srest).Pairwise (fun a b => (hubPart b.boundary).card ≤ (hubPart a.boundary).card))
    (hpw_anti : (s₀ :: s₁ :: srest).Pairwise (fun a b => ¬ (a.boundary ⊆ b.boundary) ∧ ¬ (b.boundary ⊆ a.boundary)))
    (B₁ : Finset (V ⊕ K)) (sj : RawPiece V K) (hsj : sj ∈ s₁ :: srest)
    (hB1_sub : B₁ ⊆ insert (Sum.inl x) B_out)
    (hsj_c : sj.boundary.card ≤ w) (hx_sj : Sum.inl x ∈ sj.boundary)
    (hsj_sub : sj.boundary ⊆ insert (Sum.inl x) B_out) :
    localMergeCost B₁ sj.boundary M_bar none ≤ B := by
  dsimp only [localMergeCost]
  split_ifs with hsh
  · exact Nat.zero_le _
  · have hu_c : (B₁ ∪ sj.boundary).card ≤ w + 1 :=
      (Finset.card_le_card (Finset.union_subset hB1_sub hsj_sub)).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hBout_card 1))
    have hJ_le : (hubPart sj.boundary).card ≤ w - 1 := by
      have := card_eq_card_varPart_add_hubPart sj.boundary
      have hx_q : 1 ≤ (varPart sj.boundary).card := Finset.card_pos.mpr ⟨x, mem_varPart_iff.mpr hx_sj⟩
      omega
    have hsh_le_J : (hubPart B₁ ∩ hubPart sj.boundary).card ≤ (hubPart sj.boundary).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hsh_pos : 1 ≤ (hubPart B₁ ∩ hubPart sj.boundary).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hsh)
    have hsh_ne_K : ∀ k : ℕ, Fintype.card K = k + 2 → w = k + 3 →
        (hubPart B₁ ∩ hubPart sj.boundary).card ≤ k + 1 := by
      intro k hK hw3
      by_contra hgt
      have hsh_K : (hubPart B₁ ∩ hubPart sj.boundary).card = Fintype.card K := by
        have : (hubPart B₁ ∩ hubPart sj.boundary).card ≤ Fintype.card K := Finset.card_le_univ _; omega
      have hJ_eq : hubPart sj.boundary = Finset.univ := Finset.eq_univ_of_card _ (by
        have : (hubPart sj.boundary).card ≤ Fintype.card K := Finset.card_le_univ _; omega)
      have hJ0_eq : hubPart s₀.boundary = Finset.univ := Finset.eq_univ_of_card _ (by
        have hord := (List.pairwise_cons.mp hpw_ord).1 sj hsj
        have : (hubPart s₀.boundary).card ≤ Fintype.card K := Finset.card_le_univ _; omega)
      have hQj_eq : varPart sj.boundary = {x} := by
        have hsplit := card_eq_card_varPart_add_hubPart sj.boundary
        rw [hJ_eq, Finset.card_univ] at hsplit
        have h1 : (varPart sj.boundary).card = 1 := by
          have := Finset.card_pos.mpr ⟨x, mem_varPart_iff.mpr hx_sj⟩; omega
        rcases Finset.card_eq_one.mp h1 with ⟨v0, hv0⟩
        have : x = v0 := Finset.mem_singleton.mp (hv0 ▸ mem_varPart_iff.mpr hx_sj)
        exact this ▸ hv0
      have hsub0 : sj.boundary ⊆ s₀.boundary := (boundary_subset_iff_parts _ _).mpr
        ⟨by rw [hQj_eq]; exact Finset.singleton_subset_iff.mpr (mem_varPart_iff.mpr hx_s0), by rw [hJ_eq, hJ0_eq]⟩
      exact ((List.pairwise_cons.mp hpw_anti).1 sj hsj).2 hsub0
    rcases hreg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hK, rfl, rfl⟩ | ⟨k, hK, rfl, rfl⟩ | ⟨hw1, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · have := hsh_ne_K k hK rfl; omega
    · omega

private theorem gcl_hub_nonfinal_cost {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    (M_bar : Finset V) (B_out : Finset (V ⊕ K)) (B w : ℕ) (hc : K)
    (s₀ s₁ : RawPiece V K) (srest : List (RawPiece V K))
    (hreg : GCLRegime (Fintype.card K) w B) (hBout_card : B_out.card ≤ w)
    (hs0_c : s₀.boundary.card ≤ w) (hs1_c : s₁.boundary.card ≤ w)
    (hs0_v : Sum.inr hc ∈ s₀.boundary) (hs1_v : Sum.inr hc ∈ s₁.boundary)
    (hs0_sub : s₀.boundary ⊆ insert (Sum.inr hc) B_out)
    (hs1_sub : s₁.boundary ⊆ insert (Sum.inr hc) B_out)
    (hrest_info : ∀ q ∈ srest, q.boundary.card ≤ w ∧ Sum.inr hc ∈ q.boundary ∧ q.boundary ⊆ insert (Sum.inr hc) B_out)
    (hpw_ord : (s₀ :: s₁ :: srest).Pairwise (fun a b => (hubPart b.boundary).card ≤ (hubPart a.boundary).card))
    (hpw_anti : (s₀ :: s₁ :: srest).Pairwise (fun a b => ¬ (a.boundary ⊆ b.boundary) ∧ ¬ (b.boundary ⊆ a.boundary)))
    (B₁ : Finset (V ⊕ K)) (sj : RawPiece V K) (hsj : sj ∈ srest)
    (hB1_sub : B₁ ⊆ insert (Sum.inr hc) B_out)
    (hlen1 : srest.length = 1 → B₁ = s₁.boundary) :
    localMergeCost B₁ sj.boundary M_bar none ≤ B := by
  dsimp only [localMergeCost]
  split_ifs with hsh
  · exact Nat.zero_le _
  · rcases hrest_info sj hsj with ⟨hsj_c, hsj_v, hsj_sub⟩
    have hu_c : (B₁ ∪ sj.boundary).card ≤ w + 1 :=
      (Finset.card_le_card (Finset.union_subset hB1_sub hsj_sub)).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hBout_card 1))
    have hsh_le_w : (hubPart B₁ ∩ hubPart sj.boundary).card ≤ w := by
      calc (hubPart B₁ ∩ hubPart sj.boundary).card ≤ (hubPart sj.boundary).card := Finset.card_le_card Finset.inter_subset_right
        _ ≤ sj.boundary.card := by have := card_eq_card_varPart_add_hubPart sj.boundary; omega
        _ ≤ w := hsj_c
    have hsh_pos : 1 ≤ (hubPart B₁ ∩ hubPart sj.boundary).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hsh)
    have hsub_er : ∀ p q : RawPiece V K, Sum.inr hc ∈ q.boundary →
        p.boundary.erase (Sum.inr hc) ⊆ q.boundary.erase (Sum.inr hc) → p.boundary ⊆ q.boundary := by
      intro p q hq hsub' u hu
      by_cases huc : u = Sum.inr hc
      · exact huc ▸ hq
      · exact (Finset.mem_erase.mp (hsub' (Finset.mem_erase.mpr ⟨huc, hu⟩))).2
    have h3_anti : w ≤ 2 → False := by
      intro hw2
      let A : Fin 3 → Finset (V ⊕ K) := fun i =>
        match i.val with
        | 0 => s₀.boundary.erase (Sum.inr hc)
        | 1 => s₁.boundary.erase (Sum.inr hc)
        | _ => sj.boundary.erase (Sum.inr hc)
      refine no_three_incomparable_of_card_le_two (S := B_out) (by omega) (A := A) ?_ ?_
      · intro i
        fin_cases i <;> dsimp only [A] <;> intro u hu <;> rcases Finset.mem_erase.mp hu with ⟨hne_u, hu_b⟩
        · have h := hs0_sub hu_b; simp only [Finset.mem_insert, hne_u, false_or] at h; exact h
        · have h := hs1_sub hu_b; simp only [Finset.mem_insert, hne_u, false_or] at h; exact h
        · have h := hsj_sub hu_b; simp only [Finset.mem_insert, hne_u, false_or] at h; exact h
      · have ha01 := (List.pairwise_cons.mp hpw_anti).1 s₁ List.mem_cons_self
        have ha0j := (List.pairwise_cons.mp hpw_anti).1 sj (List.mem_cons_of_mem _ hsj)
        have ha1j := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw_anti).2).1 sj hsj
        intro i j hij
        fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> dsimp only [A]
        · exact fun h => ha01.1 (hsub_er s₀ s₁ hs1_v h)
        · exact fun h => ha0j.1 (hsub_er s₀ sj hsj_v h)
        · exact fun h => ha01.2 (hsub_er s₁ s₀ hs0_v h)
        · exact fun h => ha1j.1 (hsub_er s₁ sj hsj_v h)
        · exact fun h => ha0j.2 (hsub_er sj s₀ hs0_v h)
        · exact fun h => ha1j.2 (hsub_er sj s₁ hs1_v h)
    rcases hreg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hK, rfl, rfl⟩ | ⟨k, hK, rfl, rfl⟩ | ⟨hw1, rfl⟩
    · exact False.elim (h3_anti (by omega))
    · exact False.elim (h3_anti (by omega))
    · have hsrest_len1 : srest.length = 1 := by
        cases hsrest_eq : srest with
        | nil => rw [hsrest_eq] at hsj; cases hsj
        | cons s₂ ss =>
          cases ss with
          | nil => rfl
          | cons s₃ ss' =>
            exfalso
            rcases hrest_info s₂ (by rw [hsrest_eq]; exact List.mem_cons_self) with ⟨_, hs2_v, hs2_sub⟩
            rcases hrest_info s₃ (by rw [hsrest_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self) with ⟨_, hs3_v, hs3_sub⟩
            let A : Fin 4 → Finset (V ⊕ K) := fun i =>
              match i.val with
              | 0 => s₀.boundary.erase (Sum.inr hc)
              | 1 => s₁.boundary.erase (Sum.inr hc)
              | 2 => s₂.boundary.erase (Sum.inr hc)
              | _ => s₃.boundary.erase (Sum.inr hc)
            refine no_four_incomparable_of_card_le_three (S := B_out) hBout_card (A := A) ?_ ?_
            · intro i
              fin_cases i <;> dsimp only [A] <;> intro u hu <;> rcases Finset.mem_erase.mp hu with ⟨hne_u, hu_b⟩
              · have h := hs0_sub hu_b; simp only [Finset.mem_insert, hne_u, false_or] at h; exact h
              · have h := hs1_sub hu_b; simp only [Finset.mem_insert, hne_u, false_or] at h; exact h
              · have h := hs2_sub hu_b; simp only [Finset.mem_insert, hne_u, false_or] at h; exact h
              · have h := hs3_sub hu_b; simp only [Finset.mem_insert, hne_u, false_or] at h; exact h
            · rw [hsrest_eq] at hpw_anti
              have h0 := (List.pairwise_cons.mp hpw_anti).1
              have h1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw_anti).2).1
              have h2 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw_anti).2).2).1
              intro i j hij
              fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> dsimp only [A]
              · exact fun h => (h0 s₁ (by simp)).1 (hsub_er s₀ s₁ hs1_v h)
              · exact fun h => (h0 s₂ (by simp)).1 (hsub_er s₀ s₂ hs2_v h)
              · exact fun h => (h0 s₃ (by simp)).1 (hsub_er s₀ s₃ hs3_v h)
              · exact fun h => (h0 s₁ (by simp)).2 (hsub_er s₁ s₀ hs0_v h)
              · exact fun h => (h1 s₂ (by simp)).1 (hsub_er s₁ s₂ hs2_v h)
              · exact fun h => (h1 s₃ (by simp)).1 (hsub_er s₁ s₃ hs3_v h)
              · exact fun h => (h0 s₂ (by simp)).2 (hsub_er s₂ s₀ hs0_v h)
              · exact fun h => (h1 s₂ (by simp)).2 (hsub_er s₂ s₁ hs1_v h)
              · exact fun h => (h2 s₃ (by simp)).1 (hsub_er s₂ s₃ hs3_v h)
              · exact fun h => (h0 s₃ (by simp)).2 (hsub_er s₃ s₀ hs0_v h)
              · exact fun h => (h1 s₃ (by simp)).2 (hsub_er s₃ s₁ hs1_v h)
              · exact fun h => (h2 s₃ (by simp)).2 (hsub_er s₃ s₂ hs2_v h)
      have hB1_eq := hlen1 hsrest_len1
      have hsh_le2 : (hubPart B₁ ∩ hubPart sj.boundary).card ≤ 2 := by
        rw [hB1_eq]
        have hsub_int : (hubPart s₁.boundary ∩ hubPart sj.boundary).image Sum.inr ⊆ s₁.boundary ∩ sj.boundary := by
          intro u hu; rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
          rcases Finset.mem_inter.mp hk with ⟨h1, h2⟩
          exact Finset.mem_inter.mpr ⟨mem_hubPart_iff.mp h1, mem_hubPart_iff.mp h2⟩
        have hlt_sj : (s₁.boundary ∩ sj.boundary).card < sj.boundary.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun hEq => ?_⟩)
          have hsub_1 : sj.boundary ⊆ s₁.boundary := by rw [← hEq]; exact Finset.inter_subset_left
          exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw_anti).2).1 sj hsj).2 hsub_1
        have := Finset.card_le_card hsub_int
        rw [Finset.card_image_of_injective _ Sum.inr_injective] at this; omega
      omega
    · have hsh_le : (hubPart B₁ ∩ hubPart sj.boundary).card ≤ k + 1 := by
        by_contra hgt
        have hJ_eq : hubPart sj.boundary = Finset.univ := Finset.eq_univ_of_card _ (by
          have h1 : (hubPart B₁ ∩ hubPart sj.boundary).card ≤ (hubPart sj.boundary).card := Finset.card_le_card Finset.inter_subset_right
          have h2 : (hubPart sj.boundary).card ≤ Fintype.card K := Finset.card_le_univ _; omega)
        have hJ0_eq : hubPart s₀.boundary = Finset.univ := Finset.eq_univ_of_card _ (by
          have hord := (List.pairwise_cons.mp hpw_ord).1 sj (List.mem_cons_of_mem _ hsj)
          have hJc : (hubPart sj.boundary).card = Fintype.card K := by rw [hJ_eq, Finset.card_univ]
          have h2 : (hubPart s₀.boundary).card ≤ Fintype.card K := Finset.card_le_univ _; omega)
        have hQj_empty : varPart sj.boundary = ∅ := by
          have := card_eq_card_varPart_add_hubPart sj.boundary; rw [hJ_eq, Finset.card_univ] at this
          exact Finset.card_eq_zero.mp (by omega)
        have hsub0 : sj.boundary ⊆ s₀.boundary := (boundary_subset_iff_parts _ _).mpr
          ⟨by rw [hQj_empty]; exact Finset.empty_subset _, by rw [hJ_eq, hJ0_eq]⟩
        exact ((List.pairwise_cons.mp hpw_anti).1 sj (List.mem_cons_of_mem _ hsj)).2 hsub0
      omega
    · have hsh_le : (hubPart B₁ ∩ hubPart sj.boundary).card ≤ k + 1 := by
        by_contra hgt
        have hJ_eq : hubPart sj.boundary = Finset.univ := Finset.eq_univ_of_card _ (by
          have h1 : (hubPart B₁ ∩ hubPart sj.boundary).card ≤ (hubPart sj.boundary).card := Finset.card_le_card Finset.inter_subset_right
          have h2 : (hubPart sj.boundary).card ≤ Fintype.card K := Finset.card_le_univ _; omega)
        have hJ1_eq : hubPart s₁.boundary = Finset.univ := Finset.eq_univ_of_card _ (by
          have hord := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw_ord).2).1 sj hsj
          have hJc : (hubPart sj.boundary).card = Fintype.card K := by rw [hJ_eq, Finset.card_univ]
          have h2 : (hubPart s₁.boundary).card ≤ Fintype.card K := Finset.card_le_univ _; omega)
        have hJ0_eq : hubPart s₀.boundary = Finset.univ := Finset.eq_univ_of_card _ (by
          have hord := (List.pairwise_cons.mp hpw_ord).1 s₁ List.mem_cons_self
          have hJ1c : (hubPart s₁.boundary).card = Fintype.card K := by rw [hJ1_eq, Finset.card_univ]
          have h2 : (hubPart s₀.boundary).card ≤ Fintype.card K := Finset.card_le_univ _; omega)
        have hQ_sing : ∀ (q : RawPiece V K), q ∈ [s₀, s₁, sj] →
            hubPart q.boundary = Finset.univ → ∃ v : V, varPart q.boundary = {v} := by
          intro q hq hJq
          have hqc : q.boundary.card ≤ k + 3 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> assumption
          have hsp_q := card_eq_card_varPart_add_hubPart q.boundary
          rw [hJq, Finset.card_univ] at hsp_q
          have hQ_pos : 1 ≤ (varPart q.boundary).card := by
            by_contra h0
            have hQe : varPart q.boundary = ∅ := Finset.card_eq_zero.mp (by omega)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl
            · exact ((List.pairwise_cons.mp hpw_anti).1 s₁ List.mem_cons_self).1
                ((boundary_subset_iff_parts _ _).mpr ⟨hQe ▸ Finset.empty_subset _, by rw [hJ0_eq, hJ1_eq]⟩)
            · exact ((List.pairwise_cons.mp hpw_anti).1 q List.mem_cons_self).2
                ((boundary_subset_iff_parts _ _).mpr ⟨hQe ▸ Finset.empty_subset _, by rw [hJ1_eq, hJ0_eq]⟩)
            · exact ((List.pairwise_cons.mp hpw_anti).1 q (List.mem_cons_of_mem _ hsj)).2
                ((boundary_subset_iff_parts _ _).mpr ⟨hQe ▸ Finset.empty_subset _, by rw [hJ_eq, hJ0_eq]⟩)
          exact Finset.card_eq_one.mp (by omega)
        obtain ⟨v0, hv0⟩ := hQ_sing s₀ (by simp) hJ0_eq
        obtain ⟨v1, hv1⟩ := hQ_sing s₁ (by simp) hJ1_eq
        obtain ⟨vj, hvj⟩ := hQ_sing sj (by simp) hJ_eq
        have hne01 : v0 ≠ v1 := fun hEq =>
          ((List.pairwise_cons.mp hpw_anti).1 s₁ List.mem_cons_self).1
            ((boundary_subset_iff_parts _ _).mpr ⟨by rw [hv0, hv1, hEq], by rw [hJ0_eq, hJ1_eq]⟩)
        have hne0j : v0 ≠ vj := fun hEq =>
          ((List.pairwise_cons.mp hpw_anti).1 sj (List.mem_cons_of_mem _ hsj)).1
            ((boundary_subset_iff_parts _ _).mpr ⟨by rw [hv0, hvj, hEq], by rw [hJ0_eq, hJ_eq]⟩)
        have hne1j : v1 ≠ vj := fun hEq =>
          ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw_anti).2).1 sj hsj).1
            ((boundary_subset_iff_parts _ _).mpr ⟨by rw [hv1, hvj, hEq], by rw [hJ1_eq, hJ_eq]⟩)
        have hv_in : ∀ v ∈ ({v0, v1, vj} : Finset V), v ∈ varPart B_out := by
          intro v hv_m; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_m
          rcases hv_m with rfl | rfl | rfl
          · have h := hs0_sub (mem_varPart_iff.mp (hv0 ▸ Finset.mem_singleton_self v))
            simp only [Finset.mem_insert, reduceCtorEq, false_or] at h; exact mem_varPart_iff.mpr h
          · have h := hs1_sub (mem_varPart_iff.mp (hv1 ▸ Finset.mem_singleton_self v))
            simp only [Finset.mem_insert, reduceCtorEq, false_or] at h; exact mem_varPart_iff.mpr h
          · have h := hsj_sub (mem_varPart_iff.mp (hvj ▸ Finset.mem_singleton_self v))
            simp only [Finset.mem_insert, reduceCtorEq, false_or] at h; exact mem_varPart_iff.mpr h
        have hk_in : ∀ k' : K, k' ≠ hc → k' ∈ hubPart B_out := fun k' hne' => by
          have h := hs0_sub (mem_hubPart_iff.mp (hJ0_eq ▸ Finset.mem_univ k'))
          simp only [Finset.mem_insert, Sum.inr.injEq, hne', false_or] at h; exact mem_hubPart_iff.mpr h
        have hV3 : 3 ≤ (varPart B_out).card := by
          have := Finset.card_le_card hv_in
          rw [Finset.card_insert_of_notMem (by simp [hne01, hne0j]),
            Finset.card_insert_of_notMem (by simp [hne1j]), Finset.card_singleton] at this; exact this
        have hH_ge : k + 1 ≤ (hubPart B_out).card := by
          have hsub_er' : (Finset.univ : Finset K).erase hc ⊆ hubPart B_out :=
            fun k' hk' => hk_in k' (Finset.mem_erase.mp hk').1
          have := Finset.card_le_card hsub_er'
          rw [Finset.card_erase_of_mem (Finset.mem_univ hc), Finset.card_univ] at this; omega
        have hB_split := card_eq_card_varPart_add_hubPart B_out; omega
      omega
    · omega

/-- Pure `Finset` cost theorem for `gclPolicy` under ANY `GCLRegime (Fintype.card K) w B`. -/
theorem gclPolicy_step_cost_le {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (w B : ℕ) (hw : elimWidth (hubGraph I) π ≤ w) (hreg : GCLRegime (Fintype.card K) w B)
    (s : Fin (Fintype.card (V ⊕ K)))
    (hne : (runRawEGLState I π (gclPolicy V K) s.val).1.filter (fun p => π s ∈ p.boundary) ≠ []) :
    let adjPs := (runRawEGLState I π (gclPolicy V K) s.val).1.filter (fun p => π s ∈ p.boundary)
    let closeH : Option K := match π s with | Sum.inr hc => some hc | Sum.inl _ => none
    MergeTreeCostLe (varPart (rawUnelimNbrs I π s)) closeH B
      ((gclPolicy V K).buildTree (π s) adjPs hne) := by
  classical
  let policy := gclPolicy V K
  let prev := runRawEGLState I π policy s.val
  let adjPs := prev.1.filter (fun p => π s ∈ p.boundary)
  let out := rawMacroStep I π policy s prev.1 prev.2
  let M_bar := varPart (rawUnelimNbrs I π s)
  let B_out := out.acc'.boundary
  have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
  have hms := rawMacroStep_mergeSummary I π policy s hinv
  have hBout_card : B_out.card ≤ w := (rawMacroStep_acc'_boundary_card_le I hI π policy s).trans hw
  have hacc'_eq : B_out = ((rawMergeRes I π policy s prev.1 prev.2).1.boundary ∪ rawUnelimNbrs I π s).erase (π s) :=
    rawMacroStep_acc'_boundary_eq I π policy s
  have hp_card : ∀ p ∈ adjPs, p.boundary.card ≤ w := fun p hp =>
    (hinv.hub.boundary_card_le (Nat.le_of_lt s.isLt) (List.mem_filter.mp hp).1).trans hw
  have hp_v : ∀ p ∈ adjPs, π s ∈ p.boundary := fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2
  have hp_sub : ∀ p ∈ adjPs, p.boundary ⊆ insert (π s) B_out := by
    intro p hp u hu
    by_cases huv : u = π s
    · exact huv ▸ Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      rw [hacc'_eq, Finset.mem_erase, Finset.mem_union]
      exact ⟨huv, Or.inl ((hms.boundary_iff u).mpr ⟨p, hp, hu⟩)⟩
  have hM_sub_var : M_bar ⊆ varPart B_out := by
    intro v hv_m
    have hvm := mem_varPart_iff.mp hv_m
    rw [mem_varPart_iff, hacc'_eq, Finset.mem_erase, Finset.mem_union]
    refine ⟨fun hEq => ?_, Or.inr hvm⟩
    simp only [rawUnelimNbrs, Finset.mem_filter] at hvm
    rw [hEq] at hvm; exact SimpleGraph.irrefl _ hvm.2.2
  have hsp := gclSupers_spec adjPs
  let supers := gclSupers adjPs
  have hpart := partitionBySupers_spec supers adjPs hsp.1 hsp.2.2.1 hsp.2.2.2
  have hbt_pair : ∀ (l : List (RawPiece V K × List (RawPiece V K))),
      (∀ sb ∈ l, sb.1 ∈ adjPs ∧ sb.1 ∈ sb.2 ∧ ∀ p ∈ sb.2, p.boundary ⊆ sb.1.boundary) →
      let ts := l.filterMap fun sb => match sb.2 with
        | [] => none | p :: rest => some (buildBucketTree sb.1 (p :: rest) (List.cons_ne_nil p rest))
      ts.map MergeTree.boundary = l.map (fun sb => sb.1.boundary) ∧
      ∀ t ∈ ts, MergeTreeCostLe M_bar none B t := by
    intro l hl
    induction l with
    | nil => exact ⟨rfl, fun _ h => by cases h⟩
    | cons sb rest ih =>
      rcases hl sb List.mem_cons_self with ⟨hs_adj, hs_in, hsub_sb⟩
      rcases ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) with ⟨hmap, hcost_r⟩
      cases hbs : sb.2 with
      | nil => rw [hbs] at hs_in; cases hs_in
      | cons p ps =>
        have hbt := buildBucketTree_cost_and_boundary M_bar none B w B_out sb.1 (p :: ps) (List.cons_ne_nil p ps)
          hreg hBout_card (fun _ h => by cases h) (hbs ▸ hs_in)
          (hp_card sb.1 hs_adj) (fun q hq => hsub_sb q (hbs ▸ hq))
          (fun _ h => by cases h) (fun _ h => by cases h)
        simp only [List.filterMap_cons, hbs, List.map_cons, List.mem_cons]
        exact ⟨congrArg₂ List.cons hbt.1 hmap, fun t ht => ht.elim (fun h => h ▸ hbt.2) (hcost_r t)⟩
  have hbt_info := hbt_pair (partitionBySupers supers adjPs) fun sb hsb => by
    have h1 := hpart.2 sb hsb
    have hs_mem : sb.1 ∈ supers := by
      rw [← hpart.1]; exact List.mem_map.mpr ⟨sb, hsb, rfl⟩
    exact ⟨hsp.1 sb.1 hs_mem, h1.1, h1.2⟩
  have hts_bd : (gclBucketTrees adjPs).map MergeTree.boundary = supers.map RawPiece.boundary := by
    have := hbt_info.1; rw [← hpart.1, List.map_map]; exact this
  have hbt_cost : ∀ t ∈ gclBucketTrees adjPs, MergeTreeCostLe M_bar none B t := hbt_info.2
  -- Helper for any closing merge `(B₁, B₂)` at hub step `π s = Sum.inr hc`
  have hclose_cost : ∀ (hc : K), π s = Sum.inr hc → ∀ (B₁ B₂ : Finset (V ⊕ K)),
      B₁ ⊆ insert (Sum.inr hc) B_out → B₂ ⊆ insert (Sum.inr hc) B_out →
      B₂.card ≤ w → Sum.inr hc ∈ B₁ → Sum.inr hc ∈ B₂ →
      localMergeCost B₁ B₂ M_bar (some hc) ≤ B := fun hc _ =>
    gcl_close_cost M_bar B_out B w hc hreg hBout_card hM_sub_var
  change MergeTreeCostLe M_bar (match π s with | Sum.inr hc => some hc | Sum.inl _ => none) B
    (combineGCLTrees (π s) (gclBucketTrees adjPs) _)
  cases hts : gclBucketTrees adjPs with
  | nil =>
    exfalso
    cases hadj : adjPs with
    | nil => exact hne hadj
    | cons p0 _ =>
      rcases hsp.2.2.1 p0 (hadj ▸ List.mem_cons_self) with ⟨s0, hs0, _⟩
      rw [hts] at hts_bd
      have h0 : (supers.map RawPiece.boundary) = [] := hts_bd.symm
      have : s0.boundary ∈ supers.map RawPiece.boundary := List.mem_map.mpr ⟨s0, hs0, rfl⟩
      rw [h0] at this; cases this
  | cons t₀ ts' =>
    cases ts' with
    | nil =>
      -- `r = 1`: single super-piece `s₀`, return `t₀` directly!
      dsimp only [combineGCLTrees]
      cases hv : π s with
      | inl x => exact hbt_cost t₀ (hts ▸ List.mem_cons_self)
      | inr hc =>
        -- Re-evaluate the single bucket with `closeH = some hc`
        cases hp : partitionBySupers supers adjPs with
        | nil =>
          have : gclBucketTrees adjPs = [] := by dsimp only [gclBucketTrees]; rw [hp]; rfl
          rw [hts] at this; cases this
        | cons sb rest =>
          have h1 := hpart.2 sb (hp ▸ List.mem_cons_self)
          have hs_mem : sb.1 ∈ supers := by rw [← hpart.1, hp]; exact List.mem_cons_self
          have hs_adj : sb.1 ∈ adjPs := hsp.1 sb.1 hs_mem
          cases hbs : sb.2 with
          | nil => rw [hbs] at h1; cases h1.1
          | cons p ps =>
            have ht0_eq : t₀ = buildBucketTree sb.1 (p :: ps) (List.cons_ne_nil p ps) := by
              have h0 : ∃ tl, gclBucketTrees adjPs = buildBucketTree sb.1 (p :: ps) (List.cons_ne_nil p ps) :: tl :=
                ⟨_, by dsimp only [gclBucketTrees]; rw [hp, List.filterMap_cons, hbs]⟩
              rcases h0 with ⟨tl, h0⟩
              rw [hts] at h0; exact (List.cons.inj h0).1
            rw [ht0_eq]
            refine (buildBucketTree_cost_and_boundary M_bar (some hc) B w B_out sb.1 (p :: ps) (List.cons_ne_nil p ps)
              hreg hBout_card ?_ (hbs ▸ h1.1) (hp_card sb.1 hs_adj)
              (fun q hq => h1.2 q (hbs ▸ hq))
              (fun _ hcl q hq => by
                have hEq := Option.some.inj hcl; subst hEq
                have hq_adj : q ∈ adjPs := by
                  have hperm_f := partitionBySupers_flatten_perm supers adjPs (fun hnil => by rw [hnil] at hs_mem; cases hs_mem)
                  exact hperm_f.subset (List.mem_flatMap.mpr ⟨sb, hp ▸ List.mem_cons_self, hbs ▸ hq⟩)
                simpa [hv] using hp_v q hq_adj)
              (fun _ hcl v hv_s => by
                have h := hp_sub sb.1 hs_adj (mem_varPart_iff.mp hv_s)
                rw [hv] at h; simp only [Finset.mem_insert, reduceCtorEq, false_or] at h
                exact mem_varPart_iff.mpr h)).2
            intro hc' hcl; have hEq := Option.some.inj hcl; subst hEq
            refine ⟨hM_sub_var, fun k hk hne_hc => ?_⟩
            have h := hp_sub sb.1 hs_adj (mem_hubPart_iff.mp hk)
            rw [hv] at h; simp only [Finset.mem_insert, Sum.inr.injEq, hne_hc, false_or] at h
            exact mem_hubPart_iff.mpr h
    | cons t₁ rest =>
      -- `r ≥ 2`: extract `supers = s₀ :: s₁ :: srest` matching `t₀ :: t₁ :: rest`
      rw [hts] at hts_bd
      cases hsup : gclSupers adjPs with
      | nil => change _ = (gclSupers adjPs).map _ at hts_bd; rw [hsup] at hts_bd; cases hts_bd
      | cons s₀ s_tail =>
        cases s_tail with
        | nil =>
          change _ = (gclSupers adjPs).map _ at hts_bd
          rw [hsup] at hts_bd
          have := congrArg List.length hts_bd; simp at this
        | cons s₁ srest =>
          change (t₀ :: t₁ :: rest).map MergeTree.boundary = (gclSupers adjPs).map RawPiece.boundary at hts_bd
          rw [hsup, List.map_cons, List.map_cons, List.map_cons, List.map_cons] at hts_bd
          have ht0_bd : t₀.boundary = s₀.boundary := (List.cons.inj hts_bd).1
          have ht1_bd : t₁.boundary = s₁.boundary := (List.cons.inj (List.cons.inj hts_bd).2).1
          have hrest_bd : rest.map MergeTree.boundary = srest.map RawPiece.boundary := (List.cons.inj (List.cons.inj hts_bd).2).2
          have hs0_adj : s₀ ∈ adjPs := hsp.1 s₀ (by change s₀ ∈ gclSupers adjPs; rw [hsup]; exact List.mem_cons_self)
          have hs1_adj : s₁ ∈ adjPs := hsp.1 s₁ (by change s₁ ∈ gclSupers adjPs; rw [hsup]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          have hpw_ord : (s₀ :: s₁ :: srest).Pairwise (fun a b => (hubPart b.boundary).card ≤ (hubPart a.boundary).card) := by
            have := hsp.2.1; change (gclSupers adjPs).Pairwise _ at this; rwa [hsup] at this
          have hpw_anti : (s₀ :: s₁ :: srest).Pairwise (fun a b => ¬ (a.boundary ⊆ b.boundary) ∧ ¬ (b.boundary ⊆ a.boundary)) := by
            have := hsp.2.2.2; change (gclSupers adjPs).Pairwise _ at this; rwa [hsup] at this
          have ht0_cost : MergeTreeCostLe M_bar none B t₀ := hbt_cost t₀ (hts ▸ List.mem_cons_self)
          have ht1_cost : MergeTreeCostLe M_bar none B t₁ := hbt_cost t₁ (hts ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have hrest_cost : ∀ t ∈ rest, MergeTreeCostLe M_bar none B t :=
            fun t ht => hbt_cost t (hts ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
          dsimp only [combineGCLTrees]
          cases hv : π s with
          | inl x =>
            -- Variable step: `foldMergeTrees (node t₀ t₁) rest`, `closeH = none`
            have hvar_super_cost : ∀ (B₁ : Finset (V ⊕ K)) (sj : RawPiece V K),
                sj ∈ s₁ :: srest → B₁ ⊆ insert (Sum.inl x) B_out →
                localMergeCost B₁ sj.boundary M_bar none ≤ B := by
              intro B₁ sj hsj hB1_sub
              have hsj_adj : sj ∈ adjPs := hsp.1 sj (by change sj ∈ gclSupers adjPs; rw [hsup]; exact List.mem_cons_of_mem _ hsj)
              exact gcl_var_super_cost M_bar B_out B w x s₀ s₁ srest hreg hBout_card
                (hv ▸ hp_v s₀ hs0_adj) hpw_ord hpw_anti B₁ sj hsj hB1_sub
                (hp_card sj hsj_adj) (hv ▸ hp_v sj hsj_adj) (hv ▸ hp_sub sj hsj_adj)
            suffices hfold : ∀ (acc : MergeTree (RawPiece V K)) (ts_rem : List (MergeTree (RawPiece V K)))
                (ss_rem : List (RawPiece V K)),
                MergeTreeCostLe M_bar none B acc → acc.boundary ⊆ insert (Sum.inl x) B_out →
                ts_rem.map MergeTree.boundary = ss_rem.map RawPiece.boundary →
                (∀ t ∈ ts_rem, MergeTreeCostLe M_bar none B t) →
                (∀ sj ∈ ss_rem, sj ∈ s₁ :: srest) →
                MergeTreeCostLe M_bar none B (foldMergeTrees acc ts_rem) by
              exact hfold (MergeTree.node t₀ t₁) rest srest
                ⟨ht0_cost, ht1_cost, by
                  rw [ht0_bd, ht1_bd]
                  exact hvar_super_cost s₀.boundary s₁ List.mem_cons_self (hv ▸ hp_sub s₀ hs0_adj)⟩
                (Finset.union_subset (ht0_bd ▸ (hv ▸ hp_sub s₀ hs0_adj)) (ht1_bd ▸ (hv ▸ hp_sub s₁ hs1_adj)))
                hrest_bd hrest_cost (fun sj hsj => List.mem_cons_of_mem _ hsj)
            intro acc ts_rem
            induction ts_rem generalizing acc with
            | nil => intro _ hacc _ _ _ _; exact hacc
            | cons tj ts' ih =>
              intro ss_rem hacc hacc_sub hmap htc hss
              cases ss_rem with
              | nil => cases hmap
              | cons sj ss' =>
                simp only [List.map_cons] at hmap
                have htj_bd : tj.boundary = sj.boundary := (List.cons.inj hmap).1
                have hsj_in : sj ∈ s₁ :: srest := hss sj List.mem_cons_self
                have hnode_c : MergeTreeCostLe M_bar none B (MergeTree.node acc tj) :=
                  ⟨hacc, htc tj List.mem_cons_self, by rw [htj_bd]; exact hvar_super_cost acc.boundary sj hsj_in hacc_sub⟩
                have hnode_sub : (MergeTree.node acc tj).boundary ⊆ insert (Sum.inl x) B_out :=
                  Finset.union_subset hacc_sub (htj_bd ▸ (hv ▸ hp_sub sj (hsp.1 sj (by change sj ∈ gclSupers adjPs; rw [hsup]; exact List.mem_cons_of_mem _ hsj_in))))
                exact ih (MergeTree.node acc tj) ss' hnode_c hnode_sub (List.cons.inj hmap).2
                  (fun t ht => htc t (List.mem_cons_of_mem _ ht)) (fun q hq => hss q (List.mem_cons_of_mem _ hq))
          | inr hc =>
            -- Hub step: `MergeTree.node (foldMergeTrees t₁ rest) t₀`, closing `hc` at root!
            have hhub_nonfinal : ∀ (B₁ : Finset (V ⊕ K)) (sj : RawPiece V K),
                sj ∈ srest → B₁ ⊆ insert (Sum.inr hc) B_out →
                (srest.length = 1 → B₁ = s₁.boundary) →
                localMergeCost B₁ sj.boundary M_bar none ≤ B := fun B₁ sj hsj hB1_sub hlen1 =>
              gcl_hub_nonfinal_cost M_bar B_out B w hc s₀ s₁ srest hreg hBout_card
                (hp_card s₀ hs0_adj) (hp_card s₁ hs1_adj)
                (hv ▸ hp_v s₀ hs0_adj) (hv ▸ hp_v s₁ hs1_adj)
                (hv ▸ hp_sub s₀ hs0_adj) (hv ▸ hp_sub s₁ hs1_adj)
                (fun q hq =>
                  have hq_adj : q ∈ adjPs := hsp.1 q (by change q ∈ gclSupers adjPs; rw [hsup]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
                  ⟨hp_card q hq_adj, hv ▸ hp_v q hq_adj, hv ▸ hp_sub q hq_adj⟩)
                hpw_ord hpw_anti B₁ sj hsj hB1_sub hlen1
            have hfold_hub : ∀ (acc : MergeTree (RawPiece V K)) (ts_rem : List (MergeTree (RawPiece V K)))
                (ss_rem : List (RawPiece V K)),
                MergeTreeCostLe M_bar none B acc →
                acc.boundary ⊆ insert (Sum.inr hc) B_out → Sum.inr hc ∈ acc.boundary →
                (srest.length = 1 → acc.boundary = s₁.boundary) →
                ss_rem.length ≤ srest.length →
                ts_rem.map MergeTree.boundary = ss_rem.map RawPiece.boundary →
                (∀ t ∈ ts_rem, MergeTreeCostLe M_bar none B t) →
                (∀ sj ∈ ss_rem, sj ∈ srest) →
                MergeTreeCostLe M_bar none B (foldMergeTrees acc ts_rem) ∧
                (foldMergeTrees acc ts_rem).boundary ⊆ insert (Sum.inr hc) B_out ∧
                Sum.inr hc ∈ (foldMergeTrees acc ts_rem).boundary := by
              intro acc ts_rem
              induction ts_rem generalizing acc with
              | nil => intro _ hacc hsub' hhc' _ _ _ _ _; exact ⟨hacc, hsub', hhc'⟩
              | cons tj ts' ih =>
                intro ss_rem hacc hsub' hhc' hlen1 hss_le hmap htc hss
                cases ss_rem with
                | nil => cases hmap
                | cons sj ss' =>
                  simp only [List.map_cons] at hmap
                  have htj_bd : tj.boundary = sj.boundary := (List.cons.inj hmap).1
                  have hsj_in : sj ∈ srest := hss sj List.mem_cons_self
                  have hsj_adj : sj ∈ adjPs := hsp.1 sj (by change sj ∈ gclSupers adjPs; rw [hsup]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsj_in))
                  have hnode_c : MergeTreeCostLe M_bar none B (MergeTree.node acc tj) :=
                    ⟨hacc, htc tj List.mem_cons_self, by rw [htj_bd]; exact hhub_nonfinal acc.boundary sj hsj_in hsub' hlen1⟩
                  have hnode_sub : (MergeTree.node acc tj).boundary ⊆ insert (Sum.inr hc) B_out :=
                    Finset.union_subset hsub' (htj_bd ▸ (hv ▸ hp_sub sj hsj_adj))
                  have hnode_hc : Sum.inr hc ∈ (MergeTree.node acc tj).boundary := Finset.mem_union_left _ hhc'
                  cases ts' with
                  | nil => exact ⟨hnode_c, hnode_sub, hnode_hc⟩
                  | cons t₂ ts'' =>
                    have hlen1' : srest.length = 1 → (MergeTree.node acc tj).boundary = s₁.boundary := by
                      intro h1
                      have hml := congrArg List.length hmap; simp at hml
                      simp at hss_le; omega
                    exact ih (MergeTree.node acc tj) ss' hnode_c hnode_sub hnode_hc hlen1'
                      (by simp at hss_le; omega) (List.cons.inj hmap).2
                      (fun t ht => htc t (List.mem_cons_of_mem _ ht)) (fun q hq => hss q (List.mem_cons_of_mem _ hq))
            rcases hfold_hub t₁ rest srest ht1_cost (ht1_bd ▸ (hv ▸ hp_sub s₁ hs1_adj))
              (ht1_bd ▸ (hv ▸ hp_v s₁ hs1_adj)) (fun _ => ht1_bd) le_rfl hrest_bd hrest_cost (fun _ h => h) with
              ⟨hfl_cost, hfl_sub, hfl_hc⟩
            exact ⟨hfl_cost, ht0_cost,
              hclose_cost hc hv _ _ hfl_sub (ht0_bd ▸ (hv ▸ hp_sub s₀ hs0_adj))
                (ht0_bd ▸ hp_card s₀ hs0_adj) hfl_hc (ht0_bd ▸ (hv ▸ hp_v s₀ hs0_adj))⟩

/-- **Main Theorem 2b (`GCL` bounds):** static-sort `GCL` (`gclPolicy`) achieves all exact
small-`w` and lower-regime bounds simultaneously on a single valid `GCLExecution`. -/
theorem mainTheorem2b_gcl {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (w : ℕ) (π : EliminationOrdering (V ⊕ K))
    (hI : I.Valid) (hw : elimWidth (hubGraph I) π ≤ w) :
    ∃ (L : PartialSumLifting I) (π' : EliminationOrdering (V ⊕ AuxVar L)),
      L.Valid ∧ GCLExecution I π L π' ∧
      (w = 0 → elimWidth (liftedGraph I L) π' = 0) ∧
      (w = 1 → elimWidth (liftedGraph I L) π' ≤ 2) ∧
      (w = 2 → elimWidth (liftedGraph I L) π' ≤ 3) ∧
      (w = 3 → elimWidth (liftedGraph I L) π' ≤ 5) ∧
      (∀ k : ℕ, Fintype.card K = k + 2 →
        (w = k + 2 → elimWidth (liftedGraph I L) π' ≤ 2 * k + 3) ∧
        (w = k + 3 → elimWidth (liftedGraph I L) π' ≤ 2 * k + 4)) := by
  let policy := gclPolicy V K
  let L := finalizeLifting I hI π policy
  let π' := finalizeOrdering I hI π policy
  have hrun : ∀ B : ℕ, GCLRegime (Fintype.card K) w B → elimWidth (liftedGraph I L) π' ≤ B := by
    intro B hreg
    refine buildEGL_elimWidth_le I hI π policy w B hw ?_ ?_ fun s hne =>
      gclPolicy_step_cost_le I hI π w B hw hreg s hne
    · rcases hreg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, _, rfl, rfl⟩ | ⟨k, _, rfl, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro hw1 _; rcases hreg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, _, rfl, rfl⟩ | ⟨k, _, rfl, rfl⟩ | ⟨_, rfl⟩ <;> omega
  refine ⟨L, π', finalizeLifting_valid I hI π policy, gclPolicy_exec I hI π, ?_, ?_, ?_, ?_, ?_⟩
  · intro hw0; subst hw0
    have h0 : elimWidth (liftedGraph I L) π' ≤ 0 := by
      refine buildEGL_elimWidth_le I hI π policy 0 0 hw le_rfl (fun h _ => by omega) fun s hne => ?_
      exfalso
      cases hadj : (runRawEGLState I π policy s.val).1.filter (fun p => π s ∈ p.boundary) with
      | nil => exact hne hadj
      | cons p _ =>
        have hinv := runRawEGLState_inv I hI π policy s.val (Nat.le_of_lt s.isLt)
        have hp_f := List.mem_filter.mp (hadj ▸ List.mem_cons_self)
        have hc := (hinv.hub.boundary_card_le (Nat.le_of_lt s.isLt) hp_f.1).trans hw
        have hpos := Finset.card_pos.mpr ⟨π s, of_decide_eq_true hp_f.2⟩
        omega
    omega
  · intro hw1; exact hrun 2 (Or.inl ⟨hw1, rfl⟩)
  · intro hw2; exact hrun 3 (Or.inr (Or.inl ⟨hw2, rfl⟩))
  · intro hw3; exact hrun 5 (Or.inr (Or.inr (Or.inl ⟨hw3, rfl⟩)))
  · intro k hK
    exact ⟨fun hw2 => hrun (2 * k + 3) (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hK, hw2, rfl⟩)))),
           fun hw3 => hrun (2 * k + 4) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hK, hw3, rfl⟩)))))⟩

/-- Global `GCL` `2 * w` upper bound (used in Main Theorem 2d for `w = 4 → 8`). -/
theorem gclPolicy_elimWidth_le_two_mul {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (hI : I.Valid) (π : EliminationOrdering (V ⊕ K))
    (w : ℕ) (hw1 : 1 ≤ w) (hw : elimWidth (hubGraph I) π ≤ w) :
    elimWidth (liftedGraph I (finalizeLifting I hI π (gclPolicy V K)))
      (finalizeOrdering I hI π (gclPolicy V K)) ≤ 2 * w := by
  refine buildEGL_elimWidth_le I hI π (gclPolicy V K) w (2 * w) hw (by omega) (fun _ _ => by omega)
    fun s hne => gclPolicy_step_cost_le I hI π w (2 * w) hw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw1, rfl⟩))))) s hne

end

end LiftedTreewidth
