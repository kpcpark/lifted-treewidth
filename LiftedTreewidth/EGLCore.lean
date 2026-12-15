module

public import LiftedTreewidth.Core
/-!
# Module 3A (Part 1): Elimination-Guided Lifting Engine, `MergeTree` & Merge Summaries
(`LiftedTreewidth/EGLCore.lean`)

Establishes the foundational Elimination-Guided Lifting (`Algorithm 1` / `GCL`) simulator:
1. Boundary projections (`varPart`, `hubPart`), separator-based elimination-degree bound
   (`elimDegree_le_of_separator`), and exhaustive-list ordering constructor.
2. Non-dependent `RawPiece`, binary `MergeTree`, pure `Finset`-level `localMergeCost` /
   `MergeTreeCostLe`, parameterized `MergePolicy`, and executable `runRawEGLState`.
3. Exact `foldl_mergeOneKey_spec`, `foldl_varNodeStep_spec`, `HubCompInv` + boundary-size
   bounds, `termStep` API, `ReachableUpTo`, and compositional `evalMergeTree_summary`.
(Macro-step invariant preservation, finalization, Universal Degree Reduction, and
`Main Theorem 2a` follow directly in `LiftedTreewidth/EGLProof.lean`.)
-/

namespace LiftedTreewidth

@[expose] public section

open Finset SimpleGraph

/-! ### 1. Boundary Projections, Separator Degree Bound & Ordering Builder -/

/-- Variable part of a boundary subset of `V ⊕ K`. -/
def varPart {V K : Type*} [DecidableEq V] (B : Finset (V ⊕ K)) : Finset V :=
  B.biUnion (fun x => match x with | Sum.inl v => {v} | Sum.inr _ => ∅)

/-- Hub part of a boundary subset of `V ⊕ K`. -/
def hubPart {V K : Type*} [DecidableEq K] (B : Finset (V ⊕ K)) : Finset K :=
  B.biUnion (fun x => match x with | Sum.inl _ => ∅ | Sum.inr h => {h})

theorem mem_varPart_iff {V K : Type*} [DecidableEq V] {B : Finset (V ⊕ K)} {v : V} :
    v ∈ varPart B ↔ Sum.inl v ∈ B := by
  simp only [varPart, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, hvx⟩
    cases x with
    | inl u =>
      simp only [Finset.mem_singleton] at hvx
      rwa [hvx]
    | inr _ => simp at hvx
  · intro hv
    exact ⟨Sum.inl v, hv, Finset.mem_singleton_self v⟩

theorem mem_hubPart_iff {V K : Type*} [DecidableEq K] {B : Finset (V ⊕ K)} {h : K} :
    h ∈ hubPart B ↔ Sum.inr h ∈ B := by
  simp only [hubPart, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, hhx⟩
    cases x with
    | inl _ => simp at hhx
    | inr k =>
      simp only [Finset.mem_singleton] at hhx
      rwa [hhx]
  · intro hh
    exact ⟨Sum.inr h, hh, Finset.mem_singleton_self h⟩

theorem card_eq_card_varPart_add_hubPart {V K : Type*} [DecidableEq V] [DecidableEq K]
    (B : Finset (V ⊕ K)) :
    B.card = (varPart B).card + (hubPart B).card := by
  have h1 : B = (varPart B).image Sum.inl ∪ (hubPart B).image Sum.inr := by
    ext x
    cases x with
    | inl v =>
      simp [mem_varPart_iff]
    | inr h =>
      simp [mem_hubPart_iff]
  have hdisj : Disjoint ((varPart B).image Sum.inl) ((hubPart B).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨v, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨h, _, heq⟩
    exact Sum.inl_ne_inr heq.symm
  have hcard : B.card = ((varPart B).image Sum.inl ∪ (hubPart B).image Sum.inr).card :=
    congrArg Finset.card h1
  rw [hcard, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

theorem varPart_union {V K : Type*} [DecidableEq V] [DecidableEq K] (A B : Finset (V ⊕ K)) :
    varPart (A ∪ B) = varPart A ∪ varPart B := by
  ext v; simp [mem_varPart_iff]

theorem hubPart_union {V K : Type*} [DecidableEq V] [DecidableEq K] (A B : Finset (V ⊕ K)) :
    hubPart (A ∪ B) = hubPart A ∪ hubPart B := by
  ext h; simp [mem_hubPart_iff]

theorem varPart_erase_inl {V K : Type*} [DecidableEq V] [DecidableEq K]
    (B : Finset (V ⊕ K)) (x : V) :
    varPart (B.erase (Sum.inl x)) = (varPart B).erase x := by
  ext v; simp [mem_varPart_iff]

theorem varPart_erase_inr {V K : Type*} [DecidableEq V] [DecidableEq K]
    (B : Finset (V ⊕ K)) (h : K) :
    varPart (B.erase (Sum.inr h)) = varPart B := by
  ext v; simp [mem_varPart_iff]

theorem hubPart_erase_inl {V K : Type*} [DecidableEq V] [DecidableEq K]
    (B : Finset (V ⊕ K)) (x : V) :
    hubPart (B.erase (Sum.inl x)) = hubPart B := by
  ext h; simp [mem_hubPart_iff]

theorem hubPart_erase_inr {V K : Type*} [DecidableEq V] [DecidableEq K]
    (B : Finset (V ⊕ K)) (hc : K) :
    hubPart (B.erase (Sum.inr hc)) = (hubPart B).erase hc := by
  ext h; simp [mem_hubPart_iff]

private theorem walk_mem_separator {W : Type*} {n : ℕ}
    (G : SimpleGraph W) (π : Fin n ≃ W) (i : Fin n)
    (Comp : Set W) (B : Finset W)
    (hB : ∀ b ∈ B, i.val < (π.symm b).val)
    (hclosed : ∀ z ∈ Comp, ∀ w : W, G.Adj z w → w ∈ Comp ∨ w ∈ B) :
    ∀ {a y : W} (q : G.Walk a y), y ∉ Comp → a ∈ Comp →
      (∀ z ∈ q.support, z = π i ∨ z = y ∨ (π.symm z).val < i.val) → y ∈ B := by
  intro a y q hy_not_comp ha hq
  induction q with
  | nil => exact absurd ha hy_not_comp
  | @cons a b y hadj rest ih =>
    rcases hclosed a ha b hadj with hb_comp | hb_B
    · exact ih hy_not_comp hb_comp (fun z hz => hq z (List.mem_cons_of_mem _ hz))
    · have hb_gt : i.val < (π.symm b).val := hB b hb_B
      have hb_sup : b ∈ (Walk.cons hadj rest).support :=
        List.mem_cons_of_mem _ rest.start_mem_support
      rcases hq b hb_sup with rfl | rfl | hlt
      · simp at hb_gt
      · exact hb_B
      · omega

/-- Separator degree bound: if `Comp` contains `π i` and only vertices eliminated before `i`,
`B` contains only vertices eliminated strictly after `i`, and every edge out of `Comp` lands
in `Comp ∪ B`, then `elimDegree G π i ≤ B.card`. -/
theorem elimDegree_le_of_separator {W : Type*} [Fintype W] {n : ℕ}
    (G : SimpleGraph W) (π : Fin n ≃ W) (i : Fin n)
    (Comp : Set W) (B : Finset W)
    (hu : π i ∈ Comp)
    (hComp : ∀ z ∈ Comp, z = π i ∨ (π.symm z).val < i.val)
    (hB : ∀ b ∈ B, i.val < (π.symm b).val)
    (hclosed : ∀ z ∈ Comp, ∀ y : W, G.Adj z y → y ∈ Comp ∨ y ∈ B) :
    elimDegree G π i ≤ B.card := by
  classical
  dsimp only [elimDegree]
  refine Finset.card_le_card ?_
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  rcases (elimGraph_adj_iff_walk G π (Nat.le_of_lt i.isLt) (π i) y).mp hy with
    ⟨_, hy_ge, hne, p, hp⟩
  have hy_gt : i.val < (π.symm y).val := by
    have hneq : π.symm y ≠ i := fun h => hne (by simpa using congrArg π h.symm)
    have hval : (π.symm y).val ≠ i.val := fun h => hneq (Fin.ext h)
    omega
  have hy_not_comp : y ∉ Comp := by
    intro hmem
    rcases hComp y hmem with rfl | hlt
    · exact hne rfl
    · omega
  exact walk_mem_separator G π i Comp B hB hclosed p hy_not_comp hu hp

/-- Build an `EliminationOrdering W` from a duplicate-free exhaustive list. -/
noncomputable def equivOfNodupComplete {W : Type*} [Fintype W]
    (l : List W) (hnodup : l.Nodup) (hmem : ∀ w : W, w ∈ l) :
    EliminationOrdering W := by
  classical
  have hlen : l.length = Fintype.card W := by
    have htoFin : l.toFinset = Finset.univ := by
      ext w; simp [hmem w]
    rw [← List.toFinset_card_of_nodup hnodup, htoFin, Finset.card_univ]
  refine Equiv.ofBijective (fun i : Fin (Fintype.card W) => l[i.val]'(by omega)) ⟨?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  · intro w
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (hmem w)
    exact ⟨⟨k, by omega⟩, hget⟩

theorem map_equivOfNodupComplete {W : Type*} [Fintype W]
    (l : List W) (hnodup : l.Nodup) (hmem : ∀ w : W, w ∈ l) :
    (List.finRange (Fintype.card W)).map (equivOfNodupComplete l hnodup hmem) = l := by
  classical
  have hlen : l.length = Fintype.card W := by
    have htoFin : l.toFinset = Finset.univ := by
      ext w; simp [hmem w]
    rw [← List.toFinset_card_of_nodup hnodup, htoFin, Finset.card_univ]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, equivOfNodupComplete]
    rfl

/-! ### 2. Non-Dependent Raw Pieces, Binary `MergeTree` & `localMergeCost` -/

/-- Non-dependent piece state using raw `ℕ` node IDs and eliminated component `verts`
prior to finalizing `PartialSumLifting`. -/
structure RawPiece (V K : Type*) where
  verts : Finset (V ⊕ K)
  boundary : Finset (V ⊕ K)
  sums : K → Option ℕ

/-- Binary merge tree over raw pieces: every internal node merges `left` and `right`,
eliminating `right`'s shared auxiliaries before `left`'s. -/
inductive MergeTree (α : Type*) where
  | leaf (a : α)
  | node (left right : MergeTree α)

/-- Flattened leaf list of a `MergeTree`. -/
def MergeTree.leaves {α : Type*} : MergeTree α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

/-- Number of internal binary merge steps in a `MergeTree`. -/
def MergeTree.numNodes {α : Type*} : MergeTree α → ℕ
  | .leaf _ => 0
  | .node l r => l.numNodes + r.numNodes + 1

theorem MergeTree.leaves_length {α : Type*} (t : MergeTree α) :
    t.leaves.length = t.numNodes + 1 := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [MergeTree.leaves, MergeTree.numNodes, List.length_append]
    omega

/-- Pure boundary union computed bottom-up on a `MergeTree` of `RawPiece`s. -/
def MergeTree.boundary {V K : Type*} [DecidableEq V] [DecidableEq K] :
    MergeTree (RawPiece V K) → Finset (V ⊕ K)
  | .leaf p => p.boundary
  | .node l r => l.boundary ∪ r.boundary

/-- Left-associative fold tree `(…((p₀ + p₁) + p₂) + … + p_{m-1})`. -/
def foldLeftTree {α : Type*} (a : α) (rest : List α) : MergeTree α :=
  rest.foldl (fun acc x => MergeTree.node acc (MergeTree.leaf x)) (MergeTree.leaf a)

theorem foldLeftTree_leaves {α : Type*} (a : α) (rest : List α) :
    (foldLeftTree a rest).leaves = a :: rest := by
  suffices h : ∀ (acc : MergeTree α) (xs : List α),
      (xs.foldl (fun t x => MergeTree.node t (MergeTree.leaf x)) acc).leaves = acc.leaves ++ xs by
    simpa [foldLeftTree, MergeTree.leaves] using h (MergeTree.leaf a) rest
  intro acc xs
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, MergeTree.leaves, List.append_assoc, List.singleton_append]

/-- Pure `Finset`-level local merge degree bound for merging boundary `B₁` (left) with `B₂` (right,
eliminated first), with root-term variables `M_bar` and optional closing constraint `closeH`. -/
def localMergeCost {V K : Type*} [DecidableEq V] [DecidableEq K]
    (B₁ B₂ : Finset (V ⊕ K)) (M_bar : Finset V) (closeH : Option K) : ℕ :=
  let Q₁ := varPart B₁
  let Q₂ := varPart B₂
  let J₁ := hubPart B₁
  let J₂ := hubPart B₂
  let shared := J₁ ∩ J₂
  if shared = ∅ then 0
  else
    match closeH with
    | some hc =>
        if hc ∈ shared then
          max ((Q₂ ∪ M_bar).card + (J₂.erase hc).card + 1)
              ((Q₁ ∪ Q₂ ∪ M_bar).card + ((J₁ ∪ J₂).erase hc).card + (shared.erase hc).card)
        else
          max (B₂.card + 1) ((B₁ ∪ B₂).card + shared.card - 1)
    | none =>
        max (B₂.card + 1) ((B₁ ∪ B₂).card + shared.card - 1)

/-- Pure `Finset`-level cost predicate for a `MergeTree`: every internal merge has local cost `≤ B`,
with `closeH` applied strictly at the root node. -/
def MergeTreeCostLe {V K : Type*} [DecidableEq V] [DecidableEq K]
    (M_bar : Finset V) (closeH : Option K) (B : ℕ) : MergeTree (RawPiece V K) → Prop
  | .leaf _ => True
  | .node l r =>
      MergeTreeCostLe M_bar none B l ∧
      MergeTreeCostLe M_bar none B r ∧
      localMergeCost l.boundary r.boundary M_bar closeH ≤ B

/-- A deterministic merge policy chooses a `MergeTree` permuting any nonempty `adjPs`, together
with a flag `closeAtHub` indicating whether to close `hc` on the final merge at hub steps. -/
structure MergePolicy (V K : Type*) where
  closeAtHub : Bool
  buildTree : V ⊕ K → (adjPs : List (RawPiece V K)) → adjPs ≠ [] → MergeTree (RawPiece V K)
  leaves_perm : ∀ v adjPs hne, (buildTree v adjPs hne).leaves.Perm adjPs

/-- Standard left-fold policy (`Algorithm 1`, `closeAtHub = false`). -/
def foldLeftPolicy (V K : Type*) : MergePolicy V K where
  closeAtHub := false
  buildTree := fun _ adjPs hne =>
    match adjPs, hne with
    | p :: rest, _ => foldLeftTree p rest
  leaves_perm := fun _ adjPs hne =>
    match adjPs, hne with
    | p :: rest, _ => by rw [foldLeftTree_leaves]

/-! ### 3. Executable Raw EGL State Machine -/

/-- Mutable raw builder state across macro-steps (zero dependent types). -/
structure RawEGLState {V K : Type*} (I : CouplingInstance V K) where
  nextId : K → ℕ
  parentOf : K → ℕ → ℕ
  rootOf : K → ℕ
  assignOf : (h : K) → Fin (I.terms h).length → ℕ
  createdAt : K → ℕ → ℕ
  emittedAt : K → ℕ → Option ℕ

/-- Initial empty raw state before macro-step `0`. -/
def RawEGLState.init {V K : Type*} (I : CouplingInstance V K) : RawEGLState I where
  nextId := fun _ => 0
  parentOf := fun _ _ => 0
  rootOf := fun _ => 0
  assignOf := fun _ _ => 0
  createdAt := fun _ _ => 0
  emittedAt := fun _ _ => none

/-- Allocate a fresh node ID `nextId h` for constraint `h` at macro-step `s`. -/
def RawEGLState.alloc {V K : Type*} [DecidableEq K] {I : CouplingInstance V K}
    (st : RawEGLState I) (h : K) (s : ℕ) : ℕ × RawEGLState I :=
  let id := st.nextId h
  (id, { st with
    nextId := fun k => if k = h then id + 1 else st.nextId k
    createdAt := fun k t => if k = h ∧ t = id then s else st.createdAt k t })

/-- Set `parentOf h child := par` and mark `child` as emitted at macro-step `s`. -/
def RawEGLState.setParent {V K : Type*} [DecidableEq K] {I : CouplingInstance V K}
    (st : RawEGLState I) (h : K) (child par s : ℕ) : RawEGLState I :=
  { st with
    parentOf := fun k t => if k = h ∧ t = child then par else st.parentOf k t
    emittedAt := fun k t => if k = h ∧ t = child then some s else st.emittedAt k t }

/-- Canonical duplicate-free enumeration of `K`, placing `closeH` first if present. -/
noncomputable def orderedKeys {K : Type*} [Fintype K] [DecidableEq K]
    (closeH : Option K) : List K :=
  let base := (Finset.univ : Finset K).toList
  match closeH with
  | none => base
  | some hc => hc :: base.erase hc

theorem orderedKeys_nodup {K : Type*} [Fintype K] [DecidableEq K] (closeH : Option K) :
    (orderedKeys closeH).Nodup := by
  dsimp only [orderedKeys]
  have hbase : (Finset.univ : Finset K).toList.Nodup := Finset.nodup_toList _
  cases closeH with
  | none => exact hbase
  | some hc =>
    rw [List.nodup_cons]
    exact ⟨List.Nodup.not_mem_erase hbase, hbase.erase hc⟩

theorem mem_orderedKeys {K : Type*} [Fintype K] [DecidableEq K] (closeH : Option K) (h : K) :
    h ∈ orderedKeys closeH := by
  dsimp only [orderedKeys]
  cases closeH with
  | none => simp
  | some hc =>
    by_cases heq : h = hc
    · subst heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne heq).mpr (by simp))

/-- Process one constraint `h` during a binary merge `p₁ + p₂`, emitting `n₂` before `n₁`. -/
def mergeOneKey {V K : Type*} [DecidableEq K] {I : CouplingInstance V K}
    (s : ℕ) (closeH : Option K)
    (p₁Sums p₂Sums : K → Option ℕ)
    (h : K)
    (curSums : K → Option ℕ) (emAcc : List (K × ℕ)) (st : RawEGLState I) :
    (K → Option ℕ) × List (K × ℕ) × RawEGLState I :=
  match p₁Sums h, p₂Sums h with
  | some n₁, some n₂ =>
      let (nid, st1) := st.alloc h s
      let st2 := (st1.setParent h n₂ nid s).setParent h n₁ nid s
      if closeH = some h then
        let st3 : RawEGLState I := { st2 with
          rootOf := fun k => if k = h then nid else st2.rootOf k
          parentOf := fun k t => if k = h ∧ t = nid then nid else st2.parentOf k t }
        (fun k => if k = h then none else curSums k, emAcc ++ [(h, n₂), (h, n₁)], st3)
      else
        (fun k => if k = h then some nid else curSums k, emAcc ++ [(h, n₂), (h, n₁)], st2)
  | _, _ => (curSums, emAcc, st)

/-- Non-leaf flag for a `MergeTree`. -/
def MergeTree.isNonLeaf {α : Type*} : MergeTree α → Bool
  | .leaf _ => false
  | .node _ _ => true

/-- Base sums for `mergeTwoRaw`: keeps constraints open in exactly one of `p₁, p₂`. -/
def mergeBaseSums {V K : Type*} (p₁ p₂ : RawPiece V K) : K → Option ℕ :=
  fun h => match p₁.sums h, p₂.sums h with
    | some n₁, none => some n₁
    | none, some n₂ => some n₂
    | _, _ => none

/-- Single binary merge of `p₁` (left) and `p₂` (right, eliminated first) along `orderedKeys closeH`. -/
noncomputable def mergeTwoRaw {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K}
    (s : ℕ) (closeH : Option K) (p₁ p₂ : RawPiece V K) (st : RawEGLState I) :
    RawPiece V K × List (K × ℕ) × RawEGLState I :=
  let (finalSums, em, st') :=
    (orderedKeys closeH).foldl
      (fun (acc : (K → Option ℕ) × List (K × ℕ) × RawEGLState I) h =>
        mergeOneKey s closeH p₁.sums p₂.sums h acc.1 acc.2.1 acc.2.2)
      (mergeBaseSums p₁ p₂, [], st)
  (⟨p₁.verts ∪ p₂.verts, p₁.boundary ∪ p₂.boundary, finalSums⟩, em, st')

/-- Evaluate a `MergeTree` bottom-up, applying `closeH` strictly at the root merge. -/
noncomputable def evalMergeTree {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} (s : ℕ) :
    Option K → MergeTree (RawPiece V K) → RawEGLState I →
      RawPiece V K × List (K × ℕ) × RawEGLState I
  | _, .leaf p, st => (p, [], st)
  | closeH, .node l r, st =>
      let (p₁, em₁, st₁) := evalMergeTree s none l st
      let (p₂, em₂, st₂) := evalMergeTree s none r st₁
      let (m, em₃, st₃) := mergeTwoRaw s closeH p₁ p₂ st₂
      (m, em₁ ++ em₂ ++ em₃, st₃)

/-- Predicate: term `i` of constraint `h` has `x` as its earliest variable along `π`, strictly
before hub `z_h`. -/
def isActiveTermAt {V K : Type*} {n : ℕ}
    (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K))
    (s : Fin n) (x : V) (h : K) (i : Fin (I.terms h).length) : Prop :=
  x ∈ ((I.terms h).get i).supp ∧
  s.val < (π.symm (Sum.inr h)).val ∧
  ∀ u ∈ ((I.terms h).get i).supp, s.val ≤ (π.symm (Sum.inl u)).val

/-- Predicate: term `i` of constraint `h` has all its variables eliminated strictly after hub `z_h`. -/
def isRootTermAt {V K : Type*} {n : ℕ}
    (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K))
    (s : Fin n) (h : K) (i : Fin (I.terms h).length) : Prop :=
  ∀ u ∈ ((I.terms h).get i).supp, s.val < (π.symm (Sum.inl u)).val

/-- Assign all terms satisfying `pred` for constraint `h` to node `nid`. -/
noncomputable def RawEGLState.assignWhere {V K : Type*} [DecidableEq K]
    {I : CouplingInstance V K}
    (st : RawEGLState I) (h : K) (pred : Fin (I.terms h).length → Prop) (nid : ℕ) :
    RawEGLState I :=
  letI := Classical.decPred pred
  { st with
    assignOf := fun k i =>
      if hk : k = h then
        if pred (hk ▸ i) then nid else st.assignOf k i
      else st.assignOf k i }

/-- Single-key update for `varNodeStep` at variable step `v = Sum.inl x`. -/
noncomputable def varNodeOneKey {V K : Type*} [DecidableEq K] {n : ℕ}
    (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K)) (s : Fin n) (x : V)
    (accSums : K → Option ℕ) (h : K)
    (cur : (K → Option ℕ) × List (K × ℕ) × RawEGLState I) :
    (K → Option ℕ) × List (K × ℕ) × RawEGLState I :=
  letI := Classical.dec (∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i)
  if ∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i then
    let (nid, st1) := cur.2.2.alloc h s.val
    let st2 := st1.assignWhere h (isActiveTermAt I π s x h) nid
    match accSums h with
    | some na =>
        let st3 := st2.setParent h na nid s.val
        (fun k => if k = h then some nid else cur.1 k, cur.2.1 ++ [(h, na)], st3)
    | none =>
        (fun k => if k = h then some nid else cur.1 k, cur.2.1, st2)
  else cur

/-- Variable-step node creation across all keys `h : K` for `v = Sum.inl x`. -/
noncomputable def varNodeStep {V K : Type*} [Fintype K] [DecidableEq K] {n : ℕ}
    (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K)) (s : Fin n) (x : V)
    (accSums : K → Option ℕ) (st : RawEGLState I) :
    (K → Option ℕ) × List (K × ℕ) × RawEGLState I :=
  (Finset.univ : Finset K).toList.foldl (fun cur h => varNodeOneKey I π s x accSums h cur)
    (accSums, [], st)

/-- Detailed output of one macro-step of the raw EGL simulation. -/
structure RawStepOutput {V K : Type*} (I : CouplingInstance V K) where
  acc : RawPiece V K
  acc' : RawPiece V K
  emMerge : List (K × ℕ)
  emNode : List (K × ℕ)
  emitStep : List (V ⊕ (K × ℕ))
  nextPieces : List (RawPiece V K)
  st' : RawEGLState I

/-- One full macro-step `s` of the raw EGL simulation along `π` using `policy`. -/
noncomputable def rawMacroStep {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K)))
    (pieces : List (RawPiece V K)) (st : RawEGLState I) :
    RawStepOutput I :=
  letI := Classical.decRel (hubGraph I).Adj
  let v := π s
  let adjPs := pieces.filter (fun p => v ∈ p.boundary)
  let stayPs := pieces.filter (fun p => v ∉ p.boundary)
  let unelimNbrs : Finset (V ⊕ K) :=
    Finset.univ.filter (fun u => s.val < (π.symm u).val ∧ (hubGraph I).Adj v u)
  let closeH : Option K := match v with
    | Sum.inr hc => if policy.closeAtHub then some hc else none
    | Sum.inl _ => none
  let (acc, emMerge, st1) :=
    if hne : adjPs ≠ [] then
      evalMergeTree s.val closeH (policy.buildTree v adjPs hne) st
    else
      (⟨∅, ∅, fun _ => none⟩, [], st)
  let (acc'Sums, emNode, emitStep, st2) :=
    match v with
    | Sum.inr hc =>
        match acc.sums hc with
        | none =>
            if 2 ≤ adjPs.length then
              let stR := st1.assignWhere hc (isRootTermAt I π s hc) (st1.rootOf hc)
              (acc.sums, [], emMerge.map Sum.inr, stR)
            else
              let (lf, stA) := st1.alloc hc s.val
              let (rt, stB) := stA.alloc hc s.val
              let stC := stB.setParent hc lf rt s.val
              let stD : RawEGLState I := { stC with
                rootOf := fun k => if k = hc then rt else stC.rootOf k
                parentOf := fun k t => if k = hc ∧ t = rt then rt else stC.parentOf k t }
              let stE := stD.assignWhere hc (fun i => i.val = 0) lf
              let stF := stE.assignWhere hc (fun i => i.val ≠ 0 ∧ isRootTermAt I π s hc i) rt
              (fun k => if k = hc then none else acc.sums k,
                [(hc, lf)], (emMerge ++ [(hc, lf)]).map Sum.inr, stF)
        | some na =>
            let (rt, stA) := st1.alloc hc s.val
            let stB := stA.setParent hc na rt s.val
            let stC : RawEGLState I := { stB with
              rootOf := fun k => if k = hc then rt else stB.rootOf k
              parentOf := fun k t => if k = hc ∧ t = rt then rt else stB.parentOf k t }
            let stD := stC.assignWhere hc (isRootTermAt I π s hc) rt
            (fun k => if k = hc then none else acc.sums k,
              [(hc, na)], (emMerge ++ [(hc, na)]).map Sum.inr, stD)
    | Sum.inl x =>
        let (s', emN, stV) := varNodeStep I π s x acc.sums st1
        (s', emN, (emMerge ++ emN).map Sum.inr ++ [Sum.inl x], stV)
  let acc' : RawPiece V K := ⟨insert v acc.verts, (acc.boundary ∪ unelimNbrs).erase v, acc'Sums⟩
  letI := Classical.dec (acc'.boundary.Nonempty ∨ ∃ h, (acc'.sums h).isSome)
  let nextPieces := if acc'.boundary.Nonempty ∨ ∃ h, (acc'.sums h).isSome then acc' :: stayPs else stayPs
  ⟨acc, acc', emMerge, emNode, emitStep, nextPieces, st2⟩

/-- Run the raw EGL simulation for the first `t ≤ n` macro-steps, returning `(pieces, st)`. -/
noncomputable def runRawEGLState {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) :
    (t : ℕ) → List (RawPiece V K) × RawEGLState I
  | 0 => ([], RawEGLState.init I)
  | t + 1 =>
      let prev := runRawEGLState I π policy t
      if ht : t < Fintype.card (V ⊕ K) then
        let res := rawMacroStep I π policy ⟨t, ht⟩ prev.1 prev.2
        (res.nextPieces, res.st')
      else prev

/-- Emitted raw vertex list at macro-step `s`. -/
noncomputable def rawStepEmit {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (policy : MergePolicy V K) (s : Fin (Fintype.card (V ⊕ K))) :
    List (V ⊕ (K × ℕ)) :=
  let prev := runRawEGLState I π policy s.val
  (rawMacroStep I π policy s prev.1 prev.2).emitStep

/-! ### 4. Specifications of `mergeTwoRaw`, `varNodeStep` & Hub Component Invariant -/

/-- Exact specification of folding `mergeOneKey` across a duplicate-free list `ks`. -/
theorem foldl_mergeOneKey_spec {V K : Type*} [DecidableEq K] {I : CouplingInstance V K}
    (s : ℕ) (closeH : Option K) (p₁Sums p₂Sums : K → Option ℕ)
    (ks : List K) (hnd : ks.Nodup)
    (initSums : K → Option ℕ) (initEm : List (K × ℕ)) (initSt : RawEGLState I)
    (hdisj : ∀ h ∈ ks, ∀ n₁ n₂, p₁Sums h = some n₁ → p₂Sums h = some n₂ → n₁ ≠ n₂)
    (hlt : ∀ h ∈ ks, ∀ n₁ n₂, p₁Sums h = some n₁ → p₂Sums h = some n₂ →
      n₁ < initSt.nextId h ∧ n₂ < initSt.nextId h) :
    let res := ks.foldl
      (fun (acc : (K → Option ℕ) × List (K × ℕ) × RawEGLState I) h =>
        mergeOneKey s closeH p₁Sums p₂Sums h acc.1 acc.2.1 acc.2.2)
      (initSums, initEm, initSt)
    res.2.1 = initEm ++ ks.flatMap (fun h =>
      match p₁Sums h, p₂Sums h with
      | some n₁, some n₂ => [(h, n₂), (h, n₁)]
      | _, _ => []) ∧
    res.2.2.assignOf = initSt.assignOf ∧
    (∀ h : K, h ∉ ks →
      res.1 h = initSums h ∧
      res.2.2.nextId h = initSt.nextId h ∧
      res.2.2.parentOf h = initSt.parentOf h ∧
      res.2.2.rootOf h = initSt.rootOf h ∧
      res.2.2.createdAt h = initSt.createdAt h ∧
      res.2.2.emittedAt h = initSt.emittedAt h) ∧
    (∀ h : K, h ∈ ks →
      match p₁Sums h, p₂Sums h with
      | some n₁, some n₂ =>
          let nid := initSt.nextId h
          res.2.2.nextId h = nid + 1 ∧
          res.2.2.createdAt h nid = s ∧
          (∀ t ≠ nid, res.2.2.createdAt h t = initSt.createdAt h t) ∧
          res.2.2.parentOf h n₁ = nid ∧
          res.2.2.parentOf h n₂ = nid ∧
          res.2.2.emittedAt h n₁ = some s ∧
          res.2.2.emittedAt h n₂ = some s ∧
          (∀ t, t ≠ n₁ → t ≠ n₂ → res.2.2.emittedAt h t = initSt.emittedAt h t) ∧
          (if closeH = some h then
            res.1 h = none ∧
            res.2.2.rootOf h = nid ∧
            res.2.2.parentOf h nid = nid ∧
            (∀ t, t ≠ n₁ → t ≠ n₂ → t ≠ nid → res.2.2.parentOf h t = initSt.parentOf h t)
          else
            res.1 h = some nid ∧
            res.2.2.rootOf h = initSt.rootOf h ∧
            (∀ t, t ≠ n₁ → t ≠ n₂ → res.2.2.parentOf h t = initSt.parentOf h t))
      | _, _ =>
          res.1 h = initSums h ∧
          res.2.2.nextId h = initSt.nextId h ∧
          res.2.2.parentOf h = initSt.parentOf h ∧
          res.2.2.rootOf h = initSt.rootOf h ∧
          res.2.2.createdAt h = initSt.createdAt h ∧
          res.2.2.emittedAt h = initSt.emittedAt h) := by
  induction ks generalizing initSums initEm initSt with
  | nil =>
    simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hk_not, hnd_ks⟩
    simp only [List.foldl_cons, List.flatMap_cons]
    have hstep_other : ∀ h : K, h ≠ k →
        let m1 := mergeOneKey s closeH p₁Sums p₂Sums k initSums initEm initSt
        m1.1 h = initSums h ∧
        m1.2.2.nextId h = initSt.nextId h ∧
        m1.2.2.parentOf h = initSt.parentOf h ∧
        m1.2.2.rootOf h = initSt.rootOf h ∧
        m1.2.2.createdAt h = initSt.createdAt h ∧
        m1.2.2.emittedAt h = initSt.emittedAt h := by
      intro h hne
      dsimp only [mergeOneKey]
      cases h1 : p₁Sums k <;> cases h2 : p₂Sums k <;>
        simp [RawEGLState.alloc, RawEGLState.setParent]
      split_ifs <;> simp [hne]
    have hstep_assign :
        (mergeOneKey s closeH p₁Sums p₂Sums k initSums initEm initSt).2.2.assignOf =
        initSt.assignOf := by
      dsimp only [mergeOneKey]
      cases p₁Sums k <;> cases p₂Sums k <;>
        simp [RawEGLState.alloc, RawEGLState.setParent]
      split_ifs <;> rfl
    have hstep_em :
        (mergeOneKey s closeH p₁Sums p₂Sums k initSums initEm initSt).2.1 =
        initEm ++ (match p₁Sums k, p₂Sums k with
          | some n₁, some n₂ => [(k, n₂), (k, n₁)]
          | _, _ => []) := by
      dsimp only [mergeOneKey]
      cases p₁Sums k <;> cases p₂Sums k <;> simp
      split_ifs <;> rfl
    let m1 := mergeOneKey s closeH p₁Sums p₂Sums k initSums initEm initSt
    have hih := ih hnd_ks m1.1 m1.2.1 m1.2.2
      (fun h hh => hdisj h (List.mem_cons_of_mem _ hh))
      (fun h hh n₁ n₂ hp1 hp2 => by
        have hne : h ≠ k := fun heq => hk_not (heq ▸ hh)
        rw [(hstep_other h hne).2.1]
        exact hlt h (List.mem_cons_of_mem _ hh) n₁ n₂ hp1 hp2)
    rcases hih with ⟨hem, hassign, hnot, hmem⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hem, hstep_em, List.append_assoc]
      cases p₁Sums k <;> cases p₂Sums k <;> rfl
    · rw [hassign, hstep_assign]
    · intro h hh
      have hne : h ≠ k := fun heq => hh (heq ▸ List.mem_cons_self)
      have hnk : h ∉ ks := fun hmem' => hh (List.mem_cons_of_mem _ hmem')
      rcases hnot h hnk with ⟨h1, h2, h3, h4, h5, h6⟩
      rcases hstep_other h hne with ⟨g1, g2, g3, g4, g5, g6⟩
      exact ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6⟩
    · intro h hh
      rcases List.mem_cons.mp hh with rfl | hks
      · rcases hnot h hk_not with ⟨h1, h2, h3, h4, h5, h6⟩
        cases hp1 : p₁Sums h with
        | none =>
          have hm1 : m1 = (initSums, initEm, initSt) := by
            simp only [m1, mergeOneKey, hp1]
          exact ⟨h1.trans (by rw [hm1]), h2.trans (by rw [hm1]), h3.trans (by rw [hm1]),
            h4.trans (by rw [hm1]), h5.trans (by rw [hm1]), h6.trans (by rw [hm1])⟩
        | some n₁ =>
          cases hp2 : p₂Sums h with
          | none =>
            have hm1 : m1 = (initSums, initEm, initSt) := by
              simp only [m1, mergeOneKey, hp1, hp2]
            exact ⟨h1.trans (by rw [hm1]), h2.trans (by rw [hm1]), h3.trans (by rw [hm1]),
              h4.trans (by rw [hm1]), h5.trans (by rw [hm1]), h6.trans (by rw [hm1])⟩
          | some n₂ =>
            have hne12 : n₁ ≠ n₂ := hdisj h List.mem_cons_self n₁ n₂ hp1 hp2
            have ⟨hlt1, hlt2⟩ := hlt h List.mem_cons_self n₁ n₂ hp1 hp2
            have hne1n : n₁ ≠ initSt.nextId h := Nat.ne_of_lt hlt1
            have hne2n : n₂ ≠ initSt.nextId h := Nat.ne_of_lt hlt2
            by_cases hcl : closeH = some h
            · have hm1_next : m1.2.2.nextId h = initSt.nextId h + 1 := by
                simp [m1, mergeOneKey, hp1, hp2, hcl, RawEGLState.alloc, RawEGLState.setParent]
              have hm1_cr : ∀ t, m1.2.2.createdAt h t =
                  if t = initSt.nextId h then s else initSt.createdAt h t := by
                intro t
                simp [m1, mergeOneKey, hp1, hp2, hcl, RawEGLState.alloc, RawEGLState.setParent]
              have hm1_par : ∀ t, m1.2.2.parentOf h t =
                  if t = initSt.nextId h then initSt.nextId h
                  else if t = n₁ then initSt.nextId h
                  else if t = n₂ then initSt.nextId h
                  else initSt.parentOf h t := by
                intro t
                simp [m1, mergeOneKey, hp1, hp2, hcl, RawEGLState.alloc, RawEGLState.setParent]
              have hm1_em : ∀ t, m1.2.2.emittedAt h t =
                  if t = n₁ then some s
                  else if t = n₂ then some s
                  else initSt.emittedAt h t := by
                intro t
                simp [m1, mergeOneKey, hp1, hp2, hcl, RawEGLState.alloc, RawEGLState.setParent]
              have hm1_sum : m1.1 h = none := by
                simp [m1, mergeOneKey, hp1, hp2, hcl]
              have hm1_rt : m1.2.2.rootOf h = initSt.nextId h := by
                simp [m1, mergeOneKey, hp1, hp2, hcl, RawEGLState.alloc]
              refine ⟨h2.trans hm1_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [h5, hm1_cr]; simp
              · intro t ht; rw [h5, hm1_cr]; simp [ht]
              · rw [h3, hm1_par]; simp [hne1n]
              · rw [h3, hm1_par]; simp [hne2n, hne12.symm]
              · rw [h6, hm1_em]; simp
              · rw [h6, hm1_em]; simp [hne12.symm]
              · intro t ht1 ht2; rw [h6, hm1_em]; simp [ht1, ht2]
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hcl)]
                refine ⟨h1.trans hm1_sum, h4.trans hm1_rt, ?_, ?_⟩
                · rw [h3, hm1_par]; simp
                · intro t ht1 ht2 htn; rw [h3, hm1_par]; simp [ht1, ht2, htn]
            · have hm1_next : m1.2.2.nextId h = initSt.nextId h + 1 := by
                simp [m1, mergeOneKey, hp1, hp2, hcl, RawEGLState.alloc, RawEGLState.setParent]
              have hm1_cr : ∀ t, m1.2.2.createdAt h t =
                  if t = initSt.nextId h then s else initSt.createdAt h t := by
                intro t
                simp [m1, mergeOneKey, hp1, hp2, hcl, RawEGLState.alloc, RawEGLState.setParent]
              have hm1_par : ∀ t, m1.2.2.parentOf h t =
                  if t = n₁ then initSt.nextId h
                  else if t = n₂ then initSt.nextId h
                  else initSt.parentOf h t := by
                intro t
                simp [m1, mergeOneKey, hp1, hp2, hcl, RawEGLState.alloc, RawEGLState.setParent]
              have hm1_em : ∀ t, m1.2.2.emittedAt h t =
                  if t = n₁ then some s
                  else if t = n₂ then some s
                  else initSt.emittedAt h t := by
                intro t
                simp [m1, mergeOneKey, hp1, hp2, hcl, RawEGLState.alloc, RawEGLState.setParent]
              have hm1_sum : m1.1 h = some (initSt.nextId h) := by
                simp [m1, mergeOneKey, hp1, hp2, hcl, RawEGLState.alloc]
              have hm1_rt : m1.2.2.rootOf h = initSt.rootOf h := by
                simp [m1, mergeOneKey, hp1, hp2, hcl, RawEGLState.alloc, RawEGLState.setParent]
              refine ⟨h2.trans hm1_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [h5, hm1_cr]; simp
              · intro t ht; rw [h5, hm1_cr]; simp [ht]
              · rw [h3, hm1_par]; simp
              · rw [h3, hm1_par]; simp [hne12.symm]
              · rw [h6, hm1_em]; simp
              · rw [h6, hm1_em]; simp [hne12.symm]
              · intro t ht1 ht2; rw [h6, hm1_em]; simp [ht1, ht2]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hcl)]
                refine ⟨h1.trans hm1_sum, h4.trans hm1_rt, ?_⟩
                intro t ht1 ht2; rw [h3, hm1_par]; simp [ht1, ht2]
      · have hne : h ≠ k := fun heq => hk_not (heq ▸ hks)
        rcases hstep_other h hne with ⟨g1, g2, g3, g4, g5, g6⟩
        have hm := hmem h hks
        cases hp1 : p₁Sums h with
        | none =>
          simp only [hp1] at hm ⊢
          exact ⟨hm.1.trans g1, hm.2.1.trans g2, hm.2.2.1.trans g3, hm.2.2.2.1.trans g4,
            hm.2.2.2.2.1.trans g5, hm.2.2.2.2.2.trans g6⟩
        | some n₁ =>
          cases hp2 : p₂Sums h with
          | none =>
            simp only [hp1, hp2] at hm ⊢
            exact ⟨hm.1.trans g1, hm.2.1.trans g2, hm.2.2.1.trans g3, hm.2.2.2.1.trans g4,
              hm.2.2.2.2.1.trans g5, hm.2.2.2.2.2.trans g6⟩
          | some n₂ =>
            simp only [hp1, hp2] at hm ⊢
            rw [g2, g3, g4, g5, g6] at hm
            exact hm

/-- Exact specification of `varNodeStep` across a duplicate-free key list `ks`. -/
theorem foldl_varNodeStep_spec {V K : Type*} [DecidableEq K] {n : ℕ}
    (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K)) (s : Fin n) (x : V)
    (accSums : K → Option ℕ) (ks : List K) (hnd : ks.Nodup)
    (initSums : K → Option ℕ) (initEm : List (K × ℕ)) (initSt : RawEGLState I) :
    let res := ks.foldl (fun cur h => varNodeOneKey I π s x accSums h cur)
      (initSums, initEm, initSt)
    res.2.1 = initEm ++ ks.flatMap (fun h =>
      letI := Classical.dec (∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i)
      if ∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i then
        match accSums h with | some na => [(h, na)] | none => []
      else []) ∧
    res.2.2.rootOf = initSt.rootOf ∧
    (∀ h : K, h ∉ ks →
      res.1 h = initSums h ∧
      res.2.2.nextId h = initSt.nextId h ∧
      res.2.2.parentOf h = initSt.parentOf h ∧
      res.2.2.assignOf h = initSt.assignOf h ∧
      res.2.2.createdAt h = initSt.createdAt h ∧
      res.2.2.emittedAt h = initSt.emittedAt h) ∧
    (∀ h : K, h ∈ ks →
      ((∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i) →
        let nid := initSt.nextId h
        res.1 h = some nid ∧
        res.2.2.nextId h = nid + 1 ∧
        res.2.2.createdAt h nid = s.val ∧
        (∀ t ≠ nid, res.2.2.createdAt h t = initSt.createdAt h t) ∧
        (∀ i : Fin (I.terms h).length,
          (isActiveTermAt I π s x h i → res.2.2.assignOf h i = nid) ∧
          (¬ isActiveTermAt I π s x h i → res.2.2.assignOf h i = initSt.assignOf h i)) ∧
        match accSums h with
        | some na =>
            res.2.2.parentOf h na = nid ∧
            (∀ t ≠ na, res.2.2.parentOf h t = initSt.parentOf h t) ∧
            res.2.2.emittedAt h na = some s.val ∧
            (∀ t ≠ na, res.2.2.emittedAt h t = initSt.emittedAt h t)
        | none =>
            res.2.2.parentOf h = initSt.parentOf h ∧
            res.2.2.emittedAt h = initSt.emittedAt h) ∧
      (¬ (∃ i : Fin (I.terms h).length, isActiveTermAt I π s x h i) →
        res.1 h = initSums h ∧
        res.2.2.nextId h = initSt.nextId h ∧
        res.2.2.parentOf h = initSt.parentOf h ∧
        res.2.2.assignOf h = initSt.assignOf h ∧
        res.2.2.createdAt h = initSt.createdAt h ∧
        res.2.2.emittedAt h = initSt.emittedAt h)) := by
  classical
  induction ks generalizing initSums initEm initSt with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hk_not, hnd_ks⟩
    simp only [List.foldl_cons, List.flatMap_cons]
    let m1 := varNodeOneKey I π s x accSums k (initSums, initEm, initSt)
    have hstep_root : m1.2.2.rootOf = initSt.rootOf := by
      dsimp only [m1, varNodeOneKey]
      split_ifs with hact
      · cases accSums k <;> rfl
      · rfl
    have hstep_em : m1.2.1 = initEm ++
        (letI := Classical.dec (∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i)
        if ∃ i : Fin (I.terms k).length, isActiveTermAt I π s x k i then
          match accSums k with | some na => [(k, na)] | none => []
        else []) := by
      dsimp only [m1, varNodeOneKey]
      split_ifs with hact
      · cases accSums k <;> simp
      · simp
    have hstep_other : ∀ h : K, h ≠ k →
        m1.1 h = initSums h ∧
        m1.2.2.nextId h = initSt.nextId h ∧
        m1.2.2.parentOf h = initSt.parentOf h ∧
        m1.2.2.assignOf h = initSt.assignOf h ∧
        m1.2.2.createdAt h = initSt.createdAt h ∧
        m1.2.2.emittedAt h = initSt.emittedAt h := by
      intro h hne
      dsimp only [m1, varNodeOneKey]
      split_ifs with hact
      · cases accSums k <;>
          simp [RawEGLState.alloc, RawEGLState.assignWhere, RawEGLState.setParent, hne]
      · simp
    have hih := ih hnd_ks m1.1 m1.2.1 m1.2.2
    rcases hih with ⟨hem, hroot, hnot, hmem⟩
    refine ⟨?_, hroot.trans hstep_root, ?_, ?_⟩
    · rw [hem, hstep_em, List.append_assoc]
    · intro h hh
      have hne : h ≠ k := fun heq => hh (heq ▸ List.mem_cons_self)
      have hnk : h ∉ ks := fun h' => hh (List.mem_cons_of_mem _ h')
      rcases hnot h hnk with ⟨h1, h2, h3, h4, h5, h6⟩
      rcases hstep_other h hne with ⟨g1, g2, g3, g4, g5, g6⟩
      exact ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6⟩
    · intro h hh
      rcases List.mem_cons.mp hh with rfl | hks
      · rcases hnot h hk_not with ⟨h1, h2, h3, h4, h5, h6⟩
        constructor
        · intro hact
          cases ha : accSums h with
          | none =>
            have hm1_sum : m1.1 h = some (initSt.nextId h) := by
              simp [m1, varNodeOneKey, hact, ha, RawEGLState.alloc]
            have hm1_next : m1.2.2.nextId h = initSt.nextId h + 1 := by
              simp [m1, varNodeOneKey, hact, ha, RawEGLState.alloc, RawEGLState.assignWhere]
            have hm1_cr : ∀ t, m1.2.2.createdAt h t =
                if t = initSt.nextId h then s.val else initSt.createdAt h t := by
              intro t
              simp [m1, varNodeOneKey, hact, ha, RawEGLState.alloc, RawEGLState.assignWhere]
            have hm1_asg : ∀ i,
                (isActiveTermAt I π s x h i → m1.2.2.assignOf h i = initSt.nextId h) ∧
                (¬ isActiveTermAt I π s x h i → m1.2.2.assignOf h i = initSt.assignOf h i) := by
              intro i
              constructor <;> intro hi <;>
                simp [m1, varNodeOneKey, hact, ha, RawEGLState.alloc, RawEGLState.assignWhere, hi]
            have hm1_par : m1.2.2.parentOf h = initSt.parentOf h := by
              simp [m1, varNodeOneKey, hact, ha, RawEGLState.alloc, RawEGLState.assignWhere]
            have hm1_em : m1.2.2.emittedAt h = initSt.emittedAt h := by
              simp [m1, varNodeOneKey, hact, ha, RawEGLState.alloc, RawEGLState.assignWhere]
            refine ⟨h1.trans hm1_sum, h2.trans hm1_next, ?_, ?_, ?_, h3.trans hm1_par,
              h6.trans hm1_em⟩
            · rw [h5, hm1_cr]; simp
            · intro t ht; rw [h5, hm1_cr]; simp [ht]
            · intro i; rw [h4]; exact hm1_asg i
          | some na =>
            have hm1_sum : m1.1 h = some (initSt.nextId h) := by
              simp [m1, varNodeOneKey, hact, ha, RawEGLState.alloc]
            have hm1_next : m1.2.2.nextId h = initSt.nextId h + 1 := by
              simp [m1, varNodeOneKey, hact, ha, RawEGLState.alloc, RawEGLState.assignWhere,
                RawEGLState.setParent]
            have hm1_cr : ∀ t, m1.2.2.createdAt h t =
                if t = initSt.nextId h then s.val else initSt.createdAt h t := by
              intro t
              simp [m1, varNodeOneKey, hact, ha, RawEGLState.alloc, RawEGLState.assignWhere,
                RawEGLState.setParent]
            have hm1_asg : ∀ i,
                (isActiveTermAt I π s x h i → m1.2.2.assignOf h i = initSt.nextId h) ∧
                (¬ isActiveTermAt I π s x h i → m1.2.2.assignOf h i = initSt.assignOf h i) := by
              intro i
              constructor <;> intro hi <;>
                simp [m1, varNodeOneKey, hact, ha, RawEGLState.alloc, RawEGLState.assignWhere,
                  RawEGLState.setParent, hi]
            have hm1_par : ∀ t, m1.2.2.parentOf h t =
                if t = na then initSt.nextId h else initSt.parentOf h t := by
              intro t
              simp [m1, varNodeOneKey, hact, ha, RawEGLState.alloc, RawEGLState.assignWhere,
                RawEGLState.setParent]
            have hm1_em : ∀ t, m1.2.2.emittedAt h t =
                if t = na then some s.val else initSt.emittedAt h t := by
              intro t
              simp [m1, varNodeOneKey, hact, ha, RawEGLState.alloc, RawEGLState.assignWhere,
                RawEGLState.setParent]
            refine ⟨h1.trans hm1_sum, h2.trans hm1_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [h5, hm1_cr]; simp
            · intro t ht; rw [h5, hm1_cr]; simp [ht]
            · intro i; rw [h4]; exact hm1_asg i
            · rw [h3, hm1_par]; simp
            · intro t ht; rw [h3, hm1_par]; simp [ht]
            · rw [h6, hm1_em]; simp
            · intro t ht; rw [h6, hm1_em]; simp [ht]
        · intro hnact
          have hm1 : m1 = (initSums, initEm, initSt) := by
            simp [m1, varNodeOneKey, hnact]
          exact ⟨h1.trans (by rw [hm1]), h2.trans (by rw [hm1]), h3.trans (by rw [hm1]),
            h4.trans (by rw [hm1]), h5.trans (by rw [hm1]), h6.trans (by rw [hm1])⟩
      · have hne : h ≠ k := fun heq => hk_not (heq ▸ hks)
        rcases hstep_other h hne with ⟨g1, g2, g3, g4, g5, g6⟩
        have hm := hmem h hks
        constructor
        · intro hact
          have hm1 := hm.1 hact
          rw [g2, g3, g4, g5, g6] at hm1
          exact hm1
        · intro hnact
          rcases hm.2 hnact with ⟨a1, a2, a3, a4, a5, a6⟩
          exact ⟨a1.trans g1, a2.trans g2, a3.trans g3, a4.trans g4, a5.trans g5, a6.trans g6⟩

/-- Pure hub-graph connected-component invariant for `pieces` at macro-step `s ≤ n`. -/
structure HubCompInv {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (s : ℕ) (pieces : List (RawPiece V K)) : Prop where
  verts_nonempty : ∀ p ∈ pieces, p.verts.Nonempty
  verts_lt : ∀ p ∈ pieces, ∀ x ∈ p.verts, (π.symm x).val < s
  verts_conn : ∀ p ∈ pieces, ((hubGraph I).induce (p.verts : Set (V ⊕ K))).Connected
  boundary_iff : ∀ p ∈ pieces, ∀ u : V ⊕ K,
    u ∈ p.boundary ↔ s ≤ (π.symm u).val ∧ ∃ x ∈ p.verts, (hubGraph I).Adj x u
  boundary_nonempty : ∀ p ∈ pieces, p.boundary.Nonempty
  verts_closed : ∀ p ∈ pieces, ∀ x ∈ p.verts, ∀ y : V ⊕ K,
    (π.symm y).val < s → (hubGraph I).Adj x y → y ∈ p.verts
  verts_disjoint : pieces.Pairwise (fun p₁ p₂ => Disjoint p₁.verts p₂.verts)
  complete_unelim : ∀ x y : V ⊕ K,
    (π.symm x).val < s → s ≤ (π.symm y).val → (hubGraph I).Adj x y →
    ∃ p ∈ pieces, x ∈ p.verts

/-- Every piece boundary in `HubCompInv` has cardinality `≤ elimWidth (hubGraph I) π`. -/
theorem HubCompInv.boundary_card_le {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {π : EliminationOrdering (V ⊕ K)} {s : ℕ}
    {pieces : List (RawPiece V K)} (hinv : HubCompInv I π s pieces)
    (_hs : s ≤ Fintype.card (V ⊕ K))
    {p : RawPiece V K} (hp : p ∈ pieces) :
    p.boundary.card ≤ elimWidth (hubGraph I) π := by
  classical
  obtain ⟨xMax, hxMax_mem, hxMax_ge⟩ :=
    p.verts.exists_max_image (fun x => (π.symm x).val) (hinv.verts_nonempty p hp)
  let t : Fin (Fintype.card (V ⊕ K)) := π.symm xMax
  have ht_lt : t.val < s := hinv.verts_lt p hp xMax hxMax_mem
  have hsub : p.boundary ⊆
      Finset.univ.filter (fun u => (elimGraph (hubGraph I) π t.val).Adj (π t) u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [elimGraph_adj_iff_walk (hubGraph I) π (Nat.le_of_lt t.isLt)]
    rcases (hinv.boundary_iff p hp u).mp hu with ⟨hu_ge, y, hy_mem, hyu⟩
    have hπt : π t = xMax := π.apply_symm_apply xMax
    rw [hπt]
    refine ⟨le_rfl, by omega, fun heq => by subst heq; omega, ?_⟩
    obtain ⟨w⟩ := (hinv.verts_conn p hp) ⟨xMax, hxMax_mem⟩ ⟨y, hy_mem⟩
    let w' : (hubGraph I).Walk xMax y := w.map (Embedding.induce _).toHom
    refine ⟨w'.append (Walk.cons hyu Walk.nil), ?_⟩
    intro z hz
    rw [Walk.support_append] at hz
    rcases List.mem_append.mp hz with h1 | h2
    · have hz_in : z ∈ p.verts := by
        have hmap : w'.support = w.support.map Subtype.val := Walk.support_map _ w
        rw [hmap] at h1
        rcases List.mem_map.mp h1 with ⟨⟨v, hv⟩, _, rfl⟩
        exact hv
      by_cases hzx : z = xMax
      · exact Or.inl hzx
      · right; right
        have hle : (π.symm z).val ≤ t.val := hxMax_ge z hz_in
        have hne : (π.symm z).val ≠ t.val := fun heq =>
          hzx (π.symm.injective (Fin.ext heq))
        omega
    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
      exact Or.inr (Or.inl h2)
  calc p.boundary.card
      ≤ (Finset.univ.filter (fun u => (elimGraph (hubGraph I) π t.val).Adj (π t) u)).card :=
        Finset.card_le_card hsub
    _ = elimDegree (hubGraph I) π t := rfl
    _ ≤ elimWidth (hubGraph I) π := Finset.le_sup (Finset.mem_univ t)

/-! ### 5. `termStep`, `evalMergeTree` Spec & Full Macro-Step Invariant `(I0)/(I1)` -/

/-- Exact macro-step at which term `i` of constraint `h` is assigned along `π`. -/
noncomputable def termStep {V K : Type*} {n : ℕ}
    (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K))
    (h : K) (i : Fin (I.terms h).length) : ℕ :=
  letI := Classical.dec
  let supp := ((I.terms h).get i).supp
  if hne : supp.Nonempty then
    min (π.symm (Sum.inr h)).val (supp.inf' hne (fun u => (π.symm (Sum.inl u)).val))
  else
    (π.symm (Sum.inr h)).val

theorem termStep_lt {V K : Type*} {n : ℕ}
    (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K))
    (h : K) (i : Fin (I.terms h).length) :
    termStep I π h i < n := by
  dsimp only [termStep]
  split_ifs
  · exact lt_of_le_of_lt (Nat.min_le_left _ _) (π.symm (Sum.inr h)).isLt
  · exact (π.symm (Sum.inr h)).isLt

theorem termStep_le_var {V K : Type*} {n : ℕ}
    (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K))
    (h : K) (i : Fin (I.terms h).length) {u : V} (hu : u ∈ ((I.terms h).get i).supp) :
    termStep I π h i ≤ (π.symm (Sum.inl u)).val := by
  dsimp only [termStep]
  have hne : ((I.terms h).get i).supp.Nonempty := ⟨u, hu⟩
  simp only [hne, ↓reduceDIte]
  exact le_trans (Nat.min_le_right _ _) (Finset.inf'_le (fun v => (π.symm (Sum.inl v)).val) hu)

theorem termStep_le_hub {V K : Type*} {n : ℕ}
    (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K))
    (h : K) (i : Fin (I.terms h).length) :
    termStep I π h i ≤ (π.symm (Sum.inr h)).val := by
  dsimp only [termStep]
  split_ifs
  · exact Nat.min_le_left _ _
  · exact le_rfl

theorem isActiveTermAt_iff_termStep {V K : Type*} {n : ℕ}
    (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K))
    (s : Fin n) (x : V) (h : K) (i : Fin (I.terms h).length) (hπs : π s = Sum.inl x) :
    isActiveTermAt I π s x h i ↔ termStep I π h i = s.val := by
  have hs_eq : (π.symm (Sum.inl x)).val = s.val := by rw [← hπs, π.symm_apply_apply]
  have hs_ne_hub : s.val ≠ (π.symm (Sum.inr h)).val := by
    intro heq
    have : π s = Sum.inr h := by
      have hfin : s = π.symm (Sum.inr h) := Fin.ext heq
      rw [hfin, π.apply_symm_apply]
    rw [hπs] at this
    exact Sum.inl_ne_inr this
  constructor
  · rintro ⟨hx, hlt_hub, hmin⟩
    have hne : ((I.terms h).get i).supp.Nonempty := ⟨x, hx⟩
    dsimp only [termStep]
    simp only [hne, ↓reduceDIte]
    have hinf : ((I.terms h).get i).supp.inf' hne (fun u => (π.symm (Sum.inl u)).val) = s.val := by
      apply le_antisymm
      · exact (Finset.inf'_le (fun u => (π.symm (Sum.inl u)).val) hx).trans (le_of_eq hs_eq)
      · exact (Finset.le_inf'_iff hne _).mpr (fun u hu => hmin u hu)
    rw [hinf]; omega
  · intro hts
    dsimp only [termStep] at hts
    split_ifs at hts with hne
    · have hlt_hub : s.val < (π.symm (Sum.inr h)).val := by
        have := Nat.min_le_left (π.symm (Sum.inr h)).val
          (((I.terms h).get i).supp.inf' hne (fun u => (π.symm (Sum.inl u)).val))
        omega
      have hinf : ((I.terms h).get i).supp.inf' hne (fun u => (π.symm (Sum.inl u)).val) = s.val := by
        omega
      obtain ⟨u₀, hu₀, hmin₀⟩ :=
        Finset.exists_mem_eq_inf' hne (fun u => (π.symm (Sum.inl u)).val)
      have hu₀_eq : u₀ = x := by
        have hfin : π.symm (Sum.inl u₀) = s := Fin.ext (hmin₀.symm.trans hinf)
        have : Sum.inl u₀ = π s := (π.symm_apply_eq.mp hfin)
        rw [hπs] at this
        exact Sum.inl.inj this
      subst hu₀_eq
      refine ⟨hu₀, hlt_hub, fun u hu => ?_⟩
      exact hinf ▸ Finset.inf'_le (fun v => (π.symm (Sum.inl v)).val) hu
    · exact absurd hts.symm hs_ne_hub

theorem isRootTermAt_iff_termStep {V K : Type*} {n : ℕ}
    (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K))
    (s : Fin n) (h : K) (i : Fin (I.terms h).length) (hπs : π s = Sum.inr h) :
    isRootTermAt I π s h i ↔ termStep I π h i = s.val := by
  have hs_eq : (π.symm (Sum.inr h)).val = s.val := by rw [← hπs, π.symm_apply_apply]
  dsimp only [isRootTermAt, termStep]
  split_ifs with hne
  · rw [hs_eq]
    constructor
    · intro hall
      have hgt : s.val < ((I.terms h).get i).supp.inf' hne (fun u => (π.symm (Sum.inl u)).val) :=
        (Finset.lt_inf'_iff hne).mpr (fun u hu => hall u hu)
      omega
    · intro hmin u hu
      have hle : s.val ≤ (π.symm (Sum.inl u)).val :=
        le_trans (by omega : s.val ≤ ((I.terms h).get i).supp.inf' hne _)
          (Finset.inf'_le (fun v => (π.symm (Sum.inl v)).val) hu)
      have hne' : s.val ≠ (π.symm (Sum.inl u)).val := by
        intro heq
        have : π s = Sum.inl u := by rw [Fin.ext heq, π.apply_symm_apply]
        rw [hπs] at this
        exact Sum.inl_ne_inr this.symm
      omega
  · simp only [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hs_eq]
    refine ⟨fun _ => rfl, fun _ u hu => ?_⟩
    change u ∈ ((I.terms h).get i).supp at hu
    rw [hne] at hu; simp at hu

theorem termStep_eq_or_adj {V K : Type*} {n : ℕ}
    (I : CouplingInstance V K) (hI : I.Valid) (π : Fin n ≃ (V ⊕ K))
    (h : K) (i : Fin (I.terms h).length) {u : V} (hu : u ∈ ((I.terms h).get i).supp) :
    let v0 := π ⟨termStep I π h i, termStep_lt I π h i⟩
    v0 = Sum.inl u ∨ (hubGraph I).Adj v0 (Sum.inl u) := by
  intro v0
  cases hv0 : v0 with
  | inr h' =>
    have hlt : termStep I π h i ≤ (π.symm (Sum.inr h)).val := termStep_le_hub I π h i
    have hpos : (π.symm (Sum.inr h')).val = termStep I π h i := by
      have : π.symm v0 = ⟨termStep I π h i, termStep_lt I π h i⟩ := π.symm_apply_apply _
      rw [hv0] at this; exact congrArg Fin.val this
    -- If `v0 = inr h'`, then `termStep = hubPos h`, so `h' = h`
    have hh' : h' = h := by
      by_cases heq : termStep I π h i = (π.symm (Sum.inr h)).val
      · have hfin : π.symm (Sum.inr h') = π.symm (Sum.inr h) := Fin.ext (hpos.trans heq)
        exact Sum.inr.inj (π.symm.injective hfin)
      · exfalso
        dsimp only [termStep] at heq hpos
        split_ifs at heq hpos with hne
        · have hinf : ((I.terms h).get i).supp.inf' hne (fun v => (π.symm (Sum.inl v)).val) =
              (π.symm (Sum.inr h')).val := by omega
          obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' hne (fun v => (π.symm (Sum.inl v)).val)
          have hfin : π.symm (Sum.inl u₀) = π.symm (Sum.inr h') := Fin.ext (hu₀.symm.trans hinf)
          exact Sum.inl_ne_inr (π.symm.injective hfin)
        · exact heq rfl
    cases hh'
    right
    exact ⟨(I.terms h).get i, List.get_mem _ _, hu⟩
  | inl x =>
    have hact := (isActiveTermAt_iff_termStep I π ⟨termStep I π h i, termStep_lt I π h i⟩
      x h i hv0).mpr rfl
    by_cases hxu : x = u
    · exact Or.inl (congrArg Sum.inl hxu)
    · right
      exact hI.2.2 h ((I.terms h).get i) (List.get_mem _ _) x hact.1 u hu hxu

/-- Reachability inside `{u | (π.symm u).val ≤ e}` in `hubGraph I`. -/
def ReachableUpTo {V K : Type*} {n : ℕ} (I : CouplingInstance V K) (π : Fin n ≃ (V ⊕ K))
    (e : ℕ) (a b : V ⊕ K) : Prop :=
  ∃ p : (hubGraph I).Walk a b, ∀ z ∈ p.support, (π.symm z).val ≤ e

theorem ReachableUpTo.refl {V K : Type*} {n : ℕ} {I : CouplingInstance V K} {π : Fin n ≃ (V ⊕ K)}
    {e : ℕ} {a : V ⊕ K} (ha : (π.symm a).val ≤ e) : ReachableUpTo I π e a a :=
  ⟨Walk.nil, fun z hz => by simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]⟩

theorem ReachableUpTo.trans {V K : Type*} {n : ℕ} {I : CouplingInstance V K} {π : Fin n ≃ (V ⊕ K)}
    {e : ℕ} {a b c : V ⊕ K} (h1 : ReachableUpTo I π e a b) (h2 : ReachableUpTo I π e b c) :
    ReachableUpTo I π e a c := by
  rcases h1 with ⟨p1, hp1⟩
  rcases h2 with ⟨p2, hp2⟩
  refine ⟨p1.append p2, fun z hz => ?_⟩
  rw [Walk.support_append] at hz
  rcases List.mem_append.mp hz with h | h
  · exact hp1 z h
  · exact hp2 z (List.mem_of_mem_tail h)

theorem ReachableUpTo.mono {V K : Type*} {n : ℕ} {I : CouplingInstance V K} {π : Fin n ≃ (V ⊕ K)}
    {e₁ e₂ : ℕ} {a b : V ⊕ K} (hle : e₁ ≤ e₂) (h : ReachableUpTo I π e₁ a b) :
    ReachableUpTo I π e₂ a b := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, fun z hz => (hp z hz).trans hle⟩

theorem HubCompInv.mem_verts_of_reachable {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} {π : EliminationOrdering (V ⊕ K)} {s e : ℕ}
    {pieces : List (RawPiece V K)} (hinv : HubCompInv I π s pieces)
    (hes : e < s) {p : RawPiece V K} (hp : p ∈ pieces) {a b : V ⊕ K}
    (ha : a ∈ p.verts) (hreach : ReachableUpTo I π e a b) : b ∈ p.verts := by
  rcases hreach with ⟨q, hq⟩
  induction q with
  | nil => exact ha
  | @cons x y _ hadj rest ih =>
    have hy_lt : (π.symm y).val < s := by
      have := hq y (List.mem_cons_of_mem _ rest.start_mem_support)
      omega
    exact ih (hinv.verts_closed p hp x ha y hy_lt hadj)
      (fun z hz => hq z (List.mem_cons_of_mem _ hz))

/-- Clean relational summary of a raw merge reduction (`mergeTwoRaw` or `evalMergeTree`). -/
structure MergeSummary {V K : Type*} [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} (s : ℕ) (closeH : Option K) (isNonLeaf : Bool)
    (leaves : List (RawPiece V K)) (st st' : RawEGLState I)
    (m : RawPiece V K) (em : List (K × ℕ)) : Prop where
  verts_iff : ∀ x, x ∈ m.verts ↔ ∃ p ∈ leaves, x ∈ p.verts
  boundary_iff : ∀ u, u ∈ m.boundary ↔ ∃ p ∈ leaves, u ∈ p.boundary
  sums_closed : ∀ h, closeH = some h → isNonLeaf = true → m.sums h = none
  sums_open : ∀ h, (closeH ≠ some h ∨ isNonLeaf = false) →
    ((m.sums h).isSome ↔ ∃ p ∈ leaves, (p.sums h).isSome)
  assign_eq : st'.assignOf = st.assignOf
  nextId_le : ∀ h, st.nextId h ≤ st'.nextId h
  createdAt_old : ∀ h t, t < st.nextId h → st'.createdAt h t = st.createdAt h t
  createdAt_new : ∀ h t, st.nextId h ≤ t → t < st'.nextId h → st'.createdAt h t = s
  emitted_pres : ∀ h t, t < st.nextId h → (st.emittedAt h t).isSome →
    st'.parentOf h t = st.parentOf h t ∧ st'.emittedAt h t = st.emittedAt h t
  unemitted_outside : ∀ h t, t < st.nextId h → st.emittedAt h t = none →
    (∀ p ∈ leaves, p.sums h ≠ some t) →
    st'.emittedAt h t = none ∧ st'.parentOf h t = st.parentOf h t
  out_sum_prop : ∀ h n, m.sums h = some n →
    n < st'.nextId h ∧ st'.emittedAt h n = none ∧
    (st.nextId h ≤ n ∨ ∃ p ∈ leaves, p.sums h = some n)
  newly_emitted : ∀ h t, t < st'.nextId h →
    ((st'.emittedAt h t = some s ∧ (t < st.nextId h → st.emittedAt h t = none)) ↔ (h, t) ∈ em)
  em_parent : ∀ h t, (h, t) ∈ em →
    t < st'.parentOf h t ∧ st'.parentOf h t < st'.nextId h ∧
    st'.createdAt h (st'.parentOf h t) = s ∧
    (st.nextId h ≤ t ∨ ∃ p ∈ leaves, p.sums h = some t)
  em_nodup : em.Nodup
  new_has_children : ∀ h t, st.nextId h ≤ t → t < st'.nextId h →
    ∃ c₁ c₂, c₁ < t ∧ c₂ < t ∧ c₁ ≠ c₂ ∧
      st'.emittedAt h c₁ = some s ∧ st'.emittedAt h c₂ = some s ∧
      st'.parentOf h c₁ = t ∧ st'.parentOf h c₂ = t
  root_closed : ∀ h, closeH = some h → isNonLeaf = true →
    st.nextId h ≤ st'.rootOf h ∧ st'.rootOf h < st'.nextId h ∧
    st'.parentOf h (st'.rootOf h) = st'.rootOf h ∧ st'.emittedAt h (st'.rootOf h) = none
  root_unclosed : ∀ h, (closeH ≠ some h ∨ isNonLeaf = false) →
    st'.rootOf h = st.rootOf h
  new_unemitted_is_out_or_root : ∀ h t, st.nextId h ≤ t → t < st'.nextId h →
    st'.emittedAt h t = none →
    m.sums h = some t ∨ (closeH = some h ∧ isNonLeaf = true ∧ t = st'.rootOf h)
  old_leaf_consumed : ∀ p ∈ leaves, ∀ h n, p.sums h = some n →
    st'.emittedAt h n = some s ∨ m.sums h = some n
  fresh_after : ∀ h t, st'.nextId h ≤ t → st'.emittedAt h t = none

theorem mergeTwoRaw_summary {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} (s : ℕ) (closeH : Option K)
    (p₁ p₂ : RawPiece V K) (st : RawEGLState I)
    (hdisj : ∀ h n₁ n₂, p₁.sums h = some n₁ → p₂.sums h = some n₂ → n₁ ≠ n₂)
    (hbounds : ∀ p ∈ [p₁, p₂], ∀ h n, p.sums h = some n →
      n < st.nextId h ∧ st.emittedAt h n = none)
    (hfresh : ∀ h t, st.nextId h ≤ t → st.emittedAt h t = none)
    (hclose : ∀ hc, closeH = some hc → (p₁.sums hc).isSome ∧ (p₂.sums hc).isSome) :
    let res := mergeTwoRaw s closeH p₁ p₂ st
    MergeSummary s closeH true [p₁, p₂] st res.2.2 res.1 res.2.1 := by
  dsimp only [mergeTwoRaw]
  have hspec := foldl_mergeOneKey_spec s closeH p₁.sums p₂.sums (orderedKeys closeH)
    (orderedKeys_nodup closeH) (mergeBaseSums p₁ p₂) [] st
    (fun h _ => hdisj h)
    (fun h _ n₁ n₂ hp1 hp2 =>
      ⟨(hbounds p₁ (by simp) h n₁ hp1).1, (hbounds p₂ (by simp) h n₂ hp2).1⟩)
  rcases hspec with ⟨hem_eq, hassign, _, hmem⟩
  simp only [List.nil_append] at hem_eq
  have hmem' : ∀ h : K, _ := fun h => hmem h (mem_orderedKeys closeH h)
  have hem_iff : ∀ h t, (h, t) ∈
      ((orderedKeys closeH).foldl
        (fun (acc : (K → Option ℕ) × List (K × ℕ) × RawEGLState I) k =>
          mergeOneKey s closeH p₁.sums p₂.sums k acc.1 acc.2.1 acc.2.2)
        (mergeBaseSums p₁ p₂, [], st)).2.1 ↔
      ∃ n₁ n₂, p₁.sums h = some n₁ ∧ p₂.sums h = some n₂ ∧ (t = n₁ ∨ t = n₂) := by
    intro h t
    rw [hem_eq, List.mem_flatMap]
    constructor
    · rintro ⟨k, _, hk⟩
      cases hp1 : p₁.sums k <;> cases hp2 : p₂.sums k <;> simp [hp1, hp2] at hk
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, _, hp1, hp2, Or.inr rfl⟩
      · exact ⟨_, _, hp1, hp2, Or.inl rfl⟩
    · rintro ⟨n₁, n₂, hp1, hp2, ht⟩
      refine ⟨h, mem_orderedKeys closeH h, ?_⟩
      rw [hp1, hp2]
      rcases ht with rfl | rfl <;> simp
  refine ⟨?_, ?_, ?_, ?_, hassign, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp
  · intro u; simp
  · intro h hcl _
    dsimp only
    rcases hclose h hcl with ⟨h1, h2⟩
    rcases Option.isSome_iff_exists.mp h1 with ⟨n₁, hn₁⟩
    rcases Option.isSome_iff_exists.mp h2 with ⟨n₂, hn₂⟩
    have hm := hmem' h
    rw [hn₁, hn₂] at hm
    have hcl_part := hm.2.2.2.2.2.2.2.2
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcl)] at hcl_part
    exact hcl_part.1
  · intro h hnc
    dsimp only
    have hne : closeH ≠ some h := hnc.resolve_right (by decide)
    have hm := hmem' h
    cases hp1 : p₁.sums h with
    | none =>
      cases hp2 : p₂.sums h with
      | none => simp only [hp1, hp2] at hm; simp [hm.1, mergeBaseSums, hp1, hp2]
      | some n₂ => simp only [hp1, hp2] at hm; simp [hm.1, mergeBaseSums, hp1, hp2]
    | some n₁ =>
      cases hp2 : p₂.sums h with
      | none => simp only [hp1, hp2] at hm; simp [hm.1, mergeBaseSums, hp1, hp2]
      | some n₂ =>
        simp only [hp1, hp2] at hm
        have hcl_part := hm.2.2.2.2.2.2.2.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hcl_part
        rw [hcl_part.1]; simp [hp1]
  · intro h
    have hm := hmem' h
    cases hp1 : p₁.sums h <;> cases hp2 : p₂.sums h <;> simp only [hp1, hp2] at hm
    · exact le_of_eq hm.2.1.symm
    · exact le_of_eq hm.2.1.symm
    · exact le_of_eq hm.2.1.symm
    · rw [hm.1]; exact Nat.le_succ _
  · intro h t ht
    have hm := hmem' h
    cases hp1 : p₁.sums h <;> cases hp2 : p₂.sums h <;> simp only [hp1, hp2] at hm
    · exact congrFun hm.2.2.2.2.1 t
    · exact congrFun hm.2.2.2.2.1 t
    · exact congrFun hm.2.2.2.2.1 t
    · exact hm.2.2.1 t (Nat.ne_of_lt ht)
  · intro h t hge hlt
    have hm := hmem' h
    cases hp1 : p₁.sums h <;> cases hp2 : p₂.sums h <;> simp only [hp1, hp2] at hm
    · rw [hm.2.1] at hlt; omega
    · rw [hm.2.1] at hlt; omega
    · rw [hm.2.1] at hlt; omega
    · rw [hm.1] at hlt
      have ht_eq : t = st.nextId h := by omega
      subst ht_eq; exact hm.2.1
  · intro h t ht hem_s
    have hm := hmem' h
    cases hp1 : p₁.sums h <;> cases hp2 : p₂.sums h <;> simp only [hp1, hp2] at hm
    · exact ⟨congrFun hm.2.2.1 t, congrFun hm.2.2.2.2.2 t⟩
    · exact ⟨congrFun hm.2.2.1 t, congrFun hm.2.2.2.2.2 t⟩
    · exact ⟨congrFun hm.2.2.1 t, congrFun hm.2.2.2.2.2 t⟩
    · rename_i n₁ n₂
      have hne1 : t ≠ n₁ := fun heq => by
        subst heq; simp [(hbounds p₁ (by simp) h t hp1).2] at hem_s
      have hne2 : t ≠ n₂ := fun heq => by
        subst heq; simp [(hbounds p₂ (by simp) h t hp2).2] at hem_s
      have hnen : t ≠ st.nextId h := Nat.ne_of_lt ht
      refine ⟨?_, hm.2.2.2.2.2.2.2.1 t hne1 hne2⟩
      have hcl_part := hm.2.2.2.2.2.2.2.2
      by_cases hcl : closeH = some h
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcl)] at hcl_part
        exact hcl_part.2.2.2 t hne1 hne2 hnen
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcl)] at hcl_part
        exact hcl_part.2.2 t hne1 hne2
  · intro h t ht hnone hout
    have hm := hmem' h
    cases hp1 : p₁.sums h <;> cases hp2 : p₂.sums h <;> simp only [hp1, hp2] at hm
    · exact ⟨by rw [congrFun hm.2.2.2.2.2 t]; exact hnone, congrFun hm.2.2.1 t⟩
    · exact ⟨by rw [congrFun hm.2.2.2.2.2 t]; exact hnone, congrFun hm.2.2.1 t⟩
    · exact ⟨by rw [congrFun hm.2.2.2.2.2 t]; exact hnone, congrFun hm.2.2.1 t⟩
    · rename_i n₁ n₂
      have hne1 : t ≠ n₁ := fun heq => hout p₁ (by simp) (heq ▸ hp1)
      have hne2 : t ≠ n₂ := fun heq => hout p₂ (by simp) (heq ▸ hp2)
      have hnen : t ≠ st.nextId h := Nat.ne_of_lt ht
      refine ⟨by rw [hm.2.2.2.2.2.2.2.1 t hne1 hne2]; exact hnone, ?_⟩
      have hcl_part := hm.2.2.2.2.2.2.2.2
      by_cases hcl : closeH = some h
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcl)] at hcl_part
        exact hcl_part.2.2.2 t hne1 hne2 hnen
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcl)] at hcl_part
        exact hcl_part.2.2 t hne1 hne2
  · intro h n hn
    dsimp only at hn
    have hm := hmem' h
    cases hp1 : p₁.sums h with
    | none =>
      cases hp2 : p₂.sums h with
      | none =>
        simp only [hp1, hp2] at hm
        rw [hm.1] at hn; simp [mergeBaseSums, hp1, hp2] at hn
      | some n₂ =>
        simp only [hp1, hp2] at hm
        rw [hm.1] at hn; simp only [mergeBaseSums, hp1, hp2, Option.some.injEq] at hn
        subst hn
        have hb := hbounds p₂ (by simp) h n₂ hp2
        exact ⟨hm.2.1 ▸ hb.1, (congrFun hm.2.2.2.2.2 n₂).trans hb.2, Or.inr ⟨p₂, by simp, hp2⟩⟩
    | some n₁ =>
      cases hp2 : p₂.sums h with
      | none =>
        simp only [hp1, hp2] at hm
        rw [hm.1] at hn; simp only [mergeBaseSums, hp1, hp2, Option.some.injEq] at hn
        subst hn
        have hb := hbounds p₁ (by simp) h n₁ hp1
        exact ⟨hm.2.1 ▸ hb.1, (congrFun hm.2.2.2.2.2 n₁).trans hb.2, Or.inr ⟨p₁, by simp, hp1⟩⟩
      | some n₂ =>
        simp only [hp1, hp2] at hm
        have hcl_part := hm.2.2.2.2.2.2.2.2
        by_cases hcl : closeH = some h
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcl)] at hcl_part
          rw [hcl_part.1] at hn; cases hn
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcl)] at hcl_part
          rw [hcl_part.1] at hn; cases hn
          have hne1 : st.nextId h ≠ n₁ := Nat.ne_of_gt (hbounds p₁ (by simp) h n₁ hp1).1
          have hne2 : st.nextId h ≠ n₂ := Nat.ne_of_gt (hbounds p₂ (by simp) h n₂ hp2).1
          exact ⟨by rw [hm.1]; exact Nat.lt_succ_self _,
            (hm.2.2.2.2.2.2.2.1 _ hne1 hne2).trans (hfresh h _ le_rfl),
            Or.inl le_rfl⟩
  · intro h t ht
    rw [hem_iff]
    have hm := hmem' h
    constructor
    · rintro ⟨hem_t, hnone_t⟩
      cases hp1 : p₁.sums h with
      | none =>
        cases hp2 : p₂.sums h <;> simp only [hp1, hp2] at hm
        · rw [hm.2.1] at ht
          rw [congrFun hm.2.2.2.2.2 t] at hem_t
          rw [hnone_t ht] at hem_t; cases hem_t
        · rw [hm.2.1] at ht
          rw [congrFun hm.2.2.2.2.2 t] at hem_t
          rw [hnone_t ht] at hem_t; cases hem_t
      | some n₁ =>
        cases hp2 : p₂.sums h with
        | none =>
          simp only [hp1, hp2] at hm
          rw [hm.2.1] at ht
          rw [congrFun hm.2.2.2.2.2 t] at hem_t
          rw [hnone_t ht] at hem_t; cases hem_t
        | some n₂ =>
          simp only [hp1, hp2] at hm
          by_cases h1 : t = n₁
          · exact ⟨n₁, n₂, rfl, rfl, Or.inl h1⟩
          · by_cases h2 : t = n₂
            · exact ⟨n₁, n₂, rfl, rfl, Or.inr h2⟩
            · rw [hm.2.2.2.2.2.2.2.1 t h1 h2] at hem_t
              by_cases hlt' : t < st.nextId h
              · rw [hnone_t hlt'] at hem_t; cases hem_t
              · rw [hfresh h t (by omega)] at hem_t; cases hem_t
    · rintro ⟨n₁, n₂, hp1, hp2, ht'⟩
      simp only [hp1, hp2] at hm
      rcases ht' with rfl | rfl
      · exact ⟨hm.2.2.2.2.2.1, fun _ => (hbounds p₁ (by simp) h t hp1).2⟩
      · exact ⟨hm.2.2.2.2.2.2.1, fun _ => (hbounds p₂ (by simp) h t hp2).2⟩
  · intro h t ht_mem
    rcases (hem_iff h t).mp ht_mem with ⟨n₁, n₂, hp1, hp2, ht'⟩
    have hm := hmem' h
    simp only [hp1, hp2] at hm
    have hb1 := (hbounds p₁ (by simp) h n₁ hp1).1
    have hb2 := (hbounds p₂ (by simp) h n₂ hp2).1
    rcases ht' with rfl | rfl
    · exact ⟨by rw [hm.2.2.2.1]; exact hb1, by rw [hm.2.2.2.1, hm.1]; exact Nat.lt_succ_self _,
        by rw [hm.2.2.2.1]; exact hm.2.1, Or.inr ⟨p₁, by simp, hp1⟩⟩
    · exact ⟨by rw [hm.2.2.2.2.1]; exact hb2, by rw [hm.2.2.2.2.1, hm.1]; exact Nat.lt_succ_self _,
        by rw [hm.2.2.2.2.1]; exact hm.2.1, Or.inr ⟨p₂, by simp, hp2⟩⟩
  · rw [hem_eq, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro k _
      cases hp1 : p₁.sums k <;> cases hp2 : p₂.sums k <;> simp
      exact (hdisj k _ _ hp1 hp2).symm
    · exact (orderedKeys_nodup closeH).imp (fun {a b} hab x hx1 hx2 => by
        cases h1 : p₁.sums a <;> cases h2 : p₂.sums a <;> simp [h1, h2] at hx1
        cases h3 : p₁.sums b <;> cases h4 : p₂.sums b <;> simp [h3, h4] at hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> exact hab (congrArg Prod.fst h))
  · intro h t hge hlt
    have hm := hmem' h
    cases hp1 : p₁.sums h <;> cases hp2 : p₂.sums h <;> simp only [hp1, hp2] at hm
    · rw [hm.2.1] at hlt; omega
    · rw [hm.2.1] at hlt; omega
    · rw [hm.2.1] at hlt; omega
    · rename_i n₁ n₂
      rw [hm.1] at hlt
      have ht_eq : t = st.nextId h := by omega
      subst ht_eq
      exact ⟨n₁, n₂, (hbounds p₁ (by simp) h n₁ hp1).1, (hbounds p₂ (by simp) h n₂ hp2).1,
        hdisj h n₁ n₂ hp1 hp2, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩
  · intro h hcl _
    rcases hclose h hcl with ⟨h1, h2⟩
    rcases Option.isSome_iff_exists.mp h1 with ⟨n₁, hn₁⟩
    rcases Option.isSome_iff_exists.mp h2 with ⟨n₂, hn₂⟩
    have hm := hmem' h
    simp only [hn₁, hn₂] at hm
    have hcl_part := hm.2.2.2.2.2.2.2.2
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcl)] at hcl_part
    have hne1 : st.nextId h ≠ n₁ := Nat.ne_of_gt (hbounds p₁ (by simp) h n₁ hn₁).1
    have hne2 : st.nextId h ≠ n₂ := Nat.ne_of_gt (hbounds p₂ (by simp) h n₂ hn₂).1
    rw [hcl_part.2.1]
    exact ⟨le_rfl, by rw [hm.1]; exact Nat.lt_succ_self _, hcl_part.2.2.1,
      (hm.2.2.2.2.2.2.2.1 _ hne1 hne2).trans (hfresh h _ le_rfl)⟩
  · intro h hnc
    have hne : closeH ≠ some h := hnc.resolve_right (by decide)
    have hm := hmem' h
    cases hp1 : p₁.sums h <;> cases hp2 : p₂.sums h <;> simp only [hp1, hp2] at hm
    · exact hm.2.2.2.1
    · exact hm.2.2.2.1
    · exact hm.2.2.2.1
    · have hcl_part := hm.2.2.2.2.2.2.2.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hcl_part
      exact hcl_part.2.1
  · intro h t hge hlt _
    dsimp only
    have hm := hmem' h
    cases hp1 : p₁.sums h <;> cases hp2 : p₂.sums h <;> simp only [hp1, hp2] at hm
    · rw [hm.2.1] at hlt; omega
    · rw [hm.2.1] at hlt; omega
    · rw [hm.2.1] at hlt; omega
    · rw [hm.1] at hlt
      have ht_eq : t = st.nextId h := by omega
      subst ht_eq
      have hcl_part := hm.2.2.2.2.2.2.2.2
      by_cases hcl : closeH = some h
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcl)] at hcl_part
        exact Or.inr ⟨hcl, rfl, hcl_part.2.1.symm⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcl)] at hcl_part
        exact Or.inl hcl_part.1
  · intro p hp h n hn
    dsimp only
    have hm := hmem' h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · cases hp2 : p₂.sums h with
      | none =>
        simp only [hn, hp2] at hm
        exact Or.inr (by rw [hm.1]; simp [mergeBaseSums, hn, hp2])
      | some n₂ =>
        simp only [hn, hp2] at hm
        exact Or.inl hm.2.2.2.2.2.1
    · cases hp1 : p₁.sums h with
      | none =>
        simp only [hp1, hn] at hm
        exact Or.inr (by rw [hm.1]; simp [mergeBaseSums, hp1, hn])
      | some n₁ =>
        simp only [hp1, hn] at hm
        exact Or.inl hm.2.2.2.2.2.2.1
  · intro h t ht
    have hm := hmem' h
    cases hp1 : p₁.sums h <;> cases hp2 : p₂.sums h <;> simp only [hp1, hp2] at hm
    · rw [hm.2.1] at ht; exact (congrFun hm.2.2.2.2.2 t).trans (hfresh h t ht)
    · rw [hm.2.1] at ht; exact (congrFun hm.2.2.2.2.2 t).trans (hfresh h t ht)
    · rw [hm.2.1] at ht; exact (congrFun hm.2.2.2.2.2 t).trans (hfresh h t ht)
    · rename_i n₁ n₂
      rw [hm.1] at ht
      have hne1 : t ≠ n₁ := Nat.ne_of_gt (lt_of_lt_of_le (hbounds p₁ (by simp) h n₁ hp1).1 (by omega))
      have hne2 : t ≠ n₂ := Nat.ne_of_gt (lt_of_lt_of_le (hbounds p₂ (by simp) h n₂ hp2).1 (by omega))
      exact (hm.2.2.2.2.2.2.2.1 t hne1 hne2).trans (hfresh h t (by omega))

/-- Composing `evalMergeTree` bottom-up yields a `MergeSummary` on `t.leaves`. -/
theorem evalMergeTree_summary {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    {I : CouplingInstance V K} (s : ℕ) (closeH : Option K) (t : MergeTree (RawPiece V K))
    (st : RawEGLState I)
    (hdisj : t.leaves.Pairwise (fun p₁ p₂ =>
      ∀ h n₁ n₂, p₁.sums h = some n₁ → p₂.sums h = some n₂ → n₁ ≠ n₂))
    (hbounds : ∀ p ∈ t.leaves, ∀ h n, p.sums h = some n →
      n < st.nextId h ∧ st.emittedAt h n = none)
    (hfresh : ∀ h t', st.nextId h ≤ t' → st.emittedAt h t' = none)
    (hclose : ∀ hc, closeH = some hc → ∀ p ∈ t.leaves, (p.sums hc).isSome) :
    let res := evalMergeTree s closeH t st
    MergeSummary s closeH t.isNonLeaf t.leaves st res.2.2 res.1 res.2.1 := by
  induction t generalizing closeH st with
  | leaf p =>
    dsimp only [evalMergeTree, MergeTree.leaves, MergeTree.isNonLeaf] at hdisj hbounds hclose ⊢
    refine ⟨(by intro x; simp), (by intro u; simp), (by intro _ _ h; cases h),
      (by intro h _; simp), rfl, (fun _ => le_rfl), (fun _ _ _ => rfl),
      (fun _ _ h1 h2 => by omega), (fun _ _ _ _ => ⟨rfl, rfl⟩),
      (fun _ _ _ hnone _ => ⟨hnone, rfl⟩),
      (fun h n hn => ⟨(hbounds p (by simp) h n hn).1, (hbounds p (by simp) h n hn).2,
        Or.inr ⟨p, by simp, hn⟩⟩),
      (fun h t ht => by
        refine ⟨fun ⟨h1, h2⟩ => ?_, by simp⟩
        rw [h2 ht] at h1; cases h1),
      (by simp), List.nodup_nil, (fun _ _ h1 h2 => by omega),
      (by intro _ _ h; cases h), (fun _ _ => rfl), (fun _ _ h1 h2 _ => by omega),
      (fun q hq h n hn => by simp at hq; subst hq; exact Or.inr hn), hfresh⟩
  | node l r ihl ihr =>
    dsimp only [evalMergeTree, MergeTree.leaves, MergeTree.isNonLeaf] at hdisj hbounds hclose ⊢
    rw [List.pairwise_append] at hdisj
    rcases hdisj with ⟨hdisj_l, hdisj_r, hdisj_lr⟩
    have hbl : ∀ p ∈ l.leaves, ∀ h n, p.sums h = some n →
        n < st.nextId h ∧ st.emittedAt h n = none :=
      fun p hp => hbounds p (List.mem_append_left _ hp)
    have hbr : ∀ p ∈ r.leaves, ∀ h n, p.sums h = some n →
        n < st.nextId h ∧ st.emittedAt h n = none :=
      fun p hp => hbounds p (List.mem_append_right _ hp)
    let res₁ := evalMergeTree s none l st
    have hs₁ : MergeSummary s none _ l.leaves st res₁.2.2 res₁.1 res₁.2.1 :=
      ihl none st hdisj_l hbl hfresh (by intro _ h; cases h)
    have hbr₁ : ∀ p ∈ r.leaves, ∀ h n, p.sums h = some n →
        n < res₁.2.2.nextId h ∧ res₁.2.2.emittedAt h n = none := by
      intro p hp h n hn
      have hb := hbr p hp h n hn
      have hout : ∀ q ∈ l.leaves, q.sums h ≠ some n := fun q hq hqn =>
        hdisj_lr q hq p hp h n n hqn hn rfl
      exact ⟨lt_of_lt_of_le hb.1 (hs₁.nextId_le h),
        (hs₁.unemitted_outside h n hb.1 hb.2 hout).1⟩
    let res₂ := evalMergeTree s none r res₁.2.2
    have hs₂ : MergeSummary s none _ r.leaves res₁.2.2 res₂.2.2 res₂.1 res₂.2.1 :=
      ihr none res₁.2.2 hdisj_r hbr₁ hs₁.fresh_after (by intro _ h; cases h)
    have hdisj₁₂ : ∀ h n₁ n₂, res₁.1.sums h = some n₁ → res₂.1.sums h = some n₂ → n₁ ≠ n₂ := by
      intro h n₁ n₂ hn₁ hn₂ heq
      subst heq
      have hp1 := hs₁.out_sum_prop h n₁ hn₁
      have hp2 := hs₂.out_sum_prop h n₁ hn₂
      rcases hp2.2.2 with hge | ⟨p₂, hp₂_mem, hp₂_sum⟩
      · exact absurd hp1.1 (not_lt_of_ge hge)
      · rcases hp1.2.2 with hge1 | ⟨p₁, hp₁_mem, hp₁_sum⟩
        · exact absurd (hbr p₂ hp₂_mem h n₁ hp₂_sum).1 (not_lt_of_ge hge1)
        · exact hdisj_lr p₁ hp₁_mem p₂ hp₂_mem h n₁ n₁ hp₁_sum hp₂_sum rfl
    have hbounds₁₂ : ∀ p ∈ [res₁.1, res₂.1], ∀ h n, p.sums h = some n →
        n < res₂.2.2.nextId h ∧ res₂.2.2.emittedAt h n = none := by
      intro p hp h n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · have hp1 := hs₁.out_sum_prop h n hn
        have hout : ∀ q ∈ r.leaves, q.sums h ≠ some n := by
          intro q hq hqn
          rcases hp1.2.2 with hge1 | ⟨p₁, hp₁_mem, hp₁_sum⟩
          · exact absurd (hbr q hq h n hqn).1 (not_lt_of_ge hge1)
          · exact hdisj_lr p₁ hp₁_mem q hq h n n hp₁_sum hqn rfl
        exact ⟨lt_of_lt_of_le hp1.1 (hs₂.nextId_le h),
          (hs₂.unemitted_outside h n hp1.1 hp1.2.1 hout).1⟩
      · have hp2 := hs₂.out_sum_prop h n hn
        exact ⟨hp2.1, hp2.2.1⟩
    have hl_ne : l.leaves ≠ [] := by
      intro h; have := l.leaves_length; rw [h] at this; simp at this
    have hr_ne : r.leaves ≠ [] := by
      intro h; have := r.leaves_length; rw [h] at this; simp at this
    have hclose₁₂ : ∀ hc, closeH = some hc → (res₁.1.sums hc).isSome ∧ (res₂.1.sums hc).isSome := by
      intro hc hcl
      obtain ⟨pl, hpl⟩ := List.exists_mem_of_ne_nil l.leaves hl_ne
      obtain ⟨pr, hpr⟩ := List.exists_mem_of_ne_nil r.leaves hr_ne
      exact ⟨(hs₁.sums_open hc (Or.inl (by simp))).mpr
          ⟨pl, hpl, hclose hc hcl pl (List.mem_append_left _ hpl)⟩,
        (hs₂.sums_open hc (Or.inl (by simp))).mpr
          ⟨pr, hpr, hclose hc hcl pr (List.mem_append_right _ hpr)⟩⟩
    let res₃ := mergeTwoRaw s closeH res₁.1 res₂.1 res₂.2.2
    have hs₃ : MergeSummary s closeH true [res₁.1, res₂.1] res₂.2.2 res₃.2.2 res₃.1 res₃.2.1 :=
      mergeTwoRaw_summary s closeH res₁.1 res₂.1 res₂.2.2 hdisj₁₂ hbounds₁₂ hs₂.fresh_after hclose₁₂
    -- Now compose `hs₁`, `hs₂`, `hs₃`!
    have hle12 : ∀ h, st.nextId h ≤ res₂.2.2.nextId h := fun h =>
      (hs₁.nextId_le h).trans (hs₂.nextId_le h)
    have hle13 : ∀ h, st.nextId h ≤ res₃.2.2.nextId h := fun h =>
      (hle12 h).trans (hs₃.nextId_le h)
    refine ⟨?_, ?_, hs₃.sums_closed, ?_, ?_, hle13, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs₃.fresh_after⟩
    · intro x
      rw [hs₃.verts_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        hs₁.verts_iff, hs₂.verts_iff, List.mem_append]
      constructor
      · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
        · exact ⟨p, Or.inl hp, hx⟩
        · exact ⟨p, Or.inr hp, hx⟩
      · rintro ⟨p, hp | hp, hx⟩
        · exact Or.inl ⟨p, hp, hx⟩
        · exact Or.inr ⟨p, hp, hx⟩
    · intro u
      rw [hs₃.boundary_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        hs₁.boundary_iff, hs₂.boundary_iff, List.mem_append]
      constructor
      · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
        · exact ⟨p, Or.inl hp, hu⟩
        · exact ⟨p, Or.inr hp, hu⟩
      · rintro ⟨p, hp | hp, hu⟩
        · exact Or.inl ⟨p, hp, hu⟩
        · exact Or.inr ⟨p, hp, hu⟩
    · intro h hnc
      have hne : closeH ≠ some h := hnc.resolve_right (by decide)
      rw [hs₃.sums_open h (Or.inl hne)]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        hs₁.sums_open h (Or.inl (by simp)), hs₂.sums_open h (Or.inl (by simp)), List.mem_append]
      constructor
      · rintro (⟨p, hp, hs⟩ | ⟨p, hp, hs⟩)
        · exact ⟨p, Or.inl hp, hs⟩
        · exact ⟨p, Or.inr hp, hs⟩
      · rintro ⟨p, hp | hp, hs⟩
        · exact Or.inl ⟨p, hp, hs⟩
        · exact Or.inr ⟨p, hp, hs⟩
    · exact hs₃.assign_eq.trans (hs₂.assign_eq.trans hs₁.assign_eq)
    · intro h t ht
      rw [hs₃.createdAt_old h t (lt_of_lt_of_le ht (hle12 h)),
        hs₂.createdAt_old h t (lt_of_lt_of_le ht (hs₁.nextId_le h)),
        hs₁.createdAt_old h t ht]
    · intro h t hge hlt
      by_cases h1 : t < res₁.2.2.nextId h
      · rw [hs₃.createdAt_old h t (lt_of_lt_of_le h1 (hs₂.nextId_le h)),
          hs₂.createdAt_old h t h1, hs₁.createdAt_new h t hge h1]
      · by_cases h2 : t < res₂.2.2.nextId h
        · rw [hs₃.createdAt_old h t h2, hs₂.createdAt_new h t (by omega) h2]
        · exact hs₃.createdAt_new h t (by omega) hlt
    · intro h t ht hem_s
      have p1 := hs₁.emitted_pres h t ht hem_s
      have hem1 : (res₁.2.2.emittedAt h t).isSome := p1.2 ▸ hem_s
      have p2 := hs₂.emitted_pres h t (lt_of_lt_of_le ht (hs₁.nextId_le h)) hem1
      have hem2 : (res₂.2.2.emittedAt h t).isSome := p2.2 ▸ hem1
      have p3 := hs₃.emitted_pres h t (lt_of_lt_of_le ht (hle12 h)) hem2
      exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.trans (p2.2.trans p1.2)⟩
    · intro h t ht hnone hout
      have hout1 : ∀ p ∈ l.leaves, p.sums h ≠ some t :=
        fun p hp => hout p (List.mem_append_left _ hp)
      have hout2 : ∀ p ∈ r.leaves, p.sums h ≠ some t :=
        fun p hp => hout p (List.mem_append_right _ hp)
      have p1 := hs₁.unemitted_outside h t ht hnone hout1
      have p2 := hs₂.unemitted_outside h t (lt_of_lt_of_le ht (hs₁.nextId_le h)) p1.1 hout2
      have hout3 : ∀ p ∈ [res₁.1, res₂.1], p.sums h ≠ some t := by
        intro p hp hpt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · rcases (hs₁.out_sum_prop h t hpt).2.2 with hge | ⟨q, hq, hqt⟩
          · omega
          · exact hout1 q hq hqt
        · rcases (hs₂.out_sum_prop h t hpt).2.2 with hge | ⟨q, hq, hqt⟩
          · have := hs₁.nextId_le h; omega
          · exact hout2 q hq hqt
      have p3 := hs₃.unemitted_outside h t (lt_of_lt_of_le ht (hle12 h)) p2.1 hout3
      exact ⟨p3.1, p3.2.trans (p2.2.trans p1.2)⟩
    · intro h n hn
      have hp3 := hs₃.out_sum_prop h n hn
      refine ⟨hp3.1, hp3.2.1, ?_⟩
      rcases hp3.2.2 with hge | ⟨p, hp, hpn⟩
      · exact Or.inl ((hle12 h).trans hge)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · rcases (hs₁.out_sum_prop h n hpn).2.2 with hge1 | ⟨q, hq, hqn⟩
          · exact Or.inl hge1
          · exact Or.inr ⟨q, List.mem_append_left _ hq, hqn⟩
        · rcases (hs₂.out_sum_prop h n hpn).2.2 with hge2 | ⟨q, hq, hqn⟩
          · exact Or.inl ((hs₁.nextId_le h).trans hge2)
          · exact Or.inr ⟨q, List.mem_append_right _ hq, hqn⟩
    · intro h t ht
      simp only [List.mem_append]
      constructor
      · rintro ⟨hem3, hnone0⟩
        by_cases h1 : t < res₁.2.2.nextId h ∧ res₁.2.2.emittedAt h t = some s
        · exact Or.inl (Or.inl ((hs₁.newly_emitted h t h1.1).mp ⟨h1.2, hnone0⟩))
        · have hnone1 : t < res₁.2.2.nextId h → res₁.2.2.emittedAt h t = none := by
            intro ht1
            cases he1 : res₁.2.2.emittedAt h t with
            | none => rfl
            | some e =>
              have hsome1 : (res₁.2.2.emittedAt h t).isSome := by simp [he1]
              have p2 := hs₂.emitted_pres h t ht1 hsome1
              have hsome2 : (res₂.2.2.emittedAt h t).isSome := p2.2 ▸ hsome1
              have p3 := hs₃.emitted_pres h t (lt_of_lt_of_le ht1 (hs₂.nextId_le h)) hsome2
              have he_eq : e = s := Option.some.inj (he1.symm.trans (p2.2.symm.trans (p3.2.symm.trans hem3)))
              exact absurd ⟨ht1, he_eq ▸ he1⟩ h1
          by_cases h2 : t < res₂.2.2.nextId h ∧ res₂.2.2.emittedAt h t = some s
          · exact Or.inl (Or.inr ((hs₂.newly_emitted h t h2.1).mp ⟨h2.2, hnone1⟩))
          · have hnone2 : t < res₂.2.2.nextId h → res₂.2.2.emittedAt h t = none := by
              intro ht2
              cases he2 : res₂.2.2.emittedAt h t with
              | none => rfl
              | some e =>
                have hsome2 : (res₂.2.2.emittedAt h t).isSome := by simp [he2]
                have p3 := hs₃.emitted_pres h t ht2 hsome2
                have he_eq : e = s := Option.some.inj (he2.symm.trans (p3.2.symm.trans hem3))
                exact absurd ⟨ht2, he_eq ▸ he2⟩ h2
            exact Or.inr ((hs₃.newly_emitted h t ht).mp ⟨hem3, hnone2⟩)
      · rintro ((hm1 | hm2) | hm3)
        · have hp1 := hs₁.em_parent h t hm1
          have ht1 : t < res₁.2.2.nextId h := lt_trans hp1.1 hp1.2.1
          have hne1 := (hs₁.newly_emitted h t ht1).mpr hm1
          have hsome1 : (res₁.2.2.emittedAt h t).isSome := by simp [hne1.1]
          have p2 := hs₂.emitted_pres h t ht1 hsome1
          have hsome2 : (res₂.2.2.emittedAt h t).isSome := p2.2 ▸ hsome1
          have p3 := hs₃.emitted_pres h t (lt_of_lt_of_le ht1 (hs₂.nextId_le h)) hsome2
          exact ⟨p3.2.trans (p2.2.trans hne1.1), hne1.2⟩
        · have hp2 := hs₂.em_parent h t hm2
          have ht2 : t < res₂.2.2.nextId h := lt_trans hp2.1 hp2.2.1
          have hne2 := (hs₂.newly_emitted h t ht2).mpr hm2
          have hsome2 : (res₂.2.2.emittedAt h t).isSome := by simp [hne2.1]
          have p3 := hs₃.emitted_pres h t ht2 hsome2
          refine ⟨p3.2.trans hne2.1, fun ht0 => ?_⟩
          have h1 := hne2.2 (lt_of_lt_of_le ht0 (hs₁.nextId_le h))
          cases h0 : st.emittedAt h t with
          | none => rfl
          | some e =>
            have p1 := hs₁.emitted_pres h t ht0 (by simp [h0])
            rw [h1] at p1; rw [h0] at p1; cases p1.2
        · have hp3 := hs₃.em_parent h t hm3
          have ht3 : t < res₃.2.2.nextId h := lt_trans hp3.1 hp3.2.1
          have hne3 := (hs₃.newly_emitted h t ht3).mpr hm3
          refine ⟨hne3.1, fun ht0 => ?_⟩
          have h2 := hne3.2 (lt_of_lt_of_le ht0 (hle12 h))
          cases h0 : st.emittedAt h t with
          | none => rfl
          | some e =>
            have p1 := hs₁.emitted_pres h t ht0 (by simp [h0])
            have p2 := hs₂.emitted_pres h t (lt_of_lt_of_le ht0 (hs₁.nextId_le h))
              (by rw [p1.2, h0]; simp)
            rw [h2] at p2; rw [p1.2, h0] at p2; cases p2.2
    · intro h t hmem
      simp only [List.mem_append] at hmem
      rcases hmem with (hm1 | hm2) | hm3
      · have hp1 := hs₁.em_parent h t hm1
        have ht1 : t < res₁.2.2.nextId h := lt_trans hp1.1 hp1.2.1
        have hne1 := (hs₁.newly_emitted h t ht1).mpr hm1
        have p2 := hs₂.emitted_pres h t ht1 (by simp [hne1.1])
        have p3 := hs₃.emitted_pres h t (lt_of_lt_of_le ht1 (hs₂.nextId_le h))
          (by rw [p2.2, hne1.1]; simp)
        have hpar : res₃.2.2.parentOf h t = res₁.2.2.parentOf h t := p3.1.trans p2.1
        rw [hpar]
        refine ⟨hp1.1, lt_of_lt_of_le hp1.2.1 ((hs₂.nextId_le h).trans (hs₃.nextId_le h)),
          ?_, ?_⟩
        · rw [hs₃.createdAt_old h _ (lt_of_lt_of_le hp1.2.1 (hs₂.nextId_le h)),
            hs₂.createdAt_old h _ hp1.2.1, hp1.2.2.1]
        · rcases hp1.2.2.2 with hge | ⟨p, hp, hpt⟩
          · exact Or.inl hge
          · exact Or.inr ⟨p, List.mem_append_left _ hp, hpt⟩
      · have hp2 := hs₂.em_parent h t hm2
        have ht2 : t < res₂.2.2.nextId h := lt_trans hp2.1 hp2.2.1
        have hne2 := (hs₂.newly_emitted h t ht2).mpr hm2
        have p3 := hs₃.emitted_pres h t ht2 (by simp [hne2.1])
        rw [p3.1]
        refine ⟨hp2.1, lt_of_lt_of_le hp2.2.1 (hs₃.nextId_le h),
          by rw [hs₃.createdAt_old h _ hp2.2.1, hp2.2.2.1], ?_⟩
        rcases hp2.2.2.2 with hge | ⟨p, hp, hpt⟩
        · exact Or.inl ((hs₁.nextId_le h).trans hge)
        · exact Or.inr ⟨p, List.mem_append_right _ hp, hpt⟩
      · have hp3 := hs₃.em_parent h t hm3
        refine ⟨hp3.1, hp3.2.1, hp3.2.2.1, ?_⟩
        rcases hp3.2.2.2 with hge | ⟨p, hp, hpt⟩
        · exact Or.inl ((hle12 h).trans hge)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · rcases (hs₁.out_sum_prop h t hpt).2.2 with hge | ⟨q, hq, hqt⟩
            · exact Or.inl hge
            · exact Or.inr ⟨q, List.mem_append_left _ hq, hqt⟩
          · rcases (hs₂.out_sum_prop h t hpt).2.2 with hge | ⟨q, hq, hqt⟩
            · exact Or.inl ((hs₁.nextId_le h).trans hge)
            · exact Or.inr ⟨q, List.mem_append_right _ hq, hqt⟩
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hs₁.em_nodup, hs₂.em_nodup, ?_⟩, hs₃.em_nodup, ?_⟩
      · intro a ha1 b hb2 hab
        subst hab
        have hp1 := hs₁.em_parent a.1 a.2 ha1
        have ht1 : a.2 < res₁.2.2.nextId a.1 := lt_trans hp1.1 hp1.2.1
        have hne1 := (hs₁.newly_emitted a.1 a.2 ht1).mpr ha1
        have hp2 := hs₂.em_parent a.1 a.2 hb2
        have hne2 := (hs₂.newly_emitted a.1 a.2 (lt_trans hp2.1 hp2.2.1)).mpr hb2
        rw [hne2.2 ht1] at hne1; cases hne1.1
      · intro a ha12 b hb3 hab
        subst hab
        have hp3 := hs₃.em_parent a.1 a.2 hb3
        have hne3 := (hs₃.newly_emitted a.1 a.2 (lt_trans hp3.1 hp3.2.1)).mpr hb3
        rcases List.mem_append.mp ha12 with ha1 | ha2
        · have hp1 := hs₁.em_parent a.1 a.2 ha1
          have ht1 : a.2 < res₁.2.2.nextId a.1 := lt_trans hp1.1 hp1.2.1
          have hne1 := (hs₁.newly_emitted a.1 a.2 ht1).mpr ha1
          have p2 := hs₂.emitted_pres a.1 a.2 ht1 (by simp [hne1.1])
          have hnone2 := hne3.2 (lt_of_lt_of_le ht1 (hs₂.nextId_le a.1))
          rw [hnone2] at p2; rw [hne1.1] at p2; cases p2.2
        · have hp2 := hs₂.em_parent a.1 a.2 ha2
          have ht2 : a.2 < res₂.2.2.nextId a.1 := lt_trans hp2.1 hp2.2.1
          have hne2 := (hs₂.newly_emitted a.1 a.2 ht2).mpr ha2
          rw [hne3.2 ht2] at hne2; cases hne2.1
    · intro h t hge hlt
      by_cases h1 : t < res₁.2.2.nextId h
      · rcases hs₁.new_has_children h t hge h1 with ⟨c₁, c₂, hc1, hc2, hne, he1, he2, hp1, hp2⟩
        have p12 := hs₂.emitted_pres h c₁ (lt_trans hc1 h1) (by simp [he1])
        have p22 := hs₂.emitted_pres h c₂ (lt_trans hc2 h1) (by simp [he2])
        have p13 := hs₃.emitted_pres h c₁ (lt_of_lt_of_le (lt_trans hc1 h1) (hs₂.nextId_le h))
          (by rw [p12.2, he1]; simp)
        have p23 := hs₃.emitted_pres h c₂ (lt_of_lt_of_le (lt_trans hc2 h1) (hs₂.nextId_le h))
          (by rw [p22.2, he2]; simp)
        exact ⟨c₁, c₂, hc1, hc2, hne, p13.2.trans (p12.2.trans he1),
          p23.2.trans (p22.2.trans he2), p13.1.trans (p12.1.trans hp1),
          p23.1.trans (p22.1.trans hp2)⟩
      · by_cases h2 : t < res₂.2.2.nextId h
        · rcases hs₂.new_has_children h t (by omega) h2 with ⟨c₁, c₂, hc1, hc2, hne, he1, he2, hp1, hp2⟩
          have p13 := hs₃.emitted_pres h c₁ (lt_trans hc1 h2) (by simp [he1])
          have p23 := hs₃.emitted_pres h c₂ (lt_trans hc2 h2) (by simp [he2])
          exact ⟨c₁, c₂, hc1, hc2, hne, p13.2.trans he1, p23.2.trans he2,
            p13.1.trans hp1, p23.1.trans hp2⟩
        · exact hs₃.new_has_children h t (by omega) hlt
    · intro h hcl _
      rcases hs₃.root_closed h hcl rfl with ⟨h1, h2, h3, h4⟩
      exact ⟨(hle12 h).trans h1, h2, h3, h4⟩
    · intro h hnc
      have hne : closeH ≠ some h := hnc.resolve_right (by decide)
      exact (hs₃.root_unclosed h (Or.inl hne)).trans
        ((hs₂.root_unclosed h (Or.inl (by simp))).trans (hs₁.root_unclosed h (Or.inl (by simp))))
    · intro h t hge hlt hnone3
      by_cases h2 : res₂.2.2.nextId h ≤ t
      · exact hs₃.new_unemitted_is_out_or_root h t h2 hlt hnone3
      · have ht2 : t < res₂.2.2.nextId h := by omega
        have hnone2 : res₂.2.2.emittedAt h t = none := by
          cases he2 : res₂.2.2.emittedAt h t with
          | none => rfl
          | some e =>
            have p3 := hs₃.emitted_pres h t ht2 (by simp [he2])
            rw [hnone3] at p3; rw [he2] at p3; cases p3.2
        by_cases h1 : res₁.2.2.nextId h ≤ t
        · rcases hs₂.new_unemitted_is_out_or_root h t h1 ht2 hnone2 with hsum2 | ⟨hc, _, _⟩
          · rcases hs₃.old_leaf_consumed res₂.1 (by simp) h t hsum2 with hem3 | hsum3
            · rw [hnone3] at hem3; cases hem3
            · exact Or.inl hsum3
          · cases hc
        · have ht1 : t < res₁.2.2.nextId h := by omega
          have hnone1 : res₁.2.2.emittedAt h t = none := by
            cases he1 : res₁.2.2.emittedAt h t with
            | none => rfl
            | some e =>
              have p2 := hs₂.emitted_pres h t ht1 (by simp [he1])
              rw [hnone2] at p2; rw [he1] at p2; cases p2.2
          rcases hs₁.new_unemitted_is_out_or_root h t hge ht1 hnone1 with hsum1 | ⟨hc, _, _⟩
          · rcases hs₃.old_leaf_consumed res₁.1 (by simp) h t hsum1 with hem3 | hsum3
            · rw [hnone3] at hem3; cases hem3
            · exact Or.inl hsum3
          · cases hc
    · intro p hp h n hn
      rcases List.mem_append.mp hp with hpl | hpr
      · rcases hs₁.old_leaf_consumed p hpl h n hn with hem1 | hsum1
        · have ht1 : n < res₁.2.2.nextId h := lt_of_lt_of_le (hbl p hpl h n hn).1 (hs₁.nextId_le h)
          have p2 := hs₂.emitted_pres h n ht1 (by simp [hem1])
          have p3 := hs₃.emitted_pres h n (lt_of_lt_of_le ht1 (hs₂.nextId_le h))
            (by rw [p2.2, hem1]; simp)
          exact Or.inl (p3.2.trans (p2.2.trans hem1))
        · exact hs₃.old_leaf_consumed res₁.1 (by simp) h n hsum1
      · rcases hs₂.old_leaf_consumed p hpr h n hn with hem2 | hsum2
        · have ht2 : n < res₂.2.2.nextId h := lt_of_lt_of_le (hbr₁ p hpr h n hn).1 (hs₂.nextId_le h)
          have p3 := hs₃.emitted_pres h n ht2 (by simp [hem2])
          exact Or.inl (p3.2.trans hem2)
        · exact hs₃.old_leaf_consumed res₂.1 (by simp) h n hsum2

end

end LiftedTreewidth
