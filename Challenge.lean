module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
/-!
# Palomar Challenge: Partial-Sum Lifted Treewidth in Sparse Polynomial Optimization

Self-contained, Mathlib-only specification of all 6 headline theorems from Yoon-Jong Lee (2026,
`doi:10.5281/zenodo.25242125`), formalizing Prop. 9, adapting/strengthening Lem. 17 & Thm. 16,
resolving Open Problem 1, and addressing Open Problem 2 via star width-optimality in the standalone
location-based `CarryTrace` model (without formalizing the source problem's piece-relative
non-adjacency move inside elimination-guided lifting) from Llorenç Balada Gaggioli
(`arXiv:2612.18189v1`): `mainTheorem1Spec`, `mainTheorem2Spec`, `mainTheorem3Spec`,
`mainTheorem4Spec`, `liftedTreewidthMaster`, and `liftedTreewidth_open_problems_resolved`.
Definitions match `LiftedTreewidth/Statement.lean` verbatim.
-/

namespace LiftedTreewidth
set_option genInjectivity false
set_option genSizeOfSpec false
@[expose] public section
open Finset

/-! ### 1. Tree Decompositions, Treewidth, Minors & Elimination Orderings -/
/-- Raw tree decomposition data `(tree, bag)` indexed by `ι`; validity is in `TreeDecomposition.Valid`. -/
structure TreeDecomposition {V : Type*} (G : SimpleGraph V) (ι : Type*) where
  tree : SimpleGraph ι
  bag : ι → Finset V

/-- Tree decomposition axioms (`Def. 1`): tree topology, vertex cover, edge cover, subtree connectivity. -/
def TreeDecomposition.Valid {V ι : Type*} {G : SimpleGraph V} (td : TreeDecomposition G ι) : Prop :=
  td.tree.IsTree ∧ (∀ v : V, ∃ t : ι, v ∈ td.bag t) ∧
  (∀ u v : V, G.Adj u v → ∃ t : ι, u ∈ td.bag t ∧ v ∈ td.bag t) ∧
  (∀ v : V, (td.tree.induce {t : ι | v ∈ td.bag t}).Connected)

/-- Treewidth upper bound without `ℕ` subtraction: `tw(G) ≤ w` iff every bag has `≤ w + 1` vertices. -/
def HasTreewidthLe {V : Type*} (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (td : TreeDecomposition G (Fin m)), td.Valid ∧ ∀ t : Fin m, (td.bag t).card ≤ w + 1

/-- Exact treewidth equality `tw(G) = w` without `ℕ` subtraction. -/
def TreewidthEq {V : Type*} (G : SimpleGraph V) (w : ℕ) : Prop :=
  HasTreewidthLe G w ∧ ∀ w' < w, ¬ HasTreewidthLe G w'

/-- Raw graph minor model data; validity is in `MinorModel.Valid`. -/
structure MinorModel {U V : Type*} (H : SimpleGraph U) (G : SimpleGraph V) where
  branch : U → Set V

/-- Minor model axioms (`Thm. 3`): nonempty, pairwise disjoint, connected branch sets preserving edges. -/
def MinorModel.Valid {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V} (M : MinorModel H G) : Prop :=
  (∀ u : U, (M.branch u).Nonempty) ∧ Pairwise (fun u₁ u₂ => Disjoint (M.branch u₁) (M.branch u₂)) ∧
  (∀ u : U, (G.induce (M.branch u)).Connected) ∧
  (∀ u₁ u₂ : U, H.Adj u₁ u₂ → ∃ v₁ ∈ M.branch u₁, ∃ v₂ ∈ M.branch u₂, G.Adj v₁ v₂)

/-- `H` is a minor of `G` (`Thm. 3`). -/
def IsMinor {U V : Type*} (H : SimpleGraph U) (G : SimpleGraph V) : Prop :=
  ∃ M : MinorModel H G, M.Valid

/-- One vertex-elimination step (`Def. 4`): isolate `v` and turn its neighborhood into a clique. -/
def elimStep {V : Type*} (H : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ≠ v ∧ y ≠ v ∧ (H.Adj x y ∨ (H.Adj x v ∧ H.Adj v y))
  symm := ⟨fun _ _ ⟨hxy, hxv, hyv, h⟩ =>
    ⟨hxy.symm, hyv, hxv,
      h.elim (fun h1 => Or.inl h1.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h2.symm, h1.symm⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Elimination ordering on a finite vertex type `V` (`Def. 4`). -/
abbrev EliminationOrdering (V : Type*) [Fintype V] := Fin (Fintype.card V) ≃ V

/-- Iterative filled graph after eliminating the first `k` vertices along `π` (`Def. 4`). -/
noncomputable def elimGraph {V : Type*} {n : ℕ} (G : SimpleGraph V) (π : Fin n ≃ V) :
    ℕ → SimpleGraph V
  | 0 => G
  | k + 1 => if hk : k < n then elimStep (elimGraph G π k) (π ⟨k, hk⟩) else elimGraph G π k

/-- Elimination bag of `π i`: `{π i}` together with its neighbors in `elimGraph G π i`. -/
noncomputable def elimBag {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V) (π : Fin n ≃ V)
    (i : Fin n) : Finset V :=
  letI := Classical.decRel (elimGraph G π i.val).Adj
  letI := Classical.decEq V
  insert (π i) (Finset.univ.filter fun u => (elimGraph G π i.val).Adj (π i) u)

/-- Remaining neighbor count of `π i` at step `i` (`Def. 4`). -/
noncomputable def elimDegree {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V) (π : Fin n ≃ V)
    (i : Fin n) : ℕ :=
  letI := Classical.decRel (elimGraph G π i.val).Adj
  (Finset.univ.filter fun u => (elimGraph G π i.val).Adj (π i) u).card

/-- Elimination width of ordering `π` on `G` (`Def. 4`). -/
noncomputable def elimWidth {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V)
    (π : Fin n ≃ V) : ℕ :=
  Finset.univ.sup (elimDegree G π)

/-! ### 2. Coupling Instances, Hub Graphs, Summation Trees & Lifted Graphs -/
/-- A single monomial term `coeff * ∏ v ∈ supp, (x v) ^ (exp v)`; support validity is in `PolyTerm.Valid`. -/
structure PolyTerm (V : Type*) where
  coeff : ℝ
  supp : Finset V
  exp : V → ℕ

/-- Support consistency of a monomial term (`coeff ≠ 0` omitted; extremal instances use `1`). -/
def PolyTerm.Valid {V : Type*} (t : PolyTerm V) : Prop :=
  (∀ v ∈ t.supp, 0 < t.exp v) ∧ (∀ v, v ∉ t.supp → t.exp v = 0)

/-- Exact real evaluation of a monomial term at `x : V → ℝ`. -/
noncomputable def PolyTerm.eval {V : Type*} (t : PolyTerm V) (x : V → ℝ) : ℝ :=
  t.coeff * ∏ v ∈ t.supp, (x v) ^ (t.exp v)

/-- Linear monomial term `c * x_v`. -/
noncomputable def linearTerm {V : Type*} (v : V) (c : ℝ := 1) : PolyTerm V where
  coeff := c
  supp := {v}
  exp := fun u => match Classical.propDecidable (u = v) with | isTrue _ => 1 | isFalse _ => 0

/-- Raw coupling instance data (`Def. 6`); axioms are isolated in `CouplingInstance.Valid`. -/
structure CouplingInstance (V K : Type*) where
  coreGraph : SimpleGraph V
  terms : K → List (PolyTerm V)

/-- Coupling instance axioms (`Def. 6`, `Assump. 1`): nonempty constraints, valid terms, intra-term cliques. -/
def CouplingInstance.Valid {V K : Type*} (I : CouplingInstance V K) : Prop :=
  (∀ h : K, I.terms h ≠ []) ∧
  (∀ h : K, ∀ t ∈ I.terms h, t.Valid) ∧
  (∀ (h : K), ∀ t ∈ I.terms h, ∀ u ∈ t.supp, ∀ v ∈ t.supp, u ≠ v → I.coreGraph.Adj u v)

/-- Variable `v` appears in at least one term of coupling constraint `h` (`var(h)` in `Def. 6`). -/
def varInConstraint {V K : Type*} (I : CouplingInstance V K) (h : K) (v : V) : Prop :=
  ∃ t ∈ I.terms h, v ∈ t.supp

/-- Hub graph `G_hub` (`Def. 6`): `coreGraph` on `V` plus hub vertex `z_h` adjacent to `var(h)`. -/
def hubGraph {V K : Type*} (I : CouplingInstance V K) : SimpleGraph (V ⊕ K) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => I.coreGraph.Adj u v
    | Sum.inl v, Sum.inr h => varInConstraint I h v
    | Sum.inr h, Sum.inl v => varInConstraint I h v
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h => match x, y, h with
    | Sum.inl _, Sum.inl _, h => I.coreGraph.symm.symm _ _ h
    | Sum.inl _, Sum.inr _, h => h
    | Sum.inr _, Sum.inl _, h => h⟩
  loopless := ⟨fun x h => match x, h with
    | Sum.inl u, h => I.coreGraph.loopless.irrefl u h⟩

/-- Raw summation tree data for constraint `h` (`Def. 8`); axioms are in `SummationTree.Valid`. -/
structure SummationTree {V K : Type*} (I : CouplingInstance V K) (h : K) where
  numNodes : ℕ
  root : Fin numNodes
  parent : Fin numNodes → Fin numNodes
  assign : Fin (I.terms h).length → Fin numNodes

/-- Summation tree axioms (`Def. 8`): `≥ 2` nodes, rooted tree, every leaf carries `≥ 1` term. -/
def SummationTree.Valid {V K : Type*} {I : CouplingInstance V K} {h : K}
    (T : SummationTree I h) : Prop :=
  2 ≤ T.numNodes ∧
  T.parent T.root = T.root ∧
  (∀ t : Fin T.numNodes, ∃ d : ℕ, T.parent^[d] t = T.root) ∧
  (∀ t : Fin T.numNodes, (∀ c : Fin T.numNodes, c ≠ T.root → T.parent c ≠ t) →
    ∃ i : Fin (I.terms h).length, T.assign i = t)

/-- A partial-sum lifting (`Def. 8`): one summation tree per coupling constraint `h : K`. -/
structure PartialSumLifting {V K : Type*} (I : CouplingInstance V K) where
  tree : (h : K) → SummationTree I h

/-- Validity of a partial-sum lifting: every constraint tree is a valid `Def. 8` summation tree. -/
def PartialSumLifting.Valid {V K : Type*} {I : CouplingInstance V K}
    (L : PartialSumLifting I) : Prop :=
  ∀ h : K, (L.tree h).Valid

/-- Disjoint auxiliary partial-sum variables `s_{h, t}` for non-root nodes `t` (`Def. 8`). -/
abbrev AuxVar {V K : Type*} {I : CouplingInstance V K} (L : PartialSumLifting I) : Type _ :=
  Σ h : K, { t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root }

/-- Node clique membership for node `t` of `L.tree h` (`Lem. 12`): terms at `t`, `s_{h,t}`, child `s_{h,c}`. -/
def inNodeClique {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I)
    (h : K) (t : Fin (L.tree h).numNodes) : V ⊕ AuxVar L → Prop
  | Sum.inl v =>
      ∃ i : Fin (I.terms h).length,
        (L.tree h).assign i = t ∧ v ∈ ((I.terms h).get i).supp
  | Sum.inr ⟨h', ⟨t', _⟩⟩ =>
      ∃ eq : h' = h,
        let t'' : Fin (L.tree h).numNodes := eq ▸ t'
        t'' = t ∨ (L.tree h).parent t'' = t

/-- Lifted correlative graph `G_lift(L)` (`Def. 11`, `Lem. 12`): `coreGraph` plus node cliques. -/
def liftedGraph {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I) :
    SimpleGraph (V ⊕ AuxVar L) where
  Adj x y := x ≠ y ∧ (
    (match x, y with
     | Sum.inl u, Sum.inl v => I.coreGraph.Adj u v
     | _, _ => False) ∨
    ∃ (h : K) (t : Fin (L.tree h).numNodes),
      inNodeClique I L h t x ∧ inNodeClique I L h t y)
  symm := ⟨fun x y ⟨hne, h⟩ =>
    ⟨hne.symm, h.elim
      (fun hc => Or.inl (match x, y, hc with | Sum.inl _, Sum.inl _, hc => I.coreGraph.symm.symm _ _ hc))
      (fun ⟨h', t, hx, hy⟩ => Or.inr ⟨h', t, hy, hx⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Optimal lifted treewidth equality `w⋆(I) = w` without `ℕ` subtraction (`Def. 11`). -/
def OptimalLiftedWidthEq {V K : Type*} (I : CouplingInstance V K) (w : ℕ) : Prop :=
  (∃ L : PartialSumLifting I, L.Valid ∧ HasTreewidthLe (liftedGraph I L) w) ∧
  (∀ w' < w, ∀ L : PartialSumLifting I, L.Valid → ¬ HasTreewidthLe (liftedGraph I L) w')

/-- Multi-constraint triangle overlay graph `G_Δ(I; a, b, c) := G_core ∪ ⋃_h K_3(a_h, b_h, c_h)`. -/
def triangleOverlayGraph {V K : Type*} (I : CouplingInstance V K) (a b c : K → V) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ (I.coreGraph.Adj u v ∨
    ∃ h : K, (u = a h ∨ u = b h ∨ u = c h) ∧ (v = a h ∨ v = b h ∨ v = c h))
  symm := ⟨fun _ _ ⟨hne, h⟩ =>
    ⟨hne.symm, h.elim (fun hc => Or.inl (I.coreGraph.symm.symm _ _ hc)) (fun ⟨h', hu, hv⟩ => Or.inr ⟨h', hv, hu⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-! ### 3. Concrete Extremal Families (`G_{k,r}`, `Q = K̄_3`, `H_k`, `K_{1,m}`, `w=4,k=5` Barrier) -/
/-- Vertex type for `G_{k, r}` (`3k + 3 + r` variables; automatic `Fintype` & `DecidableEq`). -/
abbrev GkrVert (k r : ℕ) := (Fin 3 × Fin k) ⊕ (Fin 3 ⊕ Fin r)

def gkrA {k r : ℕ} (j : Fin k) : GkrVert k r := Sum.inl (0, j)
def gkrB {k r : ℕ} (j : Fin k) : GkrVert k r := Sum.inl (1, j)
def gkrC {k r : ℕ} (j : Fin k) : GkrVert k r := Sum.inl (2, j)
def gkrQ {k r : ℕ} (i : Fin 3) : GkrVert k r := Sum.inr (Sum.inl i)
def gkrU {k r : ℕ} (i : Fin r) : GkrVert k r := Sum.inr (Sum.inr i)

/-- Symmetric generator relation for `G_{k, r}` (`qClique = true` for `Q = K_3`, `false` for `Q = K̄_3`). -/
def gkrCoreRel (k r : ℕ) (qClique : Bool) : GkrVert k r → GkrVert k r → Prop
  | Sum.inl (s₁, _), Sum.inl (s₂, _) => s₁ = s₂
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => qClique = true
  | Sum.inl (s, _), Sum.inr (Sum.inl i) => s ≠ i
  | Sum.inr (Sum.inr _), _ => True
  | _, _ => False

/-- Core graph of `G_{k, r}` (with `Q = K_3` when `qClique = true`, `Q = K̄_3` when `false`). -/
def gkrCoreGraph (k r : ℕ) (qClique : Bool) : SimpleGraph (GkrVert k r) :=
  SimpleGraph.fromRel (gkrCoreRel k r qClique)

/-- Coupling instance `G_{k, r}` with `k` linear constraints `a_j + b_j + c_j ≥ 0`. -/
noncomputable def gkrInstance (k r : ℕ) (qClique : Bool := true) :
    CouplingInstance (GkrVert k r) (Fin k) where
  coreGraph := gkrCoreGraph k r qClique
  terms := fun j => [linearTerm (gkrA j), linearTerm (gkrB j), linearTerm (gkrC j)]

/-- Vertex type for lower-regime sharpness families `H_k` (`r = 0`) and `H_k^{+1}` (`r = 1`). -/
abbrev HkVert (k r : ℕ) := (Fin 3 × Fin k) ⊕ Fin r
def hkA {k r : ℕ} (j : Fin k) : HkVert k r := Sum.inl (0, j)
def hkB {k r : ℕ} (j : Fin k) : HkVert k r := Sum.inl (1, j)
def hkC {k r : ℕ} (j : Fin k) : HkVert k r := Sum.inl (2, j)
def hkU {k r : ℕ} (i : Fin r) : HkVert k r := Sum.inr i

/-- Generator relation for `H_k` (`r = 0`) and `H_k^{+1}` (`r = 1`). -/
def hkCoreRel (k r : ℕ) : HkVert k r → HkVert k r → Prop
  | Sum.inl (s₁, _), Sum.inl (s₂, _) => s₁ = s₂
  | Sum.inr _, _ => True
  | _, _ => False

/-- Coupling instance `H_k^{+r}` (`r = 0`: three `k`-cliques `A, B, C`; `r = 1`: plus universal apex). -/
noncomputable def hkInstance (k r : ℕ) : CouplingInstance (HkVert k r) (Fin k) where
  coreGraph := SimpleGraph.fromRel (hkCoreRel k r)
  terms := fun j => [linearTerm (hkA j), linearTerm (hkB j), linearTerm (hkC j)]

/-- Vertex type for the star `K_{1, m}`: center `Sum.inl ()` and leaves `Sum.inr i`. -/
abbrev StarVert (m : ℕ) := Unit ⊕ Fin m
def starCenter {m : ℕ} : StarVert m := Sum.inl ()
def starLeaf {m : ℕ} (i : Fin m) : StarVert m := Sum.inr i

/-- Core graph of the star `K_{1, m}`. -/
def starCoreRel (m : ℕ) : StarVert m → StarVert m → Prop
  | Sum.inl (), Sum.inr _ => True
  | _, _ => False

/-- Star coupling instance `K_{1, m}` with `k` all-variable linear constraints (`Open Problem 2`). -/
noncomputable def starInstance (m k : ℕ) : CouplingInstance (StarVert m) (Fin k) where
  coreGraph := SimpleGraph.fromRel (starCoreRel m)
  terms := fun _ => linearTerm starCenter :: (List.finRange m).map (fun i => linearTerm (starLeaf i))

/-- Canonical balanced binary-LR local merge barrier graph `glr ∪ K_4(outs)` on `Fin 14`. -/
def localBarrierRel (x y : Fin 14) : Prop :=
  (x.val < 5 ∧ y.val < 5) ∨
  (5 ≤ x.val ∧ x.val < 10 ∧ 5 ≤ y.val ∧ y.val < 10) ∨
  (10 ≤ x.val ∧ 10 ≤ y.val) ∨
  (x.val = 0 ∧ y.val = 5) ∨
  ((x.val = 1 ∨ x.val = 8 ∨ x.val = 10) ∧ (y.val = 1 ∨ y.val = 8 ∨ y.val = 10)) ∨
  ((x.val = 2 ∨ x.val = 9 ∨ x.val = 11) ∧ (y.val = 2 ∨ y.val = 9 ∨ y.val = 11)) ∨
  ((x.val = 3 ∨ x.val = 6 ∨ x.val = 12) ∧ (y.val = 3 ∨ y.val = 6 ∨ y.val = 12)) ∨
  ((x.val = 4 ∨ x.val = 7 ∨ x.val = 13) ∧ (y.val = 4 ∨ y.val = 7 ∨ y.val = 13))

/-- The concrete 14-vertex `w = 4, k = 5` local merge barrier graph (`Main Thm 2d`). -/
def localBarrierGraph : SimpleGraph (Fin 14) :=
  SimpleGraph.fromRel localBarrierRel

/-- Concrete `w = 4, k = 5` adversarial hub-step instance (`4` prefix vars + `4` tail vars). -/
noncomputable def critHubStepInstance : CouplingInstance (Fin 8) (Fin 5) where
  coreGraph := ⊥
  terms := fun h => match h.val with
    | 0 => [linearTerm 0, linearTerm 1, linearTerm 2, linearTerm 3]
    | 1 => [linearTerm 0, linearTerm 1, linearTerm 2, linearTerm 4]
    | 2 => [linearTerm 0, linearTerm 1, linearTerm 3, linearTerm 5]
    | 3 => [linearTerm 0, linearTerm 2, linearTerm 3, linearTerm 6]
    | _ => [linearTerm 1, linearTerm 2, linearTerm 3, linearTerm 7]

/-! ### 4. Operational Models (`Alg. 1`, `GCL`, Inductive `EEGLDecomposition`, `CarryTrace`) -/
/-- Piece state during elimination-guided lifting: uneliminated boundary in `G_hub` and open sums. -/
structure PieceState {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I) where
  boundary : Finset (V ⊕ K)
  sums : (h : K) → Option { t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root }

/-- Variable-only boundary `Q(P)` of a piece (`V`-part of `boundary`). -/
def PieceState.varBoundary {V K : Type*} [DecidableEq V] {I : CouplingInstance V K}
    {L : PartialSumLifting I} (p : PieceState I L) : Finset V :=
  p.boundary.biUnion (fun x => match x with | Sum.inl v => {v} | Sum.inr _ => ∅)

/-- Open constraint set `J(P)` of a piece (`h` carried by `p`). -/
noncomputable def PieceState.openConstraints {V K : Type*} [Fintype K] {I : CouplingInstance V K}
    {L : PartialSumLifting I} (p : PieceState I L) : Finset K :=
  letI := Classical.decPred (fun h : K => (p.sums h).isSome)
  Finset.univ.filter (fun h => (p.sums h).isSome)

/-- Single binary piece merge step (`Alg. 1` / `GCL`), optionally closing `closeH` at the root. -/
def ValidMergeStep {V K : Type*} [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (L : PartialSumLifting I)
    (closeH : Option K) (p₁ p₂ merged : PieceState I L)
    (emitted : List (AuxVar L)) : Prop :=
  merged.boundary = p₁.boundary ∪ p₂.boundary ∧
  (∀ h : K,
    match p₁.sums h, p₂.sums h with
    | some n₁, some n₂ =>
        n₁ ≠ n₂ ∧
        if closeH = some h then
          merged.sums h = none ∧
          (L.tree h).parent n₁.1 = (L.tree h).root ∧
          (L.tree h).parent n₂.1 = (L.tree h).root
        else
          ∃ m : { t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root },
            merged.sums h = some m ∧
            (L.tree h).parent n₁.1 = m.1 ∧
            (L.tree h).parent n₂.1 = m.1
    | some n₁, none => merged.sums h = some n₁
    | none, some n₂ => merged.sums h = some n₂
    | none, none => merged.sums h = none) ∧
  (∀ a : AuxVar L, a ∈ emitted ↔
    ∃ n₁ n₂, p₁.sums a.1 = some n₁ ∧ p₂.sums a.1 = some n₂ ∧ (a.2 = n₁ ∨ a.2 = n₂)) ∧
  emitted.Nodup

/-- General binary merge reduction over adjacent pieces (`closeH` applied only on the final merge). -/
def MergeReduce {V K : Type*} [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (L : PartialSumLifting I)
    (closeH : Option K) (ps : List (PieceState I L))
    (merged : PieceState I L) (emitted : List (AuxVar L)) : Prop :=
  ∃ (steps : ℕ) (state : Fin (steps + 1) → List (PieceState I L))
    (em : Fin steps → List (AuxVar L)),
    state ⟨0, Nat.zero_lt_succ steps⟩ = ps ∧
    state ⟨steps, Nat.lt_succ_self steps⟩ = [merged] ∧
    (∀ j : Fin steps,
      ∃ (p₁ p₂ m : PieceState I L) (rest : List (PieceState I L)),
        (state j.castSucc).Perm (p₁ :: p₂ :: rest) ∧
        (state j.succ).Perm (m :: rest) ∧
        ValidMergeStep I L (if j.val + 1 = steps then closeH else none) p₁ p₂ m (em j)) ∧
    emitted = (List.finRange steps).flatMap em

/-- Left-fold merge of accumulator `acc` with ordered buckets `rest` (`closeH = none`). -/
def BucketLeftFoldFrom {V K : Type*} [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (L : PartialSumLifting I) :
    PieceState I L → List (List (PieceState I L)) → PieceState I L → List (AuxVar L) → Prop
  | acc, [], merged, em => merged = acc ∧ em = []
  | acc, B :: rest, merged, em =>
      ∃ (mB acc' : PieceState I L) (emB emStep emRest : List (AuxVar L)),
        MergeReduce I L none B mB emB ∧ ValidMergeStep I L none acc mB acc' emStep ∧
        BucketLeftFoldFrom I L acc' rest merged emRest ∧ em = emB ++ emStep ++ emRest

/-- Left-fold merge of a nonempty list of buckets in exact list order (`closeH = none`). -/
def BucketLeftFold {V K : Type*} [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (L : PartialSumLifting I) :
    List (List (PieceState I L)) → PieceState I L → List (AuxVar L) → Prop
  | [], _, _ => False
  | B₀ :: rest, merged, em =>
      ∃ (m₀ : PieceState I L) (em₀ emRest : List (AuxVar L)),
        MergeReduce I L none B₀ m₀ em₀ ∧ BucketLeftFoldFrom I L m₀ rest merged emRest ∧
        em = em₀ ++ emRest

/-- Static-sort grouped subset-absorption close-last (`GCL`) merge discipline bound to antichain `supers`. -/
def IsGCLMerge {V K : Type*} [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (L : PartialSumLifting I)
    (closeH : Option K) (adjPs : List (PieceState I L))
    (merged : PieceState I L) (emitted : List (AuxVar L)) : Prop :=
  MergeReduce I L closeH adjPs merged emitted ∧
  (∀ (hc : K), closeH = some hc → 2 ≤ adjPs.length → merged.sums hc = none) ∧
  (∃ (buckets : List (PieceState I L × List (PieceState I L))),
    let supers := buckets.map Prod.fst
    buckets ≠ [] ∧ (buckets.flatMap Prod.snd).Perm adjPs ∧
    supers.Pairwise (fun a b => b.openConstraints.card ≤ a.openConstraints.card) ∧
    (∀ sb ∈ buckets, sb.1 ∈ sb.2 ∧
      ∀ p ∈ sb.2, p.varBoundary ⊆ sb.1.varBoundary ∧ p.openConstraints ⊆ sb.1.openConstraints) ∧
    (2 ≤ supers.length →
      supers.Pairwise (fun a b =>
        ¬ (a.varBoundary ⊆ b.varBoundary ∧ a.openConstraints ⊆ b.openConstraints) ∧
        ¬ (b.varBoundary ⊆ a.varBoundary ∧ b.openConstraints ⊆ a.openConstraints))) ∧
    match buckets with
    | [] => False
    | [(_, B₀)] => MergeReduce I L closeH B₀ merged emitted
    | (_, B₀) :: rest =>
        match closeH with
        | none => BucketLeftFold I L (B₀ :: rest.map Prod.snd) merged emitted
        | some hc =>
            ∃ (mTail m₀ : PieceState I L) (emTail em₀ emFinal : List (AuxVar L)),
              BucketLeftFold I L (rest.map Prod.snd) mTail emTail ∧
              MergeReduce I L none B₀ m₀ em₀ ∧
              ValidMergeStep I L (some hc) mTail m₀ merged emFinal ∧
              emitted = emTail ++ em₀ ++ emFinal)

/-- Operational trace of `Algorithm 1` (`false`) / `GCL` (`true`) along `π` (fresh parent nodes). -/
def EGLExecution {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (L : PartialSumLifting I) (π' : EliminationOrdering (V ⊕ AuxVar L))
    (gclMode : Bool) : Prop :=
  let n := Fintype.card (V ⊕ K)
  letI := Classical.decRel (hubGraph I).Adj
  ∃ (pieces : Fin (n + 1) → List (PieceState I L))
    (stepEmit : Fin n → List (V ⊕ AuxVar L)),
    pieces ⟨0, Nat.zero_lt_succ n⟩ = [] ∧
    (∀ s : Fin n,
      let v := π s
      let adjPs := (pieces s.castSucc).filter (fun p => v ∈ p.boundary)
      let stayPs := (pieces s.castSucc).filter (fun p => v ∉ p.boundary)
      let unelimNbrs : Finset (V ⊕ K) :=
        Finset.univ.filter (fun u => s.val < (π.symm u).val ∧ (hubGraph I).Adj v u)
      ∃ (acc acc' : PieceState I L) (emMerge emNode : List (AuxVar L)),
        (match adjPs with
         | [] => acc = ⟨∅, fun _ => none⟩ ∧ emMerge = []
         | _ =>
             let closeH := match v with
               | Sum.inr hc => if gclMode then some hc else none
               | Sum.inl _ => none
             if gclMode then IsGCLMerge I L closeH adjPs acc emMerge
             else ∃ cH : Option K, (∀ hc, cH = some hc → v = Sum.inr hc) ∧
               MergeReduce I L cH adjPs acc emMerge) ∧
        (match v with
         | Sum.inr hc =>
             stepEmit s = (emMerge ++ emNode).map Sum.inr ∧
             (∀ h, h ≠ hc → acc'.sums h = acc.sums h) ∧
             acc'.sums hc = none ∧
             ((2 ≤ adjPs.length ∧ acc.sums hc = none ∧ emNode = []) ∨
              (∃ na, acc.sums hc = some na ∧
                (L.tree hc).parent na.1 = (L.tree hc).root ∧ emNode = [⟨hc, na⟩]) ∨
              (adjPs = [] ∧ ∃ lf : {t : Fin (L.tree hc).numNodes // t ≠ (L.tree hc).root},
                (L.tree hc).parent lf.1 = (L.tree hc).root ∧ emNode = [⟨hc, lf⟩] ∧
                ∃ i : Fin (I.terms hc).length, (L.tree hc).assign i = lf.1)) ∧
             (∀ i : Fin (I.terms hc).length,
               (∀ u ∈ ((I.terms hc).get i).supp, s.val < (π.symm (Sum.inl u)).val) →
               (L.tree hc).assign i = (L.tree hc).root ∨
               (adjPs = [] ∧ ∃ lf, emNode = [⟨hc, lf⟩] ∧ (L.tree hc).assign i = lf.1))
         | Sum.inl x =>
             stepEmit s = (emMerge ++ emNode).map Sum.inr ++ [Sum.inl x] ∧
             (∀ h : K,
               let activeAtX : Prop :=
                 ∃ i : Fin (I.terms h).length,
                   x ∈ ((I.terms h).get i).supp ∧
                   s.val < (π.symm (Sum.inr h)).val ∧
                   (∀ u ∈ ((I.terms h).get i).supp, s.val ≤ (π.symm (Sum.inl u)).val)
               (activeAtX →
                 match acc.sums h with
                 | some na =>
                     ∃ m : {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root},
                       acc'.sums h = some m ∧ (L.tree h).parent na.1 = m.1 ∧
                       ⟨h, na⟩ ∈ emNode ∧
                       (∀ i : Fin (I.terms h).length,
                         x ∈ ((I.terms h).get i).supp →
                         (∀ u ∈ ((I.terms h).get i).supp, s.val ≤ (π.symm (Sum.inl u)).val) →
                         (L.tree h).assign i = m.1)
                 | none =>
                     ∃ m : {t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root},
                       acc'.sums h = some m ∧
                       (∀ i : Fin (I.terms h).length,
                         x ∈ ((I.terms h).get i).supp →
                         (∀ u ∈ ((I.terms h).get i).supp, s.val ≤ (π.symm (Sum.inl u)).val) →
                         (L.tree h).assign i = m.1)) ∧
               (¬ activeAtX → acc'.sums h = acc.sums h)) ∧
             (∀ a ∈ emNode, ∃ na, acc.sums a.1 = some na ∧ a.2 = na) ∧
             emNode.Nodup) ∧
        acc'.boundary = (acc.boundary ∪ unelimNbrs).erase v ∧
        pieces s.succ =
          if acc'.boundary.Nonempty ∨ ∃ h, (acc'.sums h).isSome then acc' :: stayPs else stayPs) ∧
    ((List.finRange n).flatMap stepEmit) =
      (List.finRange (Fintype.card (V ⊕ AuxVar L))).map π'

/-- Standard `Algorithm 1` execution (arbitrary binary merge order). -/
def Alg1Execution {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (L : PartialSumLifting I) (π' : EliminationOrdering (V ⊕ AuxVar L)) : Prop :=
  EGLExecution I π L π' false

/-- Static-sort grouped subset-absorption close-last (`GCL`) execution. -/
def GCLExecution {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (π : EliminationOrdering (V ⊕ K))
    (L : PartialSumLifting I) (π' : EliminationOrdering (V ⊕ AuxVar L)) : Prop :=
  EGLExecution I π L π' true

/-- Graph-agnostic rooted connected-subset decomposition (`EEGLDecomposition`, `Main Thm 3b`). -/
structure EEGLDecomposition {W : Type*} (G : SimpleGraph W) where
  numPieces : ℕ
  root : Fin numPieces
  parent : Fin numPieces → Fin numPieces
  vertex : Fin numPieces → W
  verts : Fin numPieces → Finset W

/-- External boundary of piece `i` in `G`. -/
noncomputable def EEGLDecomposition.boundary {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (d : EEGLDecomposition G) (i : Fin d.numPieces) : Finset W :=
  letI := Classical.decRel G.Adj
  Finset.univ.filter fun u => u ∉ d.verts i ∧ ∃ x ∈ d.verts i, G.Adj x u

/-- Validity of an inductive connected-subset decomposition (`P_i = {v_i} ∪ ⋃_{c child} P_c` connected). -/
def EEGLDecomposition.Valid {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    (d : EEGLDecomposition G) : Prop :=
  d.parent d.root = d.root ∧
  (∀ i : Fin d.numPieces, ∃ k : ℕ, d.parent^[k] i = d.root) ∧
  (∀ i : Fin d.numPieces,
    let cs : Finset (Fin d.numPieces) :=
      Finset.univ.filter (fun c => c ≠ d.root ∧ d.parent c = i)
    (∀ c ∈ cs, d.vertex i ∉ d.verts c) ∧
    (∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁ ≠ c₂ → Disjoint (d.verts c₁) (d.verts c₂)) ∧
    d.verts i = insert (d.vertex i) (cs.biUnion d.verts) ∧
    (G.induce (d.verts i : Set W)).Connected)

/-- Every piece boundary in `d` has cardinality `≤ w`. -/
def EEGLDecomposition.MaxBoundaryLe {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (w : ℕ) (d : EEGLDecomposition G) : Prop :=
  ∀ i : Fin d.numPieces, (d.boundary i).card ≤ w

/-- Ancestor relation in a summation tree (`t₂` is reachable from `t₁` via iterated `parent`). -/
def IsTreeAncestor {V K : Type*} {I : CouplingInstance V K} {h : K}
    (T : SummationTree I h) (t₁ t₂ : Fin T.numNodes) : Prop :=
  ∃ d : ℕ, T.parent^[d] t₁ = t₂

/-- Filled lifted graph induced by a lifting `L` adhering to an `EEGLDecomposition` `d`. -/
def eeglFilledGraph {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (L : PartialSumLifting I)
    (d : EEGLDecomposition (hubGraph I))
    (rep : Fin d.numPieces → (h : K) →
      Option { t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root }) :
    SimpleGraph (V ⊕ AuxVar L) where
  Adj x y := x ≠ y ∧ ((liftedGraph I L).Adj x y ∨
    ∃ i : Fin d.numPieces,
      (match x with
       | Sum.inl v => Sum.inl v ∈ d.boundary i
       | Sum.inr ⟨h, t⟩ => Sum.inr h ∈ d.boundary i ∧ rep i h = some t) ∧
      (match y with
       | Sum.inl v => Sum.inl v ∈ d.boundary i
       | Sum.inr ⟨h, t⟩ => Sum.inr h ∈ d.boundary i ∧ rep i h = some t))
  symm := ⟨fun _ _ ⟨hne, h⟩ =>
    ⟨hne.symm, h.elim (fun hg => Or.inl ((liftedGraph I L).symm.symm _ _ hg))
      (fun ⟨i, hx, hy⟩ => Or.inr ⟨i, hy, hx⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Adherence of `(L, rep)` to `d`: open constraints have incomparable representatives across disjoint pieces. -/
def AdheresToEEGL {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (L : PartialSumLifting I)
    (d : EEGLDecomposition (hubGraph I))
    (rep : Fin d.numPieces → (h : K) →
      Option { t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root }) : Prop :=
  (∀ i : Fin d.numPieces, ∀ h : K, Sum.inr h ∈ d.boundary i → (rep i h).isSome) ∧
  (∀ i₁ i₂ : Fin d.numPieces, Disjoint (d.verts i₁) (d.verts i₂) →
    ∀ h t₁ t₂, rep i₁ h = some t₁ → rep i₂ h = some t₂ →
      ¬ IsTreeAncestor (L.tree h) t₁.1 t₂.1 ∧ ¬ IsTreeAncestor (L.tree h) t₂.1 t₁.1)

/-- Atomic actions of the stateful online location-based carry machine (`Open Problem 2`). -/
inductive CarryAction {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I) where
  | createNode (h : K) (t : Fin (L.tree h).numNodes)
      (termIdxs : List (Fin (I.terms h).length))
      (children : List { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root })
      (loc : V ⊕ K)
  | carry (h : K) (a : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root })
      (target : V ⊕ K)
  | emitVar (v : V)
  | emitAux (a : AuxVar L)

/-- Operational lifted graph generated solely from a `CarryTrace`'s `createNode` `(termIdxs, cs)`. -/
def carryTraceGraph {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I)
    (actions : List (CarryAction I L)) : SimpleGraph (V ⊕ AuxVar L) where
  Adj x y := x ≠ y ∧ (
    (match x, y with | Sum.inl u, Sum.inl v => I.coreGraph.Adj u v | _, _ => False) ∨
    ∃ (h : K) (t : Fin (L.tree h).numNodes) (tIdxs : List (Fin (I.terms h).length))
      (cs : List _) (loc : V ⊕ K),
      CarryAction.createNode h t tIdxs cs loc ∈ actions ∧
      (match x with
       | Sum.inl v => ∃ i ∈ tIdxs, v ∈ ((I.terms h).get i).supp
       | Sum.inr ⟨h', u⟩ => ∃ eq : h' = h, (eq ▸ u).1 = t ∨ (eq ▸ u) ∈ cs) ∧
      (match y with
       | Sum.inl v => ∃ i ∈ tIdxs, v ∈ ((I.terms h).get i).supp
       | Sum.inr ⟨h', u⟩ => ∃ eq : h' = h, (eq ▸ u).1 = t ∨ (eq ▸ u) ∈ cs))
  symm := ⟨fun x y ⟨hne, h⟩ =>
    ⟨hne.symm, h.elim
      (fun hc => Or.inl (match x, y, hc with | Sum.inl _, Sum.inl _, hc => I.coreGraph.symm.symm _ _ hc))
      (fun ⟨h', t, tIdxs, cs, loc, hm, hx, hy⟩ => Or.inr ⟨h', t, tIdxs, cs, loc, hm, hy, hx⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Emitted elimination sequence extracted from a `CarryTrace`. -/
def carryTraceEmitted {V K : Type*} {I : CouplingInstance V K} {L : PartialSumLifting I} :
    List (CarryAction I L) → List (V ⊕ AuxVar L)
  | [] => []
  | .emitVar v :: rest => Sum.inl v :: carryTraceEmitted rest
  | .emitAux a :: rest => Sum.inr a :: carryTraceEmitted rest
  | _ :: rest => carryTraceEmitted rest

/-- Operational state of the strictly online location-based carry machine (`openVar` bans batching). -/
structure CarryState {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I) where
  created : Set (Σ h : K, Fin (L.tree h).numNodes)
  activeLoc : AuxVar L → Option (V ⊕ K)
  emittedV : Set V
  emittedA : Set (AuxVar L)
  openVar : Option V

def CarryState.init {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I) :
    CarryState I L :=
  ⟨∅, fun _ => none, ∅, ∅, none⟩

/-- Term-anchored location: a variable in an assigned term, or `Sum.inr h` iff all assigned terms have `supp = ∅` (incl. constants). -/
def IsAnchoredLoc {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I)
    (h : K) (t : Fin (L.tree h).numNodes) (loc : V ⊕ K) : Prop :=
  (∃ (v : V) (i : Fin (I.terms h).length),
    (L.tree h).assign i = t ∧ v ∈ ((I.terms h).get i).supp ∧ loc = Sum.inl v) ∨
  ((∀ i : Fin (I.terms h).length, (L.tree h).assign i = t → ((I.terms h).get i).supp = ∅) ∧
    loc = Sum.inr h)

/-- Single-step transition of the stateful online location-based carry machine (`src ≠ target` enforced). -/
def CarryStep {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I)
    (st : CarryState I L) (act : CarryAction I L) (st' : CarryState I L) : Prop :=
  match act with
  | .createNode h t tIdxs cs loc =>
      ⟨h, t⟩ ∉ st.created ∧ tIdxs.Nodup ∧ (∀ i, i ∈ tIdxs ↔ (L.tree h).assign i = t) ∧
      cs.Nodup ∧ (∀ c, c ∈ cs ↔ (L.tree h).parent c.1 = t) ∧ IsAnchoredLoc I L h t loc ∧
      (∀ v, loc = Sum.inl v → v ∉ st.emittedV ∧ (st.openVar = none ∨ st.openVar = some v)) ∧
      (∀ h', loc = Sum.inr h' → st.openVar = none) ∧
      (∀ c ∈ cs, ⟨h, c.1⟩ ∈ st.created ∧ st.activeLoc ⟨h, c⟩ = some loc ∧ ⟨h, c⟩ ∉ st.emittedA) ∧
      st'.created = insert ⟨h, t⟩ st.created ∧
      (∀ c ∈ cs, st'.activeLoc ⟨h, c⟩ = none) ∧
      (∀ ht : t ≠ (L.tree h).root, st'.activeLoc ⟨h, ⟨t, ht⟩⟩ = some loc) ∧
      (∀ a : AuxVar L, (∀ c ∈ cs, a ≠ ⟨h, c⟩) → (∀ ht : t ≠ (L.tree h).root, a ≠ ⟨h, ⟨t, ht⟩⟩) →
        st'.activeLoc a = st.activeLoc a) ∧
      st'.emittedV = st.emittedV ∧ st'.emittedA = st.emittedA ∧
      st'.openVar = match loc with | Sum.inl v => some v | Sum.inr _ => st.openVar
  | .carry h a target =>
      ⟨h, a⟩ ∉ st.emittedA ∧ (∃ src, st.activeLoc ⟨h, a⟩ = some src ∧ src ≠ target) ∧
      (∀ v, target = Sum.inl v → v ∉ st.emittedV) ∧ st'.created = st.created ∧
      st'.activeLoc ⟨h, a⟩ = some target ∧
      (∀ b : AuxVar L, b ≠ ⟨h, a⟩ → st'.activeLoc b = st.activeLoc b) ∧
      st'.emittedV = st.emittedV ∧ st'.emittedA = st.emittedA ∧ st'.openVar = st.openVar
  | .emitAux a =>
      ⟨a.1, a.2.1⟩ ∈ st.created ∧ st.activeLoc a = none ∧ a ∉ st.emittedA ∧
      st'.created = st.created ∧ st'.activeLoc = st.activeLoc ∧ st'.emittedV = st.emittedV ∧
      st'.emittedA = insert a st.emittedA ∧ st'.openVar = st.openVar
  | .emitVar v =>
      v ∉ st.emittedV ∧ (st.openVar = none ∨ st.openVar = some v) ∧
      (∀ (h : K) (i : Fin (I.terms h).length),
        v ∈ ((I.terms h).get i).supp → ⟨h, (L.tree h).assign i⟩ ∈ st.created) ∧
      (∀ a : AuxVar L, st.activeLoc a ≠ some (Sum.inl v)) ∧
      st'.created = st.created ∧ st'.activeLoc = st.activeLoc ∧
      st'.emittedV = insert v st.emittedV ∧ st'.emittedA = st.emittedA ∧ st'.openVar = none

/-- Multi-step operational run of a `CarryTrace`. -/
def CarryRun {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I) :
    CarryState I L → List (CarryAction I L) → CarryState I L → Prop
  | st, [], st' => st' = st
  | st, act :: rest, st' => ∃ st₁, CarryStep I L st act st₁ ∧ CarryRun I L st₁ rest st'

/-- Strictly online, stateful, non-self-carry operational validity of a `CarryTrace`. -/
def ValidCarryTrace {V K : Type*} [Fintype V] [Fintype K]
    (I : CouplingInstance V K) (L : PartialSumLifting I)
    (π' : EliminationOrdering (V ⊕ AuxVar L))
    (actions : List (CarryAction I L)) : Prop :=
  ∃ stF : CarryState I L,
    CarryRun I L (CarryState.init I L) actions stF ∧
    (∀ h t, ⟨h, t⟩ ∈ stF.created) ∧ (∀ a, stF.activeLoc a = none) ∧
    (∀ v, v ∈ stF.emittedV) ∧ (∀ a, a ∈ stF.emittedA) ∧ stF.openVar = none ∧
    carryTraceEmitted actions = (List.finRange (Fintype.card (V ⊕ AuxVar L))).map π'

/-- Variable-window index of position `idx` along `π'`: count of variables eliminated before `idx`. -/
noncomputable def varWindow {V K : Type*} [Fintype V] [Fintype K]
    {I : CouplingInstance V K} {L : PartialSumLifting I}
    (π' : EliminationOrdering (V ⊕ AuxVar L)) (idx : ℕ) : ℕ :=
  (Finset.univ.filter fun v : V => (π'.symm (Sum.inl v)).val < idx).card

/-- Causal compatibility of `(L, π')` with single-pass online term-anchored node creation. -/
def IsCausalCarryOrder {V K : Type*} [Fintype V] [Fintype K]
    (I : CouplingInstance V K) (L : PartialSumLifting I)
    (π' : EliminationOrdering (V ⊕ AuxVar L)) : Prop :=
  ∃ (loc : (h : K) → Fin (L.tree h).numNodes → V ⊕ K)
    (win : (h : K) → Fin (L.tree h).numNodes → ℕ),
    (∀ h t, IsAnchoredLoc I L h t (loc h t) ∧ win h t ≤ Fintype.card V) ∧
    (∀ h t v, loc h t = Sum.inl v → win h t = varWindow π' (π'.symm (Sum.inl v)).val) ∧
    (∀ h i u, u ∈ ((I.terms h).get i).supp →
      win h ((L.tree h).assign i) ≤ varWindow π' (π'.symm (Sum.inl u)).val) ∧
    (∀ h (c : {u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root}),
      win h c.1 ≤ win h ((L.tree h).parent c.1) ∧
      (∀ v h', loc h c.1 = Sum.inl v → loc h ((L.tree h).parent c.1) = Sum.inr h' →
        win h c.1 < win h ((L.tree h).parent c.1))) ∧
    (∀ a : AuxVar L, win a.1 ((L.tree a.1).parent a.2.1) ≤ varWindow π' (π'.symm (Sum.inr a)).val)

/-- 1-child leaf-target carry predicate (`children.length ≤ 1`, carry targets are star leaves; distinct non-adjacent leaf-to-leaf hops belong to the concrete star trace outside this predicate). -/
def IsOneChildLeafCarry {m k : ℕ} {L : PartialSumLifting (starInstance m k)}
    (actions : List (CarryAction (starInstance m k) L)) : Prop :=
  (∀ h t tIdxs cs loc, CarryAction.createNode h t tIdxs cs loc ∈ actions → cs.length ≤ 1) ∧
  (∀ h a target, CarryAction.carry h a target ∈ actions →
    ∃ i : Fin m, target = Sum.inl (starLeaf i))

/-! ### 5. Algebraic Exactness (`Prop. 9`) & Bag-Tied Sparse Lifted SOS (`Eq. (16)`) -/
/-- Exact evaluation of coupling constraint `h` at `x : V → ℝ`. -/
noncomputable def evalConstraint {V K : Type*} (I : CouplingInstance V K) (h : K)
    (x : V → ℝ) : ℝ :=
  ((I.terms h).map (fun t => t.eval x)).sum

/-- Sum of terms of `h` assigned to node `t` of `L.tree h`. -/
noncomputable def nodeTermSum {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I)
    (h : K) (t : Fin (L.tree h).numNodes) (x : V → ℝ) : ℝ :=
  ∑ i : Fin (I.terms h).length,
    if (L.tree h).assign i = t then ((I.terms h).get i).eval x else 0

/-- Sum of child partial-sum variables at node `t` of `L.tree h`. -/
noncomputable def childAuxSum {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I)
    (h : K) (t : Fin (L.tree h).numNodes) (s : AuxVar L → ℝ) : ℝ :=
  ∑ c : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root },
    if (L.tree h).parent c.1 = t then s ⟨h, c⟩ else 0

/-- Node equations `s_t = h_t(x) + ∑_{c child of t} s_c` for all non-root nodes (`Eq. (10)`). -/
def NodeEqSatisfied {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I)
    (x : V → ℝ) (s : AuxVar L → ℝ) : Prop :=
  ∀ (h : K) (t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root }),
    s ⟨h, t⟩ = nodeTermSum I L h t.1 x + childAuxSum I L h t.1 s

/-- Root constraint evaluation `R_h(x, s) = h_ρ(x) + ∑_{c child of ρ} s_c` (`Eq. (10)`). -/
noncomputable def rootEval {V K : Type*} (I : CouplingInstance V K) (L : PartialSumLifting I)
    (h : K) (x : V → ℝ) (s : AuxVar L → ℝ) : ℝ :=
  nodeTermSum I L h (L.tree h).root x + childAuxSum I L h (L.tree h).root s

/-- Feasibility on the original polynomial optimization problem `(3)`. -/
def OrigFeasible {V K : Type*} {nLoc : ℕ} (I : CouplingInstance V K)
    (g : Fin nLoc → (V → ℝ) → ℝ) (x : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ 1 - (x v) ^ 2) ∧
  (∀ j : Fin nLoc, 0 ≤ g j x) ∧
  (∀ h : K, 0 ≤ evalConstraint I h x)

/-- Function `p : (W → ℝ) → ℝ` depends only on coordinates in bag `C`. -/
def DependsOnlyOn {W : Type*} (C : Finset W) (p : (W → ℝ) → ℝ) : Prop :=
  ∀ z₁ z₂ : W → ℝ, (∀ w ∈ C, z₁ w = z₂ w) → p z₁ = p z₂

/-- Functional bag-coordinate SOS on `C` (`Eq. (16)` soundness; not `MvPolynomial` `Thm. 20`). -/
def IsBagSOS {W : Type*} (C : Finset W) (p : (W → ℝ) → ℝ) : Prop :=
  ∃ (r : ℕ) (q : Fin r → (W → ℝ) → ℝ),
    (∀ j, DependsOnlyOn C (q j)) ∧ ∀ z, p z = ∑ j : Fin r, (q j z) ^ 2

/-- Raw bag-tied sparse lifted SOS certificate data; validity is in `SparseLiftedSOSCert.Valid`. -/
structure SparseLiftedSOSCert {V K : Type*} {m nLoc : ℕ}
    (I : CouplingInstance V K) (L : PartialSumLifting I) where
  σ₀ : Fin m → ((V ⊕ AuxVar L) → ℝ) → ℝ
  σ_g : Fin nLoc → Fin m → ((V ⊕ AuxVar L) → ℝ) → ℝ
  σ_R : K → Fin m → ((V ⊕ AuxVar L) → ℝ) → ℝ
  τ : V → Fin m → ((V ⊕ AuxVar L) → ℝ) → ℝ
  η_bag : (h : K) → { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root } → Fin m
  η : (h : K) → { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root } →
    ((V ⊕ AuxVar L) → ℝ) → ℝ

/-- Validity of a bag-tied sparse lifted SOS certificate (`Eq. (16)` on `td` of `G_lift(L)`). -/
def SparseLiftedSOSCert.Valid {V K : Type*} [Fintype V] [Fintype K] {nLoc m : ℕ}
    {I : CouplingInstance V K} {L : PartialSumLifting I}
    (td : TreeDecomposition (liftedGraph I L) (Fin m))
    (f : (V → ℝ) → ℝ) (g : Fin nLoc → (V → ℝ) → ℝ) (γ : ℝ)
    (cert : SparseLiftedSOSCert (m := m) (nLoc := nLoc) I L) : Prop :=
  (∀ ℓ : Fin m, IsBagSOS (td.bag ℓ) (cert.σ₀ ℓ)) ∧
  (∀ (j : Fin nLoc) (ℓ : Fin m), IsBagSOS (td.bag ℓ) (cert.σ_g j ℓ)) ∧
  (∀ (j : Fin nLoc) (ℓ : Fin m),
    (∀ x₁ x₂ : V → ℝ, (∀ v : V, Sum.inl v ∈ td.bag ℓ → x₁ v = x₂ v) → g j x₁ = g j x₂) ∨
    (∀ z, cert.σ_g j ℓ z = 0)) ∧
  (∀ (h : K) (ℓ : Fin m), IsBagSOS (td.bag ℓ) (cert.σ_R h ℓ)) ∧
  (∀ (h : K) (ℓ : Fin m),
    (∀ z, inNodeClique I L h (L.tree h).root z → z ∈ td.bag ℓ) ∨ (∀ z, cert.σ_R h ℓ z = 0)) ∧
  (∀ (v : V) (ℓ : Fin m), IsBagSOS (td.bag ℓ) (cert.τ v ℓ)) ∧
  (∀ (v : V) (ℓ : Fin m), Sum.inl v ∈ td.bag ℓ ∨ (∀ z, cert.τ v ℓ z = 0)) ∧
  (∀ (h : K) (t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root }) (z),
    inNodeClique I L h t.1 z → z ∈ td.bag (cert.η_bag h t)) ∧
  (∀ (h : K) (t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root }),
    DependsOnlyOn (td.bag (cert.η_bag h t)) (cert.η h t)) ∧
  (∀ (x : V → ℝ) (s : AuxVar L → ℝ),
    let z := Sum.elim x s
    f x - γ =
      (∑ ℓ : Fin m, cert.σ₀ ℓ z) +
      (∑ j : Fin nLoc, ∑ ℓ : Fin m, cert.σ_g j ℓ z * g j x) +
      (∑ h : K, ∑ ℓ : Fin m, cert.σ_R h ℓ z * rootEval I L h x s) +
      (∑ v : V, ∑ ℓ : Fin m, cert.τ v ℓ z * (1 - (x v) ^ 2)) +
      (∑ h : K, ∑ t : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root },
        cert.η h t z * (s ⟨h, t⟩ - (nodeTermSum I L h t.1 x + childAuxSum I L h t.1 s))))

/-! ### 6. Headline Theorem Specifications (`MainTheorem1Spec` – `MainTheorem4Spec`) -/
/-- **Main Theorem 1 (`Open Problem 1`):** Triangle minor (`1a`), `G_{k,r}` (`1b`), `Q=K̄_3` `r=0` overlay upper bound `≤ 2k+1` (`1c`), `H_k/H_k^{+1}` (`1d`). -/
def MainTheorem1Spec : Prop :=
  (∀ (V K : Type) (I : CouplingInstance V K) (a b c : K → V),
    I.Valid →
    (∀ h : K, a h ≠ b h ∧ a h ≠ c h ∧ b h ≠ c h ∧
      varInConstraint I h (a h) ∧ varInConstraint I h (b h) ∧ varInConstraint I h (c h)) →
    ∀ (L : PartialSumLifting I), L.Valid →
      IsMinor (triangleOverlayGraph I a b c) (liftedGraph I L) ∧
      ∀ w : ℕ, HasTreewidthLe (liftedGraph I L) w →
        HasTreewidthLe (triangleOverlayGraph I a b c) w) ∧
  (∀ (k r : ℕ), 1 ≤ k →
    (gkrInstance k r true).Valid ∧
    TreewidthEq (hubGraph (gkrInstance k r true)) (k + 2 + r) ∧
    OptimalLiftedWidthEq (gkrInstance k r true) (2 * k + 2 + r)) ∧
  (∀ (k : ℕ), 1 ≤ k →
    (gkrInstance k 0 false).Valid ∧
    TreewidthEq (hubGraph (gkrInstance k 0 false)) (k + 2) ∧
    HasTreewidthLe
      (triangleOverlayGraph (gkrInstance k 0 false) gkrA gkrB gkrC)
      (2 * k + 1)) ∧
  (∀ (k : ℕ),
    (hkInstance (k + 2) 0).Valid ∧
    TreewidthEq (hubGraph (hkInstance (k + 2) 0)) (k + 2) ∧
    OptimalLiftedWidthEq (hkInstance (k + 2) 0) (2 * k + 3) ∧
    (hkInstance (k + 2) 1).Valid ∧
    TreewidthEq (hubGraph (hkInstance (k + 2) 1)) (k + 3) ∧
    OptimalLiftedWidthEq (hkInstance (k + 2) 1) (2 * k + 4))

/-- **Main Theorem 2 (`Thm. 16`):** `min(w+|S|,2w)` (`2a`), `GCL` (`2b`), `w≥k+2` dichotomy (`2c`), `tw(localBarrierGraph)=8` & fixed-order `∃π` width-8 fresh-parent barrier (`2d`). -/
def MainTheorem2Spec : Prop :=
  (∀ (V K : Type) [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (w : ℕ) (π : EliminationOrdering (V ⊕ K)),
    I.Valid → elimWidth (hubGraph I) π ≤ w →
    ∃ (L : PartialSumLifting I) (π' : EliminationOrdering (V ⊕ AuxVar L)),
      L.Valid ∧ Alg1Execution I π L π' ∧
      elimWidth (liftedGraph I L) π' ≤ min (w + Fintype.card K) (2 * w)) ∧
  (∀ (V K : Type) [Fintype V] [Fintype K] (I : CouplingInstance V K) (w : ℕ),
    I.Valid → HasTreewidthLe (hubGraph I) w →
    ∃ L : PartialSumLifting I,
      L.Valid ∧ HasTreewidthLe (liftedGraph I L) (min (w + Fintype.card K) (2 * w))) ∧
  (∀ (V K : Type) [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    (I : CouplingInstance V K) (w : ℕ) (π : EliminationOrdering (V ⊕ K)),
    I.Valid → elimWidth (hubGraph I) π ≤ w →
    ∃ (L : PartialSumLifting I) (π' : EliminationOrdering (V ⊕ AuxVar L)),
      L.Valid ∧ GCLExecution I π L π' ∧
      (w = 0 → elimWidth (liftedGraph I L) π' = 0) ∧
      (w = 1 → elimWidth (liftedGraph I L) π' ≤ 2) ∧
      (w = 2 → elimWidth (liftedGraph I L) π' ≤ 3) ∧
      (w = 3 → elimWidth (liftedGraph I L) π' ≤ 5) ∧
      (∀ k : ℕ, Fintype.card K = k + 2 →
        (w = k + 2 → elimWidth (liftedGraph I L) π' ≤ 2 * k + 3) ∧
        (w = k + 3 → elimWidth (liftedGraph I L) π' ≤ 2 * k + 4))) ∧
  (∀ (k w : ℕ), 2 ≤ k →
    ((∃ (n : ℕ) (I : CouplingInstance (Fin n) (Fin k)),
      I.Valid ∧ TreewidthEq (hubGraph I) w ∧ OptimalLiftedWidthEq I (w + k)) ↔ k + 2 ≤ w)) ∧
  (∀ (w : ℕ),
    ((∃ (n : ℕ) (I : CouplingInstance (Fin n) (Fin 1)),
      I.Valid ∧ TreewidthEq (hubGraph I) w ∧ OptimalLiftedWidthEq I (w + 1)) ↔ 1 ≤ w)) ∧
  (TreewidthEq localBarrierGraph 8 ∧ critHubStepInstance.Valid ∧
    ∃ (π : EliminationOrdering (Fin 8 ⊕ Fin 5)),
      elimWidth (hubGraph critHubStepInstance) π = 4 ∧
      (∀ (L : PartialSumLifting critHubStepInstance)
         (π' : EliminationOrdering (Fin 8 ⊕ AuxVar L)),
        L.Valid → Alg1Execution critHubStepInstance π L π' →
        8 ≤ elimWidth (liftedGraph critHubStepInstance L) π') ∧
      (∃ (L : PartialSumLifting critHubStepInstance)
         (π' : EliminationOrdering (Fin 8 ⊕ AuxVar L)),
        L.Valid ∧ GCLExecution critHubStepInstance π L π' ∧
        elimWidth (liftedGraph critHubStepInstance L) π' = 8))

/-- **Main Theorem 3 (addressing `Open Problem 2` in standalone location-based `CarryTrace`):** Star `k+2` (`3a`), fresh-parent `Alg.1/GCL` `min(m+1,2k)` & conditional `EEGL` lower bound on `eeglFilledGraph` (`3b`), star width-optimality `k+2` in location-based `CarryTrace` (not proving the source piece-relative non-adjacency move inside EGL) & causal-order realizability (`3c`). -/
def MainTheorem3Spec : Prop :=
  (∀ (k m : ℕ), 1 ≤ k → max 3 (k + 1) ≤ m →
    (starInstance m k).Valid ∧
    TreewidthEq (hubGraph (starInstance m k)) (k + 1) ∧
    OptimalLiftedWidthEq (starInstance m k) (k + 2)) ∧
  (∀ (k m : ℕ), 2 ≤ k → k + 1 ≤ m →
    (∀ (π : EliminationOrdering (StarVert m ⊕ Fin k))
       (L : PartialSumLifting (starInstance m k))
       (π' : EliminationOrdering (StarVert m ⊕ AuxVar L)),
      L.Valid → Alg1Execution (starInstance m k) π L π' →
      min (m + 1) (2 * k) ≤ elimWidth (liftedGraph (starInstance m k) L) π') ∧
    (∃ (π : EliminationOrdering (StarVert m ⊕ Fin k))
       (L : PartialSumLifting (starInstance m k))
       (π' : EliminationOrdering (StarVert m ⊕ AuxVar L)),
      L.Valid ∧ GCLExecution (starInstance m k) π L π' ∧
      elimWidth (liftedGraph (starInstance m k) L) π' = min (m + 1) (2 * k))) ∧
  (∀ (k m : ℕ), max (k + 4) (2 * k + 3) ≤ m →
    ∀ (d : EEGLDecomposition (hubGraph (starInstance m (k + 2))))
      (L : PartialSumLifting (starInstance m (k + 2)))
      (rep : Fin d.numPieces → (h : Fin (k + 2)) →
        Option { t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root }),
      L.Valid → d.Valid → (∀ u, u ∈ d.verts d.root) → d.MaxBoundaryLe (2 * k + 3) →
      AdheresToEEGL (starInstance m (k + 2)) L d rep →
      IsMinor (triangleOverlayGraph (hkInstance (k + 2) 1) hkA hkB hkC)
        (eeglFilledGraph (starInstance m (k + 2)) L d rep) ∧
      ¬ HasTreewidthLe (eeglFilledGraph (starInstance m (k + 2)) L d rep) (2 * k + 3)) ∧
  (∀ (k m : ℕ), 1 ≤ k → max 3 (k + 1) ≤ m →
    ∃ (L : PartialSumLifting (starInstance m k))
      (π' : EliminationOrdering (StarVert m ⊕ AuxVar L))
      (actions : List (CarryAction (starInstance m k) L)),
      L.Valid ∧ ValidCarryTrace (starInstance m k) L π' actions ∧
      IsOneChildLeafCarry actions ∧
      carryTraceGraph (starInstance m k) L actions = liftedGraph (starInstance m k) L ∧
      elimWidth (liftedGraph (starInstance m k) L) π' = k + 2) ∧
  (∀ (V K : Type) [Fintype V] [Fintype K]
    (I : CouplingInstance V K) (L : PartialSumLifting I)
    (π' : EliminationOrdering (V ⊕ AuxVar L)),
    I.Valid → L.Valid → IsCausalCarryOrder I L π' →
    ∃ actions : List (CarryAction I L),
      ValidCarryTrace I L π' actions ∧
      carryTraceGraph I L actions = liftedGraph I L ∧
      elimWidth (carryTraceGraph I L actions) π' = elimWidth (liftedGraph I L) π')

/-- **Main Theorem 4:** `Prop. 9` exactness (`4a`), bag-tied `Eq. (16)` SOS soundness & full monomial-basis binomial comparison (`4b`), `NV1`–`NV5` (`4c`). -/
def MainTheorem4Spec : Prop :=
  (∀ (V K : Type) (I : CouplingInstance V K) (L : PartialSumLifting I) (x : V → ℝ),
    I.Valid → L.Valid →
    (∃! s : AuxVar L → ℝ, NodeEqSatisfied I L x s) ∧
    (∀ s : AuxVar L → ℝ, NodeEqSatisfied I L x s →
      ∀ h : K, rootEval I L h x s = evalConstraint I h x)) ∧
  (∀ (V K : Type) [Fintype V] [Fintype K] {nLoc m : ℕ}
    (I : CouplingInstance V K) (L : PartialSumLifting I)
    (td : TreeDecomposition (liftedGraph I L) (Fin m))
    (f : (V → ℝ) → ℝ) (g : Fin nLoc → (V → ℝ) → ℝ) (γ : ℝ)
    (cert : SparseLiftedSOSCert (m := m) (nLoc := nLoc) I L),
    I.Valid → L.Valid → td.Valid → cert.Valid td f g γ →
    ∀ x : V → ℝ, OrigFeasible I g x → γ ≤ f x) ∧
  (∀ (k r d : ℕ), 1 ≤ k → 1 ≤ d →
    Nat.choose (k + 3 + r + d) d < Nat.choose (2 * k + 3 + r + d) d) ∧
  (TreewidthEq (hubGraph (gkrInstance 2 0 true)) 4 ∧ OptimalLiftedWidthEq (gkrInstance 2 0 true) 6) ∧
  (TreewidthEq (hubGraph (gkrInstance 3 0 true)) 5 ∧ OptimalLiftedWidthEq (gkrInstance 3 0 true) 8) ∧
  (TreewidthEq (hubGraph (hkInstance 2 0)) 2 ∧ OptimalLiftedWidthEq (hkInstance 2 0) 3 ∧
    TreewidthEq (hubGraph (hkInstance 3 0)) 3 ∧ OptimalLiftedWidthEq (hkInstance 3 0) 5 ∧
    TreewidthEq (hubGraph (hkInstance 2 1)) 3 ∧ OptimalLiftedWidthEq (hkInstance 2 1) 4) ∧
  (TreewidthEq (hubGraph (starInstance 11 3)) 4 ∧ OptimalLiftedWidthEq (starInstance 11 3) 5 ∧
    (∀ (π : EliminationOrdering (StarVert 11 ⊕ Fin 3))
       (L : PartialSumLifting (starInstance 11 3))
       (π' : EliminationOrdering (StarVert 11 ⊕ AuxVar L)),
      L.Valid → Alg1Execution (starInstance 11 3) π L π' →
      6 ≤ elimWidth (liftedGraph (starInstance 11 3) L) π') ∧
    TreewidthEq (hubGraph (starInstance 7 4)) 5 ∧ OptimalLiftedWidthEq (starInstance 7 4) 6 ∧
    (∀ (π : EliminationOrdering (StarVert 7 ⊕ Fin 4))
       (L : PartialSumLifting (starInstance 7 4))
       (π' : EliminationOrdering (StarVert 7 ⊕ AuxVar L)),
      L.Valid → Alg1Execution (starInstance 7 4) π L π' →
      8 ≤ elimWidth (liftedGraph (starInstance 7 4) L) π')) ∧
  (∃ (L : PartialSumLifting (gkrInstance 2 0 true)) (m : ℕ) (_ : 0 < m)
     (td : TreeDecomposition (liftedGraph (gkrInstance 2 0 true) L) (Fin m))
     (cert : SparseLiftedSOSCert (m := m) (nLoc := 0) (gkrInstance 2 0 true) L),
    L.Valid ∧ td.Valid ∧ (∀ t : Fin m, (td.bag t).card ≤ 7) ∧
    let f : (GkrVert 2 0 → ℝ) → ℝ := fun x =>
      evalConstraint (gkrInstance 2 0 true) 0 x + evalConstraint (gkrInstance 2 0 true) 1 x +
      (x (gkrQ 0)) ^ 2 + 1
    cert.Valid td f (fun j : Fin 0 => nomatch j) 1 ∧
    (∀ x, OrigFeasible (gkrInstance 2 0 true) (fun j : Fin 0 => nomatch j) x → 1 ≤ f x) ∧
    Nat.choose (2 * 2 + 3 + 0 + 2) 2 = 36 ∧ Nat.choose (2 + 3 + 0 + 2) 2 = 21 ∧ 21 < 36)

/-! ### 7. Palomar Challenge Target Theorems (`sorry` strictly on `theorem_names`) -/
/-- **Main Theorem 1 (`Open Problem 1`):** Proved verbatim in `LiftedTreewidth/Master.lean`. -/
theorem mainTheorem1Spec : MainTheorem1Spec := by sorry
/-- **Main Theorem 2 (Sharpens `Theorem 16`):** Proved verbatim in `LiftedTreewidth/Master.lean`. -/
theorem mainTheorem2Spec : MainTheorem2Spec := by sorry
/-- **Main Theorem 3 (addressing `Open Problem 2` in standalone location-based `CarryTrace`):** Proved verbatim in `LiftedTreewidth/Master.lean`. -/
theorem mainTheorem3Spec : MainTheorem3Spec := by sorry
/-- **Main Theorem 4:** Proved verbatim in `LiftedTreewidth/Master.lean`. -/
theorem mainTheorem4Spec : MainTheorem4Spec := by sorry
/-- **Master Conjunction:** All four headline specifications verified jointly. -/
theorem liftedTreewidthMaster :
    MainTheorem1Spec ∧ MainTheorem2Spec ∧ MainTheorem3Spec ∧ MainTheorem4Spec := by sorry
/-- Universal `∀` summary (name preserved from `Master.lean`): `Open Problem 1` dichotomy, fresh-parent `Alg. 1` star execution-width lower bound `min(m+1,2k)` (strict gap for `k ≥ 3, m ≥ k+2`), star width-optimality `k+2` in the standalone location-based `CarryTrace` model (`IsOneChildLeafCarry`; concrete non-adjacent leaf-to-leaf hops lie outside the compared predicate, and the source piece-relative non-adjacency move inside EGL is not formalized), and binomial comparison of full degree-`d` monomial-basis dimensions for the two bag sizes (for `Eq. (16)` SOS soundness, see `mainTheorem4Spec`). -/
theorem liftedTreewidth_open_problems_resolved :
    (∀ (k w : ℕ), 2 ≤ k →
      ((∃ (n : ℕ) (I : CouplingInstance (Fin n) (Fin k)),
        I.Valid ∧ TreewidthEq (hubGraph I) w ∧ OptimalLiftedWidthEq I (w + k)) ↔ k + 2 ≤ w)) ∧
    (∀ (k m : ℕ), 2 ≤ k → k + 1 ≤ m →
      (∀ (π : EliminationOrdering (StarVert m ⊕ Fin k))
         (L : PartialSumLifting (starInstance m k))
         (π' : EliminationOrdering (StarVert m ⊕ AuxVar L)),
        L.Valid → Alg1Execution (starInstance m k) π L π' →
        min (m + 1) (2 * k) ≤ elimWidth (liftedGraph (starInstance m k) L) π')) ∧
    (∀ (k m : ℕ), 1 ≤ k → max 3 (k + 1) ≤ m →
      ∃ (L : PartialSumLifting (starInstance m k))
        (π' : EliminationOrdering (StarVert m ⊕ AuxVar L))
        (actions : List (CarryAction (starInstance m k) L)),
        L.Valid ∧ ValidCarryTrace (starInstance m k) L π' actions ∧
        IsOneChildLeafCarry actions ∧
        carryTraceGraph (starInstance m k) L actions = liftedGraph (starInstance m k) L ∧
        elimWidth (liftedGraph (starInstance m k) L) π' = k + 2) ∧
    (∀ (k r d : ℕ), 1 ≤ k → 1 ≤ d →
      Nat.choose (k + 3 + r + d) d < Nat.choose (2 * k + 3 + r + d) d) := by sorry
end
end LiftedTreewidth
