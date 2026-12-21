# Human Specification Review Guide (`REVIEW_GUIDE.md`)

This guide maps every mathematical definition, side condition, boundary case, and headline theorem
of the accompanying self-contained manuscript (`paper/Main.tex`; on the `palomar` branch, `paper/Main.tex`
incorporates Round 2–4 editorial clarifications while `paper/Main.pdf` is preserved verbatim from archival
`v1.0.0`)—formalizing `Proposition 9`, adapting/strengthening `Lemma 17` and `Theorem 16`, resolving
`Open Problem 1`, and addressing `Open Problem 2` via star width-optimality in a standalone location-based
`CarryTrace` model (without formalizing the source problem's piece-relative non-adjacency move inside
elimination-guided lifting)—from:

> - **Primary Source:** Llorenç Balada Gaggioli (CTU Prague; LAAS-CNRS, Université de Toulouse), *Restoring sparsity in polynomial optimization*, Dec 2026 ([`arXiv:2612.18189v1`](https://arxiv.org/abs/2612.18189), `[math.OC]`, submitted 11 Dec 2026, printed 14 Dec 2026; rendered PDF 36 pp., `sha256[:16] = a854d0240c0f8bff`).
> - **Classical Foundations Explicitly Credited:** Robertson–Seymour (`1986`) and Bodlaender (`1998`) / Bodlaender–Möhring (`1993`) treewidth, graph minors, and elimination-ordering theory (`Def. 1`, `Thm. 3`, `Def. 4`, `Lem. 5`, `Eq. (12)`); Rose (`1970`) triangulated elimination; Lasserre (`2001`, `2006`) and Waki–Kim–Kojima–Muramatsu (`2006`) correlatively sparse moment-SOS relaxations; and Balada Gaggioli's partial-sum lifting framework (`Def. 6`, `Def. 8`, `Prop. 9`, `Lem. 12`, `Thm. 13`, `Alg. 1`, `Thm. 16`, `Lem. 17`, `Eq. (16)`).

one-to-one onto the **single proof-free Lean 4.36.0 `module` specification file**
[`LiftedTreewidth/Statement.lean`](LiftedTreewidth/Statement.lean):

- **File:** `LiftedTreewidth/Statement.lean`
- **Size:** Archival `v1.0.0` `main`: `987` lines, `57,175` bytes · `palomar` docstring-synced: `991` lines, `58,080` bytes (`≤ 1,000` lines / `≤ 100 KiB` cap; zero Lean declaration/type/proof changes)
- **Full SHA-256 (archival `v1.0.0` `main`):** `01c18391074fca59adf97f60ec8804c114499c4c79424496ab1dbbdda1620d74`
- **Full SHA-256 (`palomar` branch, docstrings aligned):** `9c490613fbd78e3f2df055b6aa559cd36b9fe6661fea163e0e35ff5d3009d1ac`
- **Imports & Purity:** `8` explicit `public import Mathlib.*` lines (`L3–L10`; `10` direct header imports including Lean 4's `2` implicit `Init` modules), `0` local imports (`0` other `LiftedTreewidth.*` modules), `0` user theorems/proofs (`15` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`, `229` non-internal / `334` total declarations).

A human referee does **not** need to read the `24,528` lines of downstream proofs across Modules 1–14 to trust logical validity: once the definitions and `: Prop` statements in `LiftedTreewidth/Statement.lean` are accepted as matching the core `arXiv:2612.18189v1` framework and our project-defined refinements/extensions (`GCL`, inductive `EEGL`, and standalone location-based `CarryTrace`; see Section 5), the Lean 4.36.0 kernel, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, and sequential `lake env leanchecker -v` replay establish every theorem in `LiftedTreewidth/Master.lean` from the standard axioms `{propext, Classical.choice, Quot.sound}` alone.

---

## 1. Quick-Reference Audit Commands

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 cache (no Mathlib source compilation)
lake exe cache get

# 2. Build all 15 acyclic Lean 4.36 module-header declaration modules + thin root barrel
lake build

# 3. Fail-closed Tier 0 (Statement .olean isolation), Tier 1a/1b (65 computable defs:
#    47 graph/operational/spec defs under standard 3 axioms + 18 strictly choice-free
#    discrete defs under [propext, Quot.sound]), Tier 2 (77 principal theorems across
#    14 proof modules), Tier 3 (17 non-exempt .lean files clean of compiler overrides
#    and extended meta/IO/partial tokens)
lake env lean scripts/check_axioms.lean

# 4. Machine-checked specification sanity & edge-case checks (zero IO.)
lake env lean scripts/specification_checks.lean

# 5. Independent sequential kernel replay (all 15 declaration modules; thin barrel excluded)
for mod in Statement Core Attainment EGLCore EGLProof EGLBounds EGLWidth EGLMain2a \
           GCL Main2cd Star StarCarry Carry AlgebraWitnesses Master; do
  lake env leanchecker -v "LiftedTreewidth.$mod"
done

# 6. Pure-stdlib Zero-Float exact Python verification suite (max_abs_error = 0)
PYTHONDONTWRITEBYTECODE=1 pytest verify/test_verify.py -v
```

---

## 2. Compact Notation Table (Aligned with `paper/Main.tex`)

| Symbol | Lean Identifier (`LiftedTreewidth/Statement.lean`) | Meaning & Domain |
| :--- | :--- | :--- |
| $`(T, \{B_t\}),\; \mathrm{tw}(G) \le w,\; \mathrm{tw}(G) = w`$ | `TreeDecomposition`, `.Valid`, `HasTreewidthLe`, `TreewidthEq` (`L51–L68`) | Tree decomposition (`Def. 1`) and subtraction-free exact treewidth predicates ($`\lvert B_t \rvert \le w + 1`$) |
| $`H \preceq_m G,\; \pi,\; \mathrm{ew}(G, \pi)`$ | `MinorModel`, `.Valid`, `IsMinor`, `elimStep`, `EliminationOrdering`, `elimGraph`, `elimWidth` (`L70–L117`) | Disjoint connected branch-set minor (`Thm. 3`) and elimination-ordering fill width (`Def. 4`, `Lem. 5`) |
| $`I = (G_{\mathrm{core}}, \{h\}),\; G_{\mathrm{hub}}(I)`$ | `PolyTerm`, `CouplingInstance`, `.Valid`, `varInConstraint`, `hubGraph` (`L121–L168`) | Coupling instance (`Def. 6`, intra-term cliques) and hub graph $`G_{\mathrm{hub}}`$ on $`V \sqcup K`$ |
| $`\mathcal{T}_h,\; L,\; s_{h,t},\; G_{\mathrm{lift}}(L),\; w^\star(I)`$ | `SummationTree`, `PartialSumLifting`, `AuxVar`, `inNodeClique`, `liftedGraph`, `OptimalLiftedWidthEq` (`L170–L229`) | Partial-sum summation trees (`Def. 8`, $`q \ge 2`$, nonempty leaves), lifted graph (`Lem. 12`), and optimal lifted treewidth |
| $`G_\Delta(I; a, b, c)`$ | `triangleOverlayGraph` (`L231–L238`) | Simultaneous multi-constraint triangle overlay $`G_{\mathrm{core}} \cup \bigcup_{h \in K} K_3(a_h, b_h, c_h)`$ |
| $`G_{k,r},\; H_k^{+r},\; K_{1,m},\; G_{\mathrm{bar}},\; I_{\mathrm{crit}}`$ | `gkrInstance`, `hkInstance`, `starInstance`, `localBarrierGraph`, `critHubStepInstance` (`L242–L326`) | Universal attainment ($`Q = K_3`$ / $`\overline{K}_3`$), lower-regime sharpness, star (`OP2`), 14-vertex `w=4,k=5` local barrier, and adversarial hub-step instances |
| $`\mathrm{Alg.\,1},\; \mathrm{GCL},\; \mathrm{EEGL}`$ | `PieceState`, `ValidMergeStep`, `MergeReduce`, `IsGCLMerge`, `EGLExecution`, `Alg1Execution`, `GCLExecution`, `EEGLDecomposition`, `eeglFilledGraph`, `AdheresToEEGL` (`L329–L593`) | Operational `Algorithm 1`, static-sort grouped subset-absorption close-last `GCL`, and graph-agnostic inductive connected-subset `EEGLDecomposition` |
| $`\mathrm{CarryTrace},\; \mathrm{CarryState}`$ | `CarryAction`, `carryTraceGraph`, `CarryState`, `IsAnchoredLoc`, `CarryStep`, `ValidCarryTrace`, `varWindow`, `IsCausalCarryOrder`, `IsOneChildLeafCarry` (`L595–L734`) | Strictly online location-based carry machine (`openVar` bans batching, `src ≠ target` without a piece-boundary adjacency test, hub creation when all assigned terms have `supp = ∅`), causal-order compatibility, and 1-child leaf-target carry predicate |
| $`E_{h,t},\; R_h,\; \text{Eq. (16) SOS}`$ | `evalConstraint`, `nodeTermSum`, `childAuxSum`, `NodeEqSatisfied`, `rootEval`, `OrigFeasible`, `DependsOnlyOn`, `IsBagSOS`, `SparseLiftedSOSCert` (`L737–L821`) | Algebraic exactness (`Prop. 9`, `Eq. (10)`) and functional bag-tied sparse lifted SOS certificates (`Eq. (16)`) |

---

## 3. Three-Column Boundary Sheet (`arXiv:2612.18189v1` & Manuscript ↔ Lean 4 ↔ Exact Side Conditions)

| Mathematical Concept / Source Ref | Lean Identifier (`Module:Line`) | Exact Inequality / Side Condition / Boundary |
| :--- | :--- | :--- |
| **Main Thm 1(a)** (Simultaneous multi-constraint triangle minor; adapts/generalizes `Lem. 17`) | `MainTheorem1Spec` cl. 1 (`Statement.lean:827–834`; `Core.lean:1555,1714`) | $`\forall V, K, I`$ valid, $`\forall a, b, c : K \to V`$ distinct per $`h`$ in $`\mathrm{var}(h)`$, $`\forall L`$ valid: $`G_\Delta(I; a, b, c) \preceq_m G_{\mathrm{lift}}(L)`$ and $`\mathrm{tw}(G_{\mathrm{lift}}(L)) \le w \implies \mathrm{tw}(G_\Delta) \le w`$ |
| **Main Thm 1(b)** (Universal attainment family $`G_{k,r}`; resolves `Open Problem 1`) | `MainTheorem1Spec` cl. 2 (`Statement.lean:835–838`; `Attainment.lean:804,1237`) | $`\forall k \ge 1,\; \forall r \ge 0`$: `gkrInstance k r true` valid, $`\mathrm{tw}(G_{\mathrm{hub}}) = k + 2 + r`$, and $`w^\star(G_{k,r}) = 2k + 2 + r = \mathrm{tw}(G_{\mathrm{hub}}) + \lvert S \rvert`$ ($`3k + 3 + r`$ variables) |
| **Main Thm 1(c)** ($`Q = \overline{K}_3`$ overlay upper bound, $`r = 0`$) | `MainTheorem1Spec` cl. 3 (`Statement.lean:839–844`; `Attainment.lean:1495,1501`) | $`\forall k \ge 1`$: deleting $`Q`$-edges (`qClique = false`, $`Q = \overline{K}_3`$, $`r = 0`$) preserves exact $`\mathrm{tw}(G_{\mathrm{hub}}) = k + 2`$, while an explicit $`(k+2)`$-bag path TD gives the upper bound $`\mathrm{tw}(G_\Delta) \le 2k + 1`$ (for $`k = 1`$, $`\mathrm{tw}(G_\Delta) = 2`$), weakening this minor-based lower bound below $`2k + 2`$ (separate proof needed for $`w^\star`$ itself) |
| **Main Thm 1(d)** (Sharp lower-regime families $`H_k, H_k^{+1}`$) | `MainTheorem1Spec` cl. 4 (`Statement.lean:845–851`; `Attainment.lean:1976,2299`) | Shifted index $`k' = k - 2 \in \mathbb{N}`$ ($`K = k' + 2 \ge 2`$): $`H_K`$ attains $`(\mathrm{tw}_{\mathrm{hub}}, w^\star) = (K, 2K - 1)`$ and $`H_K^{+1}`$ attains $`(K + 1, 2K)`$ |
| **Main Thm 2(a)** (Global $`\min(w + \lvert S \rvert, 2w)`$ sharpening of `Thm. 16`) | `MainTheorem2Spec` cl. 1–2 (`Statement.lean:857–866`; `EGLMain2a.lean:2422,2467`) | $`\forall V, K, I`$ valid, $`\forall w \ge 0`$: both elimination-ordering (`Alg1Execution`) and treewidth forms achieve $`\le \min(w + \lvert K \rvert, 2w)`$ (including $`w = 0`$) |
| **Main Thm 2(b)** (Static-sort grouped subset-absorption close-last `GCL`) | `MainTheorem2Spec` cl. 3 (`Statement.lean:867–878`; `GCL.lean:1347,1391`) | $`\forall V, K, I`$ valid, $`\forall w \ge 0`$, $`\forall \pi`$ with $`\mathrm{ew}(G_{\mathrm{hub}}, \pi) \le w`$: `GCLExecution` gives $`w=0 \Rightarrow 0`$, $`w=1 \Rightarrow \le 2`$, $`w=2 \Rightarrow \le 3`$, $`w=3 \Rightarrow \le 5`$, and for $`\lvert K \rvert = k' + 2 \ge 2`$: $`w = K \Rightarrow \le 2K - 1`$, $`w = K + 1 \Rightarrow \le 2K`$ |
| **Main Thm 2(c)** (Complete attainment phase-transition dichotomy) | `MainTheorem2Spec` cl. 4–5 (`Statement.lean:879–884`; `Main2cd.lean:186,465`) | $`\forall k \ge 2, \forall w \in \mathbb{N}`$: $`(\exists n, I : \mathrm{tw}(G_{\mathrm{hub}}) = w \wedge w^\star = w + k) \iff w \ge k + 2`$; for $`k = 1`$: $`\iff w \ge 1`$ |
| **Main Thm 2(d)** (Exact $`w = 4, k = 5`$ local merge barrier & fixed-order execution barrier) | `MainTheorem2Spec` cl. 6 (`Statement.lean:885–895`; `Main2cd.lean:557,1550,2068`) | `localBarrierGraph` (`Fin 14`) has exact $`\mathrm{tw} = 8`$; on `critHubStepInstance` (`w = 4, k = 5`), there exists an exhibited width-`4` hub ordering $`\pi`$ along which every modeled fresh-parent `Alg1Execution` has width $`\ge 8`$ and a `GCLExecution` attains `8` |
| **Main Thm 3(a)** (Exact star optimal lifted width) | `MainTheorem3Spec` cl. 1 (`Statement.lean:900–903`; `Star.lean:264,1033,1041`) | $`\forall k \ge 1, \forall m \ge \max(3, k + 1)`$: `starInstance m k` ($`K_{1,m}`$) has $`\mathrm{tw}(G_{\mathrm{hub}}) = k + 1`$ and $`w^\star = k + 2`$ (direct $`K_{k+3}`$ minor + running-sum lifting) |
| **Main Thm 3(b)** (Fresh-parent `Alg. 1`/`GCL` execution-width bound & conditional inductive `EEGL` lower bound) | `MainTheorem3Spec` cl. 2–3 (`Statement.lean:904–924`; `StarCarry.lean:1275,1323`; `Carry.lean:29,467`) | $`\forall k \ge 2, m \ge k + 1`$: every modeled fresh-parent `Alg1Execution` has width $`\ge \min(m + 1, 2k)`$ and a `GCLExecution` attains exact width $`\min(m + 1, 2k)`$ (strict gap $`> k + 2`$ for $`k \ge 3, m \ge k + 2`$; gap $= 0$ e.g. at $`k = 2, m = 3`$); conditional lower bound for shifted $`k' = k - 2 \in \mathbb{N}`$ ($`K = k' + 2 \ge 2`$) and $`m \ge \max(K + 2, 2K - 1)`$: every valid full-cover `EEGLDecomposition` with `MaxBoundaryLe (2K - 1)`, valid lifting $`L`$, and adhering representatives (`AdheresToEEGL`) forces $`G_\Delta(H_K^{+1}) \preceq_m \mathrm{eeglFilledGraph}`$ and $`\mathrm{tw}(\mathrm{eeglFilledGraph}) \ge 2K`$ (no matching upper bound claimed) |
| **Main Thm 3(c)** (Location-based online `CarryTrace` width-optimality & realizability; addresses `Open Problem 2`) | `MainTheorem3Spec` cl. 4–5 (`Statement.lean:925–940`; `Carry.lean:1881,1896`) | **(i)** $`\forall k \ge 1, m \ge \max(3, k + 1)`$: width-optimality $`k + 2 = w^\star`$ on stars in the standalone location-based carry machine (`ValidCarryTrace`, independent of `EGLExecution`, `src ≠ target`) satisfying the 1-child leaf-target predicate `IsOneChildLeafCarry` (distinct non-adjacent leaf-to-leaf hops $`\ell_i \to \ell_{i+1}`$ are a feature of the concrete star construction in `Carry.lean` outside the compared conclusion, and the source problem's piece-relative non-adjacency condition inside elimination-guided lifting is not formalized); **(ii)** $`\forall I, L, \pi'`$ valid with `IsCausalCarryOrder I L π'`: constructive `ValidCarryTrace` matches `liftedGraph I L` and `elimWidth` identically |
| **Main Thm 4(a)–(c)** (`Prop. 9`, bag-tied `Eq. (16)` SOS, monomial-basis dimension comparison, `NV1`–`NV5`) | `MainTheorem4Spec` (`Statement.lean:944–985`; `AlgebraWitnesses.lean:335,363,399,425–587`) | Unique auxiliary bijection (`Prop. 9`); functional bag-tied `Eq. (16)` SOS soundness on any valid TD; binomial inequality $`\binom{k+3+r+d}{d} < \binom{2k+3+r+d}{d}`$ ($`\forall k \ge 1, d \ge 1`$, $`r \ge 0`$) comparing full degree-$`d`$ monomial-basis dimensions for the two bag sizes on $`G_{k,r}`$; concrete kernel witnesses `NV1`–`NV5` (`G_{2,0}`, `G_{3,0}`, `H_2/H_3/H_2^{+1}`, `K_{1,11}/K_{1,7}` under fresh-parent `Alg1Execution`, `NV5` SOS + `21 < 36`) |

---

## 4. Specification Sanity Checks (`SpecSanity`) & Implicit Conventions

Every check below is machine-checked in `LiftedTreewidth/Master.lean` or in [`scripts/specification_checks.lean`](scripts/specification_checks.lean) (executed in CI, zero `IO.`).

### 4.1 Positive Examples & Negative Trap Counterexamples
- **Negative traps & obstructions formally verified (`scripts/specification_checks.lean` §1):**
  - Lower-regime attainment impossibility (`invalid_lower_regime_k2_w3_no_attainment`): no valid `k = 2` coupling instance with $`\mathrm{tw}(G_{\mathrm{hub}}) = 3`$ attains $`w^\star = 5`$.
  - $`Q = \overline{K}_3`$ overlay bound (`invalid_q_indep_k2_drops_triangle_width`): deleting the 3 edges of $`Q`$ in $`G_{2,0}`$ keeps exact $`\mathrm{tw}(G_{\mathrm{hub}}) = 4`$ while yielding the upper bound $`\mathrm{tw}(G_\Delta) \le 5 < 6`$ (weakening the minor-based lower bound).
  - Local barrier & fixed-ordering hub step (`invalid_local_barrier_and_crit_hub_step`): `localBarrierGraph` has exact treewidth `8` and every modeled fresh-parent `Alg. 1` execution along the exhibited width-4 ordering on `critHubStepInstance` has width $`\ge 8`$.
  - Star fresh-parent `Alg. 1` suboptimality (`invalid_star_k3_m11_alg1_suboptimal`, `invalid_star_k4_m7_alg1_suboptimal`): every modeled fresh-parent `Alg. 1` execution on $`K_{1,11}`$ ($`k=3`$) has width $`\ge 6 > 5 = w^\star`$, and on $`K_{1,7}`$ ($`k=4`$) has width $`\ge 8 > 6 = w^\star`$.
- **Positive & worked-example checks (`scripts/specification_checks.lean` §2):**
  - Worked example $`G_{2,0}`$ ($`(4, 6)`$) and $`G_{3,0}`$ ($`(5, 8)`$) (`positive_gkr_worked_examples`).
  - Sharp lower-regime witnesses $`H_2 (2,3)`$, $`H_3 (3,5)`$, $`H_2^{+1} (3,4)`$ (`positive_hk_sharp_lower_regime`).
  - Concrete star `CarryTrace` in the location-based carry machine (distinct non-adjacent leaf-to-leaf hops in the concrete construction; compared predicate `IsOneChildLeafCarry`) achieving exact width `5` on $`K_{1,11}`$ ($`k=3`$) (`positive_star_k3_m11_one_child_carry_closure`).
  - Concrete `NV5` bag-tied `Eq. (16)` SOS witness on $`G_{2,0}`$ with exact binomial comparison of full degree-2 monomial-basis dimensions $`\binom{7}{2} = 21 < 36 = \binom{9}{2}`$ (`positive_nv5_bag_tied_sos_and_sdp_separation`).

### 4.2 Dual-Definition & Derived Equivalences
- Bidirectional elimination-width / treewidth equivalence (`Lemma 5`): `hasTreewidthLe_iff_exists_elimWidth_le` (`Core.lean:1281`).
- Minor monotonicity (`Theorem 3`): `hasTreewidthLe_of_isMinor` (`Core.lean:470`), plus minimum-degree lower bound `minDegree_le_of_hasTreewidthLe` (`Core.lean:1287`).
- Operational `GCL` inclusion inside `Algorithm 1`: `gclExecution_to_alg1Execution` (`Main2cd.lean:907`).
- Operational `CarryTrace` graph equivalence: `carryTraceGraph_eq_liftedGraph_of_valid` (`Carry.lean:805`) confirms `carryTraceGraph` built solely from online `createNode` actions equals `liftedGraph I L`.
- Exact telescoping identity (`Proposition 9`): `rootEval_add_nodeEq_telescoping` (`AlgebraWitnesses.lean:275`).

### 4.3 Primary-Source Baseline Reproductions (`arXiv:2612.18189v1`)
- **Theorem 3 & Lemma 5 (pp. 5–6):** Proved from scratch in `Core.lean` (`L470`, `L1281`).
- **Proposition 9 (p. 8):** Unique auxiliary variable bijection and exact root evaluation proved for arbitrary `(I, L, x)` in `AlgebraWitnesses.lean` (`L335`).
- **Theorem 13 (p. 9):** Universal hub-graph lower bound $`G_{\mathrm{hub}}(I) \preceq_m G_{\mathrm{lift}}(L)`$ proved in `Core.lean` (`L1410`, `L1482`).
- **Lemma 17 (p. 16):** Generalized from a single constraint to simultaneous multi-constraint triangle minors in `Core.lean` (`L1555`).

### 4.4 Condition Mutation Audit Table

| Dropped / Weakened Hypothesis | What Breaks (Concrete Counterexample / Failure) |
| :--- | :--- |
| Drop `k + 2 ≤ w` in `MainTheorem2Spec` cl. 4 ($`k \ge 2`$) | For $`k = 2, w = 3`$, the attainment target is $`w + k = 5`$; the checked $`w = k + 1`$ `GCL` upper bound guarantees $`w^\star \le 2k = 4 < 5 = w + k`$, refuting attainment of $`w + k`$ (`invalid_lower_regime_k2_w3_no_attainment`) |
| Drop `1 ≤ w` in `MainTheorem2Spec` cl. 5 ($`k = 1`$) | At $`w = 0`$, `G_hub` is edgeless so all terms are constants and `w⋆ = 0 < 1 = w + 1` (`MainTheorem2Spec` cl. 3 `w = 0 → 0`) |
| Drop `qClique = true` in `MainTheorem1Spec` cl. 2 | Setting `qClique = false` ($`Q = \overline{K}_3`$, $`r = 0`$) preserves exact $`\mathrm{tw}(G_{\mathrm{hub}}) = k + 2`$ while yielding the upper bound $`\mathrm{tw}(G_\Delta) \le 2k + 1 < 2k + 2`$ (`MainTheorem1Spec` cl. 3; for $`k = 1`$, $`\mathrm{tw}(G_\Delta) = 2`$), weakening this minor-based lower bound |
| Drop `max 3 (k + 1) ≤ m` in `MainTheorem3Spec` (3a) | At $`k = 1, m = 2`$ ($`K_{1,2} = P_3`$), $`\mathrm{tw}(G_{\mathrm{hub}}) = 2`$ and $`w^\star = 2 < 3 = k + 2`$ (only 3 variables total, so $`K_4`$ minor is impossible) |
| Drop `IsCausalCarryOrder I L π'` in `MainTheorem3Spec` (3c(ii)) | If a variable $`v`$ is eliminated in $`\pi'`$ before a node carrying a term with $`v`$ can be created (or an auxiliary variable is emitted before its parent node consumes it), no strictly online `CarryState` run can emit $`\pi'`$ |
| Drop `d ≥ 1` in `MainTheorem4Spec` (4b(ii)) | At relaxation order $`d = 0`$, $`\binom{k + 3 + r}{0} = 1 = \binom{2k + 3 + r}{0}`$ (strict inequality fails) |

### 4.5 Implicit Conventions & Edge-Case Notes
1. **Zero-based finite indexing & subtraction-free shifts (`k' = k - 2`):** All finite vertex/constraint/node ranges use `Fin n`. To avoid truncated `ℕ` subtraction, `MainTheorem1Spec` (`1d`), `MainTheorem2Spec` (`2b`), and `MainTheorem3Spec` (`3b(ii)`) quantify over shifted $`k' \in \mathbb{N}`$ representing $`K = k' + 2 \ge 2`$ coupling constraints (hence $`2K - 1 = 2k' + 3`$, $`\max(K + 2, 2K - 1) = \max(k' + 4, 2k' + 3)`$).
2. **Subtraction-free treewidth (`HasTreewidthLe`):** $`\mathrm{tw}(G) \le w`$ is encoded as $`\forall t,\; \lvert B_t \rvert \le w + 1`$ (`0 < m` bags), handling empty vertex types (`w = 0`) and isolated vertices cleanly.
3. **Computable vs. noncomputable split:** `17` real/cardinality/classical definitions in `Statement.lean` are `noncomputable def`, whereas `65` exported computable definitions (`47` Tier 1a graph/operational/specification defs under standard three axioms; `18` Tier 1b strictly choice-free discrete defs inside `[propext, Quot.sound]`) are audited `!isNoncomputable && !isUnsafe` in `scripts/check_axioms.lean`.
4. **Lean 4.36 `module` headers & zero linter warnings:** All `18` `.lean` files (`LiftedTreewidth.lean`, 15 modules in `LiftedTreewidth/`, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`) carry Lean 4.36 `module` headers and build with `0` errors and `0` warnings.

---

## 5. Manuscript-to-Lean Deviations

Every formal theorem specified in `LiftedTreewidth/Statement.lean` is proved verbatim in `LiftedTreewidth/Master.lean` (imported by `Solution.lean`) inside Lean 4.36.0 with **zero** unproven hypotheses, **zero** `sorry`s, and **zero** custom axioms (on the `palomar` branch, `Challenge.lean` intentionally places `by sorry` placeholders strictly on the 6 comparison-target theorems listed in `comparator.json` so that Comparator and the Lean kernel verify `Solution.lean` against those statements). While the core lifting objects match `arXiv:2612.18189v1` directly, static-sort `GCL`, inductive `EEGLDecomposition`, and standalone location-based `CarryTrace` are project-defined refinements/extensions of that framework; the following five transparent scope/representation conventions bridge prose and Lean syntax:

1. **Functional bag-tied SOS (`m1`, `IsBagSOS` at `Statement.lean:776–778`):** `IsBagSOS C p` formalizes sums of squares of real functions `q : (W → ℝ) → ℝ` satisfying `DependsOnlyOn C q` rather than `MvPolynomial W ℝ` algebraic objects. This establishes exact soundness of the sparse lifted SOS certificate `Eq. (16)` on any valid tree decomposition (`MainTheorem4Spec` cl. 2), while asymptotic Putinar/Lasserre convergence (`Theorem 20` of `arXiv:2612.18189v1`) is not formalized. Concrete witness `NV5` (`MainTheorem4Spec` cl. 8) instantiates genuine degree-$`\le 2`$ polynomials on bags of size $`\le 7`$. The separate numerical clause `MainTheorem4Spec` cl. 3 (`C(k+3+r+d, d) < C(2k+3+r+d, d)`) is a binomial inequality comparing full degree-$`d`$ monomial-basis dimensions for the two bag sizes on $`G_{k,r}`$, not a minimum over arbitrary SDP formulations.
2. **Fresh parent allocation in `EGLExecution` (`m2`, `Statement.lean:487–503`):** On an active variable elimination step where an accumulated partial sum already exists for constraint $`h`$, `EGLExecution` allocates a fresh parent node rather than performing optional in-place absorption into the existing node. All **upper bounds** proved via `EGLExecution` (`MainTheorem2Spec` cl. 1–3) hold a fortiori if optional in-place absorption is also permitted; conversely, the universal **lower bounds** over `Alg1Execution` (`MainTheorem2Spec` cl. 6 along the exhibited width-4 ordering, `MainTheorem3Spec` cl. 2, and `MainTheorem4Spec` cl. 7) quantify specifically over this fresh-parent execution model rather than a larger class allowing in-place absorption.
3. **Omission of `t.coeff ≠ 0` in `PolyTerm.Valid` (`m3`, `Statement.lean:127–128`):** `PolyTerm.Valid` enforces exact exponent-support consistency while omitting `t.coeff ≠ 0` (`Assumption 1`). Every constructed extremal instance (`gkrInstance`, `hkInstance`, `starInstance`, `critHubStepInstance`) uses nonzero coefficient `linearTerm v 1`, and omitting `t.coeff ≠ 0` strictly strengthens all universal upper bounds (`MainTheorem1Spec` cl. 1, `MainTheorem2Spec` cl. 1–3, `MainTheorem4Spec` cl. 1–2).
4. **Location-based `CarryTrace` machine, empty-support hub creation (`IsAnchoredLoc`), and leaf-target predicate (`IsOneChildLeafCarry`) (`m4`, `Statement.lean:646–652, 654–733`):** `CarryStep` tracks auxiliary locations and checks `src ≠ target` without a piece-boundary adjacency test (so moves along core edges are also permitted by the transition rule), and `ValidCarryTrace` defines its own online creation/emission rules rather than extending `EGLExecution`. Thus `MainTheorem3Spec` cl. 4 (`3c(i)`) certifies width-optimality ($`k + 2 = w^\star`$) on stars inside this standalone location-based carry machine rather than establishing source `Open Problem 2`'s piece-relative non-adjacency condition inside elimination-guided lifting. `IsAnchoredLoc` allows hub creation at `Sum.inr h` whenever **every term assigned to `t` has empty variable support (`supp = ∅`, including nodes carrying nonzero constant terms)**, enabling hub-anchored creation of constant-only constraint leaves in `MainTheorem3Spec` cl. 5 (`3c(ii)`). Likewise, the compared predicate `IsOneChildLeafCarry` enforces at most one child per `createNode` (`cs.length ≤ 1`) and star-leaf carry destinations (`target = Sum.inl (starLeaf i)`), without placing a single-action cap or forbidding center-to-leaf carries; the stronger **distinct non-adjacent leaf-to-leaf hops (`ℓ_i → ℓ_{i+1}`)** are a feature of our concrete width-optimal star construction in `Carry.lean` (`mainTheorem3c_star`), **outside the compared conclusion**.
5. **Shifted `k' = k - 2` parameterization & five preserved open boundaries (`m5`):** As noted in §4.5, clauses `1d`, `2b`, and `3b(ii)` quantify over `k' = k - 2 : ℕ` (`k = k' + 2 ≥ 2`) to eliminate `ℕ` subtraction. In `MainTheorem3Spec` cl. 5 (`3c(ii)`), general `CarryTrace` realizability takes a valid coupling instance `I`, valid partial-sum lifting `L`, and causally compatible ordering `π'` (`IsCausalCarryOrder I L π'`) rather than synthesizing optimal `(L, π')` online without lookahead from `(I, π)` alone on arbitrary non-star multi-constraint instances (preserved explicitly as Open Boundary #5 alongside Open Boundaries #1–#4).

---

## 6. Complete 15-Module & Barrel SHA-256 Manifest

| # | File | Lines | Bytes | Src Thms | SHA-256 (first 16 hex; full for `Statement.lean` above) |
| :-: | :--- | --: | --: | --: | :--- |
| — | `LiftedTreewidth.lean` *(thin barrel)* | 29 | 1,190 | 0 | `740664d5ca2d9088` |
| 0 | `LiftedTreewidth/Statement.lean` | 987 *(palomar: 991)* | 57,175 *(58,080)* | 0 | `01c18391074fca59adf97f60ec8804c114499c4c79424496ab1dbbdda1620d74` *(palomar docstrings: `9c490613fbd78e3f2df055b6aa559cd36b9fe6661fea163e0e35ff5d3009d1ac`)* |
| 1 | `LiftedTreewidth/Core.lean` | 1,752 | 93,957 | 46 | `b29920798f0e7989` |
| 2 | `LiftedTreewidth/Attainment.lean` | 2,336 | 143,955 | 27 | `bc882dd14f097594` |
| 3 | `LiftedTreewidth/EGLCore.lean` | 1,923 | 96,754 | 31 | `ab28f8f81161eb80` |
| 4 | `LiftedTreewidth/EGLProof.lean` | 2,191 | 119,139 | 20 | `0971c3362d80b74f` |
| 5 | `LiftedTreewidth/EGLBounds.lean` | 2,183 | 122,921 | 36 | `449bf2ae7dccbe0a` |
| 6 | `LiftedTreewidth/EGLWidth.lean` | 2,236 | 134,050 | 31 | `d5f0b39c01132738` |
| 7 | `LiftedTreewidth/EGLMain2a.lean` | 2,479 | 159,798 | 12 | `8252ad0b4d0a1fc0` |
| 8 | `LiftedTreewidth/GCL.lean` | 1,402 | 83,504 | 25 | `6a3450ea779b1921` |
| 9 | `LiftedTreewidth/Main2cd.lean` | 2,105 | 117,367 | 34 | `a60542d34ad2413d` |
| 10 | `LiftedTreewidth/Star.lean` | 1,791 | 92,564 | 32 | `552e60f47e99b26b` |
| 11 | `LiftedTreewidth/StarCarry.lean` | 1,345 | 80,299 | 15 | `c67009f669a7549a` |
| 12 | `LiftedTreewidth/Carry.lean` | 2,080 | 121,899 | 30 | `61d8743899087a6a` |
| 13 | `LiftedTreewidth/AlgebraWitnesses.lean` | 593 | 29,073 | 20 | `ed49bc41113736f2` |
| 14 | `LiftedTreewidth/Master.lean` | 112 *(palomar: 130)* | 6,012 *(8,067)* | 6 | `95c31ab6522d70be` *(palomar docstrings: `e349f50652820cc3`)* |
| **Total** | **15 declaration modules + thin barrel** | **25,544** | **1,459,657** | **365** | *(491 non-internal kernel theorems / 915 non-internal / 3,233 total decls)* |
