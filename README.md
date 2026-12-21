# Exact Attainment Phase Transition, Star Suboptimality, and Non-Adjacent Carry Resolution for Partial-Sum Lifted Treewidth

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Human Audit: Statement.lean (987 lines)](https://img.shields.io/badge/Human%20Audit-Statement.lean%20(987%20lines)-blueviolet)](LiftedTreewidth/Statement.lean)
[![Verify CI](https://github.com/kpcpark/lifted-treewidth/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/lifted-treewidth/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25242124.svg)](https://doi.org/10.5281/zenodo.25242124)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`25,515` lines across `15` strictly acyclic Lean 4.36 `module`-header declaration modules plus `29`-line zero-declaration thin root barrel `LiftedTreewidth.lean` = `25,544` total lines in independent namespace `LiftedTreewidth`; `365` source theorems / `491` non-internal kernel theorems / `3,233` total kernel declarations; `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides; fail-closed `scripts/check_axioms.lean` with Tier 0 `.olean` isolation on `LiftedTreewidth.Statement`, Tier 1a/1b computability audit on `65` definitions [`18` strictly choice-free inside `[propext, Quot.sound]`, `47` under standard three axioms], Tier 2 audit on `77` principal theorems across all `14` proof modules strictly inside `[propext, Classical.choice, Quot.sound]`, Tier 3 extended source guard across all `17` non-exempt `.lean` files, machine-checked `scripts/specification_checks.lean`, and required sequential `lake env leanchecker -v` `.olean` replay) paired with a **proof-free human-auditable specification [`LiftedTreewidth/Statement.lean`](LiftedTreewidth/Statement.lean) (`987` lines, `57,175` bytes, `8` Mathlib-only public imports; mapped 1:1 to `arXiv:2612.18189v1` in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md))**, a **100% pure Python 3.10+ standard-library Zero-Float** exact verification suite (`verify/verify_lifted_treewidth.py` & `verify/test_verify.py`, `max_abs_error = 0`), a self-contained full-proof manuscript (`paper/Main.tex`), and structured project metadata (`formalization.yaml` v0.4).

> **Exact Attainment Phase Transition, Star Suboptimality, and Non-Adjacent Carry Resolution for Partial-Sum Lifted Treewidth in Sparse Polynomial Optimization**
> Yoon-Jong Lee (2026) — Resolving `Open Problem 1` (pp. 16, 25), globally sharpening `Theorem 16`, and addressing `Open Problem 2` (pp. 17, 25) via star width-optimality in a standalone location-based `CarryTrace` model (without formalizing the source problem's piece-relative non-adjacency move inside elimination-guided lifting) from Llorenç Balada Gaggioli (*Restoring sparsity in polynomial optimization*, [`arXiv:2612.18189v1`](https://arxiv.org/abs/2612.18189), `[math.OC]`, Dec 2026).

- **Zenodo Archive (Concept DOI, all versions):** [`10.5281/zenodo.25242124`](https://doi.org/10.5281/zenodo.25242124)
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25242125`](https://doi.org/10.5281/zenodo.25242125)
- **Repository:** [`kpcpark/lifted-treewidth`](https://github.com/kpcpark/lifted-treewidth)
- **Manuscript:** [`paper/Main.tex`](paper/Main.tex) *(on the `palomar` branch, `paper/Main.tex` carries Round 2–4 prose clarifications aligned with the Lean specifications while [`paper/Main.pdf`](paper/Main.pdf) is preserved verbatim as the archival `v1.0.0` PDF from `doi:10.5281/zenodo.25242125`)*
- **Proof-free specification & audit map:** [`LiftedTreewidth/Statement.lean`](LiftedTreewidth/Statement.lean) · [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)
- **Formalization metadata:** [`formalization.yaml`](formalization.yaml)

---

## What a Human Must Check

Machine checking guarantees that every derivation obeys Lean 4's kernel rules, but human inspection is essential to confirm that the formal definitions faithfully match the core definitions in `arXiv:2612.18189v1` (tree decompositions, graph minors, elimination orderings, coupling instances, partial-sum summation trees, `Algorithm 1`, and `Eq. (16)` sparse lifted SOS certificates) and accurately reflect how this project's three introduced/extended models—static-sort `GCL`, inductive `EEGLDecomposition`, and the standalone location-based `CarryTrace` machine—refine or extend that framework. Inspect the single proof-free file **[`LiftedTreewidth/Statement.lean`](LiftedTreewidth/Statement.lean)** (archival `v1.0.0` `main`: `987` lines, `57,175` bytes, SHA-256 `01c18391074fca59adf97f60ec8804c114499c4c79424496ab1dbbdda1620d74`; `palomar` docstring-synced: `991` lines, `58,080` bytes, SHA-256 `9c490613fbd78e3f2df055b6aa559cd36b9fe6661fea163e0e35ff5d3009d1ac`, zero declaration/type changes) together with **[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)** (notation table, three-column boundary sheet, specification sanity checks, condition mutation audit table, and Manuscript-to-Lean deviations):

1. **Zero proof code & Mathlib-only isolation (Tier 0 `.olean` check):** `LiftedTreewidth/Statement.lean` carries a Lean 4.36 `module` header, declares `8` explicit `public import Mathlib.*` lines (`L3–L10`; `10` direct header imports including Lean 4's `2` implicit `Init` entries), `0` local imports (`0` other `LiftedTreewidth.*` modules), `0` user `theorem`/`lemma`/`example`/`by` proofs (`15` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`), and `229` non-internal / `334` total kernel declarations.
2. **Faithful definitions without shortcuts:** `HasTreewidthLe` and `TreewidthEq` avoid truncated `ℕ` subtraction; `CouplingInstance.Valid` enforces `Def. 6` intra-term cliques; `SummationTree.Valid` enforces `Def. 8` ($`q \ge 2`$ nodes, rooted tree, nonempty leaves); `CarryState` / `CarryStep` / `ValidCarryTrace` strictly enforce online single-variable opening (`openVar`), term anchoring (`IsAnchoredLoc`: variable in an assigned term, or hub `Sum.inr h` whenever every assigned term has empty variable support `supp = ∅`, including constant terms), and non-self-carry (`src ≠ target`); and `SparseLiftedSOSCert.Valid` ties every SOS multiplier and node-equation multiplier explicitly to bags of a valid tree decomposition of $`G_{\mathrm{lift}}(L)`$.
3. **Fail-closed kernel, computability, metadata & extended Tier 3 source audit (`scripts/check_axioms.lean` & `.github/workflows/verify.yml`):**
   - **Compile-time specification locks:** definitional equality between `liftedTreewidthMaster` (`LiftedTreewidth/Master.lean`) + all `4` headline specification theorems and the `: Prop` specs in `LiftedTreewidth/Statement.lean`.
   - **Tier 0:** standalone `.olean` isolation of `LiftedTreewidth.Statement` (`trustLevel := 0, loadExts := false`).
   - **Tier 1a (`47` defs) & Tier 1b (`18` defs):** `65` exported computable definitions checked `!isNoncomputable && !isUnsafe`; `18` discrete definitions (`elimStep`, `gkrA`–`gkrU`, `gkrCoreRel`, `gkrCoreGraph`, `hkA`–`hkU`, `hkCoreRel`, `starCenter`, `starLeaf`, `starCoreRel`, `localBarrierRel`, `localBarrierGraph`) are strictly free of `Classical.choice` (`[propext, Quot.sound]`), while `47` graph/operational/specification definitions use standard `[propext, Classical.choice, Quot.sound]`.
   - **Tier 2 (`77` theorems):** principal theorems spanning all `14` proof modules strictly inside `[propext, Classical.choice, Quot.sound]` with `!isUnsafe`.
   - **Tier 3 & Lean 4.36 `module` guard:** verifies Lean 4.36 `module` headers, line/byte caps (`Statement.lean` `≤ 1,000L / 100 KiB`), zero `unsafe`/`implemented_by`/`extern`/`csimp` and zero extended forbidden tokens (`partial`/`initialize`/`run_cmd`/`IO.`/`Lean.Elab`/`opaque`/`macro`/`syntax`) across all `17` non-exempt `.lean` files, pure-stdlib `formalization.yaml` v0.4 cross-check, machine-checked `scripts/specification_checks.lean` (zero `IO.`), and required sequential `lake env leanchecker -v` `.olean` replay across all `15` declaration modules.

---

## 1. Summary of Main Results

| Result | Scope & Exact Statement | Lean Spec Theorem |
| :--- | :--- | :--- |
| **Main Theorem 1 (Simultaneous Triangle Minor, Universal $`G_{k,r}`$ Attainment & `Open Problem 1`)** | **(1a)** For any valid coupling instance $`I`$ and distinct triple $`(a_h, b_h, c_h)`$ per constraint, every valid lifting satisfies $`G_\Delta(I) \preceq_m G_{\mathrm{lift}}(L)`$ (adapting/generalizing `Lem. 17`); **(1b)** Universal attainment family $`G_{k,r}`$ ($`\forall k \ge 1, r \ge 0`$, $`3k+3+r`$ variables) satisfies $`\mathrm{tw}(G_{\mathrm{hub}}) = k + 2 + r`$ and $`w^\star(G_{k,r}) = 2k + 2 + r = \mathrm{tw}(G_{\mathrm{hub}}) + \lvert S \rvert`$, resolving `Open Problem 1`; **(1c)** Deleting the 3 edges inside $`Q`$ ($`Q = \overline{K}_3`$, $`r = 0`$) preserves exact $`\mathrm{tw}(G_{\mathrm{hub}}) = k + 2`$ while yielding an upper bound $`\mathrm{tw}(G_\Delta) \le 2k + 1`$ via an explicit $`(k+2)`$-bag path TD (e.g., $`\mathrm{tw}(G_\Delta) = 2`$ for $`k = 1`$), weakening the $`G_\Delta`$ minor-based lower bound below $`2k + 2`$ (determining $`w^\star`$ for the modified instance itself would require a separate result); **(1d)** Sharp lower-regime families $`H_k`$ ($`k, 2k - 1`$) and $`H_k^{+1}`$ ($`k + 1, 2k`$) for all $`k \ge 2`$ | `mainTheorem1Spec` (`Master.lean` / `Core.lean` / `Attainment.lean`) |
| **Main Theorem 2 (Global $`\min(w + \lvert S \rvert, 2w)`$ Bound, `GCL`, Attainment Phase Transition & `w=4, k=5` Barrier)** | **(2a)** Globally sharpens `Theorem 16` from $`w + \lvert S \rvert`$ to $`\min(w + \lvert S \rvert, 2w)`$ for every valid instance and every $`w \ge 0`$ (both `Alg1Execution` and treewidth forms); **(2b)** Static-sort grouped subset-absorption close-last `GCL` guarantees $`w = 0 \Rightarrow 0`$, $`w = 1 \Rightarrow \le 2`$, $`w = 2 \Rightarrow \le 3`$, $`w = 3 \Rightarrow \le 5`$, and for $`\lvert S \rvert = k \ge 2`$: $`w = k \Rightarrow \le 2k - 1`$, $`w = k + 1 \Rightarrow \le 2k`$; **(2c)** Complete attainment dichotomy: for $`k \ge 2`$, $`w + k`$ is attained iff $`w \ge k + 2`$ (and for $`k = 1`$, iff $`w \ge 1`$); **(2d)** At the first open threshold $`w = 4, k = 5`$, the 14-vertex `localBarrierGraph` has exact treewidth `8`, and on `critHubStepInstance` there exists an exhibited width-`4` hub elimination ordering $`\pi`$ along which every modeled fresh-parent `Alg1Execution` has width $`\ge 8`$ and a `GCLExecution` attains `8` | `mainTheorem2Spec` (`Master.lean` / `EGLCore.lean`–`EGLMain2a.lean` / `GCL.lean` / `Main2cd.lean`) |
| **Main Theorem 3 (Star Execution-Width Bounds, Conditional `EEGL` Lower Bound & Location-Based `CarryTrace` Width-Optimality)** | **(3a)** Star $`K_{1,m}`$ ($`k \ge 1`$, $`m \ge \max(3, k + 1)`$) has $`\mathrm{tw}(G_{\mathrm{hub}}) = k + 1`$ and exact optimal lifted width $`w^\star = k + 2`$ (direct $`K_{k+3}`$ minor); **(3b)** For $`k \ge 2, m \ge k + 1`$, every modeled fresh-parent `Alg1Execution` on $`K_{1,m}`$ has execution width $`\ge \min(m + 1, 2k)`$ and a `GCLExecution` attains exact width $`\min(m + 1, 2k)`$ (yielding a strict gap $`> k + 2`$ for $`k \ge 3, m \ge k + 2`$, reaching $`k - 2`$ for $`m \ge 2k - 1`$, while the gap is $`0`$ e.g. at $`k = 2, m = 3`$), and for $`k \ge 2, m \ge \max(k + 2, 2k - 1)`$ (Lean shifted $`k' = k - 2`$), we obtain a **conditional** minor and treewidth lower bound: every valid full-cover inductive `EEGLDecomposition` with boundary $`\le 2k - 1`$, valid lifting $`L`$, and adhering open-constraint representatives (`AdheresToEEGL`) forces an $`H_k^{+1}`$ minor in `eeglFilledGraph` and hence $`\mathrm{tw}(\mathrm{eeglFilledGraph}) \ge 2k`$ (no matching upper bound claimed); **(3c)** Addressing `Open Problem 2` in the standalone strictly online location-based carry machine (`CarryState` / `ValidCarryTrace`, independent of `EGLExecution` with `src ≠ target`), stars ($`k \ge 1, m \ge \max(3, k + 1)`$) achieve width-optimality $`k + 2 = w^\star`$ satisfying the 1-child leaf-target predicate `IsOneChildLeafCarry` (distinct non-adjacent leaf-to-leaf hops $`\ell_i \to \ell_{i+1}`$ are a feature of the concrete star construction in `Carry.lean` outside the compared conclusion, and the source problem's piece-relative non-adjacency condition inside elimination-guided lifting is not formalized), and any valid $`(I, L)`$ with causally compatible $`\pi'`$ (`IsCausalCarryOrder`) is constructively realized | `mainTheorem3Spec` (`Master.lean` / `Star.lean` / `StarCarry.lean` / `Carry.lean`) |
| **Main Theorem 4 (`Prop. 9`, Bag-Tied `Eq. (16)` SOS, Monomial-Basis Dimension Comparison & `NV1`–`NV5`)** | **(4a)** Direct formalization of `Proposition 9` exact auxiliary bijection and telescoping identity for every `(I, L, x)`; **(4b)** Functional bag-tied `Eq. (16)` sparse lifted SOS soundness on any valid tree decomposition, plus the strict binomial inequality $`\binom{k+3+r+d}{d} < \binom{2k+3+r+d}{d}`$ ($`\forall k \ge 1, r \ge 0, d \ge 1`$) comparing full degree-$`d`$ monomial-basis dimensions for the hub-width-$`(k+2+r)`$ vs. lifted-width-$`(2k+2+r)`$ bag sizes on $`G_{k,r}`$; **(4c)** Concrete non-vacuity witnesses `NV1`–`NV5` (`G_{2,0}`, `G_{3,0}`, `H_2/H_3/H_2^{+1}`, `K_{1,11}/K_{1,7}` under fresh-parent `Alg1Execution`, and `NV5` bag-tied SOS on $`G_{2,0}`$ with $`21 < 36`$) | `mainTheorem4Spec` (`Master.lean` / `AlgebraWitnesses.lean`) |

---

## 2. Lean-vs-Prose & Transparency Boundaries

Full details are tabulated in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §5 (`Manuscript-to-Lean Deviations`):

- **Prior-art attribution split:** Robertson–Seymour (`1986`), Rose (`1970`), Bodlaender (`1998`) / Bodlaender–Möhring (`1993`), Lasserre (`2001`, `2006`), Waki–Kim–Kojima–Muramatsu (`2006`), and Balada Gaggioli's (`arXiv:2612.18189v1`) core framework (`Def. 6`, `Def. 8`, `Prop. 9`, `Lem. 12`, `Thm. 13`, `Alg. 1`, `Thm. 16`, `Lem. 17`, `Eq. (16)`) are explicitly separated and credited.
- **Transparent scope notes (`m1`–`m5` & `k' = k - 2`):** (m1) `IsBagSOS` proves functional bag-coordinate SOS soundness for `Eq. (16)` (not `MvPolynomial` Putinar convergence `Theorem 20`; `NV5` instantiates genuine degree at most $`2`$ polynomials); (m2) `EGLExecution` allocates fresh parent nodes on active variable steps (no optional in-place absorption — upper bounds hold a fortiori under in-place absorption, while universal `Alg1Execution` lower bounds in `2d`/`3b(i)`/`NV4` quantify over this fresh-parent model); (m3) `PolyTerm.Valid` omits `t.coeff ≠ 0` (all extremal instances use `coeff = 1`, strengthening universal upper bounds); (m4) `IsAnchoredLoc` permits hub creation (`Sum.inr h`) whenever every assigned term has empty variable support (`supp = ∅`, including constant terms), `CarryStep` enforces `src ≠ target` without a piece-boundary adjacency test and `ValidCarryTrace` uses its own creation/emission rules rather than extending `EGLExecution` (so `3c(i)` proves star width-optimality in this standalone location-based model rather than establishing source `Open Problem 2`'s piece-relative non-adjacency move inside `EGLExecution`), and `IsOneChildLeafCarry` enforces $`\le 1`$ child and star-leaf carry destinations (permitting center-to-leaf carries; distinct non-adjacent leaf-to-leaf hops belong to the concrete star construction in `Carry.lean` outside the compared conclusion); and (m5) clauses `1d`, `2b`, `3b(ii)` quantify over shifted `k' = k - 2 : ℕ` (`k = k' + 2 ≥ 2`) to eliminate `ℕ` subtraction.
- **Zero compiler warnings:** All `18` `.lean` files carry Lean 4.36 `module` headers and build with `0` errors and `0` warnings.

---

## 3. Standalone Python Verification Suite & Exploratory Solver Disclosure

The standalone verifier in [`verify/verify_lifted_treewidth.py`](verify/verify_lifted_treewidth.py) (`verify/test_verify.py`, `7` pytest tests, `< 2s`) uses **100% Python 3.10+ standard library only** under **strict Zero-Float exact arithmetic** (`fractions.Fraction` and arbitrary-precision integers, `0` float literals, `0` true-division `/` operators, `max_abs_error = "0"`; `pytest` is used solely as the optional test runner; see [`verify/requirements.txt`](verify/requirements.txt)).

- **Exploratory solver disclosure:** During preliminary conjecture exploration (not shipped as proof evidence), exact finite-graph DP and GCL stress scripts were used to discover extremal families ($`G_{k,r}`$, $`H_k`$, `localBarrierGraph`) prior to Lean formalization. Every check in `verify/verify_lifted_treewidth.py` is 100% pure-stdlib Zero-Float exact arithmetic, and every formal theorem specified in `LiftedTreewidth/Statement.lean` is proved unconditionally in `LiftedTreewidth/Master.lean` inside the Lean 4.36.0 kernel.

---

## 4. Open Boundaries Preserved

The following five questions remain **open** and are not claimed:

1. **Global maximum in the regime $`w \ge 4,\; \lvert S \rvert > w`$:** Main Theorem 2 proves $`2w - 1 \le \max w^\star(S) \le 2w < w + \lvert S \rvert`$ whenever $`\lvert S \rvert > w \ge 2`$, sharp at $`w \in \{2, 3\}`$ with local barrier $`8 = 2w`$ at $`w = 4, k = 5`$. Whether a global graph with $`w \ge 4,\; \lvert S \rvert > w`$ attains $`w^\star(S) = 2w`$ (or whether non-EGL global lifting achieves $`2w - 1`$) remains open.
2. **Minimum variable count for $`(w = k + 2, w^\star = 2k + 2)`$ attainment:** $`G_{k,0}`$ uses $`3k + 3`$ variables (`9` for $`k = 2`$); minimizing variable count over all attainment instances remains open.
3. **Quantitative asymptotic convergence rates of lifted sparse moment-SOS hierarchies (`arXiv:2612.18189v1` §9, p. 25):** Quantitative convergence-rate comparison lies outside our exact graph-theoretic and algebraic-exactness scope.
4. **Non-additive / low-rank coupling constraints (`arXiv:2612.18189v1` §9, p. 25):** Coupling constraints requiring auxiliary variables beyond additive partial sums remain open.
5. **Strictly online carry synthesis on arbitrary non-star multi-constraint instances without lookahead:** Beyond stars (`3c(i)`, width-optimal in the location-based carry machine via our concrete trace with non-adjacent leaf-to-leaf hops, satisfying `IsOneChildLeafCarry`) and exact causal-order realizability (`3c(ii)`, taking valid $`(I, L)`$ and a causally compatible $`\pi'`$), synthesizing an optimal $`(L, \pi')`$ purely online from $`(I, \pi)`$ alone without lookahead on arbitrary non-star multi-constraint instances remains open.

---

## 5. Repository Layout

```text
lifted-treewidth/
├── LiftedTreewidth.lean                # Thin 0-declaration root barrel (29L, module header)
├── LiftedTreewidth/
│   ├── Statement.lean                  # Proof-free Mathlib-only spec (987L, 0 user thms)
│   ├── Core.lean                       # Module 1: TD API, Thm 3, Lem 5 <->, Thm 13, Main Thm 1a (1,752L)
│   ├── Attainment.lean                 # Module 2: G_{k,r}, Q=Kbar_3 path TD, H_k/H_k^{+1}, Main Thm 1 (2,336L)
│   ├── EGLCore.lean                    # Module 3: RawPiece, MergeTree, HubCompInv, merge summaries (1,923L)
│   ├── EGLProof.lean                   # Module 4: Macro-step invariant preservation & postconditions (2,191L)
│   ├── EGLBounds.lean                  # Module 5: Full EGL simulator -> Alg1Execution & GCLExecution (2,183L)
│   ├── EGLWidth.lean                   # Module 6: Separator elimination-degree & merge-clique bounds (2,236L)
│   ├── EGLMain2a.lean                  # Module 7: Global min(w + |S|, 2w) sharpening (Main Thm 2a) (2,479L)
│   ├── GCL.lean                        # Module 8: Static-sort grouped subset-absorption GCL (2b) (1,402L)
│   ├── Main2cd.lean                    # Module 9: Phase-transition dichotomy (2c) & w=4,k=5 barrier (2d) (2,105L)
│   ├── Star.lean                       # Module 10: Exact star K_{1,m} optimal width k+2 (Main Thm 3a) (1,791L)
│   ├── StarCarry.lean                  # Module 11: Universal Alg.1/GCL min(m+1,2k) lower bound (3b(i)) (1,345L)
│   ├── Carry.lean                      # Module 12: Inductive EEGL barrier (3b(ii)) & CarryTrace (3c) (2,080L)
│   ├── AlgebraWitnesses.lean           # Module 13: Prop. 9, Eq. (16) SOS, SDP separation, NV1-NV5 (593L)
│   └── Master.lean                     # Module 14: All 4 headline specs & liftedTreewidthMaster (112L)
├── scripts/
│   ├── check_axioms.lean               # Fail-closed Tier 0 / 1a / 1b / 2 / 3 extended audit (module header)
│   └── specification_checks.lean       # Machine-checked SpecSanity checks, zero IO. (module header)
├── verify/
│   ├── verify_lifted_treewidth.py      # Pure-stdlib Zero-Float exact verifier (max_abs_error = 0)
│   ├── test_verify.py                  # 7 pytest verification checks (< 2s)
│   └── requirements.txt                # Zero external runtime dependencies
├── paper/
│   ├── Main.tex                        # Self-contained full-proof manuscript (palomar branch carries Round 2-4 prose clarifications)
│   └── Main.pdf                        # Archival v1.0.0 compiled PDF (preserved unchanged from Zenodo v1.0.0)
├── .github/workflows/verify.yml        # Serial build, module/Tier-3/YAML guards, check_axioms, leanchecker, pytest
├── formalization.yaml                  # Mathlib-initiative v0.4 formalization metadata
├── REVIEW_GUIDE.md                     # Notation, 3-col boundary sheet, SpecSanity, SHA-256 & Deviations
├── CITATION.cff                        # Machine-readable citation metadata
├── lakefile.toml / lake-manifest.json / lean-toolchain
└── LICENSE                             # MIT License
```

---

## AI-Assistance and Methodology Disclosure

In the spirit of full scientific transparency, proof exploration, exact Python verification coding, Lean 4 formalization, and manuscript drafting were predominantly AI-assisted using Google Antigravity under the author's direction. The human author directed problem selection, soundness constraints, line-by-line auditing of `LiftedTreewidth/Statement.lean` against the rendered PDF of `arXiv:2612.18189v1`, prior-art attribution separating classical graph-width and sparse-POP literature from our new results, and explicit preservation of Lean-vs-prose conventions (`m1`–`m5`) and all five open boundaries. All formal proofs in `LiftedTreewidth/Master.lean` (imported by `Solution.lean`) and all 15 library modules are independently machine-checked by the Lean 4.36.0 kernel against pinned Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with zero `sorry`, zero custom axioms, zero compiler overrides, and zero meta/IO escape hatches; on the `palomar` branch, `Challenge.lean` intentionally places `by sorry` placeholders strictly on the 6 comparison-target theorems declared in `comparator.json` so that Comparator and the Lean kernel verify `Solution.lean` against those exact statements.

---

## Contact

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
