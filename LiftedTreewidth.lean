module

public import LiftedTreewidth.Statement
public import LiftedTreewidth.Core
public import LiftedTreewidth.Attainment
public import LiftedTreewidth.EGLCore
public import LiftedTreewidth.EGLProof
public import LiftedTreewidth.EGLBounds
public import LiftedTreewidth.EGLWidth
public import LiftedTreewidth.EGLMain2a
public import LiftedTreewidth.GCL
public import LiftedTreewidth.Main2cd
public import LiftedTreewidth.Star
public import LiftedTreewidth.StarCarry
public import LiftedTreewidth.Carry
public import LiftedTreewidth.AlgebraWitnesses
public import LiftedTreewidth.Master

/-!
# LiftedTreewidth

Thin zero-declaration root barrel importing all 15 acyclic Lean 4.36.0 modules for
*Exact Attainment Phase Transition, Star Suboptimality, and Non-Adjacent Carry Resolution
for Partial-Sum Lifted Treewidth in Sparse Polynomial Optimization* (resolving `Open Problem 1`
and `Open Problem 2` and sharpening `Theorem 16` of Llorenç Balada Gaggioli, `arXiv:2612.18189v1`).
All proof-free definitions and top-level `: Prop` specifications live in
`LiftedTreewidth/Statement.lean`, and all top-level proofs are assembled in
`LiftedTreewidth/Master.lean` (`liftedTreewidthMaster`).
-/
