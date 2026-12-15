module

public import LiftedTreewidth.Statement
/-!
# Module 1: Core Treewidth, Minor Monotonicity, Elimination Equivalence & Triangle Minor
(`LiftedTreewidth/Core.lean`)

Establishes the foundational graph-theoretic infrastructure for partial-sum lifted treewidth:
1. Tree decomposition API, graph-isomorphism invariance, path-TD builder, Helly clique-in-bag
   lemma, tree median existence, and universal 3-clique median-bag lower-bound lemmas.
2. `Theorem 3` (minor monotonicity `IsMinor H G → HasTreewidthLe G w → HasTreewidthLe H w`).
3. `Lemma 5` (eliminated-path characterization and bidirectional equivalence
   `HasTreewidthLe G w ↔ ∃ π, elimWidth G π ≤ w`, plus minimum-degree lower bound `δ(G) ≤ tw(G)`).
4. Summation-tree line-graph edge duality, `Theorem 13` (hub lower bound), and `Main Theorem 1a`
   (simultaneous multi-constraint triangle minor `G_Δ ⪯_m G_lift(L)`).
-/

namespace LiftedTreewidth

@[expose] public section

open Finset SimpleGraph

/-! ### 1. Tree Decomposition API, Path TDs, Clique-in-Bag & Universal Median-Bag Lemma -/

theorem hasTreewidthLe_mono {V : Type*} {G : SimpleGraph V} {w₁ w₂ : ℕ}
    (hle : w₁ ≤ w₂) (h : HasTreewidthLe G w₁) : HasTreewidthLe G w₂ := by
  rcases h with ⟨m, hm, td, hval, hcard⟩
  exact ⟨m, hm, td, hval, fun t => (hcard t).trans (Nat.add_le_add_right hle 1)⟩

theorem hasTreewidthLe_of_le {V : Type*} {H G : SimpleGraph V} {w : ℕ}
    (hle : H ≤ G) (h : HasTreewidthLe G w) : HasTreewidthLe H w := by
  rcases h with ⟨m, hm, td, ⟨htree, hcov, hedge, hconn⟩, hcard⟩
  refine ⟨m, hm, ⟨td.tree, td.bag⟩, ⟨htree, hcov, ?_, hconn⟩, hcard⟩
  intro u v huv
  exact hedge u v (hle huv)

theorem hasTreewidthLe_of_iso {U V : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V} {w : ℕ}
    (e : G₁ ≃g G₂) (h : HasTreewidthLe G₁ w) : HasTreewidthLe G₂ w := by
  classical
  rcases h with ⟨m, hm, td, ⟨htree, hcov, hedge, hconn⟩, hcard⟩
  let bag' : Fin m → Finset V := fun t => (td.bag t).map e.toEquiv.toEmbedding
  refine ⟨m, hm, ⟨td.tree, bag'⟩, ⟨htree, ?_, ?_, ?_⟩, ?_⟩
  · intro v
    rcases hcov (e.symm v) with ⟨t, ht⟩
    exact ⟨t, Finset.mem_map.mpr ⟨e.symm v, ht, by simp⟩⟩
  · intro u v huv
    have huv' : G₁.Adj (e.symm u) (e.symm v) := by
      simpa using (e.symm.map_rel_iff).mpr huv
    rcases hedge (e.symm u) (e.symm v) huv' with ⟨t, hu, hv⟩
    exact ⟨t, Finset.mem_map.mpr ⟨e.symm u, hu, by simp⟩,
      Finset.mem_map.mpr ⟨e.symm v, hv, by simp⟩⟩
  · intro v
    have hset : {t : Fin m | v ∈ bag' t} = {t : Fin m | e.symm v ∈ td.bag t} := by
      ext t
      simp only [Set.mem_ofPred_eq, bag', Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa using hu
      · intro hu
        exact ⟨e.symm v, hu, by simp⟩
    rw [hset]
    exact hconn (e.symm v)
  · intro t
    simpa [bag'] using hcard t

theorem hasTreewidthLe_iff_of_iso {U V : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V} {w : ℕ}
    (e : G₁ ≃g G₂) : HasTreewidthLe G₁ w ↔ HasTreewidthLe G₂ w :=
  ⟨hasTreewidthLe_of_iso e, hasTreewidthLe_of_iso e.symm⟩

theorem treewidthEq_iff_of_iso {U V : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V} {w : ℕ}
    (e : G₁ ≃g G₂) : TreewidthEq G₁ w ↔ TreewidthEq G₂ w := by
  unfold TreewidthEq
  simp only [hasTreewidthLe_iff_of_iso e]

theorem hasTreewidthLe_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) (w : ℕ) :
    HasTreewidthLe G w := by
  refine ⟨1, Nat.zero_lt_one, ⟨⊥, fun _ => ∅⟩, ⟨IsTree.of_subsingleton, ?_, ?_, ?_⟩, ?_⟩
  · intro v; exact isEmptyElim v
  · intro u; exact isEmptyElim u
  · intro v; exact isEmptyElim v
  · intro t; simp

/-- Path tree decomposition builder: contiguous bag intervals on `pathGraph m` yield `HasTreewidthLe`. -/
theorem hasTreewidthLe_of_pathTD {V : Type*} {G : SimpleGraph V} {m w : ℕ}
    (hm : 0 < m) (bag : Fin m → Finset V)
    (hcov : ∀ v : V, ∃ t : Fin m, v ∈ bag t)
    (hedge : ∀ u v : V, G.Adj u v → ∃ t : Fin m, u ∈ bag t ∧ v ∈ bag t)
    (hinterval : ∀ (v : V) (i j k : Fin m), i ≤ j → j ≤ k → v ∈ bag i → v ∈ bag k → v ∈ bag j)
    (hcard : ∀ t : Fin m, (bag t).card ≤ w + 1) :
    HasTreewidthLe G w := by
  refine ⟨m, hm, ⟨pathGraph m, bag⟩, ⟨isTree_pathGraph.mpr (Nat.ne_of_gt hm), hcov, hedge, ?_⟩, hcard⟩
  intro v
  rcases hcov v with ⟨t₀, ht₀⟩
  have : Nonempty {t : Fin m | v ∈ bag t} := ⟨⟨t₀, ht₀⟩⟩
  refine Connected.mk ?_
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  suffices hmono : ∀ (x y : Fin m) (hx : v ∈ bag x) (hy : v ∈ bag y), x ≤ y →
      ((pathGraph m).induce {t | v ∈ bag t}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ by
    rcases le_total a b with hab | hba
    · exact hmono a b ha hb hab
    · exact (hmono b a hb ha hba).symm
  intro x y hx hy hxy
  have hwalk : ∀ d : ℕ, ∀ (a b : Fin m) (ha : v ∈ bag a) (hb : v ∈ bag b),
      a.val + d = b.val →
      ((pathGraph m).induce {t | v ∈ bag t}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro d
    induction d with
    | zero =>
      intro a b ha hb hd
      have : a = b := Fin.ext (by omega)
      subst this
      exact Reachable.refl _
    | succ d ih =>
      intro a b ha hb hd
      have ha1_lt : a.val + 1 < m := by omega
      let a' : Fin m := ⟨a.val + 1, ha1_lt⟩
      have ha' : v ∈ bag a' := hinterval v a a' b (Fin.mk_le_mk.mpr (by omega))
        (Fin.mk_le_mk.mpr (by omega)) ha hb
      have hadj : ((pathGraph m).induce {t | v ∈ bag t}).Adj ⟨a, ha⟩ ⟨a', ha'⟩ := by
        simp [pathGraph_adj, a']
      exact hadj.reachable.trans (ih a' b ha' hb (by simp [a']; omega))
  exact hwalk (y.val - x.val) x y hx hy (by omega)

/-- In a tree `T`, every vertex on the unique path between `u` and `v` belongs to any walk `u → v`. -/
theorem mem_support_of_isPath_mem_walk {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree)
    {u v x : ι} {p : T.Walk u v} (hp : p.IsPath) (q : T.Walk u v) (hx : x ∈ p.support) :
    x ∈ q.support := by
  classical
  have huniq : p = q.toPath := by
    have := hT.existsUnique_path u v
    exact this.unique hp q.toPath.isPath
  rw [huniq] at hx
  exact Walk.support_toPath_subset_support q hx

/-- In a valid tree decomposition, any vertex in both `bag t₁` and `bag t₂` lies in every bag
along the unique `td.tree`-path from `t₁` to `t₂`. -/
theorem TreeDecomposition.mem_bag_of_mem_path {V ι : Type*} {G : SimpleGraph V}
    {td : TreeDecomposition G ι} (hval : td.Valid)
    {v : V} {t₁ t₂ t : ι} (h₁ : v ∈ td.bag t₁) (h₂ : v ∈ td.bag t₂)
    {p : td.tree.Walk t₁ t₂} (hp : p.IsPath) (ht : t ∈ p.support) :
    v ∈ td.bag t := by
  rcases (hval.2.2.2 v).preconnected ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ with ⟨q⟩
  let f : (td.tree.induce {t : ι | v ∈ td.bag t}) →g td.tree := ⟨Subtype.val, fun h => h⟩
  let q' : td.tree.Walk t₁ t₂ := q.map f
  have hmem : t ∈ q'.support := mem_support_of_isPath_mem_walk hval.1 hp q' ht
  dsimp only [q'] at hmem
  rw [Walk.support_map] at hmem
  rcases List.mem_map.mp hmem with ⟨⟨t', ht'⟩, _, rfl⟩
  exact ht'

/-- Lifting a walk inside a subset `S` whose vertices all stay in `S` back to `T.induce S`. -/
theorem walk_induce_of_support_subset {ι : Type*} {T : SimpleGraph ι} {S : Set ι}
    {u v : ι} (p : T.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S) :
    (T.induce S).Reachable ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hab q ih =>
    have ha : a ∈ S := hp a (by simp)
    have hb : b ∈ S := hp b (by simp)
    have hq : ∀ x ∈ q.support, x ∈ S := fun x hx => hp x (by simp [hx])
    have hadj : (T.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    exact hadj.reachable.trans (ih hq)

/-- Removing a degree-1 leaf from a finite nontrivial tree yields a tree on `{ℓ}ᶜ`. -/
theorem isTree_induce_compl_singleton_of_degree_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : SimpleGraph ι} [DecidableRel T.Adj] (hT : T.IsTree) {ℓ : ι} (hdeg : T.degree ℓ = 1) :
    (T.induce ({ℓ}ᶜ : Set ι)).IsTree := by
  refine ⟨?_, hT.isAcyclic.induce _⟩
  have hconn := hT.connected
  have : Nontrivial ι := by
    rcases (T.degree_eq_one_iff_existsUnique_adj.mp hdeg) with ⟨p, hp, _⟩
    exact ⟨⟨ℓ, p, hp.ne⟩⟩
  exact hconn.induce_compl_singleton_of_degree_eq_one hdeg

/-- Removing a leaf `ℓ` from a tree preserves connectedness of induced subtrees not strictly at `ℓ`. -/
theorem connected_induce_of_remove_leaf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : SimpleGraph ι} [DecidableRel T.Adj] (_hT : T.IsTree) {ℓ : ι} (hdeg : T.degree ℓ = 1)
    {S : Set ι} (hS : (T.induce S).Connected) (hnon : (S ∩ {ℓ}ᶜ).Nonempty) :
    ((T.induce ({ℓ}ᶜ : Set ι)).induce {x : ({ℓ}ᶜ : Set ι) | x.1 ∈ S}).Connected := by
  rcases hnon with ⟨x₀, hx₀S, hx₀ne⟩
  have : Nonempty {x : ({ℓ}ᶜ : Set ι) | x.1 ∈ S} := ⟨⟨⟨x₀, hx₀ne⟩, hx₀S⟩⟩
  refine Connected.mk ?_
  rintro ⟨⟨a, ha_ne⟩, haS⟩ ⟨⟨b, hb_ne⟩, hbS⟩
  rcases hS.preconnected ⟨a, haS⟩ ⟨b, hbS⟩ with ⟨q⟩
  let fS : (T.induce S) →g T := ⟨Subtype.val, fun h => h⟩
  let q' : T.Walk a b := q.map fS
  let p := q'.toPath
  have hp_sub : ∀ z ∈ p.1.support, z ∈ S := by
    intro z hz
    have hz' := Walk.support_toPath_subset_support _ hz
    dsimp only [q'] at hz'
    rw [Walk.support_map] at hz'
    rcases List.mem_map.mp hz' with ⟨⟨w, hw⟩, _, rfl⟩
    exact hw
  have hℓ_not : ℓ ∉ p.1.support := by
    intro hmem
    have hlt_ne_a : ℓ ≠ a := fun h => ha_ne (by simpa using h.symm)
    have hlt_ne_b : ℓ ≠ b := fun h => hb_ne (by simpa using h.symm)
    rcases p.2.mem_support_iff_exists_append.mp hmem with ⟨p₁, p₂, hp₁, hp₂, happ⟩
    rcases T.degree_eq_one_iff_existsUnique_adj.mp hdeg with ⟨p₀, _, huniq⟩
    have hp₀_mem₁ : p₀ ∈ p₁.support := by
      cases hp₁r : p₁.reverse with
      | nil => exact absurd rfl hlt_ne_a
      | @cons _ u _ hadj rest =>
        have hpeq : u = p₀ := huniq u hadj
        have hu_mem : u ∈ p₁.reverse.support := by rw [hp₁r]; exact List.mem_cons_of_mem _ rest.start_mem_support
        rw [Walk.support_reverse, List.mem_reverse] at hu_mem
        exact hpeq ▸ hu_mem
    have hp₀_mem₂ : p₀ ∈ p₂.support.tail := by
      cases p₂ with
      | nil => exact absurd rfl hlt_ne_b
      | @cons _ w _ hadj rest =>
        have hpeq : w = p₀ := huniq w hadj
        subst hpeq
        exact rest.start_mem_support
    have hnodup := p.2.support_nodup
    rw [happ, Walk.support_append] at hnodup
    exact (List.nodup_append.mp hnodup).2.2 p₀ hp₀_mem₁ p₀ hp₀_mem₂ rfl
  have hsub' : ∀ z ∈ p.1.support, z ∈ S ∩ ({ℓ}ᶜ : Set ι) := fun z hz =>
    ⟨hp_sub z hz, fun h => hℓ_not (h ▸ hz)⟩
  have hreach := walk_induce_of_support_subset p.1 hsub'
  rcases hreach with ⟨w⟩
  let g : (T.induce (S ∩ ({ℓ}ᶜ : Set ι))) →g
      ((T.induce ({ℓ}ᶜ : Set ι)).induce {x : ({ℓ}ᶜ : Set ι) | x.1 ∈ S}) :=
    ⟨fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩, fun h => h⟩
  exact ⟨w.map g⟩

/-- Helly / Clique-in-Bag Theorem: every finite clique `C` of `G` is contained in some bag of any
valid finite tree decomposition `td`. -/
theorem TreeDecomposition.exists_bag_of_clique {V : Type u} {G : SimpleGraph V}
    {m : ℕ} {td : TreeDecomposition G (Fin m)} (hval : td.Valid)
    {C : Finset V} (hC : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) :
    ∃ t : Fin m, C ⊆ td.bag t := by
  classical
  suffices hgen : ∀ (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      {W : Type u} (H : SimpleGraph W) (td : TreeDecomposition H ι) (K : Finset W),
      Fintype.card ι = n → td.Valid → (∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v) →
      ∃ t : ι, K ⊆ td.bag t by
    exact hgen m G td C (Fintype.card_fin m) hval hC
  intro n
  induction n with
  | zero =>
    intro ι _ _ W H td K hcard hval' _
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr hval'.1.connected.nonempty
    omega
  | succ k ih =>
    intro ι _ _ W H td K hcard hval' hK
    by_cases hk : k = 0
    · subst hk
      rcases hval'.1.connected.nonempty with ⟨t₀⟩
      have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨t₀, fun v _ => ?_⟩
      rcases hval'.2.1 v with ⟨t, ht⟩
      rwa [Subsingleton.elim t t₀] at ht
    · have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      let _ := Classical.decRel td.tree.Adj
      obtain ⟨ℓ, hdeg⟩ := hval'.1.exists_vert_degree_one_of_nontrivial
      by_cases hsub : K ⊆ td.bag ℓ
      · exact ⟨ℓ, hsub⟩
      · obtain ⟨x, hxK, hxℓ⟩ := Finset.not_subset.mp hsub
        obtain ⟨p, hp_adj, hp_uniq⟩ := td.tree.degree_eq_one_iff_existsUnique_adj.mp hdeg
        have hy_other : ∀ y ∈ K, ∃ t : ι, t ≠ ℓ ∧ y ∈ td.bag t := by
          intro y hyK
          by_cases hyx : y = x
          · subst hyx
            rcases hval'.2.1 y with ⟨t, ht⟩
            exact ⟨t, fun h => hxℓ (h ▸ ht), ht⟩
          · rcases hval'.2.2.1 x y (hK x hxK y hyK (Ne.symm hyx)) with ⟨t, hxt, hyt⟩
            exact ⟨t, fun h => hxℓ (h ▸ hxt), hyt⟩
        let ι' := ({ℓ}ᶜ : Set ι)
        let H_K : SimpleGraph {v : W // v ∈ K} := H.induce (K : Set W)
        let td' : TreeDecomposition H_K ι' :=
          { tree := td.tree.induce ι'
            bag := fun t => (td.bag t.1).subtype (· ∈ K) }
        have hval'_tree : td'.tree.IsTree :=
          isTree_induce_compl_singleton_of_degree_eq_one hval'.1 hdeg
        have hval'_cov : ∀ v : {v : W // v ∈ K}, ∃ t : ι', v ∈ td'.bag t := by
          intro ⟨v, hvK⟩
          rcases hy_other v hvK with ⟨t, htne, hvt⟩
          exact ⟨⟨t, htne⟩, by simp [td', hvt]⟩
        have hval'_edge : ∀ u v : {v : W // v ∈ K}, H_K.Adj u v →
            ∃ t : ι', u ∈ td'.bag t ∧ v ∈ td'.bag t := by
          intro ⟨u, huK⟩ ⟨v, hvK⟩ huv
          by_cases hboth : u ∈ td.bag ℓ ∧ v ∈ td.bag ℓ
          · have hmem_p : ∀ y ∈ K, y ∈ td.bag ℓ → y ∈ td.bag p := by
              intro y hyK hyℓ
              have hyx : y ≠ x := fun h => hxℓ (h ▸ hyℓ)
              rcases hval'.2.2.1 x y (hK x hxK y hyK hyx.symm) with ⟨t, hxt, hyt⟩
              have htne : t ≠ ℓ := fun h => hxℓ (h ▸ hxt)
              obtain ⟨q, hq⟩ := hval'.1.connected.exists_isPath ℓ t
              have hp_mem : p ∈ q.support := by
                cases q with
                | nil => exact absurd rfl htne
                | cons hadj rest =>
                  have hpeq : _ = p := hp_uniq _ hadj
                  subst hpeq
                  exact List.mem_cons_of_mem _ rest.start_mem_support
              exact TreeDecomposition.mem_bag_of_mem_path hval' hyℓ hyt hq hp_mem
            exact ⟨⟨p, hp_adj.ne.symm⟩,
              by simp [td', hmem_p u huK hboth.1], by simp [td', hmem_p v hvK hboth.2]⟩
          · rcases hval'.2.2.1 u v huv with ⟨t, hut, hvt⟩
            have htne : t ≠ ℓ := fun h => hboth ⟨h ▸ hut, h ▸ hvt⟩
            exact ⟨⟨t, htne⟩, by simp [td', hut], by simp [td', hvt]⟩
        have hval'_conn : ∀ v : {v : W // v ∈ K},
            (td'.tree.induce {t : ι' | v ∈ td'.bag t}).Connected := by
          intro ⟨v, hvK⟩
          rcases hy_other v hvK with ⟨t, htne, hvt⟩
          have hset : {t : ι' | (⟨v, hvK⟩ : {w : W // w ∈ K}) ∈ td'.bag t} =
              {t : ι' | t.1 ∈ {s : ι | v ∈ td.bag s}} := by
            ext t; simp [td']
          rw [hset]
          exact connected_induce_of_remove_leaf hval'.1 hdeg (hval'.2.2.2 v) ⟨t, hvt, htne⟩
        have hcard' : Fintype.card ι' = k := by
          have h1 : Fintype.card {t : ι // t ∈ ({ℓ}ᶜ : Set ι)} =
              Fintype.card ι - Fintype.card {t : ι // t = ℓ} := by
            have := Fintype.card_subtype_compl (fun t : ι => t = ℓ)
            simp [Set.mem_compl_iff, Set.mem_singleton_iff]
          have h2 : Fintype.card {t : ι // t = ℓ} = 1 := Fintype.card_unique
          change Fintype.card {t : ι // t ∈ ({ℓ}ᶜ : Set ι)} = k
          omega
        obtain ⟨⟨t, _⟩, ht⟩ := ih H_K td' Finset.univ hcard'
          ⟨hval'_tree, hval'_cov, hval'_edge, hval'_conn⟩
          (fun ⟨u, hu⟩ _ ⟨v, hv⟩ _ hne => hK u hu v hv (fun h => hne (Subtype.ext h)))
        refine ⟨t, fun y hyK => ?_⟩
        have hmem := ht (Finset.mem_univ ⟨y, hyK⟩)
        simpa [td'] using hmem

/-- Clique treewidth lower bound: if `C` is a clique in `G` and `tw(G) ≤ w`, then `|C| ≤ w + 1`. -/
theorem clique_card_le_of_hasTreewidthLe {V : Type*} {G : SimpleGraph V} {w : ℕ}
    {C : Finset V} (hC : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v)
    (htw : HasTreewidthLe G w) : C.card ≤ w + 1 := by
  rcases htw with ⟨m, _, td, hval, hcard⟩
  rcases td.exists_bag_of_clique hval hC with ⟨t, ht⟩
  exact (Finset.card_le_card ht).trans (hcard t)

/-- Tree median existence: for any three vertices `t₁, t₂, t₃` in a tree `T`, there exists a
median vertex `t*` lying simultaneously on the unique paths `t₁–t₂`, `t₂–t₃`, and `t₁–t₃`. -/
theorem exists_tree_median {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree) (t₁ t₂ t₃ : ι) :
    ∃ t : ι,
      (∀ (p : T.Walk t₁ t₂), p.IsPath → t ∈ p.support) ∧
      (∀ (p : T.Walk t₂ t₃), p.IsPath → t ∈ p.support) ∧
      (∀ (p : T.Walk t₁ t₃), p.IsPath → t ∈ p.support) := by
  classical
  obtain ⟨p₁₂, hp₁₂⟩ := hT.connected.exists_isPath t₁ t₂
  obtain ⟨p₁₃, hp₁₃⟩ := hT.connected.exists_isPath t₁ t₃
  -- Take the vertex `t` on `p₁₂` maximizing `p₁₂.takeUntil t` length among vertices also on `p₁₃`
  let S : Finset ι := p₁₂.support.toFinset.filter (· ∈ p₁₃.support)
  have hS : S.Nonempty := ⟨t₁, Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr p₁₂.start_mem_support, p₁₃.start_mem_support⟩⟩
  obtain ⟨t, htS, htmax⟩ :=
    S.exists_max_image (fun x => if hx : x ∈ p₁₂.support then (p₁₂.takeUntil x hx).length else 0) hS
  have ht₁₂ : t ∈ p₁₂.support := List.mem_toFinset.mp (Finset.mem_filter.mp htS).1
  have ht₁₃ : t ∈ p₁₃.support := (Finset.mem_filter.mp htS).2
  -- Concatenate `(p₁₂.dropUntil t ht₁₂).reverse` and `p₁₃.dropUntil t ht₁₃` to get a path `t₂ → t₃`
  let q₂ : T.Walk t t₂ := p₁₂.dropUntil t ht₁₂
  let q₃ : T.Walk t t₃ := p₁₃.dropUntil t ht₁₃
  have hq₂ : q₂.IsPath := hp₁₂.dropUntil ht₁₂
  have hq₃ : q₃.IsPath := hp₁₃.dropUntil ht₁₃
  have hdisj : ∀ x ∈ q₂.support, x ∈ q₃.support → x = t := by
    intro x hx₂ hx₃
    have hx₁₂ : x ∈ p₁₂.support := Walk.support_dropUntil_subset_support p₁₂ ht₁₂ hx₂
    have hx₁₃ : x ∈ p₁₃.support := Walk.support_dropUntil_subset_support p₁₃ ht₁₃ hx₃
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx₁₂, hx₁₃⟩
    have hle := htmax x hxS
    simp only [hx₁₂, ht₁₂, ↓reduceDIte] at hle
    have htake : (p₁₂.takeUntil t ht₁₂).append (q₂.takeUntil x hx₂) = p₁₂.takeUntil x hx₁₂ := by
      have hpath₁ : ((p₁₂.takeUntil t ht₁₂).append (q₂.takeUntil x hx₂)).IsPath := by
        have happ := Walk.take_spec p₁₂ ht₁₂
        have hdrop := Walk.take_spec q₂ hx₂
        have hfull : ((p₁₂.takeUntil t ht₁₂).append (q₂.takeUntil x hx₂)).append
            (q₂.dropUntil x hx₂) = p₁₂ := by
          rw [← Walk.append_assoc, hdrop, happ]
        have hp_full : (((p₁₂.takeUntil t ht₁₂).append (q₂.takeUntil x hx₂)).append
            (q₂.dropUntil x hx₂)).IsPath := hfull.symm ▸ hp₁₂
        exact hp_full.of_append_left
      exact Subtype.mk.inj ((hT.isAcyclic.subsingleton_path t₁ x).elim
        ⟨_, hpath₁⟩ ⟨_, hp₁₂.takeUntil hx₁₂⟩)
    have hlen : (p₁₂.takeUntil t ht₁₂).length + (q₂.takeUntil x hx₂).length =
        (p₁₂.takeUntil x hx₁₂).length := by
      rw [← htake, Walk.length_append]
    have hzero : (q₂.takeUntil x hx₂).length = 0 := by omega
    exact (Walk.eq_of_length_eq_zero hzero).symm
  let p₂₃ : T.Walk t₂ t₃ := q₂.reverse.append q₃
  have hp₂₃ : p₂₃.IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr ⟨hq₂.reverse.support_nodup, hq₃.support_nodup.tail, ?_⟩
    intro x hx₂ y hy₃ hxy
    subst hxy
    have hx₂' : x ∈ q₂.support := by simpa [Walk.support_reverse] using hx₂
    have hx₃' : x ∈ q₃.support := List.mem_of_mem_tail hy₃
    have hxt : x = t := hdisj x hx₂' hx₃'
    subst hxt
    have hnodup₃ := hq₃.support_nodup
    cases hq₃_eq : q₃ with
    | nil =>
      rw [hq₃_eq] at hy₃
      simp at hy₃
    | cons hadj rest =>
      rw [hq₃_eq] at hnodup₃ hy₃
      simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnodup₃ hy₃
      exact hnodup₃.1 hy₃
  refine ⟨t, ?_, ?_, ?_⟩
  · intro p hp
    have := (hT.existsUnique_path t₁ t₂).unique hp hp₁₂
    exact this ▸ ht₁₂
  · intro p hp
    have := (hT.existsUnique_path t₂ t₃).unique hp hp₂₃
    rw [this, Walk.support_append]
    exact List.mem_append_left _ (by simp [Walk.support_reverse])
  · intro p hp
    have := (hT.existsUnique_path t₁ t₃).unique hp hp₁₃
    exact this ▸ ht₁₃

/-- Median-bag edge lemma: if `t*` lies on the unique path `t₁–t₂` and `G.Adj x y` with
`x ∈ bag t₁` and `y ∈ bag t₂`, then `x ∈ bag t* ∨ y ∈ bag t*`. -/
theorem TreeDecomposition.median_bag_of_adj {V ι : Type*} {G : SimpleGraph V}
    {td : TreeDecomposition G ι} (hval : td.Valid)
    {t₁ t₂ t : ι} (ht : ∀ p : td.tree.Walk t₁ t₂, p.IsPath → t ∈ p.support)
    {x y : V} (hx : x ∈ td.bag t₁) (hy : y ∈ td.bag t₂) (hadj : G.Adj x y) :
    x ∈ td.bag t ∨ y ∈ td.bag t := by
  rcases hval.2.2.1 x y hadj with ⟨s, hxs, hys⟩
  obtain ⟨p₁, hp₁⟩ := hval.1.connected.exists_isPath t₁ s
  obtain ⟨p₂, hp₂⟩ := hval.1.connected.exists_isPath s t₂
  obtain ⟨p₁₂, hp₁₂⟩ := hval.1.connected.exists_isPath t₁ t₂
  have hmem := mem_support_of_isPath_mem_walk hval.1 hp₁₂ (p₁.append p₂) (ht p₁₂ hp₁₂)
  rw [Walk.support_append] at hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · exact Or.inl (td.mem_bag_of_mem_path hval hx hxs hp₁ h1)
  · exact Or.inr (td.mem_bag_of_mem_path hval hys hy hp₂ (List.mem_of_mem_tail h2))

/-- Median-bag triangle lemma: for any triangle `(x, y, z)` touching bags `t₁, t₂, t₃`, at least
two of `{x, y, z}` belong to the median bag `td.bag t*`. -/
theorem TreeDecomposition.median_bag_triangle {V ι : Type*} [DecidableEq V] {G : SimpleGraph V}
    {td : TreeDecomposition G ι} (hval : td.Valid)
    {t₁ t₂ t₃ t : ι}
    (ht₁₂ : ∀ p : td.tree.Walk t₁ t₂, p.IsPath → t ∈ p.support)
    (ht₂₃ : ∀ p : td.tree.Walk t₂ t₃, p.IsPath → t ∈ p.support)
    (ht₁₃ : ∀ p : td.tree.Walk t₁ t₃, p.IsPath → t ∈ p.support)
    {x y z : V} (hxy_ne : x ≠ y) (hxz_ne : x ≠ z) (hyz_ne : y ≠ z)
    (hx : x ∈ td.bag t₁) (hy : y ∈ td.bag t₂) (hz : z ∈ td.bag t₃)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    2 ≤ (td.bag t ∩ {x, y, z}).card := by
  have h1 := td.median_bag_of_adj hval ht₁₂ hx hy hxy
  have h2 := td.median_bag_of_adj hval ht₂₃ hy hz hyz
  have h3 := td.median_bag_of_adj hval ht₁₃ hx hz hxz
  by_cases hxt : x ∈ td.bag t
  · rcases h2 with hyt | hzt
    · have hsub : ({x, y} : Finset V) ⊆ td.bag t ∩ {x, y, z} := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp [hxt, hyt]
      calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy_ne).symm
        _ ≤ (td.bag t ∩ {x, y, z}).card := Finset.card_le_card hsub
    · have hsub : ({x, z} : Finset V) ⊆ td.bag t ∩ {x, y, z} := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp [hxt, hzt]
      calc 2 = ({x, z} : Finset V).card := (Finset.card_pair hxz_ne).symm
        _ ≤ (td.bag t ∩ {x, y, z}).card := Finset.card_le_card hsub
  · have hyt : y ∈ td.bag t := h1.resolve_left hxt
    have hzt : z ∈ td.bag t := h3.resolve_left hxt
    have hsub : ({y, z} : Finset V) ⊆ td.bag t ∩ {x, y, z} := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [hyt, hzt]
    calc 2 = ({y, z} : Finset V).card := (Finset.card_pair hyz_ne).symm
      _ ≤ (td.bag t ∩ {x, y, z}).card := Finset.card_le_card hsub

/-! ### 2. Theorem 3: Minor Monotonicity (`IsMinor H G → HasTreewidthLe G w → HasTreewidthLe H w`) -/

/-- Minor monotonicity (`Theorem 3`, `[50, 7]`): works for arbitrary `U, V` without `[Fintype]`. -/
theorem hasTreewidthLe_of_isMinor {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V} {w : ℕ}
    (hmin : IsMinor H G) (htw : HasTreewidthLe G w) : HasTreewidthLe H w := by
  classical
  rcases hmin with ⟨M, hnon, hdisj, hconn, hadj⟩
  rcases htw with ⟨m, hm, td, ⟨htree, hcov, hedge, hbconn⟩, hcard⟩
  let bag' : Fin m → Finset U := fun t =>
    (td.bag t).biUnion fun v => if h : ∃ u : U, v ∈ M.branch u then {h.choose} else ∅
  have hmem_iff : ∀ (t : Fin m) (u : U), u ∈ bag' t ↔ ∃ v ∈ td.bag t, v ∈ M.branch u := by
    intro t u
    simp only [bag', Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hv, hu⟩
      split_ifs at hu with hex
      · have heq : u = hex.choose := Finset.mem_singleton.mp hu
        exact ⟨v, hv, heq ▸ hex.choose_spec⟩
      · exact absurd hu (Finset.notMem_empty u)
    · rintro ⟨v, hv, hvb⟩
      refine ⟨v, hv, ?_⟩
      have hex : ∃ u' : U, v ∈ M.branch u' := ⟨u, hvb⟩
      simp only [hex, ↓reduceDIte]
      have heq : hex.choose = u := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hex.choose_spec hvb
      simp [heq]
  refine ⟨m, hm, ⟨td.tree, bag'⟩, ⟨htree, ?_, ?_, ?_⟩, ?_⟩
  · intro u
    rcases hnon u with ⟨v, hv⟩
    rcases hcov v with ⟨t, ht⟩
    exact ⟨t, (hmem_iff t u).mpr ⟨v, ht, hv⟩⟩
  · intro u₁ u₂ hu
    rcases hadj u₁ u₂ hu with ⟨v₁, hv₁, v₂, hv₂, hg⟩
    rcases hedge v₁ v₂ hg with ⟨t, ht₁, ht₂⟩
    exact ⟨t, (hmem_iff t u₁).mpr ⟨v₁, ht₁, hv₁⟩, (hmem_iff t u₂).mpr ⟨v₂, ht₂, hv₂⟩⟩
  · intro u
    rcases hnon u with ⟨v₀, hv₀⟩
    rcases hcov v₀ with ⟨t₀, ht₀⟩
    have : Nonempty {t : Fin m | u ∈ bag' t} := ⟨⟨t₀, (hmem_iff t₀ u).mpr ⟨v₀, ht₀, hv₀⟩⟩⟩
    refine Connected.mk ?_
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    rcases (hmem_iff t₁ u).mp ht₁ with ⟨v₁, hv₁t, hv₁b⟩
    rcases (hmem_iff t₂ u).mp ht₂ with ⟨v₂, hv₂t, hv₂b⟩
    have hreach_same : ∀ (v : V) (hvb : v ∈ M.branch u) (s₁ s₂ : Fin m)
        (hs₁ : v ∈ td.bag s₁) (hs₂ : v ∈ td.bag s₂),
        (td.tree.induce {t : Fin m | u ∈ bag' t}).Reachable
          ⟨s₁, (hmem_iff s₁ u).mpr ⟨v, hs₁, hvb⟩⟩
          ⟨s₂, (hmem_iff s₂ u).mpr ⟨v, hs₂, hvb⟩⟩ := by
      intro v hvb s₁ s₂ hs₁ hs₂
      rcases (hbconn v).preconnected ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ with ⟨q⟩
      let f : (td.tree.induce {t : Fin m | v ∈ td.bag t}) →g
          (td.tree.induce {t : Fin m | u ∈ bag' t}) :=
        ⟨fun x => ⟨x.1, (hmem_iff x.1 u).mpr ⟨v, x.2, hvb⟩⟩, fun h => h⟩
      exact ⟨q.map f⟩
    rcases (hconn u).preconnected ⟨v₁, hv₁b⟩ ⟨v₂, hv₂b⟩ with ⟨w⟩
    suffices hwalk : ∀ {a b : {v : V // v ∈ M.branch u}} (p : (G.induce (M.branch u)).Walk a b)
        (s₁ s₂ : Fin m) (hs₁ : a.1 ∈ td.bag s₁) (hs₂ : b.1 ∈ td.bag s₂),
        (td.tree.induce {t : Fin m | u ∈ bag' t}).Reachable
          ⟨s₁, (hmem_iff s₁ u).mpr ⟨a.1, hs₁, a.2⟩⟩
          ⟨s₂, (hmem_iff s₂ u).mpr ⟨b.1, hs₂, b.2⟩⟩ by
      exact hwalk w t₁ t₂ hv₁t hv₂t
    intro a b p
    induction p with
    | @nil a' =>
      intro s₁ s₂ hs₁ hs₂
      exact hreach_same a'.1 a'.2 s₁ s₂ hs₁ hs₂
    | @cons x y z hxy rest ih =>
      intro s₁ s₂ hs₁ hs₂
      rcases hedge x.1 y.1 hxy with ⟨sm, hxm, hym⟩
      exact (hreach_same x.1 x.2 s₁ sm hs₁ hxm).trans (ih sm s₂ hym hs₂)
  · intro t
    calc (bag' t).card
        ≤ ∑ v ∈ td.bag t,
            (if h : ∃ u : U, v ∈ M.branch u then ({h.choose} : Finset U) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ td.bag t, 1 := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs <;> simp
      _ = (td.bag t).card := by simp
      _ ≤ w + 1 := hcard t

/-- Minor transitivity helper: `H₁ ⪯_m H₂` and `H₂ ⪯_m H₃` implies `H₁ ⪯_m H₃`. -/
theorem isMinor_trans {A B C : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    {G₃ : SimpleGraph C} (h₁₂ : IsMinor G₁ G₂) (h₂₃ : IsMinor G₂ G₃) : IsMinor G₁ G₃ := by
  rcases h₁₂ with ⟨M₁, hnon₁, hdisj₁, hconn₁, hadj₁⟩
  rcases h₂₃ with ⟨M₂, hnon₂, hdisj₂, hconn₂, hadj₂⟩
  let branch : A → Set C := fun a => ⋃ b ∈ M₁.branch a, M₂.branch b
  refine ⟨⟨branch⟩, ?_, ?_, ?_, ?_⟩
  · intro a
    rcases hnon₁ a with ⟨b, hb⟩
    rcases hnon₂ b with ⟨c, hc⟩
    exact ⟨c, Set.mem_biUnion hb hc⟩
  · intro a₁ a₂ hne
    rw [Set.disjoint_left]
    intro c hc₁ hc₂
    rcases Set.mem_iUnion₂.mp hc₁ with ⟨b₁, hb₁, hcb₁⟩
    rcases Set.mem_iUnion₂.mp hc₂ with ⟨b₂, hb₂, hcb₂⟩
    have hbne : b₁ ≠ b₂ := fun h => Set.disjoint_left.mp (hdisj₁ hne) hb₁ (h ▸ hb₂)
    exact Set.disjoint_left.mp (hdisj₂ hbne) hcb₁ hcb₂
  · intro a
    rcases hnon₁ a with ⟨b₀, hb₀⟩
    rcases hnon₂ b₀ with ⟨c₀, hc₀⟩
    have : Nonempty (branch a) := ⟨⟨c₀, Set.mem_biUnion hb₀ hc₀⟩⟩
    refine Connected.mk ?_
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    rcases Set.mem_iUnion₂.mp hc₁ with ⟨b₁, hb₁, hcb₁⟩
    rcases Set.mem_iUnion₂.mp hc₂ with ⟨b₂, hb₂, hcb₂⟩
    have hsame : ∀ (b : B) (hb : b ∈ M₁.branch a) (x y : C) (hx : x ∈ M₂.branch b)
        (hy : y ∈ M₂.branch b),
        (G₃.induce (branch a)).Reachable ⟨x, Set.mem_biUnion hb hx⟩ ⟨y, Set.mem_biUnion hb hy⟩ := by
      intro b hb x y hx hy
      rcases (hconn₂ b).preconnected ⟨x, hx⟩ ⟨y, hy⟩ with ⟨q⟩
      let f : (G₃.induce (M₂.branch b)) →g (G₃.induce (branch a)) :=
        ⟨fun z => ⟨z.1, Set.mem_biUnion hb z.2⟩, fun h => h⟩
      exact ⟨q.map f⟩
    rcases (hconn₁ a).preconnected ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ with ⟨w⟩
    suffices hwalk : ∀ {u v : {b : B // b ∈ M₁.branch a}} (p : (G₂.induce (M₁.branch a)).Walk u v)
        (x y : C) (hx : x ∈ M₂.branch u.1) (hy : y ∈ M₂.branch v.1),
        (G₃.induce (branch a)).Reachable ⟨x, Set.mem_biUnion u.2 hx⟩ ⟨y, Set.mem_biUnion v.2 hy⟩ by
      exact hwalk w c₁ c₂ hcb₁ hcb₂
    intro u v p
    induction p with
    | @nil u' => intro x y hx hy; exact hsame u'.1 u'.2 x y hx hy
    | @cons b₁ b₂ b₃ hbb rest ih =>
      intro x y hx hy
      rcases hadj₂ b₁.1 b₂.1 hbb with ⟨z₁, hz₁, z₂, hz₂, hzz⟩
      have hstep : (G₃.induce (branch a)).Adj
          ⟨z₁, Set.mem_biUnion b₁.2 hz₁⟩ ⟨z₂, Set.mem_biUnion b₂.2 hz₂⟩ := hzz
      exact (hsame b₁.1 b₁.2 x z₁ hx hz₁).trans (hstep.reachable.trans (ih z₂ y hz₂ hy))
  · intro a₁ a₂ ha
    rcases hadj₁ a₁ a₂ ha with ⟨b₁, hb₁, b₂, hb₂, hbb⟩
    rcases hadj₂ b₁ b₂ hbb with ⟨c₁, hc₁, c₂, hc₂, hcc⟩
    exact ⟨c₁, Set.mem_biUnion hb₁ hc₁, c₂, Set.mem_biUnion hb₂ hc₂, hcc⟩

/-- A `K_r` minor forces `¬ HasTreewidthLe G w` for all `w + 1 < r`. -/
theorem not_hasTreewidthLe_of_complete_minor {V : Type*} {G : SimpleGraph V} {r w : ℕ}
    (hmin : IsMinor (⊤ : SimpleGraph (Fin r)) G) (hr : w + 1 < r) : ¬ HasTreewidthLe G w := by
  intro htw
  have htw_top := hasTreewidthLe_of_isMinor hmin htw
  have hcard := clique_card_le_of_hasTreewidthLe (C := (Finset.univ : Finset (Fin r)))
    (fun _ _ _ _ hne => hne) htw_top
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-! ### 3. Parent-Pointer Tree Builder & Lemma 5 (Elimination Orderings ↔ Treewidth) -/

/-- Undirected tree graph generated by a rooted parent function on `Fin m`. -/
def rootedTreeGraph {m : ℕ} (root : Fin m) (par : Fin m → Fin m) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ((u ≠ root ∧ par u = v) ∨ (v ≠ root ∧ par v = u))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Any parent function on `Fin m` (`m > 0`) fixing `root` and reaching `root` from every node
has no non-root fixed points and no 2-cycles, and its undirected graph `rootedTreeGraph` is a tree. -/
theorem parent_ne_self_of_reaches {m : ℕ} {root : Fin m} {par : Fin m → Fin m}
    (hreach : ∀ t : Fin m, ∃ d : ℕ, par^[d] t = root) {t : Fin m} (ht : t ≠ root) :
    par t ≠ t := by
  intro hfix
  rcases hreach t with ⟨d, hd⟩
  have hiter : ∀ k : ℕ, par^[k] t = t := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  exact ht ((hiter d).symm.trans hd)

theorem parent_no_two_cycle_of_reaches {m : ℕ} {root : Fin m} {par : Fin m → Fin m}
    (hreach : ∀ t : Fin m, ∃ d : ℕ, par^[d] t = root)
    {u v : Fin m} (hu : u ≠ root) (hv : v ≠ root) (huv : par u = v) (hvu : par v = u) : False := by
  rcases hreach u with ⟨d, hd⟩
  have hiter : ∀ k : ℕ, par^[k] u = u ∨ par^[k] u = v := by
    intro k; induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · rw [h]; exact Or.inr huv
      · rw [h]; exact Or.inl hvu
  rcases hiter d with h | h
  · exact hu (h.symm.trans hd)
  · exact hv (h.symm.trans hd)

theorem isTree_rootedTreeGraph {m : ℕ} (hm : 0 < m) (root : Fin m) (par : Fin m → Fin m)
    (hroot : par root = root) (hreach : ∀ t : Fin m, ∃ d : ℕ, par^[d] t = root) :
    (rootedTreeGraph root par).IsTree := by
  classical
  have hconn : (rootedTreeGraph root par).Connected := by
    have : Nonempty (Fin m) := ⟨root⟩
    refine Connected.mk fun u v => ?_
    have hto : ∀ t : Fin m, (rootedTreeGraph root par).Reachable t root := by
      intro t
      rcases hreach t with ⟨d, hd⟩
      induction d generalizing t with
      | zero =>
        simp only [Function.iterate_zero_apply] at hd
        subst hd
        exact Reachable.refl _
      | succ d ih =>
        by_cases ht : t = root
        · subst ht; exact Reachable.refl _
        · have hne : t ≠ par t := (parent_ne_self_of_reaches hreach ht).symm
          have hadj : (rootedTreeGraph root par).Adj t (par t) := ⟨hne, Or.inl ⟨ht, rfl⟩⟩
          rw [Function.iterate_succ_apply] at hd
          exact hadj.reachable.trans (ih (par t) hd)
    exact (hto u).trans (hto v).symm
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  let _ := Classical.decRel (rootedTreeGraph root par).Adj
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hedge_card : Fintype.card (rootedTreeGraph root par).edgeSet = m - 1 := by
    rw [← SimpleGraph.edgeFinset_card]
    have hbij : (rootedTreeGraph root par).edgeFinset.card =
        (Finset.univ.filter (fun t : Fin m => t ≠ root)).card := by
      refine Eq.symm (Finset.card_bij (fun t _ => s(t, par t)) ?_ ?_ ?_)
      · intro t ht
        have htne : t ≠ root := (Finset.mem_filter.mp ht).2
        have hne : t ≠ par t := (parent_ne_self_of_reaches hreach htne).symm
        exact SimpleGraph.mem_edgeFinset.mpr ⟨hne, Or.inl ⟨htne, rfl⟩⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        have h₁ : t₁ ≠ root := (Finset.mem_filter.mp ht₁).2
        have h₂ : t₂ ≠ root := (Finset.mem_filter.mp ht₂).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h12, h21⟩
        · rfl
        · exact False.elim (parent_no_two_cycle_of_reaches hreach h₁ h₂ h21 h12.symm)
      · intro e he
        rcases e with ⟨u, v⟩
        have hadj : (rootedTreeGraph root par).Adj u v := SimpleGraph.mem_edgeFinset.mp he
        rcases hadj.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
        · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, Sym2.eq_swap⟩
    rw [hbij]
    have hsub : (Finset.univ.filter (fun t : Fin m => t ≠ root)) = Finset.univ.erase root := by
      ext t; simp [and_comm]
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_univ, Fintype.card_fin]
  rw [hedge_card]
  omega

/-- Walk append support helper (avoids dependent elimination on `let`-bound vertices). -/
theorem mem_support_tail_of_ne_start {V : Type*} {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hz : z ∈ p.support) (hne : z ≠ u) : z ∈ p.support.tail := by
  cases p with
  | nil => simp at hz; exact absurd hz hne
  | cons _ rest =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact absurd rfl hne
    · simpa [Walk.support_cons] using hz'

theorem mem_support_append_right_walk {V : Type*} {G : SimpleGraph V} {u v w z : V}
    (p₁ : G.Walk u v) (p₂ : G.Walk v w) (hz : z ∈ p₂.support) : z ∈ (p₁.append p₂).support := by
  rw [Walk.support_append]
  by_cases hzv : z = v
  · subst hzv; exact List.mem_append_left _ p₁.end_mem_support
  · exact List.mem_append_right _ (mem_support_tail_of_ne_start p₂ hz hzv)

/-- Eliminated-path characterization (`Lemma 5`, p. 6): after eliminating the first `k` vertices
along `π`, two vertices are adjacent iff both remain uneliminated and are linked in `G` by a walk
whose internal vertices all lie in `{π 0, ..., π (k - 1)}`. -/
theorem elimGraph_adj_iff_walk {V : Type*} {n : ℕ} (G : SimpleGraph V) (π : Fin n ≃ V)
    {k : ℕ} (hk : k ≤ n) (x y : V) :
    (elimGraph G π k).Adj x y ↔
      k ≤ (π.symm x).val ∧ k ≤ (π.symm y).val ∧ x ≠ y ∧
      ∃ p : G.Walk x y, ∀ z ∈ p.support, z = x ∨ z = y ∨ (π.symm z).val < k := by
  classical
  induction k generalizing x y with
  | zero =>
    simp only [elimGraph, Nat.zero_le, true_and, Nat.not_lt_zero, or_false]
    constructor
    · intro h
      refine ⟨h.ne, Walk.cons h Walk.nil, ?_⟩
      intro z hz
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      exact hz
    · rintro ⟨hne, p, hp⟩
      let q := p.toPath
      have hq : ∀ z ∈ q.1.support, z = x ∨ z = y := fun z hz =>
        hp z (Walk.support_toPath_subset_support p hz)
      cases hq_eq : q.1 with
      | nil => exact absurd rfl hne
      | @cons _ b _ hadj rest =>
        have hnodup := q.2.support_nodup
        rw [hq_eq, Walk.support_cons, List.nodup_cons] at hnodup
        have hb_mem : b ∈ q.1.support := by
          rw [hq_eq]; exact List.mem_cons_of_mem _ rest.start_mem_support
        rcases hq b hb_mem with rfl | rfl
        · exact absurd rest.start_mem_support hnodup.1
        · exact hadj
  | succ k ih =>
    have hk_lt : k < n := by omega
    have hk_le : k ≤ n := by omega
    let v : V := π ⟨k, hk_lt⟩
    have hv_eq : ∀ u : V, (π.symm u).val = k ↔ u = v := by
      intro u
      constructor
      · intro h
        have : π.symm u = ⟨k, hk_lt⟩ := Fin.ext h
        exact (π.symm_apply_eq.mp this)
      · rintro rfl
        simp [v]
    have hstep : elimGraph G π (k + 1) = elimStep (elimGraph G π k) v := by
      simp [elimGraph, hk_lt, v]
    rw [hstep]
    change (x ≠ y ∧ x ≠ v ∧ y ≠ v ∧
      ((elimGraph G π k).Adj x y ∨ ((elimGraph G π k).Adj x v ∧ (elimGraph G π k).Adj v y))) ↔ _
    constructor
    · rintro ⟨hxy, hxv, hyv, h⟩
      rcases h with h1 | ⟨h1, h2⟩
      · rcases (ih hk_le x y).mp h1 with ⟨hxk, hyk, _, p, hp⟩
        refine ⟨by have := (hv_eq x).not.mpr hxv; omega,
          by have := (hv_eq y).not.mpr hyv; omega, hxy, p, ?_⟩
        intro z hz
        rcases hp z hz with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Nat.lt_succ_of_lt h))
      · rcases (ih hk_le x v).mp h1 with ⟨hxk, _, _, p₁, hp₁⟩
        rcases (ih hk_le v y).mp h2 with ⟨_, hyk, _, p₂, hp₂⟩
        refine ⟨by have := (hv_eq x).not.mpr hxv; omega,
          by have := (hv_eq y).not.mpr hyv; omega, hxy, p₁.append p₂, ?_⟩
        intro z hz
        rw [Walk.support_append] at hz
        rcases List.mem_append.mp hz with h1 | h2
        · rcases hp₁ z h1 with rfl | rfl | hz'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (by simp [v]))
          · exact Or.inr (Or.inr (Nat.lt_succ_of_lt hz'))
        · rcases hp₂ z (List.mem_of_mem_tail h2) with rfl | rfl | hz'
          · exact Or.inr (Or.inr (by simp [v]))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Nat.lt_succ_of_lt hz'))
    · rintro ⟨hxk, hyk, hxy, p, hp⟩
      have hxv : x ≠ v := fun h => by have := (hv_eq x).mpr h; omega
      have hyv : y ≠ v := fun h => by have := (hv_eq y).mpr h; omega
      refine ⟨hxy, hxv, hyv, ?_⟩
      let q := p.toPath
      have hq : ∀ z ∈ q.1.support, z = x ∨ z = y ∨ (π.symm z).val < k + 1 := fun z hz =>
        hp z (Walk.support_toPath_subset_support p hz)
      by_cases hv_mem : v ∈ q.1.support
      · rcases q.2.mem_support_iff_exists_append.mp hv_mem with ⟨q₁, q₂, hq₁, hq₂, happ⟩
        refine Or.inr ⟨(ih hk_le x v).mpr ⟨by omega, by simp [v], hxv, q₁, ?_⟩,
          (ih hk_le v y).mpr ⟨by simp [v], by omega, hyv.symm, q₂, ?_⟩⟩
        · intro z hz
          have hz_q : z ∈ q.1.support := by
            rw [happ, Walk.support_append]; exact List.mem_append_left _ hz
          rcases hq z hz_q with rfl | hzy | hz'
          · exact Or.inl rfl
          · exfalso
            have hnodup := q.2.support_nodup
            rw [happ, Walk.support_append] at hnodup
            have hy_tail : y ∈ q₂.support.tail :=
              mem_support_tail_of_ne_start q₂ q₂.end_mem_support hyv
            exact (List.nodup_append.mp hnodup).2.2 y (hzy ▸ hz) y hy_tail rfl
          · by_cases hzv : z = v
            · exact Or.inr (Or.inl hzv)
            · have := (hv_eq z).not.mpr hzv
              exact Or.inr (Or.inr (by omega))
        · intro z hz
          have hz_q : z ∈ q.1.support := by
            rw [happ]; exact mem_support_append_right_walk q₁ q₂ hz
          rcases hq z hz_q with hzx | hzy | hz'
          · exfalso
            have hnodup := q.2.support_nodup
            rw [happ, Walk.support_append] at hnodup
            have hx_tail : x ∈ q₂.support.tail :=
              mem_support_tail_of_ne_start q₂ (hzx ▸ hz) hxv
            exact (List.nodup_append.mp hnodup).2.2 x q₁.start_mem_support x hx_tail rfl
          · exact Or.inr (Or.inl hzy)
          · by_cases hzv : z = v
            · exact Or.inl hzv
            · have := (hv_eq z).not.mpr hzv
              exact Or.inr (Or.inr (by omega))
      · refine Or.inl ((ih hk_le x y).mpr ⟨by omega, by omega, hxy, q.1, ?_⟩)
        intro z hz
        rcases hq z hz with h | h | hz'
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have hzv : z ≠ v := fun h => hv_mem (h ▸ hz)
          have := (hv_eq z).not.mpr hzv
          exact Or.inr (Or.inr (by omega))

/-- Elimination ordering to tree decomposition (`Lemma 5 ←`). -/
theorem hasTreewidthLe_of_elimWidth_le {V : Type*} [Fintype V] {n w : ℕ}
    (G : SimpleGraph V) (π : Fin n ≃ V) (hw : elimWidth G π ≤ w) :
    HasTreewidthLe G w := by
  classical
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty V := ⟨fun v => Fin.elim0 (π.symm v)⟩
    exact hasTreewidthLe_of_isEmpty G w
  · have hm : 0 < n := Nat.pos_of_ne_zero hn
    let root : Fin n := ⟨n - 1, by omega⟩
    let nbrIdx : Fin n → Finset (Fin n) := fun i =>
      Finset.univ.filter fun j : Fin n => (elimGraph G π i.val).Adj (π i) (π j)
    let par : Fin n → Fin n := fun i =>
      if h : (nbrIdx i).Nonempty then (nbrIdx i).min' h else root
    have hpar_gt : ∀ i : Fin n, i ≠ root → i.val < (par i).val := by
      intro i hi
      dsimp only [par]
      split_ifs with hne
      · have hmem : (nbrIdx i).min' hne ∈ nbrIdx i := Finset.min'_mem _ hne
        have hadj : (elimGraph G π i.val).Adj (π i) (π ((nbrIdx i).min' hne)) :=
          (Finset.mem_filter.mp hmem).2
        rcases (elimGraph_adj_iff_walk G π (Nat.le_of_lt i.isLt) _ _).mp hadj with ⟨_, hj, hne', _⟩
        simp only [Equiv.symm_apply_apply] at hj
        have hine : i ≠ (nbrIdx i).min' hne := fun h => hne' (congrArg π h)
        have hval_ne : i.val ≠ ((nbrIdx i).min' hne).val := fun h => hine (Fin.ext h)
        omega
      · have hne' : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
        show i.val < n - 1
        omega
    have hpar_root : par root = root := by
      dsimp only [par]
      split_ifs with hne
      · have hmem := Finset.min'_mem _ hne
        have hadj := (Finset.mem_filter.mp hmem).2
        rcases (elimGraph_adj_iff_walk G π (Nat.le_of_lt root.isLt) _ _).mp hadj with ⟨_, hj, hne', _⟩
        simp only [Equiv.symm_apply_apply] at hj
        have hlt := ((nbrIdx root).min' hne).isLt
        have hrv : root.val = n - 1 := rfl
        rw [hrv] at hj
        have heq : (nbrIdx root).min' hne = root := Fin.ext (by rw [hrv]; omega)
        exact absurd (congrArg π heq.symm) hne'
      · rfl
    have hreach : ∀ t : Fin n, ∃ d : ℕ, par^[d] t = root := by
      intro t
      suffices h : ∀ k : ℕ, ∀ t : Fin n, (n - 1) - t.val ≤ k → ∃ d, par^[d] t = root by
        exact h (n - 1) t (by omega)
      intro k
      induction k with
      | zero =>
        intro t ht
        refine ⟨0, Fin.ext ?_⟩
        show t.val = n - 1
        omega
      | succ k ih =>
        intro t ht
        by_cases htr : t = root
        · exact ⟨0, htr⟩
        · have hgt := hpar_gt t htr
          rcases ih (par t) (by omega) with ⟨d, hd⟩
          exact ⟨d + 1, by rw [Function.iterate_succ_apply]; exact hd⟩
    let td : TreeDecomposition G (Fin n) :=
      { tree := rootedTreeGraph root par
        bag := elimBag G π }
    have hmem_bag : ∀ (i : Fin n) (v : V),
        v ∈ elimBag G π i ↔ v = π i ∨ (elimGraph G π i.val).Adj (π i) v := by
      intro i v
      simp [elimBag]
    refine ⟨n, hm, td, ⟨isTree_rootedTreeGraph hm root par hpar_root hreach, ?_, ?_, ?_⟩, ?_⟩
    · intro v
      exact ⟨π.symm v, (hmem_bag (π.symm v) v).mpr (Or.inl (by simp))⟩
    · intro u v huv
      wlog hlt : (π.symm u).val ≤ (π.symm v).val generalizing u v
      · rcases this v u huv.symm (by omega) with ⟨t, hvt, hut⟩
        exact ⟨t, hut, hvt⟩
      refine ⟨π.symm u, (hmem_bag _ _).mpr (Or.inl (by simp)), (hmem_bag _ _).mpr (Or.inr ?_)⟩
      rw [Equiv.apply_symm_apply]
      exact (elimGraph_adj_iff_walk G π (Nat.le_of_lt (π.symm u).isLt) u v).mpr
        ⟨le_rfl, hlt, huv.ne, Walk.cons huv Walk.nil, fun z hz => by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl <;> simp⟩
    · intro v
      have hv_self : v ∈ td.bag (π.symm v) := (hmem_bag _ _).mpr (Or.inl (by simp))
      have : Nonempty {t : Fin n | v ∈ td.bag t} := ⟨⟨π.symm v, hv_self⟩⟩
      refine Connected.mk ?_
      have hto : ∀ (t : Fin n) (ht : v ∈ td.bag t),
          (td.tree.induce {s : Fin n | v ∈ td.bag s}).Reachable ⟨t, ht⟩ ⟨π.symm v, hv_self⟩ := by
        suffices h : ∀ (d : ℕ) (t : Fin n) (ht : v ∈ td.bag t),
            (π.symm v).val - t.val ≤ d →
            (td.tree.induce {s : Fin n | v ∈ td.bag s}).Reachable ⟨t, ht⟩ ⟨π.symm v, hv_self⟩ by
          intro t ht; exact h (n - 1) t ht (by omega)
        intro d
        induction d with
        | zero =>
          intro t ht hd
          rcases (hmem_bag t v).mp ht with htv | hadj
          · have heq : t = π.symm v := (π.symm_apply_eq.mpr htv).symm
            subst heq; exact Reachable.refl _
          · rcases (elimGraph_adj_iff_walk G π (Nat.le_of_lt t.isLt) _ _).mp hadj with ⟨_, hv_ge, hne, _⟩
            have : t = π.symm v := Fin.ext (by omega)
            exact absurd (by rw [this]; simp) hne
        | succ d ih =>
          intro t ht hd
          by_cases heq : t = π.symm v
          · subst heq; exact Reachable.refl _
          · have hadj_tv : (elimGraph G π t.val).Adj (π t) v :=
              ((hmem_bag t v).mp ht).resolve_left (fun h => heq (π.symm_apply_eq.mpr h).symm)
            have hv_mem_nbr : π.symm v ∈ nbrIdx t :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hadj_tv⟩
            have hne_nbr : (nbrIdx t).Nonempty := ⟨π.symm v, hv_mem_nbr⟩
            have hpar_eq : par t = (nbrIdx t).min' hne_nbr := by simp only [par, hne_nbr, ↓reduceDIte]
            have hpar_le : par t ≤ π.symm v := hpar_eq ▸ Finset.min'_le _ _ hv_mem_nbr
            have ht_ne_root : t ≠ root := by
              intro htr
              rw [htr] at hpar_le
              have := hpar_root
              rw [this] at hpar_le
              have hlt := (π.symm v).isLt
              have hteq : root = π.symm v := Fin.ext (by show n - 1 = _; have : n - 1 ≤ (π.symm v).val := hpar_le; omega)
              exact heq (htr.trans hteq)
            have hgt : t.val < (par t).val := hpar_gt t ht_ne_root
            have hpar_in : v ∈ td.bag (par t) := by
              by_cases hpv : par t = π.symm v
              · rw [hpv]; exact hv_self
              · refine (hmem_bag _ _).mpr (Or.inr ?_)
                have hadj_tp : (elimGraph G π t.val).Adj (π t) (π (par t)) := by
                  have hmem := Finset.min'_mem _ hne_nbr
                  rw [← hpar_eq] at hmem
                  exact (Finset.mem_filter.mp hmem).2
                rcases (elimGraph_adj_iff_walk G π (Nat.le_of_lt t.isLt) _ _).mp hadj_tp with
                  ⟨_, _, _, p₁, hp₁⟩
                rcases (elimGraph_adj_iff_walk G π (Nat.le_of_lt t.isLt) _ _).mp hadj_tv with
                  ⟨_, _, _, p₂, hp₂⟩
                refine (elimGraph_adj_iff_walk G π (Nat.le_of_lt (par t).isLt) _ _).mpr
                  ⟨by simp, hpar_le, fun h => hpv (π.symm_apply_eq.mpr h.symm).symm,
                    p₁.reverse.append p₂, ?_⟩
                intro z hz
                rw [Walk.support_append] at hz
                rcases List.mem_append.mp hz with h1 | h2
                · rw [Walk.support_reverse, List.mem_reverse] at h1
                  rcases hp₁ z h1 with rfl | rfl | hz'
                  · exact Or.inr (Or.inr (by simp; omega))
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr (by omega))
                · rcases hp₂ z (List.mem_of_mem_tail h2) with rfl | rfl | hz'
                  · exact Or.inr (Or.inr (by simp; omega))
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (by omega))
            have hstep : (td.tree.induce {s : Fin n | v ∈ td.bag s}).Adj ⟨t, ht⟩ ⟨par t, hpar_in⟩ :=
              ⟨fun h => Nat.ne_of_lt hgt (congrArg Fin.val h), Or.inl ⟨ht_ne_root, rfl⟩⟩
            exact hstep.reachable.trans (ih (par t) hpar_in (by omega))
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      exact (hto t₁ ht₁).trans (hto t₂ ht₂).symm
    · intro t
      dsimp only [td]
      have hcard_bag : (elimBag G π t).card ≤ elimDegree G π t + 1 := by
        simp [elimBag, elimDegree]
      have hdeg_le : elimDegree G π t ≤ w :=
        (Finset.le_sup (f := elimDegree G π) (Finset.mem_univ t)).trans hw
      omega

/-- Prepending a vertex `v₀` to an elimination ordering `π'` on `{u // u ≠ v₀}`. -/
noncomputable def prependEquiv {V : Type*} {n : ℕ} (v₀ : V) (π' : Fin n ≃ {u : V // u ≠ v₀}) :
    Fin (n + 1) ≃ V where
  toFun := Fin.cases v₀ (fun i => (π' i).1)
  invFun := fun u =>
    @dite _ (u = v₀) (Classical.dec (u = v₀)) (fun _ => 0) (fun h => (π'.symm ⟨u, h⟩).succ)
  left_inv := fun i => by
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      have hne : (π' j).1 ≠ v₀ := (π' j).2
      simp [hne]
  right_inv := fun u => by
    by_cases h : u = v₀
    · simp [h]
    · simp [h]

theorem elimGraph_prepend_adj {V : Type*} {n : ℕ} (G : SimpleGraph V) (v₀ : V)
    (π' : Fin n ≃ {u : V // u ≠ v₀}) :
    ∀ {k : ℕ} (_hk : k ≤ n) (x y : {u : V // u ≠ v₀}),
      (elimGraph G (prependEquiv v₀ π') (k + 1)).Adj x.1 y.1 ↔
        (elimGraph ((elimStep G v₀).induce {u : V | u ≠ v₀}) π' k).Adj x y := by
  intro k
  induction k with
  | zero =>
    intro _ x y
    simp [elimGraph, prependEquiv]
  | succ k ih =>
    intro hk x y
    have hk_lt : k < n := by omega
    have hk1_lt : k + 1 < n + 1 := by omega
    have hstepL : elimGraph G (prependEquiv v₀ π') (k + 2) =
        elimStep (elimGraph G (prependEquiv v₀ π') (k + 1)) (π' ⟨k, hk_lt⟩).1 := by
      simp [elimGraph, hk1_lt, prependEquiv]
    have hstepR : elimGraph ((elimStep G v₀).induce {u : V | u ≠ v₀}) π' (k + 1) =
        elimStep (elimGraph ((elimStep G v₀).induce {u : V | u ≠ v₀}) π' k) (π' ⟨k, hk_lt⟩) := by
      simp [elimGraph, hk_lt]
    rw [hstepL, hstepR]
    change (x.1 ≠ y.1 ∧ x.1 ≠ (π' ⟨k, hk_lt⟩).1 ∧ y.1 ≠ (π' ⟨k, hk_lt⟩).1 ∧
      ((elimGraph G (prependEquiv v₀ π') (k + 1)).Adj x.1 y.1 ∨
        ((elimGraph G (prependEquiv v₀ π') (k + 1)).Adj x.1 (π' ⟨k, hk_lt⟩).1 ∧
         (elimGraph G (prependEquiv v₀ π') (k + 1)).Adj (π' ⟨k, hk_lt⟩).1 y.1))) ↔ _
    simp only [ih (by omega), Subtype.coe_ne_coe]
    rfl

theorem elimWidth_prepend_le {V : Type*} [Fintype V] [DecidableEq V] {n w : ℕ}
    (G : SimpleGraph V) (v₀ : V) (π' : Fin n ≃ {u : V // u ≠ v₀})
    (hdeg₀ : letI := Classical.decRel G.Adj; (Finset.univ.filter (G.Adj v₀)).card ≤ w)
    (hw' : elimWidth ((elimStep G v₀).induce {u : V | u ≠ v₀}) π' ≤ w) :
    elimWidth G (prependEquiv v₀ π') ≤ w := by
  classical
  refine Finset.sup_le fun i _ => ?_
  refine Fin.cases ?_ ?_ i
  · have hEq : elimDegree G (prependEquiv v₀ π') 0 =
        (Finset.univ.filter (G.Adj v₀)).card := by
      simp only [elimDegree, Fin.val_zero, elimGraph, prependEquiv, Equiv.coe_fn_mk, Fin.cases_zero]
    simpa [hEq] using hdeg₀
  · intro j
    have hdeg_j : elimDegree G (prependEquiv v₀ π') j.succ =
        elimDegree ((elimStep G v₀).induce {u : V | u ≠ v₀}) π' j := by
      dsimp only [elimDegree]
      refine Eq.symm (Finset.card_bij (fun (u : {u : V // u ≠ v₀}) _ => u.1) ?_ ?_ ?_)
      · intro u hu
        have hadj := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [prependEquiv] using (elimGraph_prepend_adj G v₀ π' (Nat.le_of_lt j.isLt) (π' j) u).mpr hadj
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro u hu
        have hadj := (Finset.mem_filter.mp hu).2
        have hne : u ≠ v₀ := by
          intro heq
          have hadj' : (elimGraph G (prependEquiv v₀ π') j.succ.val).Adj
              ((prependEquiv v₀ π') j.succ) v₀ := heq ▸ hadj
          have hwalk := (elimGraph_adj_iff_walk G (prependEquiv v₀ π')
            (Nat.le_of_lt j.succ.isLt) _ _).mp hadj'
          have hsym : ((prependEquiv v₀ π').symm v₀).val = 0 := by simp [prependEquiv]
          rw [hsym] at hwalk
          have : 0 < j.succ.val := Nat.succ_pos _
          omega
        refine ⟨⟨u, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact (elimGraph_prepend_adj G v₀ π' (Nat.le_of_lt j.isLt) (π' j) ⟨u, hne⟩).mp (by simpa [prependEquiv] using hadj)
    rw [hdeg_j]
    exact (Finset.le_sup (f := elimDegree _ π') (Finset.mem_univ j)).trans hw'

/-- Tree decomposition to elimination ordering (`Lemma 5 →`). -/
theorem exists_elimWidth_le_of_hasTreewidthLe {V : Type u} [Fintype V] {G : SimpleGraph V} {w : ℕ}
    (htw : HasTreewidthLe G w) :
    ∃ π : EliminationOrdering V, elimWidth G π ≤ w := by
  classical
  suffices hgen : ∀ (n : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → HasTreewidthLe H w →
      ∃ π : Fin n ≃ W, elimWidth H π ≤ w by
    exact hgen (Fintype.card V) G rfl htw
  intro n
  induction n with
  | zero =>
    intro W _ H hcard _
    have e : Fin 0 ≃ W := (Fintype.equivFinOfCardEq hcard).symm
    exact ⟨e, by simp [elimWidth]⟩
  | succ k ih =>
    intro W _ H hcard htwH
    -- Pick a minimum-bag-count valid tree decomposition of `H` of width `≤ w`
    let P : ℕ → Prop := fun m =>
      0 < m ∧ ∃ td : TreeDecomposition H (Fin m), td.Valid ∧ ∀ t : Fin m, (td.bag t).card ≤ w + 1
    have hPex : ∃ m, P m := by
      rcases htwH with ⟨m, hm, td, hval, hbc⟩
      exact ⟨m, hm, td, hval, hbc⟩
    let m := Nat.find hPex
    have hm_spec : P m := Nat.find_spec hPex
    rcases hm_spec with ⟨hm_pos, td, hval, hbc⟩
    -- Obtain a vertex `v₀ : W` of degree `≤ w` whose elimination keeps width `≤ w`
    have hex_v0 : ∃ v₀ : W,
        (Finset.univ.filter (H.Adj v₀)).card ≤ w ∧
        HasTreewidthLe ((elimStep H v₀).induce {u : W | u ≠ v₀}) w := by
      by_cases hm1 : m = 1
      · have hposW : 0 < Fintype.card W := by omega
        rcases Fintype.card_pos_iff.mp hposW with ⟨v₀⟩
        refine ⟨v₀, ?_, ?_⟩
        · have hsub : Finset.univ.filter (H.Adj v₀) ⊆ (td.bag ⟨0, hm_pos⟩).erase v₀ := by
            intro u hu
            have hadj := (Finset.mem_filter.mp hu).2
            rcases hval.2.1 u with ⟨t, ht⟩
            have ht0 : t = ⟨0, hm_pos⟩ := Fin.ext (by omega)
            exact Finset.mem_erase.mpr ⟨hadj.ne.symm, ht0 ▸ ht⟩
          have hv0_mem : v₀ ∈ td.bag ⟨0, hm_pos⟩ := by
            rcases hval.2.1 v₀ with ⟨t, ht⟩
            have ht0 : t = ⟨0, hm_pos⟩ := Fin.ext (by omega)
            exact ht0 ▸ ht
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hv0_mem] at h1
          have h2 := hbc ⟨0, hm_pos⟩
          omega
        · refine ⟨1, Nat.zero_lt_one, ⟨⊥, fun _ => (td.bag ⟨0, hm_pos⟩).subtype (· ≠ v₀)⟩,
            ⟨IsTree.of_subsingleton, ?_, ?_, ?_⟩, ?_⟩
          · intro ⟨u, hu⟩
            rcases hval.2.1 u with ⟨t, ht⟩
            have ht0 : t = ⟨0, hm_pos⟩ := Fin.ext (by omega)
            exact ⟨0, by simp [ht0 ▸ ht]⟩
          · intro ⟨u, hu⟩ ⟨v, hv⟩ _
            rcases hval.2.1 u with ⟨tu, htu⟩
            rcases hval.2.1 v with ⟨tv, htv⟩
            have htu0 : tu = ⟨0, hm_pos⟩ := Fin.ext (by omega)
            have htv0 : tv = ⟨0, hm_pos⟩ := Fin.ext (by omega)
            exact ⟨0, by simp [htu0 ▸ htu], by simp [htv0 ▸ htv]⟩
          · intro ⟨u, hu⟩
            rcases hval.2.1 u with ⟨t, ht⟩
            have ht0 : t = ⟨0, hm_pos⟩ := Fin.ext (by omega)
            have : Nonempty {t : Fin 1 | (⟨u, hu⟩ : {x // x ≠ v₀}) ∈ (td.bag ⟨0, hm_pos⟩).subtype (· ≠ v₀)} :=
              ⟨⟨0, by simp [ht0 ▸ ht]⟩⟩
            exact Connected.mk fun a b => by
              have : a = b := Subtype.ext (Subsingleton.elim a.1 b.1)
              rw [this]
          · intro _
            rw [Finset.card_subtype]
            exact (Finset.card_filter_le _ _).trans (hbc ⟨0, hm_pos⟩)
      · have hm2 : 2 ≤ m := by omega
        have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
        let _ := Classical.decRel td.tree.Adj
        obtain ⟨ℓ, hdeg⟩ := hval.1.exists_vert_degree_one_of_nontrivial
        obtain ⟨p, hp_adj, hp_uniq⟩ := td.tree.degree_eq_one_iff_existsUnique_adj.mp hdeg
        -- Minimality of `m` forbids `td.bag ℓ ⊆ td.bag p`
        have hnot_sub : ¬ td.bag ℓ ⊆ td.bag p := by
          intro hsub
          let ι' := ({ℓ}ᶜ : Set (Fin m))
          have hcard' : Fintype.card ι' = m - 1 := by
            have h1 : Fintype.card {t : Fin m // t ∈ ({ℓ}ᶜ : Set (Fin m))} =
                Fintype.card (Fin m) - Fintype.card {t : Fin m // t = ℓ} := by
              have := Fintype.card_subtype_compl (fun t : Fin m => t = ℓ)
              simp [Set.mem_compl_iff, Set.mem_singleton_iff]
            have h2 : Fintype.card {t : Fin m // t = ℓ} = 1 := Fintype.card_unique
            rw [Fintype.card_fin] at h1
            change Fintype.card {t : Fin m // t ∈ ({ℓ}ᶜ : Set (Fin m))} = m - 1
            omega
          let e : Fin (m - 1) ≃ ι' := (Fintype.equivFinOfCardEq hcard').symm
          let T' : SimpleGraph (Fin (m - 1)) := (td.tree.induce ι').comap e
          have hT'_iso : T' ≃g td.tree.induce ι' :=
            { toEquiv := e, map_rel_iff' := Iff.rfl }
          have hT'_tree : T'.IsTree :=
            (hT'_iso.isTree_iff).mpr (isTree_induce_compl_singleton_of_degree_eq_one hval.1 hdeg)
          let td' : TreeDecomposition H (Fin (m - 1)) :=
            { tree := T', bag := fun t => td.bag (e t).1 }
          have hP_lt : P (m - 1) := by
            refine ⟨by omega, td', ⟨hT'_tree, ?_, ?_, ?_⟩, fun t => hbc (e t).1⟩
            · intro u
              rcases hval.2.1 u with ⟨t, ht⟩
              by_cases htl : t = ℓ
              · exact ⟨e.symm ⟨p, hp_adj.ne.symm⟩, by simpa [td'] using hsub (htl ▸ ht)⟩
              · exact ⟨e.symm ⟨t, htl⟩, by simpa [td'] using ht⟩
            · intro u v huv
              rcases hval.2.2.1 u v huv with ⟨t, hut, hvt⟩
              by_cases htl : t = ℓ
              · exact ⟨e.symm ⟨p, hp_adj.ne.symm⟩,
                  by simpa [td'] using hsub (htl ▸ hut), by simpa [td'] using hsub (htl ▸ hvt)⟩
              · exact ⟨e.symm ⟨t, htl⟩, by simpa [td'] using hut, by simpa [td'] using hvt⟩
            · intro u
              have hnon : ({s : Fin m | u ∈ td.bag s} ∩ {ℓ}ᶜ).Nonempty := by
                rcases hval.2.1 u with ⟨t, ht⟩
                by_cases htl : t = ℓ
                · exact ⟨p, hsub (htl ▸ ht), hp_adj.ne.symm⟩
                · exact ⟨t, ht, htl⟩
              have hconn_i := connected_induce_of_remove_leaf hval.1 hdeg (hval.2.2.2 u) hnon
              let eS : {t : Fin (m - 1) | u ∈ td'.bag t} ≃
                  {x : ι' | x.1 ∈ {s : Fin m | u ∈ td.bag s}} :=
                { toFun := fun x => ⟨e x.1, x.2⟩
                  invFun := fun y => ⟨e.symm y.1, by
                    change u ∈ td.bag (e (e.symm y.1)).1
                    rw [e.apply_symm_apply]
                    exact y.2⟩
                  left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
                  right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
              let isoS : (T'.induce {t : Fin (m - 1) | u ∈ td'.bag t}) ≃g
                  ((td.tree.induce ι').induce {x : ι' | x.1 ∈ {s : Fin m | u ∈ td.bag s}}) :=
                { toEquiv := eS, map_rel_iff' := Iff.rfl }
              exact isoS.connected_iff.mpr hconn_i
          exact Nat.find_min hPex (show m - 1 < m by omega) hP_lt
        obtain ⟨v₀, hv₀ℓ, hv₀p⟩ := Finset.not_subset.mp hnot_sub
        -- `ℓ` is the UNIQUE bag containing `v₀`
        have hv₀_uniq : ∀ t : Fin m, v₀ ∈ td.bag t → t = ℓ := by
          intro t hvt
          by_contra htne
          obtain ⟨q, hq⟩ := hval.1.connected.exists_isPath ℓ t
          have hp_mem : p ∈ q.support := by
            cases q with
            | nil => exact absurd rfl htne
            | cons hadj rest =>
              have hpeq := hp_uniq _ hadj
              subst hpeq
              exact List.mem_cons_of_mem _ rest.start_mem_support
          exact hv₀p (td.mem_bag_of_mem_path hval hv₀ℓ hvt hq hp_mem)
        have hnbr_sub : ∀ u : W, H.Adj v₀ u → u ∈ (td.bag ℓ).erase v₀ := by
          intro u hu
          rcases hval.2.2.1 v₀ u hu with ⟨t, hv₀t, hut⟩
          have htℓ := hv₀_uniq t hv₀t
          exact Finset.mem_erase.mpr ⟨hu.ne.symm, htℓ ▸ hut⟩
        refine ⟨v₀, ?_, ?_⟩
        · have hsub : Finset.univ.filter (H.Adj v₀) ⊆ (td.bag ℓ).erase v₀ := fun u hu =>
            hnbr_sub u (Finset.mem_filter.mp hu).2
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hv₀ℓ] at h1
          have h2 := hbc ℓ
          omega
        · let H' := (elimStep H v₀).induce {u : W | u ≠ v₀}
          let td' : TreeDecomposition H' (Fin m) :=
            { tree := td.tree, bag := fun t => (td.bag t).subtype (· ≠ v₀) }
          refine ⟨m, hm_pos, td', ⟨hval.1, ?_, ?_, ?_⟩, fun t => by
            dsimp only [td']; rw [Finset.card_subtype]; exact (Finset.card_filter_le _ _).trans (hbc t)⟩
          · intro ⟨u, hu⟩
            rcases hval.2.1 u with ⟨t, ht⟩
            exact ⟨t, by simp [td', ht]⟩
          · intro ⟨u, hu⟩ ⟨v, hv⟩ huv
            rcases huv.2.2.2 with hadj | ⟨huv₀, hv₀v⟩
            · rcases hval.2.2.1 u v hadj with ⟨t, hut, hvt⟩
              exact ⟨t, by simp [td', hut], by simp [td', hvt]⟩
            · exact ⟨ℓ, by simp [td', (Finset.mem_erase.mp (hnbr_sub u huv₀.symm)).2],
                by simp [td', (Finset.mem_erase.mp (hnbr_sub v hv₀v)).2]⟩
          · intro ⟨u, hu⟩
            have hset : {t : Fin m | (⟨u, hu⟩ : {x // x ≠ v₀}) ∈ td'.bag t} =
                {t : Fin m | u ∈ td.bag t} := by
              ext t; simp [td']
            rw [hset]
            exact hval.2.2.2 u
    rcases hex_v0 with ⟨v₀, hdeg₀, htw'⟩
    have hcard' : Fintype.card {u : W // u ≠ v₀} = k := by
      have h1 := Fintype.card_subtype_compl (fun u : W => u = v₀)
      have h2 : Fintype.card {u : W // u = v₀} = 1 := Fintype.card_unique
      change Fintype.card {u : W // ¬ u = v₀} = k
      omega
    obtain ⟨π', hπ'⟩ := ih ((elimStep H v₀).induce {u : W | u ≠ v₀}) hcard' htw'
    exact ⟨prependEquiv v₀ π', elimWidth_prepend_le H v₀ π' hdeg₀ hπ'⟩

/-- Bidirectional `Lemma 5` (`def:elim`, `lem:elim`, p. 6): `tw(G) ≤ w ↔ ∃ π, elimWidth(G, π) ≤ w`. -/
theorem hasTreewidthLe_iff_exists_elimWidth_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : ℕ) :
    HasTreewidthLe G w ↔ ∃ π : EliminationOrdering V, elimWidth G π ≤ w :=
  ⟨exists_elimWidth_le_of_hasTreewidthLe, fun ⟨π, hπ⟩ => hasTreewidthLe_of_elimWidth_le G π hπ⟩

/-- Minimum-degree treewidth lower bound (`δ(G) ≤ tw(G)`): a 4-line corollary of `Lemma 5`. -/
theorem minDegree_le_of_hasTreewidthLe {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {d w : ℕ}
    (hmin : ∀ v : V, letI := Classical.decRel G.Adj; d ≤ (Finset.univ.filter (G.Adj v)).card)
    (htw : HasTreewidthLe G w) : d ≤ w := by
  classical
  rcases exists_elimWidth_le_of_hasTreewidthLe htw with ⟨π, hπ⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  let i₀ : Fin (Fintype.card V) := ⟨0, hpos⟩
  have hdeg0 : elimDegree G π i₀ ≤ w :=
    (Finset.le_sup (f := elimDegree G π) (Finset.mem_univ i₀)).trans hπ
  have hle : d ≤ elimDegree G π i₀ := by
    have h0 := hmin (π i₀)
    have hcard_eq : (letI := Classical.decRel G.Adj; (Finset.univ.filter (G.Adj (π i₀))).card) =
        elimDegree G π i₀ := by
      dsimp only [elimDegree, i₀, Fin.val_zero, elimGraph]
      congr 1
    exact hcard_eq ▸ h0
  exact hle.trans hdeg0

/-! ### 4. Summation-Tree Edge Duality, Theorem 13 (Hub Bound) & Main Theorem 1a (Triangle Minor) -/

/-- Underlying undirected tree of a summation tree `T`. -/
def SummationTree.treeGraph {V K : Type*} {I : CouplingInstance V K} {h : K}
    (T : SummationTree I h) : SimpleGraph (Fin T.numNodes) :=
  rootedTreeGraph T.root T.parent

theorem SummationTree.isTree {V K : Type*} {I : CouplingInstance V K} {h : K}
    {T : SummationTree I h} (hT : T.Valid) : T.treeGraph.IsTree :=
  isTree_rootedTreeGraph (by have := hT.1; omega) T.root T.parent hT.2.1 hT.2.2.1

/-- Every valid summation tree has at least one child directly attached to `root`. -/
theorem SummationTree.exists_root_child {V K : Type*} {I : CouplingInstance V K} {h : K}
    {T : SummationTree I h} (hT : T.Valid) :
    ∃ c : { u : Fin T.numNodes // u ≠ T.root }, T.parent c.1 = T.root := by
  have h2 : 2 ≤ T.numNodes := hT.1
  have hex : ∃ u : Fin T.numNodes, u ≠ T.root := by
    by_cases h0 : (⟨0, by omega⟩ : Fin T.numNodes) = T.root
    · exact ⟨⟨1, by omega⟩, fun heq => by
        have := congrArg Fin.val (heq.trans h0.symm); simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  rcases hex with ⟨u, hu⟩
  rcases hT.2.2.1 u with ⟨d, hd⟩
  induction d generalizing u with
  | zero => exact absurd hd hu
  | succ d ih =>
    by_cases hp : T.parent u = T.root
    · exact ⟨⟨u, hu⟩, hp⟩
    · rw [Function.iterate_succ_apply] at hd
      exact ih (T.parent u) hp hd

/-- Every edge of `T.treeGraph` corresponds to a unique non-root child node `c` (`s(c, parent c)`),
whose auxiliary variable lies in the node cliques of BOTH endpoints of the edge. -/
theorem SummationTree.edge_exists_unique_aux {V K : Type*} {I : CouplingInstance V K} {h : K}
    {T : SummationTree I h} (hT : T.Valid) {u v : Fin T.numNodes}
    (hadj : T.treeGraph.Adj u v) :
    ∃! c : { t : Fin T.numNodes // t ≠ T.root }, s(u, v) = s(c.1, T.parent c.1) := by
  rcases hadj.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · refine ⟨⟨u, hu⟩, rfl, fun c hc => Subtype.ext ?_⟩
    rcases Sym2.eq_iff.mp hc with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1.symm
    · exact False.elim (parent_no_two_cycle_of_reaches hT.2.2.1 hu c.2 h2 h1.symm)
  · refine ⟨⟨v, hv⟩, Sym2.eq_swap, fun c hc => Subtype.ext ?_⟩
    rcases Sym2.eq_iff.mp hc with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact False.elim (parent_no_two_cycle_of_reaches hT.2.2.1 hv c.2 h1 h2.symm)
    · exact h2.symm

theorem SummationTree.inNodeClique_of_edge_eq {V K : Type*} {I : CouplingInstance V K}
    {L : PartialSumLifting I} {h : K} {u v : Fin (L.tree h).numNodes}
    {c : { t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root }}
    (heq : s(u, v) = s(c.1, (L.tree h).parent c.1)) :
    inNodeClique I L h u (Sum.inr ⟨h, c⟩) ∧ inNodeClique I L h v (Sum.inr ⟨h, c⟩) := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩⟩
  · exact ⟨⟨rfl, Or.inr rfl⟩, ⟨rfl, Or.inl rfl⟩⟩

theorem liftedGraph_adj_of_inNodeClique {V K : Type*} {I : CouplingInstance V K}
    {L : PartialSumLifting I} {h : K} {t : Fin (L.tree h).numNodes}
    {x y : V ⊕ AuxVar L} (hne : x ≠ y)
    (hx : inNodeClique I L h t x) (hy : inNodeClique I L h t y) :
    (liftedGraph I L).Adj x y :=
  ⟨hne, Or.inr ⟨h, t, hx, hy⟩⟩

/-- Every auxiliary variable set of a single constraint `h` is connected in `liftedGraph I L`. -/
theorem auxSet_connected {V K : Type*} {I : CouplingInstance V K} {L : PartialSumLifting I}
    (hL : L.Valid) (h : K) :
    ((liftedGraph I L).induce {x : V ⊕ AuxVar L | ∃ c, x = Sum.inr ⟨h, c⟩}).Connected := by
  rcases (L.tree h).exists_root_child (hL h) with ⟨c₀, hc₀⟩
  let S : Set (V ⊕ AuxVar L) := {x | ∃ c, x = Sum.inr ⟨h, c⟩}
  have : Nonempty S := ⟨⟨Sum.inr ⟨h, c₀⟩, c₀, rfl⟩⟩
  refine Connected.mk ?_
  have hto : ∀ c : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root },
      ((liftedGraph I L).induce S).Reachable ⟨Sum.inr ⟨h, c⟩, c, rfl⟩ ⟨Sum.inr ⟨h, c₀⟩, c₀, rfl⟩ := by
    intro c
    rcases (hL h).2.2.1 c.1 with ⟨d, hd⟩
    induction d generalizing c with
    | zero => exact absurd hd c.2
    | succ d ih =>
      by_cases hp : (L.tree h).parent c.1 = (L.tree h).root
      · by_cases hcc : c = c₀
        · subst hcc; exact Reachable.refl _
        · have hadj : ((liftedGraph I L).induce S).Adj
              ⟨Sum.inr ⟨h, c⟩, c, rfl⟩ ⟨Sum.inr ⟨h, c₀⟩, c₀, rfl⟩ :=
            liftedGraph_adj_of_inNodeClique
              (fun heq => hcc (by cases heq; rfl))
              (t := (L.tree h).root) ⟨rfl, Or.inr hp⟩ ⟨rfl, Or.inr hc₀⟩
          exact hadj.reachable
      · let c' : { u : Fin (L.tree h).numNodes // u ≠ (L.tree h).root } :=
          ⟨(L.tree h).parent c.1, hp⟩
        have hne_c : c ≠ c' := fun heq =>
          parent_ne_self_of_reaches (hL h).2.2.1 c.2 (congrArg Subtype.val heq.symm)
        have hadj : ((liftedGraph I L).induce S).Adj
            ⟨Sum.inr ⟨h, c⟩, c, rfl⟩ ⟨Sum.inr ⟨h, c'⟩, c', rfl⟩ :=
          liftedGraph_adj_of_inNodeClique
            (fun heq => hne_c (eq_of_heq (Sigma.mk.inj (Sum.inr.inj heq)).2))
            (t := c'.1) ⟨rfl, Or.inr rfl⟩ ⟨rfl, Or.inl rfl⟩
        rw [Function.iterate_succ_apply] at hd
        exact hadj.reachable.trans (ih c' hd)
  rintro ⟨_, c₁, rfl⟩ ⟨_, c₂, rfl⟩
  exact (hto c₁).trans (hto c₂).symm

/-- **Theorem 13 (Hub Lower Bound, `thm:lower`, p. 9):**
For EVERY valid lifting `L`, `hubGraph I` is a minor of `liftedGraph I L`, hence
`HasTreewidthLe (liftedGraph I L) w → HasTreewidthLe (hubGraph I) w`. -/
theorem isMinor_hubGraph_liftedGraph {V K : Type*} (I : CouplingInstance V K)
    (L : PartialSumLifting I) (hL : L.Valid) :
    IsMinor (hubGraph I) (liftedGraph I L) := by
  let branch : V ⊕ K → Set (V ⊕ AuxVar L)
    | Sum.inl v => {Sum.inl v}
    | Sum.inr h => {x | ∃ c, x = Sum.inr ⟨h, c⟩}
  refine ⟨⟨branch⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    cases x with
    | inl v => exact ⟨Sum.inl v, rfl⟩
    | inr h =>
      rcases (L.tree h).exists_root_child (hL h) with ⟨c₀, _⟩
      exact ⟨Sum.inr ⟨h, c₀⟩, c₀, rfl⟩
  · intro x₁ x₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    cases x₁ <;> cases x₂
    · simp only [branch, Set.mem_singleton_iff] at hz₁ hz₂
      exact hne (by cases hz₁.symm.trans hz₂; rfl)
    · simp only [branch, Set.mem_singleton_iff] at hz₁
      rcases hz₂ with ⟨_, h2⟩
      exact absurd (hz₁.symm.trans h2) (by simp)
    · rcases hz₁ with ⟨_, h1⟩
      simp only [branch, Set.mem_singleton_iff] at hz₂
      exact absurd (h1.symm.trans hz₂) (by simp)
    · rcases hz₁ with ⟨_, h1⟩
      rcases hz₂ with ⟨_, h2⟩
      have h' := h1.symm.trans h2
      cases h'
      exact hne rfl
  · intro x
    cases x with
    | inl v =>
      have : Nonempty (branch (Sum.inl v)) := ⟨⟨Sum.inl v, rfl⟩⟩
      exact Connected.mk fun a b => by
        have : a = b := Subtype.ext (a.2.trans b.2.symm)
        rw [this]
    | inr h => exact auxSet_connected hL h
  · intro x₁ x₂ hadj
    cases x₁ with
    | inl u =>
      cases x₂ with
      | inl v =>
        exact ⟨Sum.inl u, rfl, Sum.inl v, rfl, ⟨by intro heq; cases heq; exact I.coreGraph.loopless.irrefl u hadj, Or.inl hadj⟩⟩
      | inr h =>
        rcases hadj with ⟨t, ht_mem, hu_supp⟩
        rcases List.mem_iff_get.mp ht_mem with ⟨i, rfl⟩
        let node := (L.tree h).assign i
        by_cases hroot : node = (L.tree h).root
        · rcases (L.tree h).exists_root_child (hL h) with ⟨c, hc⟩
          exact ⟨Sum.inl u, rfl, Sum.inr ⟨h, c⟩, ⟨c, rfl⟩,
            liftedGraph_adj_of_inNodeClique (by simp) (t := (L.tree h).root)
              ⟨i, hroot, hu_supp⟩ ⟨rfl, Or.inr hc⟩⟩
        · exact ⟨Sum.inl u, rfl, Sum.inr ⟨h, ⟨node, hroot⟩⟩, ⟨⟨node, hroot⟩, rfl⟩,
            liftedGraph_adj_of_inNodeClique (by simp) (t := node)
              ⟨i, rfl, hu_supp⟩ ⟨rfl, Or.inl rfl⟩⟩
    | inr h =>
      cases x₂ with
      | inl v =>
        rcases hadj with ⟨t, ht_mem, hv_supp⟩
        rcases List.mem_iff_get.mp ht_mem with ⟨i, rfl⟩
        let node := (L.tree h).assign i
        by_cases hroot : node = (L.tree h).root
        · rcases (L.tree h).exists_root_child (hL h) with ⟨c, hc⟩
          exact ⟨Sum.inr ⟨h, c⟩, ⟨c, rfl⟩, Sum.inl v, rfl,
            liftedGraph_adj_of_inNodeClique (by simp) (t := (L.tree h).root)
              ⟨rfl, Or.inr hc⟩ ⟨i, hroot, hv_supp⟩⟩
        · exact ⟨Sum.inr ⟨h, ⟨node, hroot⟩⟩, ⟨⟨node, hroot⟩, rfl⟩, Sum.inl v, rfl,
            liftedGraph_adj_of_inNodeClique (by simp) (t := node)
              ⟨rfl, Or.inl rfl⟩ ⟨i, rfl, hv_supp⟩⟩
      | inr _ => exact False.elim hadj

theorem hasTreewidthLe_hubGraph_of_liftedGraph {V K : Type*} {I : CouplingInstance V K}
    {L : PartialSumLifting I} (hL : L.Valid) {w : ℕ}
    (htw : HasTreewidthLe (liftedGraph I L) w) : HasTreewidthLe (hubGraph I) w :=
  hasTreewidthLe_of_isMinor (isMinor_hubGraph_liftedGraph I L hL) htw

/-- Edge-walk connectivity helper inside a summation tree: every auxiliary variable `s_{h, c}`
lying on an edge of a walk `p : (L.tree h).treeGraph.Walk a b` is connected inside the edge-aux
set of `p` to any anchor vertex `x₀` lying in `inNodeClique I L h a` (and if `p` is non-nil,
some edge-aux of `p` lies in `inNodeClique I L h b`). -/
theorem walk_edgeAux_connected {V K : Type*} {I : CouplingInstance V K}
    {L : PartialSumLifting I} (hL : L.Valid) (h : K)
    {a b : Fin (L.tree h).numNodes} (p : (L.tree h).treeGraph.Walk a b)
    {S : Set (V ⊕ AuxVar L)}
    (hS : ∀ c : { t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root },
      s(c.1, (L.tree h).parent c.1) ∈ p.edges → Sum.inr ⟨h, c⟩ ∈ S)
    {x₀ : V ⊕ AuxVar L} (hx₀S : x₀ ∈ S) (hx₀_clique : inNodeClique I L h a x₀) :
    (∀ c : { t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root },
      (hc : s(c.1, (L.tree h).parent c.1) ∈ p.edges) →
      ((liftedGraph I L).induce S).Reachable ⟨Sum.inr ⟨h, c⟩, hS c hc⟩ ⟨x₀, hx₀S⟩) ∧
    ∃ y ∈ S, inNodeClique I L h b y := by
  induction p generalizing x₀ with
  | nil =>
    exact ⟨fun _ hc => by simp at hc, ⟨x₀, hx₀S, hx₀_clique⟩⟩
  | @cons u v w hadj rest ih =>
    rcases (L.tree h).edge_exists_unique_aux (hL h) hadj with ⟨c₁, hc₁_eq, _⟩
    have hc₁_mem : s(c₁.1, (L.tree h).parent c₁.1) ∈ (Walk.cons hadj rest).edges := by
      rw [Walk.edges_cons, ← hc₁_eq]; exact List.mem_cons_self
    have hc₁_S : Sum.inr ⟨h, c₁⟩ ∈ S := hS c₁ hc₁_mem
    have ⟨hc₁_u, hc₁_v⟩ := SummationTree.inNodeClique_of_edge_eq (I := I) (L := L) hc₁_eq
    have hreach_c₁ : ((liftedGraph I L).induce S).Reachable ⟨Sum.inr ⟨h, c₁⟩, hc₁_S⟩ ⟨x₀, hx₀S⟩ := by
      by_cases heq : Sum.inr ⟨h, c₁⟩ = x₀
      · have : (⟨Sum.inr ⟨h, c₁⟩, hc₁_S⟩ : S) = ⟨x₀, hx₀S⟩ := Subtype.ext heq
        rw [this]
      · have hadj_ind : ((liftedGraph I L).induce S).Adj ⟨Sum.inr ⟨h, c₁⟩, hc₁_S⟩ ⟨x₀, hx₀S⟩ :=
          liftedGraph_adj_of_inNodeClique heq hc₁_u hx₀_clique
        exact hadj_ind.reachable
    have hS_rest : ∀ c, s(c.1, (L.tree h).parent c.1) ∈ rest.edges → Sum.inr ⟨h, c⟩ ∈ S :=
      fun c hc => hS c (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ hc)
    obtain ⟨hih_reach, hih_end⟩ := ih hS_rest hc₁_S hc₁_v
    refine ⟨fun c hc => ?_, hih_end⟩
    rw [Walk.edges_cons, List.mem_cons] at hc
    rcases hc with hfirst | hrest
    · have hceq : c = c₁ := by
        rcases (L.tree h).edge_exists_unique_aux (hL h) hadj with ⟨c', _, huniq⟩
        exact (huniq c hfirst.symm).trans (huniq c₁ hc₁_eq).symm
      subst hceq
      exact hreach_c₁
    · exact (hih_reach c hrest).trans hreach_c₁

/-- Tree median path-edge disjointness: for any 3 vertices `t₁, t₂, t₃` in a tree `T` with
median `m`, the unique paths `t₁ → m`, `t₂ → m`, `t₃ → m` have pairwise disjoint edge lists. -/
theorem tree_median_paths_edges_disjoint {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree)
    {t₁ t₂ m : ι} (hm : ∀ p : T.Walk t₁ t₂, p.IsPath → m ∈ p.support)
    {p₁ : T.Walk t₁ m} {p₂ : T.Walk t₂ m} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) :
    ∀ e, e ∈ p₁.edges → e ∉ p₂.edges := by
  classical
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath t₁ t₂
  have hm_q : m ∈ q.support := hm q hq
  have hp₁_eq : p₁ = q.takeUntil m hm_q :=
    (hT.existsUnique_path t₁ m).unique hp₁ (hq.takeUntil hm_q)
  have hp₂_eq : p₂ = (q.dropUntil m hm_q).reverse :=
    (hT.existsUnique_path t₂ m).unique hp₂ (hq.dropUntil hm_q).reverse
  have hnodup : q.edges.Nodup := Walk.edges_nodup_of_support_nodup hq.support_nodup
  have happ : q = (q.takeUntil m hm_q).append (q.dropUntil m hm_q) := (Walk.take_spec q hm_q).symm
  rw [happ, Walk.edges_append] at hnodup
  intro e he₁ he₂
  rw [hp₁_eq] at he₁
  rw [hp₂_eq, Walk.edges_reverse, List.mem_reverse] at he₂
  exact (List.nodup_append.mp hnodup).2.2 e he₁ e he₂ rfl

/-- **Main Theorem 1a (`lem:triangle`, simultaneous multi-constraint triangle minor):**
For ANY `I : CouplingInstance V K` and ANY triple choice `a, b, c : K → V` of 3 distinct variables
per `h : K`, EVERY valid `PartialSumLifting I` contains `triangleOverlayGraph I a b c` as a minor. -/
theorem isMinor_triangleOverlay_liftedGraph {V K : Type*} (I : CouplingInstance V K)
    (a b c : K → V)
    (htriple : ∀ h : K, a h ≠ b h ∧ a h ≠ c h ∧ b h ≠ c h ∧
      varInConstraint I h (a h) ∧ varInConstraint I h (b h) ∧ varInConstraint I h (c h))
    (L : PartialSumLifting I) (hL : L.Valid) :
    IsMinor (triangleOverlayGraph I a b c) (liftedGraph I L) := by
  classical
  -- For each `h`, pick term indices for `a h, b h, c h`, their assigned tree nodes, median `m h`,
  -- and the three unique paths `pA h, pB h, pC h` to `m h`.
  have hterm : ∀ (h : K) (v : V), varInConstraint I h v →
      ∃ i : Fin (I.terms h).length, v ∈ ((I.terms h).get i).supp := by
    intro h v ⟨t, ht, hv⟩
    rcases List.mem_iff_get.mp ht with ⟨i, rfl⟩
    exact ⟨i, hv⟩
  let iA : ∀ h : K, Fin (I.terms h).length := fun h => (hterm h (a h) (htriple h).2.2.2.1).choose
  let iB : ∀ h : K, Fin (I.terms h).length := fun h => (hterm h (b h) (htriple h).2.2.2.2.1).choose
  let iC : ∀ h : K, Fin (I.terms h).length := fun h => (hterm h (c h) (htriple h).2.2.2.2.2).choose
  let tA : ∀ h : K, Fin (L.tree h).numNodes := fun h => (L.tree h).assign (iA h)
  let tB : ∀ h : K, Fin (L.tree h).numNodes := fun h => (L.tree h).assign (iB h)
  let tC : ∀ h : K, Fin (L.tree h).numNodes := fun h => (L.tree h).assign (iC h)
  let med : ∀ h : K, Fin (L.tree h).numNodes := fun h =>
    (exists_tree_median ((L.tree h).isTree (hL h)) (tA h) (tB h) (tC h)).choose
  have hmed : ∀ h : K,
      (∀ p : (L.tree h).treeGraph.Walk (tA h) (tB h), p.IsPath → med h ∈ p.support) ∧
      (∀ p : (L.tree h).treeGraph.Walk (tB h) (tC h), p.IsPath → med h ∈ p.support) ∧
      (∀ p : (L.tree h).treeGraph.Walk (tA h) (tC h), p.IsPath → med h ∈ p.support) := fun h =>
    (exists_tree_median ((L.tree h).isTree (hL h)) (tA h) (tB h) (tC h)).choose_spec
  let pA : ∀ h : K, (L.tree h).treeGraph.Path (tA h) (med h) := fun h =>
    ⟨(((L.tree h).isTree (hL h)).connected.exists_isPath (tA h) (med h)).choose,
     (((L.tree h).isTree (hL h)).connected.exists_isPath (tA h) (med h)).choose_spec⟩
  let pB : ∀ h : K, (L.tree h).treeGraph.Path (tB h) (med h) := fun h =>
    ⟨(((L.tree h).isTree (hL h)).connected.exists_isPath (tB h) (med h)).choose,
     (((L.tree h).isTree (hL h)).connected.exists_isPath (tB h) (med h)).choose_spec⟩
  let pC : ∀ h : K, (L.tree h).treeGraph.Path (tC h) (med h) := fun h =>
    ⟨(((L.tree h).isTree (hL h)).connected.exists_isPath (tC h) (med h)).choose,
     (((L.tree h).isTree (hL h)).connected.exists_isPath (tC h) (med h)).choose_spec⟩
  let branch : V → Set (V ⊕ AuxVar L) := fun v =>
    {x | x = Sum.inl v ∨
      ∃ (h : K) (u : { t : Fin (L.tree h).numNodes // t ≠ (L.tree h).root }),
        x = Sum.inr ⟨h, u⟩ ∧
        ((v = a h ∧ s(u.1, (L.tree h).parent u.1) ∈ (pA h).1.edges) ∨
         (v = b h ∧ s(u.1, (L.tree h).parent u.1) ∈ (pB h).1.edges) ∨
         (v = c h ∧ s(u.1, (L.tree h).parent u.1) ∈ (pC h).1.edges))}
  refine ⟨⟨branch⟩, ?_, ?_, ?_, ?_⟩
  · intro v; exact ⟨Sum.inl v, Or.inl rfl⟩
  · intro v₁ v₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases hx₁ with rfl | ⟨h₁, u₁, rfl, hcase₁⟩
    · rcases hx₂ with h2 | ⟨_, _, h2, _⟩
      · exact hne (by cases h2; rfl)
      · exact absurd h2 (by simp)
    · rcases hx₂ with h2 | ⟨h₂, u₂, heq, hcase₂⟩
      · exact absurd h2 (by simp)
      · cases heq
        have hdisjAB := tree_median_paths_edges_disjoint ((L.tree h₁).isTree (hL h₁))
          (hmed h₁).1 (pA h₁).2 (pB h₁).2
        have hdisjBC := tree_median_paths_edges_disjoint ((L.tree h₁).isTree (hL h₁))
          (hmed h₁).2.1 (pB h₁).2 (pC h₁).2
        have hdisjAC := tree_median_paths_edges_disjoint ((L.tree h₁).isTree (hL h₁))
          (hmed h₁).2.2 (pA h₁).2 (pC h₁).2
        rcases hcase₁ with ⟨rfl, e₁⟩ | ⟨rfl, e₁⟩ | ⟨rfl, e₁⟩ <;>
          rcases hcase₂ with ⟨h2, e₂⟩ | ⟨h2, e₂⟩ | ⟨h2, e₂⟩
        · exact hne h2.symm
        · exact hdisjAB _ e₁ e₂
        · exact hdisjAC _ e₁ e₂
        · exact hdisjAB _ e₂ e₁
        · exact hne h2.symm
        · exact hdisjBC _ e₁ e₂
        · exact hdisjAC _ e₂ e₁
        · exact hdisjBC _ e₂ e₁
        · exact hne h2.symm
  · intro v
    have hv0 : Sum.inl v ∈ branch v := Or.inl rfl
    have : Nonempty (branch v) := ⟨⟨Sum.inl v, hv0⟩⟩
    refine Connected.mk ?_
    have hto : ∀ (x : V ⊕ AuxVar L) (hx : x ∈ branch v),
        ((liftedGraph I L).induce (branch v)).Reachable ⟨x, hx⟩ ⟨Sum.inl v, hv0⟩ := by
      intro x hx
      rcases hx with rfl | ⟨h, u, rfl, hcase⟩
      · exact Reachable.refl _
      · rcases hcase with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
        · have hcl : inNodeClique I L h (tA h) (Sum.inl (a h)) :=
            ⟨iA h, rfl, (hterm h (a h) (htriple h).2.2.2.1).choose_spec⟩
          exact (walk_edgeAux_connected hL h (pA h).1
            (fun u' hu' => Or.inr ⟨h, u', rfl, Or.inl ⟨rfl, hu'⟩⟩) hv0 hcl).1 u he
        · have hcl : inNodeClique I L h (tB h) (Sum.inl (b h)) :=
            ⟨iB h, rfl, (hterm h (b h) (htriple h).2.2.2.2.1).choose_spec⟩
          exact (walk_edgeAux_connected hL h (pB h).1
            (fun u' hu' => Or.inr ⟨h, u', rfl, Or.inr (Or.inl ⟨rfl, hu'⟩)⟩) hv0 hcl).1 u he
        · have hcl : inNodeClique I L h (tC h) (Sum.inl (c h)) :=
            ⟨iC h, rfl, (hterm h (c h) (htriple h).2.2.2.2.2).choose_spec⟩
          exact (walk_edgeAux_connected hL h (pC h).1
            (fun u' hu' => Or.inr ⟨h, u', rfl, Or.inr (Or.inr ⟨rfl, hu'⟩)⟩) hv0 hcl).1 u he
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    exact (hto x₁ hx₁).trans (hto x₂ hx₂).symm
  · intro u v ⟨huv_ne, hkind⟩
    rcases hkind with hcore | ⟨h, hu_abc, hv_abc⟩
    · exact ⟨Sum.inl u, Or.inl rfl, Sum.inl v, Or.inl rfl, ⟨by intro heq; cases heq; exact huv_ne rfl, Or.inl hcore⟩⟩
    · have hclA : inNodeClique I L h (tA h) (Sum.inl (a h)) :=
        ⟨iA h, rfl, (hterm h (a h) (htriple h).2.2.2.1).choose_spec⟩
      have hhitA : ∃ y ∈ branch (a h), inNodeClique I L h (med h) y :=
        (walk_edgeAux_connected hL h (pA h).1
          (fun u' hu' => Or.inr ⟨h, u', rfl, Or.inl ⟨rfl, hu'⟩⟩) (Or.inl rfl) hclA).2
      have hclB : inNodeClique I L h (tB h) (Sum.inl (b h)) :=
        ⟨iB h, rfl, (hterm h (b h) (htriple h).2.2.2.2.1).choose_spec⟩
      have hhitB : ∃ y ∈ branch (b h), inNodeClique I L h (med h) y :=
        (walk_edgeAux_connected hL h (pB h).1
          (fun u' hu' => Or.inr ⟨h, u', rfl, Or.inr (Or.inl ⟨rfl, hu'⟩)⟩) (Or.inl rfl) hclB).2
      have hclC : inNodeClique I L h (tC h) (Sum.inl (c h)) :=
        ⟨iC h, rfl, (hterm h (c h) (htriple h).2.2.2.2.2).choose_spec⟩
      have hhitC : ∃ y ∈ branch (c h), inNodeClique I L h (med h) y :=
        (walk_edgeAux_connected hL h (pC h).1
          (fun u' hu' => Or.inr ⟨h, u', rfl, Or.inr (Or.inr ⟨rfl, hu'⟩)⟩) (Or.inl rfl) hclC).2
      have hhit : ∀ w : V, (w = a h ∨ w = b h ∨ w = c h) →
          ∃ y ∈ branch w, inNodeClique I L h (med h) y := by
        intro w hw
        rcases hw with rfl | rfl | rfl
        · exact hhitA
        · exact hhitB
        · exact hhitC
      rcases hhit u hu_abc with ⟨yu, hyu_b, hyu_cl⟩
      rcases hhit v hv_abc with ⟨yv, hyv_b, hyv_cl⟩
      have hy_ne : yu ≠ yv := by
        intro heq
        subst heq
        -- Disjointness of `branch u` and `branch v` for `u ≠ v`
        have hdisjAB := tree_median_paths_edges_disjoint ((L.tree h).isTree (hL h))
          (hmed h).1 (pA h).2 (pB h).2
        have hdisjBC := tree_median_paths_edges_disjoint ((L.tree h).isTree (hL h))
          (hmed h).2.1 (pB h).2 (pC h).2
        have hdisjAC := tree_median_paths_edges_disjoint ((L.tree h).isTree (hL h))
          (hmed h).2.2 (pA h).2 (pC h).2
        rcases hyu_b with rfl | ⟨h₁, u₁, rfl, h1⟩
        · rcases hyv_b with h2 | ⟨_, _, h2, _⟩
          · exact huv_ne (by cases h2; rfl)
          · exact absurd h2 (by simp)
        · rcases hyv_b with h2 | ⟨h₂, u₂, heq2, h2⟩
          · exact absurd h2 (by simp)
          · cases heq2
            have hdisjAB' := tree_median_paths_edges_disjoint ((L.tree h₁).isTree (hL h₁))
              (hmed h₁).1 (pA h₁).2 (pB h₁).2
            have hdisjBC' := tree_median_paths_edges_disjoint ((L.tree h₁).isTree (hL h₁))
              (hmed h₁).2.1 (pB h₁).2 (pC h₁).2
            have hdisjAC' := tree_median_paths_edges_disjoint ((L.tree h₁).isTree (hL h₁))
              (hmed h₁).2.2 (pA h₁).2 (pC h₁).2
            rcases h1 with ⟨rfl, e₁⟩ | ⟨rfl, e₁⟩ | ⟨rfl, e₁⟩ <;>
              rcases h2 with ⟨h2', e₂⟩ | ⟨h2', e₂⟩ | ⟨h2', e₂⟩
            · exact huv_ne h2'.symm
            · exact hdisjAB' _ e₁ e₂
            · exact hdisjAC' _ e₁ e₂
            · exact hdisjAB' _ e₂ e₁
            · exact huv_ne h2'.symm
            · exact hdisjBC' _ e₁ e₂
            · exact hdisjAC' _ e₂ e₁
            · exact hdisjBC' _ e₂ e₁
            · exact huv_ne h2'.symm
      exact ⟨yu, hyu_b, yv, hyv_b, liftedGraph_adj_of_inNodeClique hy_ne hyu_cl hyv_cl⟩

theorem hasTreewidthLe_triangleOverlay_of_liftedGraph {V K : Type*} (I : CouplingInstance V K)
    (a b c : K → V)
    (htriple : ∀ h : K, a h ≠ b h ∧ a h ≠ c h ∧ b h ≠ c h ∧
      varInConstraint I h (a h) ∧ varInConstraint I h (b h) ∧ varInConstraint I h (c h))
    (L : PartialSumLifting I) (hL : L.Valid) {w : ℕ}
    (htw : HasTreewidthLe (liftedGraph I L) w) :
    HasTreewidthLe (triangleOverlayGraph I a b c) w :=
  hasTreewidthLe_of_isMinor (isMinor_triangleOverlay_liftedGraph I a b c htriple L hL) htw

/-- Every `linearTerm v c` satisfies `PolyTerm.Valid`. -/
theorem linearTerm_valid {V : Type*} (v : V) (c : ℝ := 1) : (linearTerm v c).Valid := by
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have huv : u = v := Finset.mem_singleton.mp hu
    dsimp only [linearTerm]
    cases Classical.propDecidable (u = v) with
    | isTrue _ => exact Nat.zero_lt_one
    | isFalse h => exact absurd huv h
  · have huv : u ≠ v := fun h => hu (Finset.mem_singleton.mpr h)
    dsimp only [linearTerm]
    cases Classical.propDecidable (u = v) with
    | isTrue h => exact absurd h huv
    | isFalse _ => rfl

/-- Helper: a `CouplingInstance` whose constraints are nonempty lists of `linearTerm`s is `Valid`. -/
theorem couplingInstance_valid_of_linear {V K : Type*} (I : CouplingInstance V K)
    (hne : ∀ h : K, I.terms h ≠ [])
    (hlin : ∀ (h : K), ∀ t ∈ I.terms h, ∃ (v : V) (c : ℝ), t = linearTerm v c) :
    I.Valid := by
  refine ⟨hne, fun h t ht => ?_, fun h t ht u hu v hv huv => ?_⟩
  · rcases hlin h t ht with ⟨v, c, rfl⟩
    exact linearTerm_valid v c
  · rcases hlin h t ht with ⟨w, c, rfl⟩
    have huw : u = w := Finset.mem_singleton.mp hu
    have hvw : v = w := Finset.mem_singleton.mp hv
    exact absurd (huw.trans hvw.symm) huv

end

end LiftedTreewidth
