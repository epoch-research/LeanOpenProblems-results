/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Potential

/-!
# Krivelevich's DFS Cycle Theorem, Check 1, and Locally Sparse Core Destruction

This module formalizes Theorem 1 of Krivelevich (`1609.06851`):
if `|V(G)| > k₀` and `|N_G(W) \ W| ≥ t ≥ 2` for every subset `W` with `(k₀ + 1)/2 ≤ |W| ≤ k₀`,
then `G` contains a simple cycle of length at least `t + 1`.

From this single DFS theorem we obtain BOTH:
1. **Check 1 (`sublinearExpander_long_cycle`)**: Every `s₀`-robust `ε`-sublinear expander on
   `m ≥ 2^20` vertices contains a simple cycle of length `≥ m / (256 * (Nat.log 2 m + 6)^2) + 1`.
2. **Locally Sparse Core Destruction (`hasCycleEdgeDecomp_of_locally_sparse`)**: Every subgraph
   `G'` of a graph `G` satisfying `e_G(S) < 2 |S|` for all `|S| ≤ L₀` (`L₀ ≥ 24`) decomposes
   into at most `G'.edgeFinset.card / (L₀ / 6) + 15 * |V|` cycles and single edges.
-/

open SimpleGraph

namespace Erdos184Proof

/- Cycle Closing Helpers -/

/-- Closing a simple path `p : G.Walk v u` of length `≥ 2` with an edge `h : G.Adj u v` yields
a simple cycle of length `p.length + 1`. -/
lemma cons_isCycle_of_isPath_of_two_le_length {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk v u} (hp : p.IsPath) (hlen : 2 ≤ p.length) (h : G.Adj u v) :
    (Walk.cons h p).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hp, fun hmem ↦ ?_⟩
  have hadj_sub : p.toSubgraph.Adj u v := Walk.adj_toSubgraph_iff_mem_edges.mpr hmem
  obtain ⟨i, hsym, hi_lt⟩ := p.toSubgraph_adj_iff.mp hadj_sub
  rw [Sym2.eq_iff] at hsym
  cases hsym with
  | inl h =>
    have hi_end : i = p.length := by
      apply hp.getVert_injOn (by change i ≤ p.length; omega) (by change p.length ≤ p.length; omega)
      simpa using h.1
    omega
  | inr h =>
    have hi_zero : i = 0 := by
      apply hp.getVert_injOn (by change i ≤ p.length; omega) (by change 0 ≤ p.length; omega)
      simpa using h.1
    have hi1_end : i + 1 = p.length := by
      apply hp.getVert_injOn (by change i + 1 ≤ p.length; omega)
        (by change p.length ≤ p.length; omega)
      simpa using h.2
    omega

open scoped Classical in
/-- Deleting the spanning graph of a simple cycle walk `c` decreases `edgeFinset.card`
by `c.length`. -/
lemma card_edgeFinset_sdiff_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    (G \ c.toSubgraph.spanningCoe).edgeFinset.card + c.length = G.edgeFinset.card := by
  let C := c.toSubgraph.spanningCoe
  have hle : C ≤ G := fun a b hab ↦ c.toSubgraph.adj_sub hab
  have hsub : C.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hle
  have hsdiff : (G \ C).edgeFinset = G.edgeFinset \ C.edgeFinset := by
    ext e
    induction e with
    | h a b =>
      simp [C]
  have hC_card : C.edgeFinset.card = c.length := by
    have heq : C.edgeFinset = c.edges.toFinset := by
      ext e
      induction e with
      | h a b =>
        simp [C]
    rw [heq, List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  rw [hsdiff, ← hC_card]
  exact Finset.card_sdiff_add_card_eq_card hsub

/- Abstract Rooted DFS Tree (`RTree`) -/

/-- Abstract finite rooted tree on vertex type `V`. -/
inductive RTree (V : Type*) : Type _
  | node (root : V) (children : List (RTree V)) : RTree V

namespace RTree

/-- Root vertex of an `RTree`. -/
@[simp]
def root {V : Type*} : RTree V → V
  | node r _ => r

/-- Direct children subtrees of an `RTree`. -/
@[simp]
def children {V : Type*} : RTree V → List (RTree V)
  | node _ cs => cs

/-- Preorder list of all vertices in an `RTree`. -/
@[simp]
def verts {V : Type*} : RTree V → List V
  | node r cs => r :: cs.flatMap verts

lemma root_mem_verts {V : Type*} (t : RTree V) : t.root ∈ t.verts := by
  cases t
  simp

/-- Validity of `t` as a DFS tree in `G`:
1. Every child root is adjacent to the parent root in `G`;
2. `t.verts` is duplicate-free;
3. Pairwise distinct sibling subtrees at every node have NO `G`-edges between them. -/
def IsDFSTree {V : Type*} (G : SimpleGraph V) : RTree V → Prop
  | node r cs =>
      (∀ c ∈ cs, G.Adj r c.root ∧ IsDFSTree G c) ∧
      (r :: cs.flatMap verts).Nodup ∧
      cs.Pairwise (fun c₁ c₂ ↦ ∀ x ∈ c₁.verts, ∀ y ∈ c₂.verts, ¬ G.Adj x y)

@[simp]
lemma isDFSTree_node {V : Type*} (G : SimpleGraph V) (r : V) (cs : List (RTree V)) :
    IsDFSTree G (node r cs) ↔
      (∀ c ∈ cs, G.Adj r c.root ∧ IsDFSTree G c) ∧
      (r :: cs.flatMap verts).Nodup ∧
      cs.Pairwise (fun c₁ c₂ ↦ ∀ x ∈ c₁.verts, ∀ y ∈ c₂.verts, ¬ G.Adj x y) := by
  conv_lhs => unfold IsDFSTree

lemma pairwise_disjoint_symm_lookup {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {cs : List α} (hp : cs.Pairwise R)
    {c₁ c₂ : α} (h1 : c₁ ∈ cs) (h2 : c₂ ∈ cs) (hne : c₁ ≠ c₂) : R c₁ c₂ := by
  induction cs with
  | nil => cases h1
  | cons a rest ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · exact (hne rfl).elim
    · exact hp.1 c₂ h2'
    · exact hsym c₂ c₁ (hp.1 c₁ h1')
    · exact ih hp.2 h1' h2'

/-- `t.verts.Nodup` extracted from `IsDFSTree`. -/
lemma IsDFSTree.verts_nodup {V : Type*} {G : SimpleGraph V} {t : RTree V}
    (ht : t.IsDFSTree G) : t.verts.Nodup := by
  cases t with
  | node r cs =>
    rw [isDFSTree_node] at ht
    simp only [verts]
    exact ht.2.1

/-- Existence of a closed DFS tree rooted at `r` inside `avail` (`r ∉ avail`),
proved by a single strong induction on `avail.card`. -/
lemma exists_dfs_tree {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (n : ℕ) (avail : Finset V), avail.card ≤ n → ∀ r : V, r ∉ avail →
      ∃ t : RTree V,
        t.root = r ∧
        t.IsDFSTree G ∧
        (∀ x ∈ t.verts, x = r ∨ x ∈ avail) ∧
        (∀ x ∈ t.verts, ∀ y ∈ avail, y ∉ t.verts → ¬ G.Adj x y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro avail havail r hr_not
    by_cases hex : ∃ u ∈ avail, G.Adj r u
    · obtain ⟨u, hu_avail, hadj_ru⟩ := hex
      have hcard1 : (avail.erase u).card < n := by
        have := Finset.card_erase_lt_of_mem hu_avail
        omega
      obtain ⟨c₁, hc₁_root, hc₁_dfs, hc₁_sub, hc₁_closed⟩ :=
        ih (avail.erase u).card hcard1 (avail.erase u) le_rfl u (Finset.notMem_erase u avail)
      have hc₁_in_avail : ∀ x ∈ c₁.verts, x ∈ avail := by
        intro x hx
        rcases hc₁_sub x hx with rfl | hx_er
        · exact hc₁_root ▸ hu_avail
        · exact Finset.mem_of_mem_erase hx_er
      let avail' := avail \ c₁.verts.toFinset
      have hu_mem_c₁ : u ∈ c₁.verts := hc₁_root ▸ c₁.root_mem_verts
      have hcard2 : avail'.card < n := by
        have hlt : avail'.card < avail.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, fun hEq ↦ ?_⟩
          have hu_in : u ∈ avail' := hEq ▸ hu_avail
          simp [avail', hu_mem_c₁] at hu_in
        omega
      have hr_not' : r ∉ avail' := fun hr' ↦ hr_not (Finset.sdiff_subset hr')
      obtain ⟨t₂, ht₂_root, ht₂_dfs, ht₂_sub, ht₂_closed⟩ :=
        ih avail'.card hcard2 avail' le_rfl r hr_not'
      cases t₂ with
      | node r₂ cs_rest =>
        simp only [root] at ht₂_root
        subst r₂
        rw [isDFSTree_node] at ht₂_dfs
        simp only [verts] at ht₂_sub ht₂_closed
        rcases ht₂_dfs with ⟨hcs_adj, hrest_nodup, hcs_pair⟩
        have hc₁_nodup : c₁.verts.Nodup := hc₁_dfs.verts_nodup
        have hr_not_c₁ : r ∉ c₁.verts := fun hrc ↦ hr_not (hc₁_in_avail r hrc)
        have hr_not_rest : r ∉ cs_rest.flatMap verts := (List.nodup_cons.mp hrest_nodup).1
        have hrest_nd : (cs_rest.flatMap verts).Nodup := (List.nodup_cons.mp hrest_nodup).2
        refine ⟨node r (c₁ :: cs_rest), rfl, ?_, ?_, ?_⟩
        · rw [isDFSTree_node]
          refine ⟨?_, ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc_rest
            · exact ⟨hc₁_root.symm ▸ hadj_ru, hc₁_dfs⟩
            · exact hcs_adj c hc_rest
          · rw [List.flatMap_cons, List.nodup_cons]
            refine ⟨fun hmem ↦ ?_, List.nodup_append.mpr ⟨hc₁_nodup, hrest_nd, ?_⟩⟩
            · rcases List.mem_append.mp hmem with h1 | h2
              · exact hr_not_c₁ h1
              · exact hr_not_rest h2
            · intro x hx1 y hy2 hxy
              subst hxy
              have hx_sub := ht₂_sub x (List.mem_cons_of_mem r hy2)
              rcases hx_sub with rfl | hx_av'
              · exact hr_not_c₁ hx1
              · simp [avail', hx1] at hx_av'
          · rw [List.pairwise_cons]
            refine ⟨fun c₂ hc₂ x hx y hy hadj ↦ ?_, hcs_pair⟩
            have hy_flat : y ∈ cs_rest.flatMap verts := List.mem_flatMap.mpr ⟨c₂, hc₂, hy⟩
            have hy_sub := ht₂_sub y (List.mem_cons_of_mem r hy_flat)
            rcases hy_sub with rfl | hy_av'
            · exact hr_not_rest hy_flat
            · simp only [avail', Finset.mem_sdiff, List.mem_toFinset] at hy_av'
              have hy_ne_u : y ≠ u := fun hEq ↦ hy_av'.2 (hEq ▸ hu_mem_c₁)
              exact hc₁_closed x hx y (Finset.mem_erase.mpr ⟨hy_ne_u, hy_av'.1⟩) hy_av'.2 hadj
        · intro x hx
          simp only [verts, List.flatMap_cons] at hx
          rcases List.mem_cons.mp hx with rfl | hx_app
          · exact Or.inl rfl
          · rcases List.mem_append.mp hx_app with hx1 | hx2
            · exact Or.inr (hc₁_in_avail x hx1)
            · rcases ht₂_sub x (List.mem_cons_of_mem r hx2) with rfl | hx_av'
              · exact Or.inl rfl
              · exact Or.inr (Finset.sdiff_subset hx_av')
        · intro x hx y hy_avail hy_not
          simp only [verts, List.flatMap_cons] at hx hy_not
          have hy_not_c₁ : y ∉ c₁.verts := fun hy1 ↦
            hy_not (List.mem_cons_of_mem r (List.mem_append_left _ hy1))
          have hy_av' : y ∈ avail' := by
            simp [avail', hy_avail, hy_not_c₁]
          have hy_not_t₂ : y ∉ r :: cs_rest.flatMap verts := by
            intro hy2
            rcases List.mem_cons.mp hy2 with rfl | hy_rest
            · exact hy_not List.mem_cons_self
            · exact hy_not (List.mem_cons_of_mem r (List.mem_append_right _ hy_rest))
          rcases List.mem_cons.mp hx with rfl | hx_app
          · exact ht₂_closed x List.mem_cons_self y hy_av' hy_not_t₂
          · rcases List.mem_append.mp hx_app with hx1 | hx2
            · have hy_ne_u : y ≠ u := fun hEq ↦ hy_not_c₁ (hEq ▸ hu_mem_c₁)
              exact hc₁_closed x hx1 y (Finset.mem_erase.mpr ⟨hy_ne_u, hy_avail⟩) hy_not_c₁
            · exact ht₂_closed x (List.mem_cons_of_mem r hx2) y hy_av' hy_not_t₂
    · push Not at hex
      refine ⟨node r [], rfl, ?_, ?_, ?_⟩
      · simp [isDFSTree_node]
      · intro x hx
        simp only [verts, List.flatMap_nil, List.mem_singleton] at hx
        exact Or.inl hx
      · intro x hx y hy _
        simp only [verts, List.flatMap_nil, List.mem_singleton] at hx
        subst hx
        exact hex y hy

/-- Walk inside `t` from `t.root` to any vertex `x ∈ t.verts`, proved by strong induction
on `t.verts.length`. -/
lemma IsDFSTree.exists_path_from_root {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) (t : RTree V), t.verts.length ≤ n → t.IsDFSTree G →
      ∀ {x : V}, x ∈ t.verts →
        ∃ p : G.Walk t.root x, p.IsPath ∧ ∀ z ∈ p.support, z ∈ t.verts := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t hlen ht x hx
    cases t with
    | node r cs =>
      rw [isDFSTree_node] at ht
      simp only [root, verts] at hlen hx ⊢
      rcases ht with ⟨hcs_adj, hnodup, _⟩
      rcases List.mem_cons.mp hx with rfl | hx_flat
      · refine ⟨Walk.nil, Walk.IsPath.nil, ?_⟩
        intro z hz
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst hz
        exact List.mem_cons_self
      · obtain ⟨c, hc_mem, hxc⟩ := List.mem_flatMap.mp hx_flat
        obtain ⟨hadj_rc, hc_dfs⟩ := hcs_adj c hc_mem
        have hc_len_lt : c.verts.length < n := by
          have hsub : c.verts.length ≤ (cs.flatMap verts).length := by
            obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp hc_mem
            rw [hl, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append]
            omega
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨p, hp_path, hp_sub⟩ := ih c.verts.length hc_len_lt c le_rfl hc_dfs hxc
        have hr_not_c : r ∉ c.verts := by
          intro hrc
          exact (List.nodup_cons.mp hnodup).1 (List.mem_flatMap.mpr ⟨c, hc_mem, hrc⟩)
        have hr_not_p : r ∉ p.support := fun hrp ↦ hr_not_c (hp_sub r hrp)
        refine ⟨Walk.cons hadj_rc p, hp_path.cons hr_not_p, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzp
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem r (List.mem_flatMap.mpr ⟨c, hc_mem, hp_sub z hzp⟩)

/-- Greedy sublist lemma for Proposition 2.1. -/
lemma exists_sublist_sum_in_range {α : Type*} (L : List α) (f : α → ℕ) (k₀ : ℕ)
    (hk₀ : 1 ≤ k₀)
    (hsum : k₀ ≤ (L.map f).sum)
    (hsmall : ∀ a ∈ L, f a < (k₀ + 1) / 2) :
    ∃ X : List α, X.Sublist L ∧ (k₀ + 1) / 2 ≤ (X.map f).sum ∧ (X.map f).sum ≤ k₀ := by
  induction L with
  | nil =>
    simp at hsum
    omega
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have ha_lt : f a < (k₀ + 1) / 2 := hsmall a List.mem_cons_self
    by_cases hrest_ge : k₀ ≤ (rest.map f).sum
    · obtain ⟨X, hX_sub, hX_lo, hX_hi⟩ :=
        ih hrest_ge (fun b hb ↦ hsmall b (List.mem_cons_of_mem a hb))
      exact ⟨X, List.Sublist.cons a hX_sub, hX_lo, hX_hi⟩
    · by_cases hrest_mid : (k₀ + 1) / 2 ≤ (rest.map f).sum
      · exact ⟨rest, List.Sublist.cons a (List.Sublist.refl rest), hrest_mid, by omega⟩
      · refine ⟨a :: rest, List.Sublist.refl _, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons]; omega
        · simp only [List.map_cons, List.sum_cons]; omega

lemma length_flatMap_verts {V : Type*} (X : List (RTree V)) :
    (X.flatMap verts).length = (X.map (fun c ↦ c.verts.length)).sum := by
  induction X with
  | nil => simp
  | cons c rest ih =>
    simp [List.flatMap_cons, List.length_append, ih]

lemma nodup_sublist_flatMap {V : Type*} {X cs : List (RTree V)}
    (hsub : X.Sublist cs) (hnd : (cs.flatMap verts).Nodup) :
    (X.flatMap verts).Nodup := by
  have hsub_flat : (X.flatMap verts).Sublist (cs.flatMap verts) := by
    clear hnd
    induction hsub with
    | slnil => simp
    | cons a _ ih =>
      rw [List.flatMap_cons]
      exact List.Sublist.append (List.nil_sublist _) ih
    | cons_cons a _ ih =>
      rw [List.flatMap_cons, List.flatMap_cons]
      exact List.Sublist.append (List.Sublist.refl _) ih
  exact hsub_flat.nodup hnd

/-- **Combined Proposition 2.1 + 2.2 on `RTree`** (`1609.06851`):
Finds a vertex `v ∈ t.verts`, ancestor path `P : G.Walk t.root v`, and child sublist `X`
whose union of vertices `W = X.flatMap verts` has `(k₀ + 1)/2 ≤ W.length ≤ k₀` and has ALL
its `t.verts \ W` neighbors inside `P.support`. -/
lemma dfs_tree_subtree_window {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ (n : ℕ) (t : RTree V), t.verts.length ≤ n → t.IsDFSTree G →
      ∀ {k₀ : ℕ}, 1 ≤ k₀ → k₀ < t.verts.length →
        ∃ (v : V) (P : G.Walk t.root v) (X : List (RTree V)),
          let W := X.flatMap verts
          P.IsPath ∧
          W.Nodup ∧
          (∀ x ∈ W, x ∈ t.verts) ∧
          (∀ z ∈ P.support, z ∈ t.verts ∧ z ∉ W) ∧
          (k₀ + 1) / 2 ≤ W.length ∧
          W.length ≤ k₀ ∧
          (∀ c ∈ X, G.Adj v c.root ∧ c.IsDFSTree G) ∧
          (∀ w ∈ W, ∀ z ∈ t.verts, z ∉ W → G.Adj w z → z ∈ P.support) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t hlen ht k₀ hk₀ hgt
    cases t with
    | node r cs =>
      rw [isDFSTree_node] at ht
      simp only [root, verts] at hlen hgt ⊢
      rcases ht with ⟨hcs_adj, hnodup, hcs_pair⟩
      have hr_not_flat : r ∉ cs.flatMap verts := (List.nodup_cons.mp hnodup).1
      have hflat_nodup : (cs.flatMap verts).Nodup := (List.nodup_cons.mp hnodup).2
      have hpair_sym : ∀ c₁ c₂ : RTree V,
          (∀ x ∈ c₁.verts, ∀ y ∈ c₂.verts, ¬ G.Adj x y) →
          (∀ x ∈ c₂.verts, ∀ y ∈ c₁.verts, ¬ G.Adj x y) :=
        fun _ _ h x hx y hy hadj ↦ h y hy x hx hadj.symm
      by_cases hbig : ∃ c ∈ cs, k₀ < c.verts.length
      · obtain ⟨c, hc_mem, hc_gt⟩ := hbig
        obtain ⟨hadj_rc, hc_dfs⟩ := hcs_adj c hc_mem
        have hc_len_lt : c.verts.length < n := by
          have hsub : c.verts.length ≤ (cs.flatMap verts).length := by
            obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp hc_mem
            rw [hl, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append]
            omega
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨v, P, X, hP_path, hW_nd, hW_sub_c, hP_in_c, hW_lo, hW_hi, hX_adj, hW_nbr⟩ :=
          ih c.verts.length hc_len_lt c le_rfl hc_dfs hk₀ hc_gt
        have hr_not_c : r ∉ c.verts := fun hrc ↦
          hr_not_flat (List.mem_flatMap.mpr ⟨c, hc_mem, hrc⟩)
        have hr_not_P : r ∉ P.support := fun hrP ↦ hr_not_c (hP_in_c r hrP).1
        have hr_not_W : r ∉ X.flatMap verts := fun hrW ↦ hr_not_c (hW_sub_c r hrW)
        refine ⟨v, Walk.cons hadj_rc P, X, hP_path.cons hr_not_P, hW_nd, ?_, ?_,
          hW_lo, hW_hi, hX_adj, ?_⟩
        · intro x hxW
          exact List.mem_cons_of_mem r (List.mem_flatMap.mpr ⟨c, hc_mem, hW_sub_c x hxW⟩)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzP
          · exact ⟨List.mem_cons_self, hr_not_W⟩
          · exact ⟨List.mem_cons_of_mem r
              (List.mem_flatMap.mpr ⟨c, hc_mem, (hP_in_c z hzP).1⟩), (hP_in_c z hzP).2⟩
        · intro w hwW z hzt hz_not_W hadj_wz
          rcases List.mem_cons.mp hzt with rfl | hz_flat
          · exact List.mem_cons_self
          · obtain ⟨c', hc'_mem, hzc'⟩ := List.mem_flatMap.mp hz_flat
            by_cases hcc' : c = c'
            · subst hcc'
              exact List.mem_cons_of_mem r (hW_nbr w hwW z hzc' hz_not_W hadj_wz)
            · exfalso
              exact pairwise_disjoint_symm_lookup hpair_sym hcs_pair hc_mem hc'_mem hcc'
                w (hW_sub_c w hwW) z hzc' hadj_wz
      · push Not at hbig
        have hsum_ge : k₀ ≤ (cs.map (fun c ↦ c.verts.length)).sum := by
          rw [← length_flatMap_verts]
          simp only [List.length_cons] at hgt
          omega
        have hX_exists : ∃ X : List (RTree V), X.Sublist cs ∧
            (k₀ + 1) / 2 ≤ (X.flatMap verts).length ∧ (X.flatMap verts).length ≤ k₀ := by
          by_cases hmid : ∃ c ∈ cs, (k₀ + 1) / 2 ≤ c.verts.length
          · obtain ⟨c, hc_mem, hc_mid⟩ := hmid
            refine ⟨[c], List.singleton_sublist.mpr hc_mem, ?_, ?_⟩
            · simpa [List.flatMap_singleton] using hc_mid
            · simpa [List.flatMap_singleton] using hbig c hc_mem
          · push Not at hmid
            obtain ⟨X, hX_sub, hX_lo, hX_hi⟩ :=
              exists_sublist_sum_in_range cs (fun c ↦ c.verts.length) k₀ hk₀ hsum_ge hmid
            rw [← length_flatMap_verts] at hX_lo hX_hi
            exact ⟨X, hX_sub, hX_lo, hX_hi⟩
        obtain ⟨X, hX_sub, hW_lo, hW_hi⟩ := hX_exists
        have hW_nd : (X.flatMap verts).Nodup := nodup_sublist_flatMap hX_sub hflat_nodup
        have hW_in_flat : ∀ x ∈ X.flatMap verts, x ∈ cs.flatMap verts := by
          intro x hx
          obtain ⟨c, hcX, hxc⟩ := List.mem_flatMap.mp hx
          exact List.mem_flatMap.mpr ⟨c, hX_sub.subset hcX, hxc⟩
        refine ⟨r, Walk.nil, X, Walk.IsPath.nil, hW_nd, ?_, ?_, hW_lo, hW_hi, ?_, ?_⟩
        · intro x hx
          exact List.mem_cons_of_mem r (hW_in_flat x hx)
        · intro z hz
          simp only [Walk.support_nil, List.mem_singleton] at hz
          subst z
          exact ⟨List.mem_cons_self, fun hrW ↦ hr_not_flat (hW_in_flat r hrW)⟩
        · intro c hcX
          exact hcs_adj c (hX_sub.subset hcX)
        · intro w hwW z hzt hz_not_W hadj_wz
          rcases List.mem_cons.mp hzt with rfl | hz_flat
          · simp
          · exfalso
            obtain ⟨c₁, hc₁X, hwc₁⟩ := List.mem_flatMap.mp hwW
            obtain ⟨c₂, hc₂_mem, hzc₂⟩ := List.mem_flatMap.mp hz_flat
            have hc₁_mem : c₁ ∈ cs := hX_sub.subset hc₁X
            have hne : c₁ ≠ c₂ := by
              intro hEq
              subst hEq
              exact hz_not_W (List.mem_flatMap.mpr ⟨c₁, hc₁X, hzc₂⟩)
            exact pairwise_disjoint_symm_lookup hpair_sym hcs_pair hc₁_mem hc₂_mem hne
              w hwc₁ z hzc₂ hadj_wz

end RTree

/- Krivelevich Theorem 1 (`1609.06851`) -/

open scoped Classical in
/-- Any closed vertex subset `C` of `G` has empty external neighborhood, so under `hexp` its
size cannot lie in `[(k₀ + 1)/2, k₀]`. -/
lemma closed_set_not_in_window {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k₀ t : ℕ} (ht : 2 ≤ t)
    (hexp : ∀ W : Finset V, (k₀ + 1) / 2 ≤ W.card → W.card ≤ k₀ →
      t ≤ (extNeighborhood G W).card)
    {C : Finset V} (hclosed : ∀ x ∈ C, ∀ z : V, z ∉ C → ¬ G.Adj x z) :
    ¬ ((k₀ + 1) / 2 ≤ C.card ∧ C.card ≤ k₀) := by
  rintro ⟨hlo, hhi⟩
  have hempty : extNeighborhood G C = ∅ := by
    ext z
    simp only [extNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and, not_exists]
    intro hz x hx hadj
    exact hclosed x hx z hz hadj
  have hge := hexp C hlo hhi
  rw [hempty, Finset.card_empty] at hge
  omega

open scoped Classical in
/-- **Theorem 1 of Krivelevich (`1609.06851`)**:
Let `G` be a finite simple graph with `|V(G)| > k₀ ≥ 1` and `t ≥ 2`. Suppose that for every
subset `W : Finset V` with `(k₀ + 1) / 2 ≤ |W| ≤ k₀`, we have `|N_G(W) \ W| ≥ t`.
Then `G` contains a simple cycle walk `c` (`c.IsCycle`) of length `≥ t + 1`. -/
theorem krivelevich_dfs_cycle {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k₀ t : ℕ} (hk₀ : 1 ≤ k₀) (ht : 2 ≤ t) (hV : k₀ < Fintype.card V)
    (hexp : ∀ W : Finset V, (k₀ + 1) / 2 ≤ W.card → W.card ≤ k₀ →
      t ≤ (extNeighborhood G W).card) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ t + 1 ≤ c.length := by
  have hexists_big_tree : ∃ (r : V) (T : RTree V),
      T.root = r ∧ T.IsDFSTree G ∧
      (∀ x ∈ T.verts, ∀ z : V, z ∉ T.verts → ¬ G.Adj x z) ∧
      k₀ < T.verts.length := by
    by_contra hno_big
    push Not at hno_big
    have hacc_contra : ∀ (n : ℕ) (acc : Finset V),
        (Finset.univ \ acc).card ≤ n →
        acc.card < (k₀ + 1) / 2 →
        (∀ x ∈ acc, ∀ z : V, z ∉ acc → ¬ G.Adj x z) → False := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro acc hrem_le hacc_lt hacc_closed
        have hrem_pos : 0 < (Finset.univ \ acc).card := by
          have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ acc)
          rw [Finset.card_univ] at hadd
          omega
        obtain ⟨r, hr_sdiff⟩ := Finset.card_pos.mp hrem_pos
        have hr_not_acc : r ∉ acc := (Finset.mem_sdiff.mp hr_sdiff).2
        let avail := (Finset.univ \ acc).erase r
        obtain ⟨T, hT_root, hT_dfs, hT_sub, hT_closed_avail⟩ :=
          RTree.exists_dfs_tree G avail.card avail le_rfl r (Finset.notMem_erase r _)
        have hT_disj_acc : ∀ x ∈ T.verts, x ∉ acc := by
          intro x hx hx_acc
          rcases hT_sub x hx with rfl | hx_av
          · exact hr_not_acc hx_acc
          · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx_av)).2 hx_acc
        have hT_closed_all : ∀ x ∈ T.verts, ∀ z : V, z ∉ T.verts → ¬ G.Adj x z := by
          intro x hx z hz_not hadj
          by_cases hz_acc : z ∈ acc
          · exact hacc_closed z hz_acc x (hT_disj_acc x hx) hadj.symm
          · have hz_ne_r : z ≠ r := fun hEq ↦ hz_not (hEq ▸ hT_root ▸ T.root_mem_verts)
            have hz_av : z ∈ avail := Finset.mem_erase.mpr
              ⟨hz_ne_r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_acc⟩⟩
            exact hT_closed_avail x hx z hz_av hz_not hadj
        have hT_le_k₀ : T.verts.length ≤ k₀ := hno_big r T hT_root hT_dfs hT_closed_all
        let C := T.verts.toFinset
        have hC_card : C.card = T.verts.length := List.toFinset_card_of_nodup hT_dfs.verts_nodup
        have hC_closed : ∀ x ∈ C, ∀ z : V, z ∉ C → ¬ G.Adj x z := by
          intro x hx z hz
          rw [List.mem_toFinset] at hx hz
          exact hT_closed_all x hx z hz
        have hC_not_win := closed_set_not_in_window ht hexp hC_closed
        have hC_lt_half : C.card < (k₀ + 1) / 2 := by omega
        have hdisj_acc_C : Disjoint acc C := by
          rw [Finset.disjoint_left]
          intro x hx_acc hx_C
          rw [List.mem_toFinset] at hx_C
          exact hT_disj_acc x hx_C hx_acc
        let acc' := acc ∪ C
        have hacc'_card : acc'.card = acc.card + C.card := Finset.card_union_of_disjoint hdisj_acc_C
        have hacc'_closed : ∀ x ∈ acc', ∀ z : V, z ∉ acc' → ¬ G.Adj x z := by
          intro x hx z hz
          rcases Finset.mem_union.mp hx with hx_a | hx_C
          · exact hacc_closed x hx_a z (fun hza ↦ hz (Finset.mem_union_left C hza))
          · exact hC_closed x hx_C z (fun hzC ↦ hz (Finset.mem_union_right acc hzC))
        have hacc'_not_win := closed_set_not_in_window ht hexp hacc'_closed
        have hacc'_lt_half : acc'.card < (k₀ + 1) / 2 := by omega
        have hr_in_C : r ∈ C := List.mem_toFinset.mpr (hT_root ▸ T.root_mem_verts)
        have hrem'_lt : (Finset.univ \ acc').card < n := by
          have hlt : (Finset.univ \ acc').card < (Finset.univ \ acc).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left,
              fun hEq ↦ ?_⟩
            have hr_in : r ∈ Finset.univ \ acc' := hEq ▸ hr_sdiff
            exact (Finset.mem_sdiff.mp hr_in).2 (Finset.mem_union_right acc hr_in_C)
          omega
        exact ih (Finset.univ \ acc').card hrem'_lt acc' le_rfl hacc'_lt_half hacc'_closed
    exact hacc_contra (Finset.univ \ ∅).card ∅ le_rfl (by simp; omega) (by simp)
  obtain ⟨r, T, _, hT_dfs, hT_closed, hT_gt⟩ := hexists_big_tree
  obtain ⟨v, P, X, hP_path, hW_nd, hW_in_T, hP_in_T, hW_lo, hW_hi, hX_adj, hW_nbr⟩ :=
    RTree.dfs_tree_subtree_window T.verts.length T le_rfl hT_dfs hk₀ hT_gt
  let W_list := X.flatMap RTree.verts
  let W_fin : Finset V := W_list.toFinset
  have hW_card : W_fin.card = W_list.length := List.toFinset_card_of_nodup hW_nd
  let B := extNeighborhood G W_fin
  have hB_ge : t ≤ B.card :=
    hexp W_fin (hW_card ▸ hW_lo) (hW_card ▸ hW_hi)
  have hB_in_P : ∀ z ∈ B, z ∈ P.support := by
    intro z hzB
    simp only [B, extNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and,
      W_fin, List.mem_toFinset] at hzB
    rcases hzB with ⟨hz_not_W, w, hw_W, hadj_wz⟩
    have hz_in_T : z ∈ T.verts := by
      by_contra hz_out
      exact hT_closed w (hW_in_T w hw_W) z hz_out hadj_wz
    exact hW_nbr w hw_W z hz_in_T hz_not_W hadj_wz
  have hB_pos : 0 < B.card := lt_of_lt_of_le (by omega) hB_ge
  have hB_nonempty : B.Nonempty := Finset.card_pos.mp hB_pos
  obtain ⟨zstar, hzstar_B, hzstar_min⟩ := B.exists_min_image (fun z ↦ P.support.idxOf z) hB_nonempty
  have hzstar_P : zstar ∈ P.support := hB_in_P zstar hzstar_B
  have hdrop_len : t - 1 ≤ (P.dropUntil zstar hzstar_P).length := by
    rw [Walk.length_dropUntil]
    have himg_sub :
        B.image (fun z ↦ P.support.idxOf z) ⊆ Finset.Ico (P.support.idxOf zstar) (P.length + 1) := by
      intro k hk
      obtain ⟨z, hzB, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_Ico]
      refine ⟨hzstar_min z hzB, ?_⟩
      have hlt : P.support.idxOf z < P.support.length := List.idxOf_lt_length_of_mem (hB_in_P z hzB)
      rw [Walk.length_support] at hlt
      exact hlt
    have hinj_on : Set.InjOn (fun z ↦ P.support.idxOf z) (B : Set V) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      exact (List.idxOf_inj (hB_in_P z₁ hz₁)).mp hEq
    have hcard_le : B.card ≤ (Finset.Ico (P.support.idxOf zstar) (P.length + 1)).card := by
      rw [← Finset.card_image_of_injOn hinj_on]
      exact Finset.card_le_card himg_sub
    rw [Nat.card_Ico] at hcard_le
    omega
  have hzstar_unpack : zstar ∉ W_list ∧ ∃ w ∈ W_list, G.Adj w zstar := by
    simpa [B, extNeighborhood, W_fin] using hzstar_B
  obtain ⟨_, w, hw_W, hadj_wz⟩ := hzstar_unpack
  obtain ⟨c_sub, hc_sub_X, hwc⟩ := List.mem_flatMap.mp hw_W
  obtain ⟨hadj_vc, hc_sub_dfs⟩ := hX_adj c_sub hc_sub_X
  obtain ⟨Q, hQ_path, hQ_in_c⟩ :=
    RTree.IsDFSTree.exists_path_from_root c_sub.verts.length c_sub le_rfl hc_sub_dfs hwc
  let P_drop := P.dropUntil zstar hzstar_P
  have hP_drop_path : P_drop.IsPath := hP_path.dropUntil hzstar_P
  have hP_drop_sub : ∀ z ∈ P_drop.support, z ∈ P.support :=
    fun z hz ↦ Walk.support_dropUntil_subset_support P hzstar_P hz
  let tail_walk : G.Walk v w := Walk.cons hadj_vc Q
  let full_path : G.Walk zstar w := P_drop.append tail_walk
  have hfull_len : t ≤ full_path.length := by
    simp only [full_path, tail_walk, P_drop, Walk.length_append, Walk.length_cons]
    omega
  have hfull_path : full_path.IsPath := by
    rw [Walk.isPath_def]
    have hsup_eq : full_path.support = P_drop.support ++ Q.support := by
      dsimp [full_path, tail_walk]
      rw [Walk.support_append]
      rfl
    rw [hsup_eq, List.nodup_append]
    refine ⟨hP_drop_path.support_nodup, hQ_path.support_nodup, ?_⟩
    intro z₁ hz₁ z₂ hz₂ hEq
    subst hEq
    have hz₁_not_W : z₁ ∉ W_list := (hP_in_T z₁ (hP_drop_sub z₁ hz₁)).2
    have hz₁_in_W : z₁ ∈ W_list := List.mem_flatMap.mpr ⟨c_sub, hc_sub_X, hQ_in_c z₁ hz₂⟩
    exact hz₁_not_W hz₁_in_W
  let cyc : G.Walk w w := Walk.cons hadj_wz full_path
  refine ⟨w, cyc, ?_, ?_⟩
  · exact cons_isCycle_of_isPath_of_two_le_length hfull_path (by omega) hadj_wz
  · simp only [cyc, Walk.length_cons]
    omega

/- Corollary 1: Check 1 (Long Cycle in Sublinear Expanders) -/

/-- Elementary induction: for `k ≥ 20`, `512 * (k + 6)^2 ≤ 2^k`. -/
lemma pow_two_ge_quad_twenty {k : ℕ} (hk : 20 ≤ k) :
    512 * (k + 6) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hquad : 512 * (d + 1 + 6) ^ 2 ≤ 2 * (512 * (d + 6) ^ 2) := by nlinarith
    calc
      512 * (d + 1 + 6) ^ 2 ≤ 2 * (512 * (d + 6) ^ 2) := hquad
      _ ≤ 2 * 2 ^ d := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1) := by ring

open scoped Classical in
/-- **Check 1 Long Cycle Theorem**:
Every `IsRobustSublinearExpander G` on `m = Fintype.card V ≥ 2^20` vertices contains a simple
cycle walk `c` (`c.IsCycle`) of length `≥ m / (256 * (Nat.log 2 m + 6)^2) + 1`. -/
theorem sublinearExpander_long_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hexp : IsRobustSublinearExpander G) (hm : 2 ^ 20 ≤ Fintype.card V) :
    ∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧
      Fintype.card V / (256 * (Nat.log 2 (Fintype.card V) + 6) ^ 2) + 1 ≤ c.length := by
  let m := Fintype.card V
  let k := Nat.log 2 m
  have hk20 : 20 ≤ k := Nat.le_log_of_pow_le (by norm_num) hm
  have hm_pow : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt_pow : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  let t := m / (256 * (k + 6) ^ 2)
  have ht2 : 2 ≤ t := by
    have h512 : 512 * (k + 6) ^ 2 ≤ m := le_trans (pow_two_ge_quad_twenty hk20) hm_pow
    have hpos : 0 < 256 * (k + 6) ^ 2 := by positivity
    rw [Nat.le_div_iff_mul_le hpos]
    omega
  let k₀ := m / 2
  have hk₀ : 1 ≤ k₀ := by omega
  have hV_gt : k₀ < m := by omega
  apply krivelevich_dfs_cycle G hk₀ ht2 hV_gt
  intro W hW_lo hW_hi
  have hW1 : 1 ≤ W.card := by omega
  have hW_2m : 2 * W.card ≤ m := by omega
  have hbot_card : ((⊥ : SimpleGraph V).edgeFinset.card : ℝ) ≤
      (robustnessS0 : ℝ) * epsSublinear W.card * (W.card : ℝ) := by
    have heq0 : (⊥ : SimpleGraph V).edgeFinset = ∅ := by ext; simp
    rw [heq0, Finset.card_empty, Nat.cast_zero]
    have heps := epsSublinear_pos hW1
    positivity
  have hexp_W := hexp W hW1 hW_2m ⊥ bot_le (by convert hbot_card)
  rw [sdiff_bot] at hexp_W
  have hexp1_gt_two : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  have h40W_lt : (40 : ℝ) * (W.card : ℝ) < Real.exp ((k + 6 : ℕ) : ℝ) := by
    have hnat : 40 * W.card < 2 ^ (k + 6) := by
      have : 2 ^ (k + 6) = 32 * 2 ^ (k + 1) := by ring
      omega
    have hreal1 : (40 : ℝ) * (W.card : ℝ) < (2 : ℝ) ^ (k + 6) := by exact_mod_cast hnat
    have hreal2 : (2 : ℝ) ^ (k + 6) < (Real.exp 1) ^ (k + 6) :=
      pow_lt_pow_left₀ hexp1_gt_two (by norm_num) (by omega)
    have hreal3 : (Real.exp 1) ^ (k + 6) = Real.exp ((k + 6 : ℕ) : ℝ) := by
      rw [← Real.exp_nat_mul]; simp
    linarith
  have h40W_pos : (0 : ℝ) < 40 * (W.card : ℝ) := by
    have : (1 : ℝ) ≤ (W.card : ℝ) := Nat.one_le_cast.mpr hW1
    linarith
  have hlog_lt : Real.log (40 * (W.card : ℝ)) < ((k + 6 : ℕ) : ℝ) := by
    have hlt := Real.log_lt_log h40W_pos h40W_lt
    rwa [Real.log_exp] at hlt
  have hlog_pos : 0 < Real.log (40 * (W.card : ℝ)) := by linarith [two_lt_log_forty_mul hW1]
  have heps_ge : 1 / (16 * ((k + 6 : ℕ) : ℝ) ^ 2) ≤ epsSublinear W.card := by
    have hW0 : W.card ≠ 0 := by omega
    simp only [epsSublinear, hW0, ↓reduceIte]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have h4W : (m : ℝ) ≤ 5 * (W.card : ℝ) := by
    have : m ≤ 5 * W.card := by omega
    exact_mod_cast this
  have hreal_bound : (t : ℝ) ≤ ((extNeighborhood G W).card : ℝ) := by
    have ht_le : (t : ℝ) ≤ (m : ℝ) / (256 * ((k + 6 : ℕ) : ℝ) ^ 2) := by
      have hmul : t * (256 * (k + 6) ^ 2) ≤ m := Nat.div_mul_le_self m _
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hmul
    have hmid : (m : ℝ) / (256 * ((k + 6 : ℕ) : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) * (1 / (16 * ((k + 6 : ℕ) : ℝ) ^ 2)) * (W.card : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hdenom_ne : ((k + 6 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hdenom_ne]
      linarith
    have hmid2 : (1 / 2 : ℝ) * (1 / (16 * ((k + 6 : ℕ) : ℝ) ^ 2)) * (W.card : ℝ) ≤
        (1 / 2 : ℝ) * epsSublinear W.card * (W.card : ℝ) := by
      have hW_nn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  exact_mod_cast hreal_bound

/- Corollary 2: Locally Sparse Core Cycle Extraction & 15-Degenerate Destruction -/

open scoped Classical in
/-- Number of edges of `G` with both endpoints in `S`. -/
noncomputable def inducedEdgeCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ S)).card

open scoped Classical in
/-- Handshaking lower bound on `inducedEdgeCount`. -/
lemma sum_neighborsWithin_le_two_mul_inducedEdgeCount {V : Type*} [Fintype V]
    (G' : SimpleGraph V) {W S : Finset V} (hWS : W ⊆ S) :
    ∑ w ∈ W, (G'.neighborsWithin S w).card ≤ 2 * inducedEdgeCount G' S := by
  let Es := G'.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ S)
  let Darts := W.biUnion (fun w ↦ (G'.neighborsWithin S w).image (fun u ↦ (w, u)))
  have hcard_darts : Darts.card = ∑ w ∈ W, (G'.neighborsWithin S w).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      exact Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).2
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp hp2
      exact hne (Prod.mk.inj heq).1.symm
  rw [← hcard_darts, inducedEdgeCount]
  have hmaps : ∀ p ∈ Darts, s(p.1, p.2) ∈ Es := by
    intro p hp
    obtain ⟨w, hwW, hp_img⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨u, hu_nbr, rfl⟩ := Finset.mem_image.mp hp_img
    simp only [neighborsWithin, Finset.mem_filter] at hu_nbr
    simp only [Es, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
    refine ⟨hu_nbr.2, fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hWS hwW
    · exact hu_nbr.1
  calc
    Darts.card = ∑ e ∈ Es, (Darts.filter (fun p ↦ s(p.1, p.2) = e)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _e ∈ Es, 2 := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      induction e with
      | h a b =>
        have hsub : Darts.filter (fun p ↦ s(p.1, p.2) = s(a, b)) ⊆ {(a, b), (b, a)} := by
          intro ⟨x, y⟩ hp
          simp only [Finset.mem_filter, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          tauto
        exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    _ = 2 * Es.card := by simp [Nat.mul_comm]

open scoped Classical in
/-- If `G` satisfies `inducedEdgeCount G S < 2 * S.card` for all `|S| ≤ L₀` (`L₀ ≥ 24`), then
every subgraph `G' ≤ G` EITHER is `15`-degenerate OR contains a simple cycle of length `> L₀ / 6`. -/
lemma locally_sparse_isDegenerate_or_cycle {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} (hle : G' ≤ G) {L₀ : ℕ} (hL₀ : 24 ≤ L₀)
    (hsparse : ∀ S : Finset V, S.card ≤ L₀ → inducedEdgeCount G S < 2 * S.card) :
    G'.IsDegenerate 15 ∨ ∃ (u : V) (c : G'.Walk u u), c.IsCycle ∧ L₀ / 6 + 1 ≤ c.length := by
  by_cases hdeg : G'.IsDegenerate 15
  · exact Or.inl hdeg
  · right
    unfold IsDegenerate at hdeg
    push Not at hdeg
    obtain ⟨C, hC_ne, hC_min16⟩ := hdeg
    let K : SimpleGraph ↥C := G'.induce (C : Set V)
    have hK_exp : ∀ W : Finset ↥C, (L₀ / 6 + 1) / 2 ≤ W.card → W.card ≤ L₀ / 6 →
        L₀ / 6 ≤ (extNeighborhood K W).card := by
      intro W hW_lo hW_le
      let W_V := W.map (Function.Embedding.subtype (· ∈ C))
      let B_V := (extNeighborhood K W).map (Function.Embedding.subtype (· ∈ C))
      have hdisj_WB : Disjoint W_V B_V := by
        rw [Finset.disjoint_left]
        intro x hxW hxB
        obtain ⟨a, haW, rfl⟩ := Finset.mem_map.mp hxW
        obtain ⟨b, hbB, hEq⟩ := Finset.mem_map.mp hxB
        have hab : a = b := Subtype.ext hEq.symm
        subst hab
        simp only [extNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hbB
        exact hbB.1 haW
      let S := W_V ∪ B_V
      have hS_card : S.card = W.card + (extNeighborhood K W).card := by
        rw [Finset.card_union_of_disjoint hdisj_WB, Finset.card_map, Finset.card_map]
      by_cases hS_big : L₀ < S.card
      · omega
      · push Not at hS_big
        have hdeg_in_S : ∀ w ∈ W_V, 16 ≤ (G'.neighborsWithin S w).card := by
          intro w hw
          obtain ⟨a, haW, rfl⟩ := Finset.mem_map.mp hw
          have hsub_nbr : G'.neighborsWithin C a.1 ⊆ G'.neighborsWithin S a.1 := by
            intro y hy
            simp only [neighborsWithin, Finset.mem_filter] at hy ⊢
            refine ⟨?_, hy.2⟩
            let yC : ↥C := ⟨y, hy.1⟩
            by_cases hyW : yC ∈ W
            · exact Finset.mem_union_left B_V (Finset.mem_map.mpr ⟨yC, hyW, rfl⟩)
            · apply Finset.mem_union_right W_V
              refine Finset.mem_map.mpr ⟨yC, ?_, rfl⟩
              simp only [extNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hyW, a, haW, hy.2⟩
          exact le_trans (hC_min16 a.1 a.2) (Finset.card_le_card hsub_nbr)
        have hsum16 : 16 * W.card ≤ ∑ w ∈ W_V, (G'.neighborsWithin S w).card := by
          calc
            16 * W.card = ∑ _w ∈ W_V, 16 := by simp [W_V, Nat.mul_comm]
            _ ≤ ∑ w ∈ W_V, (G'.neighborsWithin S w).card := Finset.sum_le_sum hdeg_in_S
        have hshake := sum_neighborsWithin_le_two_mul_inducedEdgeCount G'
          (W := W_V) (S := S) Finset.subset_union_left
        have hmono_edges : inducedEdgeCount G' S ≤ inducedEdgeCount G S := by
          unfold inducedEdgeCount
          apply Finset.card_le_card
          intro e he
          simp only [Finset.mem_filter, mem_edgeFinset] at he ⊢
          exact ⟨mem_edgeFinset.mp (edgeFinset_mono hle (mem_edgeFinset.mpr he.1)), he.2⟩
        have hsp := hsparse S hS_big
        omega
    have hC_gt_k₀ : L₀ / 6 < Fintype.card ↥C := by
      by_contra hle_C
      push Not at hle_C
      have hcard_C : Fintype.card ↥C = C.card := Fintype.card_coe C
      have hC_pos : 0 < C.card := Finset.Nonempty.card_pos hC_ne
      have hC_le_L₀ : C.card ≤ L₀ := by omega
      have hsum16_C : 16 * C.card ≤ ∑ v ∈ C, (G'.neighborsWithin C v).card := by
        calc
          16 * C.card = ∑ _v ∈ C, 16 := by simp [Nat.mul_comm]
          _ ≤ ∑ v ∈ C, (G'.neighborsWithin C v).card := Finset.sum_le_sum hC_min16
      have hshake_C := sum_neighborsWithin_le_two_mul_inducedEdgeCount G'
        (W := C) (S := C) Finset.Subset.rfl
      have hmono_C : inducedEdgeCount G' C ≤ inducedEdgeCount G C := by
        unfold inducedEdgeCount
        apply Finset.card_le_card
        intro e he
        simp only [Finset.mem_filter, mem_edgeFinset] at he ⊢
        exact ⟨mem_edgeFinset.mp (edgeFinset_mono hle (mem_edgeFinset.mpr he.1)), he.2⟩
      have hsp_C := hsparse C hC_le_L₀
      omega
    obtain ⟨u₀, c₀, hc₀_cyc, hc₀_len⟩ := krivelevich_dfs_cycle K
      (by omega) (by omega) hC_gt_k₀ hK_exp
    let φ : K →g G' := ⟨Subtype.val, fun h ↦ h⟩
    have hφ_inj : Function.Injective φ := Subtype.val_injective
    refine ⟨u₀.1, c₀.map φ, (Walk.isCycle_map_iff_of_injective hφ_inj).mpr hc₀_cyc, ?_⟩
    simpa using hc₀_len

open scoped Classical in
/-- **Locally Sparse Core Destruction Theorem**:
If `G` satisfies `inducedEdgeCount G S < 2 * S.card` for all `|S| ≤ L₀` (`L₀ ≥ 24`), then
every subgraph `G' ≤ G` decomposes into at most `G'.edgeFinset.card / (L₀ / 6) + 15 * |V|`
cycles and single edges. -/
theorem hasCycleEdgeDecomp_of_locally_sparse {V : Type*} [Fintype V]
    {G : SimpleGraph V} {L₀ : ℕ} (hL₀ : 24 ≤ L₀)
    (hsparse : ∀ S : Finset V, S.card ≤ L₀ → inducedEdgeCount G S < 2 * S.card) :
    ∀ (G' : SimpleGraph V), G' ≤ G →
      HasCycleEdgeDecomp G' (G'.edgeFinset.card / (L₀ / 6) + 15 * Fintype.card V) := by
  suffices ∀ (n : ℕ) (G' : SimpleGraph V), G' ≤ G → G'.edgeFinset.card ≤ n →
      HasCycleEdgeDecomp G' (G'.edgeFinset.card / (L₀ / 6) + 15 * Fintype.card V) by
    intro G' hle
    exact this G'.edgeFinset.card G' hle le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G' hle hn
    rcases locally_sparse_isDegenerate_or_cycle hle hL₀ hsparse with hdeg | ⟨u, c, hc_cyc, hc_len⟩
    · exact (HasCycleEdgeDecomp.of_isDegenerate hdeg).mono (Nat.le_add_left _ _)
    · have hG''_le : G' \ c.toSubgraph.spanningCoe ≤ G := le_trans sdiff_le hle
      set m' := (G' \ c.toSubgraph.spanningCoe).edgeFinset.card
      have hcard_eq : ∀ (inst : Fintype (G' \ c.toSubgraph.spanningCoe).edgeSet),
          (@edgeFinset V (G' \ c.toSubgraph.spanningCoe) inst).card = m' := by
        intro inst
        congr 2
        exact Subsingleton.elim _ _
      have hedge_eq : m' + c.length = G'.edgeFinset.card := by
        rw [← hcard_eq _]
        exact card_edgeFinset_sdiff_cycle hc_cyc
      have hG''_lt : m' < n := by omega
      have hih : HasCycleEdgeDecomp (G' \ c.toSubgraph.spanningCoe)
          (m' / (L₀ / 6) + 15 * Fintype.card V) := by
        have hraw := ih m' hG''_lt (G' \ c.toSubgraph.spanningCoe) hG''_le (le_of_eq (hcard_eq _))
        rwa [hcard_eq _] at hraw
      have hpeel : HasCycleEdgeDecomp G'
          (m' / (L₀ / 6) + 15 * Fintype.card V + 1) :=
        HasCycleEdgeDecomp.peel_cycle hc_cyc hih
      refine hpeel.mono ?_
      have hd_pos : 0 < L₀ / 6 := by omega
      have hle_add : m' + (L₀ / 6) ≤ G'.edgeFinset.card := by omega
      have hstep_div : m' / (L₀ / 6) + 1 ≤ G'.edgeFinset.card / (L₀ / 6) := by
        calc
          m' / (L₀ / 6) + 1 = (m' + (L₀ / 6)) / (L₀ / 6) :=
            (Nat.add_div_right _ hd_pos).symm
          _ ≤ G'.edgeFinset.card / (L₀ / 6) := Nat.div_le_div_right hle_add
      omega

end Erdos184Proof
