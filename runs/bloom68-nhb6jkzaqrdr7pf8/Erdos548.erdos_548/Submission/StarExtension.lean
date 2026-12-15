import Submission.Minimality

/-!
# Star Extension, Shadow Inequalities, and Copy Permutation Lemmas

This module builds on `Submission.Minimality` to provide:
1. Multi-leaf star deletion (`isTree_induce_compl_finset_of_leaves`) and one-shot star extension
   of graph copies (`extendCopyOfStar`, `isContained_of_star_extension`).
2. High-degree star extension (`isContained_of_star_extension_of_degree_ge`) and Sidorenko's
   theorem (`isContained_of_star_card_le`), which immediately settles all stars, double stars,
   and trees having a vertex with at least `k / 2` leaves.
3. The Single-Leaf and Star Shadow Inequalities (`leaf_shadow_subset_range`,
   `single_leaf_shadow_witness`).
4. Explicit permutation and cross-swap lemmas (`copy_comp_equiv_of_adj`, `copy_comp_swap_leaves`,
   `copy_comp_swap_sibling`, `copy_comp_swap_parent`, `isContained_of_universal_cross_swap`).
-/

open SimpleGraph Finset

namespace Erdos548

/-
## 1. Multi-Leaf Deletion and Star Extension
-/

/-- If every `l ∈ L` has unique neighbor `u₀ ∉ L` in `T`, then removing `L` from a tree `T`
yields a tree. -/
theorem isTree_induce_notMem_of_leaves {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u₀ : V} (L : Finset V)
    (hu₀ : u₀ ∉ L) (hL : ∀ l ∈ L, ∀ w : V, T.Adj l w ↔ w = u₀) :
    (T.induce {x : V | x ∉ L}).IsTree := by
  induction L using Finset.induction with
  | empty =>
    let e : T.induce {x : V | x ∉ (∅ : Finset V)} ≃g T :=
      { toEquiv :=
          { toFun := Subtype.val
            invFun := fun x => ⟨x, Finset.notMem_empty x⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := Iff.rfl }
    exact e.symm.isTree_iff.mp hT
  | @insert a s ha ih =>
    have hu₀_a : u₀ ≠ a := fun h => hu₀ (h ▸ Finset.mem_insert_self a s)
    have hu₀_s : u₀ ∉ s := fun h => hu₀ (Finset.mem_insert_of_mem h)
    have hLs : ∀ l ∈ s, ∀ w : V, T.Adj l w ↔ w = u₀ := fun l hl =>
      hL l (Finset.mem_insert_of_mem hl)
    have hTs : (T.induce {x : V | x ∉ s}).IsTree := ih hu₀_s hLs
    let a' : {x : V | x ∉ s} := ⟨a, ha⟩
    let u₀' : {x : V | x ∉ s} := ⟨u₀, hu₀_s⟩
    have ha_adj : ∀ w : {x : V | x ∉ s}, (T.induce {x : V | x ∉ s}).Adj a' w ↔ w = u₀' := by
      intro w
      change T.Adj a w.val ↔ w = u₀'
      rw [hL a (Finset.mem_insert_self a s) w.val]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    have ha_deg : (T.induce {x : V | x ∉ s}).degree a' = 1 := by
      rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
      exact ⟨u₀', (ha_adj u₀').mpr rfl, fun w hw => (ha_adj w).mp hw⟩
    have hT_sub := isTree_induce_ne_of_degree_eq_one hTs ha_deg
    let e : T.induce {x : V | x ∉ insert a s} ≃g
        (T.induce {x : V | x ∉ s}).induce {y : {x : V | x ∉ s} | y ≠ a'} :=
      { toEquiv :=
          { toFun := fun x =>
              ⟨⟨x.val, fun hxs => x.property (Finset.mem_insert_of_mem hxs)⟩,
                fun h => x.property (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h)))⟩
            invFun := fun y =>
              ⟨y.val.val, fun h => by
                rcases Finset.mem_insert.mp h with h1 | hs
                · exact y.property (Subtype.ext h1)
                · exact y.val.property hs⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := Iff.rfl }
    exact e.symm.isTree_iff.mp hT_sub

/-- One-shot star extension of a copy: if `L : Finset V` is a set of leaves of `T` with unique
neighbor `u₀ ∉ L`, `φ : Copy (T.induce {x : V | x ∉ L}) G`, and `u₀`'s image has at least `L.card`
neighbors in `G` outside `Set.range φ`, then `φ` extends to a copy of `T` in `G`. -/
noncomputable def extendCopyOfStar {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u₀ : V} (L : Finset V) (hu₀ : u₀ ∉ L)
    (hL : ∀ l ∈ L, ∀ w : V, T.Adj l w ↔ w = u₀)
    (φ : Copy (T.induce {x : V | x ∉ L}) G)
    (hcard : L.card ≤ (G.neighborFinset (φ ⟨u₀, hu₀⟩) \ Finset.univ.image φ).card) :
    Copy T G := by
  classical
  let B : Finset (Fin n) := G.neighborFinset (φ ⟨u₀, hu₀⟩) \ Finset.univ.image φ
  have hcard_coe : Fintype.card L ≤ Fintype.card B := by
    simpa [Fintype.card_coe] using hcard
  let emb : L ↪ B := Classical.choice (Function.Embedding.nonempty_of_card_le hcard_coe)
  refine
    { toHom :=
        { toFun := fun x => if hx : x ∈ L then (emb ⟨x, hx⟩).val else φ ⟨x, hx⟩
          map_rel' := ?_ }
      injective' := ?_ }
  · intro x y hxy
    by_cases hx : x ∈ L
    · have hy : y = u₀ := (hL x hx y).mp hxy
      subst hy
      rw [dif_pos hx, dif_neg hu₀]
      have hmem : (emb ⟨x, hx⟩).val ∈ B := (emb ⟨x, hx⟩).property
      exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hmem).1).symm
    · by_cases hy : y ∈ L
      · have hx_eq : x = u₀ := (hL y hy x).mp hxy.symm
        subst hx_eq
        rw [dif_neg hu₀, dif_pos hy]
        have hmem : (emb ⟨y, hy⟩).val ∈ B := (emb ⟨y, hy⟩).property
        exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hmem).1
      · rw [dif_neg hx, dif_neg hy]
        exact φ.toHom.map_adj hxy
  · intro x y hxy
    dsimp at hxy
    by_cases hx : x ∈ L <;> by_cases hy : y ∈ L
    · rw [dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (emb.injective (Subtype.ext hxy))
    · rw [dif_pos hx, dif_neg hy] at hxy
      have hmem : (emb ⟨x, hx⟩).val ∈ B := (emb ⟨x, hx⟩).property
      have hnot : (emb ⟨x, hx⟩).val ∉ Finset.univ.image φ := (Finset.mem_sdiff.mp hmem).2
      exact False.elim (hnot (hxy ▸ Finset.mem_image_of_mem φ (Finset.mem_univ (⟨y, hy⟩ : {z : V | z ∉ L}))))
    · rw [dif_neg hx, dif_pos hy] at hxy
      have hmem : (emb ⟨y, hy⟩).val ∈ B := (emb ⟨y, hy⟩).property
      have hnot : (emb ⟨y, hy⟩).val ∉ Finset.univ.image φ := (Finset.mem_sdiff.mp hmem).2
      exact False.elim (hnot (hxy.symm ▸ Finset.mem_image_of_mem φ (Finset.mem_univ (⟨x, hx⟩ : {z : V | z ∉ L}))))
    · rw [dif_neg hx, dif_neg hy] at hxy
      exact congrArg Subtype.val (φ.injective hxy)

/-- If `φ : Copy (T.induce {x : V | x ∉ L}) G` and `u₀`'s image has at least `L.card` neighbors
outside `Finset.univ.image φ`, then `T.IsContained G`. -/
theorem isContained_of_star_extension {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u₀ : V} (L : Finset V) (hu₀ : u₀ ∉ L)
    (hL : ∀ l ∈ L, ∀ w : V, T.Adj l w ↔ w = u₀)
    (φ : Copy (T.induce {x : V | x ∉ L}) G)
    (hcard : L.card ≤ (G.neighborFinset (φ ⟨u₀, hu₀⟩) \ Finset.univ.image φ).card) :
    T.IsContained G :=
  ⟨extendCopyOfStar L hu₀ hL φ hcard⟩

/-- Cardinality of `{x : V | x ∉ L}` when `L : Finset V`. -/
theorem card_subtype_notMem {V : Type*} [Fintype V] [DecidableEq V] (L : Finset V) :
    Fintype.card {x : V | x ∉ L} + L.card = Fintype.card V := by
  have h1 : Fintype.card {x : V | x ∉ L} = (Finset.univ \ L).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun x => ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.property⟩⟩
        invFun := fun x => ⟨x.val, (Finset.mem_sdiff.mp x.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L), Finset.card_univ]

/-- High-degree star extension: if `Fintype.card V = k + 1`, `φ : Copy (T.induce {x : V | x ∉ L}) G`,
and `k ≤ G.degree (φ ⟨u₀, hu₀⟩)`, then `T.IsContained G`. -/
theorem isContained_of_star_extension_of_degree_ge {V : Type*} [Fintype V] [DecidableEq V]
    {n k : ℕ} {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hcardV : Fintype.card V = k + 1) {u₀ : V} (L : Finset V) (hu₀ : u₀ ∉ L)
    (hL : ∀ l ∈ L, ∀ w : V, T.Adj l w ↔ w = u₀)
    (φ : Copy (T.induce {x : V | x ∉ L}) G)
    (hdeg : k ≤ G.degree (φ ⟨u₀, hu₀⟩)) :
    T.IsContained G := by
  apply isContained_of_star_extension L hu₀ hL φ
  have hv₀_mem : φ ⟨u₀, hu₀⟩ ∈ Finset.univ.image φ :=
    Finset.mem_image_of_mem φ (Finset.mem_univ (⟨u₀, hu₀⟩ : {x : V | x ∉ L}))
  have hI_card : (Finset.univ.image φ).card ≤ Fintype.card {x : V | x ∉ L} :=
    Finset.card_image_le.trans (by rw [Finset.card_univ])
  have hsum := card_subtype_notMem L
  have hv₀_not_nb : φ ⟨u₀, hu₀⟩ ∉ G.neighborFinset (φ ⟨u₀, hu₀⟩) := by
    simp [SimpleGraph.mem_neighborFinset]
  have hsdiff_sub :
      G.neighborFinset (φ ⟨u₀, hu₀⟩) \ (Finset.univ.image φ).erase (φ ⟨u₀, hu₀⟩) ⊆
        G.neighborFinset (φ ⟨u₀, hu₀⟩) \ Finset.univ.image φ := by
    intro z hz
    rw [Finset.mem_sdiff] at hz ⊢
    refine ⟨hz.1, fun hzI => hz.2 (Finset.mem_erase.mpr ⟨?_, hzI⟩)⟩
    rintro rfl
    exact hv₀_not_nb hz.1
  have hcard_le :
      (G.neighborFinset (φ ⟨u₀, hu₀⟩)).card - ((Finset.univ.image φ).erase (φ ⟨u₀, hu₀⟩)).card ≤
        (G.neighborFinset (φ ⟨u₀, hu₀⟩) \ Finset.univ.image φ).card := by
    calc (G.neighborFinset (φ ⟨u₀, hu₀⟩)).card - ((Finset.univ.image φ).erase (φ ⟨u₀, hu₀⟩)).card
      _ ≤ (G.neighborFinset (φ ⟨u₀, hu₀⟩) \ (Finset.univ.image φ).erase (φ ⟨u₀, hu₀⟩)).card :=
        Finset.le_card_sdiff _ _
      _ ≤ (G.neighborFinset (φ ⟨u₀, hu₀⟩) \ Finset.univ.image φ).card :=
        Finset.card_le_card hsdiff_sub
  have herase : ((Finset.univ.image φ).erase (φ ⟨u₀, hu₀⟩)).card = (Finset.univ.image φ).card - 1 :=
    Finset.card_erase_of_mem hv₀_mem
  have hnb : (G.neighborFinset (φ ⟨u₀, hu₀⟩)).card = G.degree (φ ⟨u₀, hu₀⟩) :=
    G.card_neighborFinset_eq_degree (φ ⟨u₀, hu₀⟩)
  have hI_pos : 1 ≤ (Finset.univ.image φ).card := Finset.card_pos.mpr ⟨φ ⟨u₀, hu₀⟩, hv₀_mem⟩
  omega

/-- **Sidorenko's Star-Core Theorem:** In a minimal counterexample `G` at `(n, k)`, if a tree `T`
on `k + 1` vertices has a vertex `u₀` and a set `L` of leaves attached to `u₀` such that
`k ≤ 2 * L.card + 1` (i.e. `L.card ≥ k / 2`), then `T.IsContained G`. -/
theorem isContained_of_star_card_le {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hcardV : Fintype.card V = k + 1)
    {u₀ : V} (L : Finset V) (hu₀ : u₀ ∉ L)
    (hL : ∀ l ∈ L, ∀ w : V, T.Adj l w ↔ w = u₀)
    (hL_card : k ≤ 2 * L.card + 1) :
    T.IsContained G := by
  obtain ⟨v₀, hv₀⟩ := exists_max_degree_ge_k hG
  have hT' : (T.induce {x : V | x ∉ L}).IsTree := isTree_induce_notMem_of_leaves hT L hu₀ hL
  have hsum := card_subtype_notMem L
  have hm : Fintype.card {x : V | x ∉ L} ≤ (k + 1) / 2 + 1 := by omega
  obtain ⟨φ, hφ⟩ := greedy_tree_embedding_of_card_le G (min_degree_bound_div hG)
    (T.induce {x : V | x ∉ L}) hT' hm ⟨u₀, hu₀⟩ v₀
  exact isContained_of_star_extension_of_degree_ge hcardV L hu₀ hL φ (hφ.symm ▸ hv₀)

/-
## 2. Single-Leaf and Star Shadow Inequalities (★ and ♦♦)
-/

/-- If `¬ T.IsContained G`, `l` is a leaf of `T` with neighbor `p`, and `φ` is a copy of `T - l`
in `G`, then every neighbor of `φ ⟨p, hp⟩` in `G` belongs to `(Finset.univ.image φ).erase (φ ⟨p, hp⟩)`. -/
theorem leaf_shadow_subset_range {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hnot : ¬ T.IsContained G) {l p : V} [Fintype (T.neighborSet l)]
    (hl : T.degree l = 1) (hpl : T.Adj p l) (hp : p ≠ l)
    (φ : Copy (T.induce {x : V | x ≠ l}) G) :
    G.neighborFinset (φ ⟨p, hp⟩) ⊆ (Finset.univ.image φ).erase (φ ⟨p, hp⟩) := by
  intro z hz
  have hadj : G.Adj (φ ⟨p, hp⟩) z := (G.mem_neighborFinset _ _).mp hz
  have hne : z ≠ φ ⟨p, hp⟩ := G.ne_of_adj hadj.symm
  rw [Finset.mem_erase]
  refine ⟨hne, ?_⟩
  by_contra hnot_mem
  have hz_range : z ∉ Set.range φ := by
    rintro ⟨w, rfl⟩
    exact hnot_mem (Finset.mem_image_of_mem φ (Finset.mem_univ w))
  exact hnot (isContained_of_leaf_extension hl hpl hp φ hadj hz_range)

/-- If `¬ T.IsContained G`, then for any star-leaf set `L` attached to `u₀ ∉ L` and any copy
`φ : Copy (T.induce {x : V | x ∉ L}) G`, `(G.neighborFinset (φ ⟨u₀, hu₀⟩) \ Finset.univ.image φ).card < L.card`. -/
theorem star_shadow_sdiff_card_lt {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hnot : ¬ T.IsContained G) {u₀ : V} (L : Finset V) (hu₀ : u₀ ∉ L)
    (hL : ∀ l ∈ L, ∀ w : V, T.Adj l w ↔ w = u₀)
    (φ : Copy (T.induce {x : V | x ∉ L}) G) :
    (G.neighborFinset (φ ⟨u₀, hu₀⟩) \ Finset.univ.image φ).card < L.card := by
  by_contra! hge
  exact hnot (isContained_of_star_extension L hu₀ hL φ hge)

/-- **Single-Leaf Shadow Inequality (★):** If `hG : IsMinimalCounterexample n k G`, `Fintype.card V = k + 1`,
`¬ T.IsContained G`, `l` is a leaf of `T` (`T.degree l = 1`) adjacent to `p` (`hp : p ≠ l`), and
`S : Finset (Fin n)` is a nonempty set such that every `v ∈ S` is of the form `φ ⟨p, hp⟩` for some
copy `φ : Copy (T.induce {x : V | x ≠ l}) G`, then there exists a copy `φ` with `φ ⟨p, hp⟩ ∈ S` such that:
`((Finset.univ.image φ).erase (φ ⟨p, hp⟩) \ G.neighborFinset (φ ⟨p, hp⟩)).card + 1 ≤ (G.neighborFinset (φ ⟨p, hp⟩) \ S).card`. -/
theorem single_leaf_shadow_witness {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hcardV : Fintype.card V = k + 1) (hnot : ¬ T.IsContained G)
    {l p : V} [Fintype (T.neighborSet l)] (hl : T.degree l = 1) (hpl : T.Adj p l) (hp : p ≠ l)
    (S : Finset (Fin n)) (hS : S.Nonempty)
    (hS_realiz : ∀ v ∈ S, ∃ φ : Copy (T.induce {x : V | x ≠ l}) G, φ ⟨p, hp⟩ = v) :
    ∃ φ : Copy (T.induce {x : V | x ≠ l}) G,
      φ ⟨p, hp⟩ ∈ S ∧
      G.neighborFinset (φ ⟨p, hp⟩) ⊆ (Finset.univ.image φ).erase (φ ⟨p, hp⟩) ∧
      ((Finset.univ.image φ).erase (φ ⟨p, hp⟩) \ G.neighborFinset (φ ⟨p, hp⟩)).card + 1 ≤
        (G.neighborFinset (φ ⟨p, hp⟩) \ S).card := by
  obtain ⟨v, hvS, hkv⟩ := heartsuit_exists hG S hS
  obtain ⟨φ, rfl⟩ := hS_realiz v hvS
  have hsub := leaf_shadow_subset_range hnot hl hpl hp φ
  refine ⟨φ, hvS, hsub, ?_⟩
  have hp_mem : φ ⟨p, hp⟩ ∈ Finset.univ.image φ :=
    Finset.mem_image_of_mem φ (Finset.mem_univ (⟨p, hp⟩ : {x : V | x ≠ l}))
  have hcard_sub : Fintype.card {x : V | x ≠ l} = k := by
    have h1 := card_subtype_notMem ({l} : Finset V)
    have h2 : Fintype.card {x : V | x ≠ l} = Fintype.card {x : V | x ∉ ({l} : Finset V)} := by
      refine Fintype.card_congr ?_
      exact
        { toFun := fun x => ⟨x.val, Finset.notMem_singleton.mpr x.property⟩
          invFun := fun x => ⟨x.val, Finset.notMem_singleton.mp x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [Finset.card_singleton] at h1
    omega
  have hI_card : (Finset.univ.image φ).card ≤ k := by
    calc (Finset.univ.image φ).card
      _ ≤ (Finset.univ : Finset {x : V | x ≠ l}).card := Finset.card_image_le
      _ = k := by rw [Finset.card_univ, hcard_sub]
  have hW_card : ((Finset.univ.image φ).erase (φ ⟨p, hp⟩)).card = (Finset.univ.image φ).card - 1 :=
    Finset.card_erase_of_mem hp_mem
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  have hnb : (G.neighborFinset (φ ⟨p, hp⟩)).card = G.degree (φ ⟨p, hp⟩) :=
    G.card_neighborFinset_eq_degree (φ ⟨p, hp⟩)
  have hI_pos : 1 ≤ (Finset.univ.image φ).card :=
    Finset.card_pos.mpr ⟨φ ⟨p, hp⟩, hp_mem⟩
  omega

/-
## 3. Explicit Copy Permutation and Cross-Swap Lemmas
-/

/-- Compose a copy `ψ : Copy T' G` with a permutation `σ : V' ≃ V'` whenever `ψ ∘ σ` maps edges of
`T'` to edges of `G`. -/
def copyCompEquivOfAdj {V' W : Type*} {T' : SimpleGraph V'} {G : SimpleGraph W}
    (ψ : Copy T' G) (σ : V' ≃ V')
    (hadj : ∀ a b : V', T'.Adj a b → G.Adj (ψ (σ a)) (ψ (σ b))) : Copy T' G where
  toHom :=
    { toFun := fun x => ψ (σ x)
      map_rel' := @hadj }
  injective' := ψ.injective.comp σ.injective

@[simp]
theorem copyCompEquivOfAdj_apply {V' W : Type*} {T' : SimpleGraph V'} {G : SimpleGraph W}
    (ψ : Copy T' G) (σ : V' ≃ V')
    (hadj : ∀ a b : V', T'.Adj a b → G.Adj (ψ (σ a)) (ψ (σ b))) (x : V') :
    copyCompEquivOfAdj ψ σ hadj x = ψ (σ x) :=
  rfl

/-- Swapping two leaves `v₁, v₂` of `T'` that have the same unique neighbor `r₀` in `T'` gives
a valid copy `ψ ∘ Equiv.swap v₁ v₂` of `T'` in `G`. -/
def copyCompSwapLeaves {V' W : Type*} [DecidableEq V'] {T' : SimpleGraph V'} {G : SimpleGraph W}
    (ψ : Copy T' G) {v₁ v₂ r₀ : V'}
    (hv₁ : ∀ w : V', T'.Adj v₁ w ↔ w = r₀)
    (hv₂ : ∀ w : V', T'.Adj v₂ w ↔ w = r₀) : Copy T' G :=
  copyCompEquivOfAdj ψ (Equiv.swap v₁ v₂) (by
    intro a b hab
    have hr₀_v₁ : r₀ ≠ v₁ := T'.ne_of_adj ((hv₁ r₀).mpr rfl).symm
    have hr₀_v₂ : r₀ ≠ v₂ := T'.ne_of_adj ((hv₂ r₀).mpr rfl).symm
    by_cases ha1 : a = v₁
    · subst ha1
      have hb : b = r₀ := (hv₁ b).mp hab
      subst hb
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hr₀_v₁ hr₀_v₂]
      exact ψ.toHom.map_adj ((hv₂ b).mpr rfl)
    · by_cases ha2 : a = v₂
      · subst ha2
        have hb : b = r₀ := (hv₂ b).mp hab
        subst hb
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hr₀_v₁ hr₀_v₂]
        exact ψ.toHom.map_adj ((hv₁ b).mpr rfl)
      · by_cases hb1 : b = v₁
        · subst hb1
          have ha : a = r₀ := (hv₁ a).mp hab.symm
          subst ha
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hr₀_v₁ hr₀_v₂]
          exact ψ.toHom.map_adj ((hv₂ a).mpr rfl).symm
        · by_cases hb2 : b = v₂
          · subst hb2
            have ha : a = r₀ := (hv₂ a).mp hab.symm
            subst ha
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hr₀_v₁ hr₀_v₂]
            exact ψ.toHom.map_adj ((hv₁ a).mpr rfl).symm
          · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
            exact ψ.toHom.map_adj hab)

/-- **Universal Sibling-Transposition Lemma (★_sib):** If `v₁` has unique neighbor `r₀` in `T'`,
`T'.Adj r₀ q`, and `ψ v₁` is adjacent in `G` to `ψ y` for every neighbor `y ≠ r₀` of `q` in `T'`,
then `ψ ∘ Equiv.swap v₁ q` is a copy of `T'` in `G` mapping `v₁` to `ψ q`. -/
def copyCompSwapSibling {V' W : Type*} [DecidableEq V'] {T' : SimpleGraph V'} {G : SimpleGraph W}
    (ψ : Copy T' G) {v₁ q r₀ : V'}
    (hv₁ : ∀ w : V', T'.Adj v₁ w ↔ w = r₀)
    (hrq : T'.Adj r₀ q)
    (hchild : ∀ y : V', T'.Adj q y → y ≠ r₀ → G.Adj (ψ v₁) (ψ y)) : Copy T' G :=
  copyCompEquivOfAdj ψ (Equiv.swap v₁ q) (by
    intro a b hab
    by_cases hvq : v₁ = q
    · subst hvq
      simp only [Equiv.swap_self]
      exact ψ.toHom.map_adj hab
    · have hr₀_v₁ : r₀ ≠ v₁ := T'.ne_of_adj ((hv₁ r₀).mpr rfl).symm
      have hr₀_q : r₀ ≠ q := T'.ne_of_adj hrq
      have hab_ne : a ≠ b := T'.ne_of_adj hab
      by_cases ha1 : a = v₁
      · subst ha1
        have hb : b = r₀ := (hv₁ b).mp hab
        subst hb
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hr₀_v₁ hr₀_q]
        exact ψ.toHom.map_adj hrq.symm
      · by_cases haq : a = q
        · subst haq
          rw [Equiv.swap_apply_right]
          by_cases hbr : b = r₀
          · subst hbr
            rw [Equiv.swap_apply_of_ne_of_ne hr₀_v₁ hr₀_q]
            exact ψ.toHom.map_adj ((hv₁ b).mpr rfl)
          · have hb1 : b ≠ v₁ := fun h => hr₀_q ((hv₁ a).mp (h ▸ hab.symm)).symm
            have hbq : b ≠ a := hab_ne.symm
            rw [Equiv.swap_apply_of_ne_of_ne hb1 hbq]
            exact hchild b hab hbr
        · by_cases hb1 : b = v₁
          · subst hb1
            have ha : a = r₀ := (hv₁ a).mp hab.symm
            subst ha
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hr₀_v₁ hr₀_q]
            exact ψ.toHom.map_adj hrq
          · by_cases hbq : b = q
            · subst hbq
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha1 haq]
              by_cases har : a = r₀
              · subst har
                exact ψ.toHom.map_adj ((hv₁ a).mpr rfl).symm
              · exact (hchild a hab.symm har).symm
            · rw [Equiv.swap_apply_of_ne_of_ne ha1 haq, Equiv.swap_apply_of_ne_of_ne hb1 hbq]
              exact ψ.toHom.map_adj hab)

/-- **Parent-Transposition Lemma (★_{r₀}):** If `v₁` has unique neighbor `r₀` in `T'`, and `ψ v₁`
is adjacent in `G` to `ψ y` for every neighbor `y ≠ v₁` of `r₀` in `T'`, then
`ψ ∘ Equiv.swap v₁ r₀` is a copy of `T'` in `G` mapping `v₁` to `ψ r₀`. -/
def copyCompSwapParent {V' W : Type*} [DecidableEq V'] {T' : SimpleGraph V'} {G : SimpleGraph W}
    (ψ : Copy T' G) {v₁ r₀ : V'}
    (hv₁ : ∀ w : V', T'.Adj v₁ w ↔ w = r₀)
    (hnb : ∀ y : V', T'.Adj r₀ y → y ≠ v₁ → G.Adj (ψ v₁) (ψ y)) : Copy T' G :=
  copyCompEquivOfAdj ψ (Equiv.swap v₁ r₀) (by
    intro a b hab
    have hr₀_v₁ : r₀ ≠ v₁ := T'.ne_of_adj ((hv₁ r₀).mpr rfl).symm
    have hab_ne : a ≠ b := T'.ne_of_adj hab
    by_cases ha1 : a = v₁
    · subst ha1
      have hb : b = r₀ := (hv₁ b).mp hab
      subst hb
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ψ.toHom.map_adj hab.symm
    · by_cases har : a = r₀
      · subst har
        rw [Equiv.swap_apply_right]
        by_cases hb1 : b = v₁
        · subst hb1
          rw [Equiv.swap_apply_left]
          exact ψ.toHom.map_adj hab.symm
        · have hbr : b ≠ a := hab_ne.symm
          rw [Equiv.swap_apply_of_ne_of_ne hb1 hbr]
          exact hnb b hab hb1
      · by_cases hb1 : b = v₁
        · subst hb1
          have ha : a = r₀ := (hv₁ a).mp hab.symm
          exact False.elim (har ha)
        · by_cases hbr : b = r₀
          · subst hbr
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha1 har]
            exact (hnb a hab.symm ha1).symm
          · rw [Equiv.swap_apply_of_ne_of_ne ha1 har, Equiv.swap_apply_of_ne_of_ne hb1 hbr]
            exact ψ.toHom.map_adj hab)

/-- **Universal Neighborhood Substitution / Cross-Swap Construction (★★★_UNIVERSAL):**
Suppose `l₁` is a leaf of `T` with unique neighbor `v₁`, and `v₁` has degree 2 in `T` with neighbors
`r₀` and `l₁` (`hr₀_v₁ : r₀ ≠ v₁`, `hr₀_l₁ : r₀ ≠ l₁`).
Given a copy `φ : Copy (T.induce {y : V | y ≠ v₁ ∧ y ≠ l₁}) G`, two distinct vertices
`w₁, w₂ ∉ Set.range φ` with `G.Adj (φ ⟨r₀, ⟨hr₀_v₁, hr₀_l₁⟩⟩) w₂`, and a vertex
`x : {y : V | y ≠ v₁ ∧ y ≠ l₁}` with `x.val ≠ r₀` such that:
- `G.Adj w₂ (φ x)`
- `∀ u : {y : V | y ≠ v₁ ∧ y ≠ l₁}, T.Adj x.val u.val → G.Adj w₁ (φ u)`
we can construct a copy of `T` in `G` by mapping `v₁ ↦ w₂`, `l₁ ↦ φ x`, `x.val ↦ w₁`, and all other
vertices `y ↦ φ y`. -/
def extendCopyOfUniversalCrossSwap {V W : Type*} [DecidableEq V] {T : SimpleGraph V}
    {G : SimpleGraph W} {v₁ l₁ r₀ : V}
    (hl₁ : ∀ w : V, T.Adj l₁ w ↔ w = v₁)
    (hv₁ : ∀ w : V, T.Adj v₁ w ↔ w = r₀ ∨ w = l₁)
    (hr₀_v₁ : r₀ ≠ v₁) (hr₀_l₁ : r₀ ≠ l₁)
    (φ : Copy (T.induce {y : V | y ≠ v₁ ∧ y ≠ l₁}) G)
    {w₁ w₂ : W} (hw_ne : w₁ ≠ w₂) (hw₁ : w₁ ∉ Set.range φ) (hw₂ : w₂ ∉ Set.range φ)
    (hr₀_w₂ : G.Adj (φ ⟨r₀, ⟨hr₀_v₁, hr₀_l₁⟩⟩) w₂)
    (x : {y : V | y ≠ v₁ ∧ y ≠ l₁}) (hx_r₀ : x.val ≠ r₀)
    (hx_w₂ : G.Adj w₂ (φ x))
    (hx_w₁ : ∀ u : {y : V | y ≠ v₁ ∧ y ≠ l₁}, T.Adj x.val u.val → G.Adj w₁ (φ u)) :
    Copy T G where
  toHom :=
    { toFun := fun y =>
        if hy1 : y = v₁ then w₂
        else if hy2 : y = l₁ then φ x
        else if hyx : y = x.val then w₁
        else φ ⟨y, ⟨hy1, hy2⟩⟩
      map_rel' := by
        intro a b hab
        have hab_ne : a ≠ b := T.ne_of_adj hab
        have hv₁_l₁ : v₁ ≠ l₁ := T.ne_of_adj ((hl₁ v₁).mpr rfl).symm
        by_cases ha1 : a = v₁
        · subst ha1
          rw [dif_pos rfl]
          rcases (hv₁ b).mp hab with rfl | rfl
          · rw [dif_neg hr₀_v₁, dif_neg hr₀_l₁, dif_neg hx_r₀.symm]
            exact hr₀_w₂.symm
          · rw [dif_neg hv₁_l₁.symm, dif_pos rfl]
            exact hx_w₂
        · rw [dif_neg ha1]
          by_cases hb1 : b = v₁
          · subst hb1
            rw [dif_pos rfl]
            rcases (hv₁ a).mp hab.symm with rfl | rfl
            · rw [dif_neg hr₀_l₁, dif_neg hx_r₀.symm]
              exact hr₀_w₂
            · rw [dif_pos rfl]
              exact hx_w₂.symm
          · rw [dif_neg hb1]
            by_cases ha2 : a = l₁
            · exact False.elim (hb1 ((hl₁ b).mp (ha2 ▸ hab)))
            · rw [dif_neg ha2]
              by_cases hb2 : b = l₁
              · exact False.elim (ha1 ((hl₁ a).mp (hb2 ▸ hab.symm)))
              · rw [dif_neg hb2]
                by_cases hax : a = x.val
                · subst hax
                  have hbx : b ≠ x.val := hab_ne.symm
                  rw [dif_pos rfl, dif_neg hbx]
                  exact hx_w₁ ⟨b, ⟨hb1, hb2⟩⟩ hab
                · rw [dif_neg hax]
                  by_cases hbx : b = x.val
                  · subst hbx
                    rw [dif_pos rfl]
                    exact (hx_w₁ ⟨a, ⟨ha1, ha2⟩⟩ hab.symm).symm
                  · rw [dif_neg hbx]
                    exact φ.toHom.map_adj hab }
  injective' := by
    intro a b hab
    dsimp at hab
    by_cases ha1 : a = v₁ <;> by_cases hb1 : b = v₁
    · exact ha1.trans hb1.symm
    · rw [dif_pos ha1, dif_neg hb1] at hab
      by_cases hb2 : b = l₁
      · rw [dif_pos hb2] at hab
        exact False.elim (hw₂ ⟨x, hab.symm⟩)
      · rw [dif_neg hb2] at hab
        by_cases hbx : b = x.val
        · rw [if_pos hbx] at hab
          exact False.elim (hw_ne hab.symm)
        · rw [if_neg hbx] at hab
          exact False.elim (hw₂ ⟨⟨b, ⟨hb1, hb2⟩⟩, hab.symm⟩)
    · rw [dif_neg ha1, dif_pos hb1] at hab
      by_cases ha2 : a = l₁
      · rw [dif_pos ha2] at hab
        exact False.elim (hw₂ ⟨x, hab⟩)
      · rw [dif_neg ha2] at hab
        by_cases hax : a = x.val
        · rw [if_pos hax] at hab
          exact False.elim (hw_ne hab)
        · rw [if_neg hax] at hab
          exact False.elim (hw₂ ⟨⟨a, ⟨ha1, ha2⟩⟩, hab⟩)
    · rw [dif_neg ha1, dif_neg hb1] at hab
      by_cases ha2 : a = l₁ <;> by_cases hb2 : b = l₁
      · exact ha2.trans hb2.symm
      · rw [dif_pos ha2, dif_neg hb2] at hab
        by_cases hbx : b = x.val
        · rw [if_pos hbx] at hab
          exact False.elim (hw₁ ⟨x, hab⟩)
        · rw [if_neg hbx] at hab
          exact False.elim (hbx (congrArg Subtype.val (φ.injective hab)).symm)
      · rw [dif_neg ha2, dif_pos hb2] at hab
        by_cases hax : a = x.val
        · rw [if_pos hax] at hab
          exact False.elim (hw₁ ⟨x, hab.symm⟩)
        · rw [if_neg hax] at hab
          exact False.elim (hax (congrArg Subtype.val (φ.injective hab)))
      · rw [dif_neg ha2, dif_neg hb2] at hab
        by_cases hax : a = x.val <;> by_cases hbx : b = x.val
        · exact hax.trans hbx.symm
        · rw [if_pos hax, if_neg hbx] at hab
          exact False.elim (hw₁ ⟨⟨b, ⟨hb1, hb2⟩⟩, hab.symm⟩)
        · rw [if_neg hax, if_pos hbx] at hab
          exact False.elim (hw₁ ⟨⟨a, ⟨ha1, ha2⟩⟩, hab⟩)
        · rw [if_neg hax, if_neg hbx] at hab
          exact congrArg Subtype.val (φ.injective hab)

/-- Existence form of `extendCopyOfUniversalCrossSwap` (★★★_UNIVERSAL). -/
theorem isContained_of_universal_cross_swap {V W : Type*} [DecidableEq V] {T : SimpleGraph V}
    {G : SimpleGraph W} {v₁ l₁ r₀ : V}
    (hl₁ : ∀ w : V, T.Adj l₁ w ↔ w = v₁)
    (hv₁ : ∀ w : V, T.Adj v₁ w ↔ w = r₀ ∨ w = l₁)
    (hr₀_v₁ : r₀ ≠ v₁) (hr₀_l₁ : r₀ ≠ l₁)
    (φ : Copy (T.induce {y : V | y ≠ v₁ ∧ y ≠ l₁}) G)
    {w₁ w₂ : W} (hw_ne : w₁ ≠ w₂) (hw₁ : w₁ ∉ Set.range φ) (hw₂ : w₂ ∉ Set.range φ)
    (hr₀_w₂ : G.Adj (φ ⟨r₀, ⟨hr₀_v₁, hr₀_l₁⟩⟩) w₂)
    (x : {y : V | y ≠ v₁ ∧ y ≠ l₁}) (hx_r₀ : x.val ≠ r₀)
    (hx_w₂ : G.Adj w₂ (φ x))
    (hx_w₁ : ∀ u : {y : V | y ≠ v₁ ∧ y ≠ l₁}, T.Adj x.val u.val → G.Adj w₁ (φ u)) :
    T.IsContained G :=
  ⟨extendCopyOfUniversalCrossSwap hl₁ hv₁ hr₀_v₁ hr₀_l₁ φ hw_ne hw₁ hw₂ hr₀_w₂ x hx_r₀ hx_w₂ hx_w₁⟩

/-
## 4. Induced Pullback Co-Criticality on a Single Copy (★★★_{W'})
-/

/-- Given an embedding `f : V ↪ Fin n` and a copy `π : Copy T' (G.comap f)`,
composing `π` with `f` gives a copy of `T'` in `G`. -/
def copyMapComap {V' V : Type*} {n : ℕ} {T' : SimpleGraph V'} {G : SimpleGraph (Fin n)}
    (f : V ↪ Fin n) (π : Copy T' (G.comap f)) : Copy T' G where
  toHom :=
    { toFun := fun x => f (π x)
      map_rel' := fun {_ _} hab => π.toHom.map_adj hab }
  injective' := f.injective.comp π.injective

/-- If `¬ T.IsContained G`, `f : V ↪ Fin n`, `l` is a leaf of `T` adjacent to `p`, and
`π : Copy (T.induce {x : V | x ≠ l}) (G.comap f)` maps `⟨p, hp⟩` to `u`, then every `G`-neighbor
of `f u` lies in `(Finset.univ.image π).erase u` mapped by `f`. -/
theorem neighborFinset_subset_map_of_copy_comap {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hnot : ¬ T.IsContained G) (f : V ↪ Fin n)
    {l p u : V} [Fintype (T.neighborSet l)] (hl : T.degree l = 1) (hpl : T.Adj p l) (hp : p ≠ l)
    (π : Copy (T.induce {x : V | x ≠ l}) (G.comap f)) (hπ : π ⟨p, hp⟩ = u) :
    G.neighborFinset (f u) ⊆ ((Finset.univ.image π).erase u).map f := by
  have hsub := leaf_shadow_subset_range hnot hl hpl hp (copyMapComap f π)
  have hfu : copyMapComap f π ⟨p, hp⟩ = f u := congrArg f hπ
  rw [hfu] at hsub
  refine hsub.trans ?_
  intro z hz
  rw [Finset.mem_erase] at hz
  rcases Finset.mem_image.mp hz.2 with ⟨w, hw, rfl⟩
  rw [Finset.mem_map]
  refine ⟨π w, Finset.mem_erase.mpr ⟨fun h => hz.1 (congrArg f h), ?_⟩, rfl⟩
  exact Finset.mem_image_of_mem π hw

/-- Under the hypotheses of `neighborFinset_subset_map_of_copy_comap`, the degree and external
neighborhood of `f u` in `G` coincide with those of `u` in `H = G.comap f`. -/
theorem degree_and_sdiff_eq_comap_of_copy {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hnot : ¬ T.IsContained G) (f : V ↪ Fin n)
    {l p u : V} [Fintype (T.neighborSet l)] (hl : T.degree l = 1) (hpl : T.Adj p l) (hp : p ≠ l)
    (π : Copy (T.induce {x : V | x ≠ l}) (G.comap f)) (hπ : π ⟨p, hp⟩ = u)
    (S' : Finset V) :
    G.degree (f u) = (G.comap f).degree u ∧
      (G.neighborFinset (f u) \ S'.map f).card = ((G.comap f).neighborFinset u \ S').card ∧
      (G.comap f).neighborFinset u ⊆ (Finset.univ.image π).erase u := by
  have hsub := neighborFinset_subset_map_of_copy_comap hnot f hl hpl hp π hπ
  have hmap_nb : ((G.comap f).neighborFinset u).map f = G.neighborFinset (f u) := by
    ext z
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj]
    constructor
    · rintro ⟨w, hwu, rfl⟩
      exact hwu
    · intro hfz
      have hz_mem : z ∈ ((Finset.univ.image π).erase u).map f :=
        hsub ((G.mem_neighborFinset _ _).mpr hfz)
      rcases Finset.mem_map.mp hz_mem with ⟨w, _, rfl⟩
      exact ⟨w, hfz, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← G.card_neighborFinset_eq_degree, ← (G.comap f).card_neighborFinset_eq_degree,
      ← hmap_nb, Finset.card_map]
  · rw [← hmap_nb, ← Finset.map_sdiff, Finset.card_map]
  · intro w hw
    have hfw : f w ∈ ((Finset.univ.image π).erase u).map f := by
      apply hsub
      rw [← hmap_nb]
      exact Finset.mem_map_of_mem f hw
    rcases Finset.mem_map.mp hfw with ⟨w', hw', hfw'⟩
    exact f.injective hfw' ▸ hw'

/-- **Single-Copy Pullback Co-Criticality Sum (★★★_{W'}):**
For any `f : V ↪ Fin n` and any nonempty `S' : Finset V` such that every `u ∈ S'` is the image of
`p_T(l)` under some copy of `T - l` in `G.comap f`, we have:
`(k - 1) * S'.card + 1 ≤ ∑ u ∈ S', ((G.comap f).degree u + ((G.comap f).neighborFinset u \ S').card)`. -/
theorem heartsuit_sum_comap {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hnot : ¬ T.IsContained G)
    (f : V ↪ Fin n) (S' : Finset V) (hS' : S'.Nonempty)
    (hS'_realiz : ∀ u ∈ S', ∃ (l p : V) (hp : p ≠ l) (π : Copy (T.induce {x : V | x ≠ l}) (G.comap f)),
      T.degree l = 1 ∧ T.Adj p l ∧ π ⟨p, hp⟩ = u) :
    (k - 1) * S'.card + 1 ≤
      ∑ u ∈ S', ((G.comap f).degree u + ((G.comap f).neighborFinset u \ S').card) := by
  have hsum := heartsuit_sum hG (S'.map f) (hS'.map)
  rw [Finset.card_map, Finset.sum_map] at hsum
  refine hsum.trans (Finset.sum_le_sum fun u hu => ?_)
  obtain ⟨l, p, hp, π, hl, hpl, hπ⟩ := hS'_realiz u hu
  obtain ⟨hdeg, hsdiff, _⟩ := degree_and_sdiff_eq_comap_of_copy hnot f hl hpl hp π hπ S'
  omega

/-
## 5. Universal Leaf-Transfer, Branch-Star Extension, and Two-Star Extension
-/

/-- **Universal Leaf-Transfer Lemma (`★_transfer`):**
If `l₁` is a leaf of `T` with unique neighbor `v₁` (`v₁ ≠ l₁`), `l₂` is any vertex of `T` with
`l₁ ≠ l₂`, and `φ : Copy (T.induce {x : V | x ≠ l₁}) G` satisfies
`G.Adj (φ ⟨v₁, hv₁_l₁⟩) (φ ⟨l₂, hl_ne.symm⟩)`, then mapping `l₁ ↦ φ l₂` and `x ↦ φ x` (`x ≠ l₁`)
gives a copy of `T.induce {x : V | x ≠ l₂}` in `G` with the exact same vertex image as `φ`. -/
def copyOfLeafTransfer {V W : Type*} [DecidableEq V] {T : SimpleGraph V} {G : SimpleGraph W}
    {l₁ l₂ v₁ : V} (hl_ne : l₁ ≠ l₂) (hv₁_l₁ : v₁ ≠ l₁)
    (hl₁ : ∀ w : V, T.Adj l₁ w ↔ w = v₁)
    (φ : Copy (T.induce {x : V | x ≠ l₁}) G)
    (hadj : G.Adj (φ ⟨v₁, hv₁_l₁⟩) (φ ⟨l₂, hl_ne.symm⟩)) :
    Copy (T.induce {x : V | x ≠ l₂}) G where
  toHom :=
    { toFun := fun x => if hx : x.val = l₁ then φ ⟨l₂, hl_ne.symm⟩ else φ ⟨x.val, hx⟩
      map_rel' := by
        intro x y hxy
        change T.Adj x.val y.val at hxy
        by_cases hx : x.val = l₁
        · have hy : y.val = v₁ := (hl₁ y.val).mp (hx ▸ hxy)
          rw [dif_pos hx, dif_neg (hy ▸ hv₁_l₁)]
          have hy_eq : (⟨y.val, hy ▸ hv₁_l₁⟩ : {z : V | z ≠ l₁}) = ⟨v₁, hv₁_l₁⟩ :=
            Subtype.ext hy
          rw [hy_eq]
          exact hadj.symm
        · by_cases hy : y.val = l₁
          · have hx_v₁ : x.val = v₁ := (hl₁ x.val).mp (hy ▸ hxy.symm)
            rw [dif_neg hx, dif_pos hy]
            have hx_eq : (⟨x.val, hx⟩ : {z : V | z ≠ l₁}) = ⟨v₁, hv₁_l₁⟩ :=
              Subtype.ext hx_v₁
            rw [hx_eq]
            exact hadj
          · rw [dif_neg hx, dif_neg hy]
            exact φ.toHom.map_adj hxy }
  injective' := by
    intro x y hxy
    dsimp at hxy
    by_cases hx : x.val = l₁ <;> by_cases hy : y.val = l₁
    · exact Subtype.ext (hx.trans hy.symm)
    · rw [dif_pos hx, dif_neg hy] at hxy
      have h_eq := congrArg Subtype.val (φ.injective hxy)
      exact False.elim (y.property h_eq.symm)
    · rw [dif_neg hx, dif_pos hy] at hxy
      have h_eq := congrArg Subtype.val (φ.injective hxy)
      exact False.elim (x.property h_eq)
    · rw [dif_neg hx, dif_neg hy] at hxy
      have h_eq := congrArg Subtype.val (φ.injective hxy)
      exact Subtype.ext h_eq

@[simp]
theorem copyOfLeafTransfer_apply_ne {V W : Type*} [DecidableEq V] {T : SimpleGraph V}
    {G : SimpleGraph W} {l₁ l₂ v₁ : V} (hl_ne : l₁ ≠ l₂) (hv₁_l₁ : v₁ ≠ l₁)
    (hl₁ : ∀ w : V, T.Adj l₁ w ↔ w = v₁)
    (φ : Copy (T.induce {x : V | x ≠ l₁}) G)
    (hadj : G.Adj (φ ⟨v₁, hv₁_l₁⟩) (φ ⟨l₂, hl_ne.symm⟩))
    (x : {z : V | z ≠ l₂}) (hx : x.val ≠ l₁) :
    copyOfLeafTransfer hl_ne hv₁_l₁ hl₁ φ hadj x = φ ⟨x.val, hx⟩ := by
  change (if h : x.val = l₁ then φ ⟨l₂, hl_ne.symm⟩ else φ ⟨x.val, h⟩) = φ ⟨x.val, hx⟩
  rw [dif_neg hx]

/-- Branch-star extension: if `v₁` is a core-leaf of `T` with parent `r₀` and leaf set `L₁`,
`φ : Copy (T.induce {x : V | x ≠ v₁ ∧ x ∉ L₁}) G`, and `w ∉ Finset.univ.image φ` is adjacent to
`φ r₀` and has at least `L₁.card` neighbors outside `Finset.univ.image φ`, then `φ` extends to a
copy of `T` in `G`. -/
noncomputable def extendCopyOfBranchStar {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ r₀ : V} (L₁ : Finset V) (hv₁_notMem : v₁ ∉ L₁)
    (hr₀_ne : r₀ ≠ v₁) (hr₀_notMem : r₀ ∉ L₁)
    (hL₁ : ∀ l ∈ L₁, ∀ u : V, T.Adj l u ↔ u = v₁)
    (hv₁ : ∀ u : V, T.Adj v₁ u ↔ u = r₀ ∨ u ∈ L₁)
    (φ : Copy (T.induce {x : V | x ≠ v₁ ∧ x ∉ L₁}) G)
    {w : Fin n} (hw_notMem : w ∉ Finset.univ.image φ)
    (hw_adj : G.Adj (φ ⟨r₀, ⟨hr₀_ne, hr₀_notMem⟩⟩) w)
    (hcard : L₁.card ≤ (G.neighborFinset w \ Finset.univ.image φ).card) :
    Copy T G := by
  classical
  let B : Finset (Fin n) := G.neighborFinset w \ Finset.univ.image φ
  have hcard_coe : Fintype.card L₁ ≤ Fintype.card B := by
    simpa [Fintype.card_coe] using hcard
  let emb : L₁ ↪ B := Classical.choice (Function.Embedding.nonempty_of_card_le hcard_coe)
  refine
    { toHom :=
        { toFun := fun x =>
            if hx_v₁ : x = v₁ then w
            else if hx_L₁ : x ∈ L₁ then (emb ⟨x, hx_L₁⟩).val
            else φ ⟨x, ⟨hx_v₁, hx_L₁⟩⟩
          map_rel' := ?_ }
      injective' := ?_ }
  · intro x y hxy
    by_cases hx_v₁ : x = v₁
    · subst hx_v₁
      rw [dif_pos rfl]
      rcases (hv₁ y).mp hxy with rfl | hy_L₁
      · rw [dif_neg hr₀_ne, dif_neg hr₀_notMem]
        exact hw_adj.symm
      · have hy_ne : y ≠ x := fun h => hv₁_notMem (h ▸ hy_L₁)
        rw [dif_neg hy_ne, dif_pos hy_L₁]
        have hmem : (emb ⟨y, hy_L₁⟩).val ∈ B := (emb ⟨y, hy_L₁⟩).property
        exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hmem).1
    · by_cases hy_v₁ : y = v₁
      · subst hy_v₁
        rw [dif_pos rfl]
        rcases (hv₁ x).mp hxy.symm with rfl | hx_L₁
        · rw [dif_neg hr₀_ne, dif_neg hr₀_notMem]
          exact hw_adj
        · rw [dif_neg hx_v₁, dif_pos hx_L₁]
          have hmem : (emb ⟨x, hx_L₁⟩).val ∈ B := (emb ⟨x, hx_L₁⟩).property
          exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hmem).1).symm
      · by_cases hx_L₁ : x ∈ L₁
        · exact False.elim (hy_v₁ ((hL₁ x hx_L₁ y).mp hxy))
        · by_cases hy_L₁ : y ∈ L₁
          · exact False.elim (hx_v₁ ((hL₁ y hy_L₁ x).mp hxy.symm))
          · rw [dif_neg hx_v₁, dif_neg hx_L₁, dif_neg hy_v₁, dif_neg hy_L₁]
            exact φ.toHom.map_adj hxy
  · intro x y hxy
    dsimp at hxy
    by_cases hx_v₁ : x = v₁ <;> by_cases hy_v₁ : y = v₁
    · exact hx_v₁.trans hy_v₁.symm
    · rw [dif_pos hx_v₁, dif_neg hy_v₁] at hxy
      by_cases hy_L₁ : y ∈ L₁
      · rw [dif_pos hy_L₁] at hxy
        have hmem : (emb ⟨y, hy_L₁⟩).val ∈ B := (emb ⟨y, hy_L₁⟩).property
        have hadj_w : G.Adj w (emb ⟨y, hy_L₁⟩).val :=
          (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hmem).1
        exact False.elim (G.loopless.irrefl w (hxy ▸ hadj_w))
      · rw [dif_neg hy_L₁] at hxy
        exact False.elim (hw_notMem (hxy ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)))
    · rw [dif_neg hx_v₁, dif_pos hy_v₁] at hxy
      by_cases hx_L₁ : x ∈ L₁
      · rw [dif_pos hx_L₁] at hxy
        have hmem : (emb ⟨x, hx_L₁⟩).val ∈ B := (emb ⟨x, hx_L₁⟩).property
        have hadj_w : G.Adj w (emb ⟨x, hx_L₁⟩).val :=
          (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hmem).1
        exact False.elim (G.loopless.irrefl w (hxy.symm ▸ hadj_w))
      · rw [dif_neg hx_L₁] at hxy
        exact False.elim (hw_notMem (hxy.symm ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)))
    · rw [dif_neg hx_v₁, dif_neg hy_v₁] at hxy
      by_cases hx_L₁ : x ∈ L₁ <;> by_cases hy_L₁ : y ∈ L₁
      · rw [dif_pos hx_L₁, dif_pos hy_L₁] at hxy
        exact congrArg Subtype.val (emb.injective (Subtype.ext hxy))
      · rw [dif_pos hx_L₁, dif_neg hy_L₁] at hxy
        have hmem : (emb ⟨x, hx_L₁⟩).val ∈ B := (emb ⟨x, hx_L₁⟩).property
        have hnot : (emb ⟨x, hx_L₁⟩).val ∉ Finset.univ.image φ := (Finset.mem_sdiff.mp hmem).2
        exact False.elim (hnot (hxy ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)))
      · rw [dif_neg hx_L₁, dif_pos hy_L₁] at hxy
        have hmem : (emb ⟨y, hy_L₁⟩).val ∈ B := (emb ⟨y, hy_L₁⟩).property
        have hnot : (emb ⟨y, hy_L₁⟩).val ∉ Finset.univ.image φ := (Finset.mem_sdiff.mp hmem).2
        exact False.elim (hnot (hxy.symm ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)))
      · rw [dif_neg hx_L₁, dif_neg hy_L₁] at hxy
        exact congrArg Subtype.val (φ.injective hxy)

/-- If `¬ T.IsContained G`, every neighbor `w` of `φ r₀` outside `Finset.univ.image φ` has
strictly fewer than `L₁.card` neighbors outside `Finset.univ.image φ`. -/
theorem branch_neighbor_sdiff_card_lt {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hnot : ¬ T.IsContained G)
    {v₁ r₀ : V} (L₁ : Finset V) (hv₁_notMem : v₁ ∉ L₁)
    (hr₀_ne : r₀ ≠ v₁) (hr₀_notMem : r₀ ∉ L₁)
    (hL₁ : ∀ l ∈ L₁, ∀ u : V, T.Adj l u ↔ u = v₁)
    (hv₁ : ∀ u : V, T.Adj v₁ u ↔ u = r₀ ∨ u ∈ L₁)
    (φ : Copy (T.induce {x : V | x ≠ v₁ ∧ x ∉ L₁}) G)
    {w : Fin n} (hw_notMem : w ∉ Finset.univ.image φ)
    (hw_adj : G.Adj (φ ⟨r₀, ⟨hr₀_ne, hr₀_notMem⟩⟩) w) :
    (G.neighborFinset w \ Finset.univ.image φ).card < L₁.card := by
  by_contra hge
  exact hnot ⟨extendCopyOfBranchStar L₁ hv₁_notMem hr₀_ne hr₀_notMem hL₁ hv₁ φ hw_notMem hw_adj
    (Nat.le_of_not_lt hge)⟩

/-- **Two-Star Simultaneous Extension (`★★★_TWO-STAR`):**
If `L₁, L₂` are leaf sets of `T` attached to `v₁, v₂ ∉ L₁ ∪ L₂`,
`φ₀ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G`, `v₁`'s image has at least `L₁.card` neighbors
outside `Finset.univ.image φ₀`, and `v₂`'s image has at least `L₁.card + L₂.card` neighbors
outside `Finset.univ.image φ₀`, then `φ₀` extends to a copy of `T` in `G`. -/
noncomputable def extendCopyOfTwoStars {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} (L₁ L₂ : Finset V)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (φ₀ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard₁ : L₁.card ≤ (G.neighborFinset (φ₀ ⟨v₁, hv₁⟩) \ Finset.univ.image φ₀).card)
    (hcard₂ : L₁.card + L₂.card ≤ (G.neighborFinset (φ₀ ⟨v₂, hv₂⟩) \ Finset.univ.image φ₀).card) :
    Copy T G := by
  classical
  let B₁ : Finset (Fin n) := G.neighborFinset (φ₀ ⟨v₁, hv₁⟩) \ Finset.univ.image φ₀
  have hcard₁_coe : Fintype.card L₁ ≤ Fintype.card B₁ := by
    simpa [Fintype.card_coe] using hcard₁
  let emb₁ : L₁ ↪ B₁ := Classical.choice (Function.Embedding.nonempty_of_card_le hcard₁_coe)
  let U₁ : Finset (Fin n) := Finset.univ.image (fun x : L₁ => (emb₁ x).val)
  have hU₁_card : U₁.card = L₁.card := by
    have hinj : Function.Injective (fun x : L₁ => (emb₁ x).val) :=
      Subtype.val_injective.comp emb₁.injective
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  let A₂ : Finset (Fin n) := G.neighborFinset (φ₀ ⟨v₂, hv₂⟩) \ Finset.univ.image φ₀
  let B₂ : Finset (Fin n) := A₂ \ U₁
  have hcard₂_coe : Fintype.card L₂ ≤ Fintype.card B₂ := by
    rw [Fintype.card_coe, Fintype.card_coe]
    change L₁.card + L₂.card ≤ A₂.card at hcard₂
    have hsdiff : A₂.card ≤ B₂.card + U₁.card := by
      have h := Finset.card_sdiff_add_card_inter A₂ U₁
      have hinter : (A₂ ∩ U₁).card ≤ U₁.card := Finset.card_le_card Finset.inter_subset_right
      change B₂.card + (A₂ ∩ U₁).card = A₂.card at h
      omega
    omega
  let emb₂ : L₂ ↪ B₂ := Classical.choice (Function.Embedding.nonempty_of_card_le hcard₂_coe)
  have hv₁_L₁ : v₁ ∉ L₁ := fun h => hv₁ (Finset.mem_union_left _ h)
  have hv₁_L₂ : v₁ ∉ L₂ := fun h => hv₁ (Finset.mem_union_right _ h)
  have hv₂_L₁ : v₂ ∉ L₁ := fun h => hv₂ (Finset.mem_union_left _ h)
  have hv₂_L₂ : v₂ ∉ L₂ := fun h => hv₂ (Finset.mem_union_right _ h)
  refine
    { toHom :=
        { toFun := fun x =>
            if hx₁ : x ∈ L₁ then (emb₁ ⟨x, hx₁⟩).val
            else if hx₂ : x ∈ L₂ then (emb₂ ⟨x, hx₂⟩).val
            else φ₀ ⟨x, Finset.notMem_union.mpr ⟨hx₁, hx₂⟩⟩
          map_rel' := ?_ }
      injective' := ?_ }
  · intro x y hxy
    by_cases hx₁ : x ∈ L₁
    · have hy : y = v₁ := (hL₁ x hx₁ y).mp hxy
      subst hy
      rw [dif_pos hx₁, dif_neg hv₁_L₁, dif_neg hv₁_L₂]
      have hmem : (emb₁ ⟨x, hx₁⟩).val ∈ B₁ := (emb₁ ⟨x, hx₁⟩).property
      exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hmem).1).symm
    · by_cases hy₁ : y ∈ L₁
      · have hx : x = v₁ := (hL₁ y hy₁ x).mp hxy.symm
        subst hx
        rw [dif_neg hv₁_L₁, dif_neg hv₁_L₂, dif_pos hy₁]
        have hmem : (emb₁ ⟨y, hy₁⟩).val ∈ B₁ := (emb₁ ⟨y, hy₁⟩).property
        exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hmem).1
      · by_cases hx₂ : x ∈ L₂
        · have hy : y = v₂ := (hL₂ x hx₂ y).mp hxy
          subst hy
          rw [dif_neg hx₁, dif_pos hx₂, dif_neg hv₂_L₁, dif_neg hv₂_L₂]
          have hmem : (emb₂ ⟨x, hx₂⟩).val ∈ A₂ := (Finset.mem_sdiff.mp (emb₂ ⟨x, hx₂⟩).property).1
          exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hmem).1).symm
        · by_cases hy₂ : y ∈ L₂
          · have hx : x = v₂ := (hL₂ y hy₂ x).mp hxy.symm
            subst hx
            rw [dif_neg hv₂_L₁, dif_neg hv₂_L₂, dif_neg hy₁, dif_pos hy₂]
            have hmem : (emb₂ ⟨y, hy₂⟩).val ∈ A₂ := (Finset.mem_sdiff.mp (emb₂ ⟨y, hy₂⟩).property).1
            exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hmem).1
          · rw [dif_neg hx₁, dif_neg hx₂, dif_neg hy₁, dif_neg hy₂]
            exact φ₀.toHom.map_adj hxy
  · intro x y hxy
    dsimp at hxy
    by_cases hx₁ : x ∈ L₁ <;> by_cases hy₁ : y ∈ L₁
    · rw [dif_pos hx₁, dif_pos hy₁] at hxy
      exact congrArg Subtype.val (emb₁.injective (Subtype.ext hxy))
    · rw [dif_pos hx₁, dif_neg hy₁] at hxy
      by_cases hy₂ : y ∈ L₂
      · rw [dif_pos hy₂] at hxy
        have hnotU₁ : (emb₂ ⟨y, hy₂⟩).val ∉ U₁ := (Finset.mem_sdiff.mp (emb₂ ⟨y, hy₂⟩).property).2
        have hinU₁ : (emb₁ ⟨x, hx₁⟩).val ∈ U₁ :=
          Finset.mem_image_of_mem (fun z : L₁ => (emb₁ z).val) (Finset.mem_univ (⟨x, hx₁⟩ : L₁))
        exact False.elim (hnotU₁ (hxy ▸ hinU₁))
      · rw [dif_neg hy₂] at hxy
        have hnot : (emb₁ ⟨x, hx₁⟩).val ∉ Finset.univ.image φ₀ :=
          (Finset.mem_sdiff.mp (emb₁ ⟨x, hx₁⟩).property).2
        exact False.elim (hnot (hxy ▸ Finset.mem_image_of_mem φ₀ (Finset.mem_univ _)))
    · rw [dif_neg hx₁, dif_pos hy₁] at hxy
      by_cases hx₂ : x ∈ L₂
      · rw [dif_pos hx₂] at hxy
        have hnotU₁ : (emb₂ ⟨x, hx₂⟩).val ∉ U₁ := (Finset.mem_sdiff.mp (emb₂ ⟨x, hx₂⟩).property).2
        have hinU₁ : (emb₁ ⟨y, hy₁⟩).val ∈ U₁ :=
          Finset.mem_image_of_mem (fun z : L₁ => (emb₁ z).val) (Finset.mem_univ (⟨y, hy₁⟩ : L₁))
        exact False.elim (hnotU₁ (hxy.symm ▸ hinU₁))
      · rw [dif_neg hx₂] at hxy
        have hnot : (emb₁ ⟨y, hy₁⟩).val ∉ Finset.univ.image φ₀ :=
          (Finset.mem_sdiff.mp (emb₁ ⟨y, hy₁⟩).property).2
        exact False.elim (hnot (hxy.symm ▸ Finset.mem_image_of_mem φ₀ (Finset.mem_univ _)))
    · rw [dif_neg hx₁, dif_neg hy₁] at hxy
      by_cases hx₂ : x ∈ L₂ <;> by_cases hy₂ : y ∈ L₂
      · rw [dif_pos hx₂, dif_pos hy₂] at hxy
        exact congrArg Subtype.val (emb₂.injective (Subtype.ext hxy))
      · rw [dif_pos hx₂, dif_neg hy₂] at hxy
        have hmemA₂ : (emb₂ ⟨x, hx₂⟩).val ∈ A₂ := (Finset.mem_sdiff.mp (emb₂ ⟨x, hx₂⟩).property).1
        have hnot : (emb₂ ⟨x, hx₂⟩).val ∉ Finset.univ.image φ₀ := (Finset.mem_sdiff.mp hmemA₂).2
        exact False.elim (hnot (hxy ▸ Finset.mem_image_of_mem φ₀ (Finset.mem_univ _)))
      · rw [dif_neg hx₂, dif_pos hy₂] at hxy
        have hmemA₂ : (emb₂ ⟨y, hy₂⟩).val ∈ A₂ := (Finset.mem_sdiff.mp (emb₂ ⟨y, hy₂⟩).property).1
        have hnot : (emb₂ ⟨y, hy₂⟩).val ∉ Finset.univ.image φ₀ := (Finset.mem_sdiff.mp hmemA₂).2
        exact False.elim (hnot (hxy.symm ▸ Finset.mem_image_of_mem φ₀ (Finset.mem_univ _)))
      · rw [dif_neg hx₂, dif_neg hy₂] at hxy
        exact congrArg Subtype.val (φ₀.injective hxy)

/-- Existence form of `extendCopyOfTwoStars` (`★★★_TWO-STAR`). -/
theorem isContained_of_two_star_extension {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} (L₁ L₂ : Finset V)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (φ₀ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard₁ : L₁.card ≤ (G.neighborFinset (φ₀ ⟨v₁, hv₁⟩) \ Finset.univ.image φ₀).card)
    (hcard₂ : L₁.card + L₂.card ≤ (G.neighborFinset (φ₀ ⟨v₂, hv₂⟩) \ Finset.univ.image φ₀).card) :
    T.IsContained G :=
  ⟨extendCopyOfTwoStars L₁ L₂ hv₁ hv₂ hL₁ hL₂ φ₀ hcard₁ hcard₂⟩

/-- Contrapositive of `isContained_of_two_star_extension`: if `¬ T.IsContained G` and `φ₀ v₂` has at
least `L₁.card + L₂.card` neighbors outside `Finset.univ.image φ₀`, then `φ₀ v₁` has strictly fewer
than `L₁.card` neighbors outside `Finset.univ.image φ₀`. -/
theorem two_star_shadow_sdiff_card_lt {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hnot : ¬ T.IsContained G)
    {v₁ v₂ : V} (L₁ L₂ : Finset V)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (φ₀ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard₂ : L₁.card + L₂.card ≤ (G.neighborFinset (φ₀ ⟨v₂, hv₂⟩) \ Finset.univ.image φ₀).card) :
    (G.neighborFinset (φ₀ ⟨v₁, hv₁⟩) \ Finset.univ.image φ₀).card < L₁.card := by
  by_contra hge
  exact hnot (isContained_of_two_star_extension L₁ L₂ hv₁ hv₂ hL₁ hL₂ φ₀
    (Nat.le_of_not_lt hge) hcard₂)

/-- **Root Cross-Swap Construction (`x = r₀` case of Universal Cross-Swap):**
Suppose `l₁` is a leaf of `T` with unique neighbor `v₁`, and `v₁` has degree 2 in `T` with neighbors
`r₀` and `l₁` (`hr₀_v₁ : r₀ ≠ v₁`, `hr₀_l₁ : r₀ ≠ l₁`).
Given a copy `φ : Copy (T.induce {y : V | y ≠ v₁ ∧ y ≠ l₁}) G` and two distinct vertices
`w₁, w₂ ∉ Set.range φ` both adjacent in `G` to `φ ⟨r₀, ⟨hr₀_v₁, hr₀_l₁⟩⟩`, if `w₁` is adjacent in `G`
to `φ u` for every neighbor `u` of `r₀` in `T \ {v₁, l₁}`, then mapping `v₁ ↦ φ r₀`, `l₁ ↦ w₂`,
`r₀ ↦ w₁`, and `y ↦ φ y` (`y ∉ {v₁, l₁, r₀}`) constructs a copy of `T` in `G`. -/
def extendCopyOfRootCrossSwap {V W : Type*} [DecidableEq V] {T : SimpleGraph V}
    {G : SimpleGraph W} {v₁ l₁ r₀ : V}
    (hl₁ : ∀ w : V, T.Adj l₁ w ↔ w = v₁)
    (hv₁ : ∀ w : V, T.Adj v₁ w ↔ w = r₀ ∨ w = l₁)
    (hr₀_v₁ : r₀ ≠ v₁) (hr₀_l₁ : r₀ ≠ l₁)
    (φ : Copy (T.induce {y : V | y ≠ v₁ ∧ y ≠ l₁}) G)
    {w₁ w₂ : W} (hw_ne : w₁ ≠ w₂) (hw₁ : w₁ ∉ Set.range φ) (hw₂ : w₂ ∉ Set.range φ)
    (hr₀_w₁ : G.Adj (φ ⟨r₀, ⟨hr₀_v₁, hr₀_l₁⟩⟩) w₁)
    (hr₀_w₂ : G.Adj (φ ⟨r₀, ⟨hr₀_v₁, hr₀_l₁⟩⟩) w₂)
    (hr₀_nb : ∀ u : {y : V | y ≠ v₁ ∧ y ≠ l₁}, T.Adj r₀ u.val → G.Adj w₁ (φ u)) :
    Copy T G where
  toHom :=
    { toFun := fun y =>
        if hy1 : y = v₁ then φ ⟨r₀, ⟨hr₀_v₁, hr₀_l₁⟩⟩
        else if hy2 : y = l₁ then w₂
        else if y = r₀ then w₁
        else φ ⟨y, ⟨hy1, hy2⟩⟩
      map_rel' := by
        intro a b hab
        have hab_ne : a ≠ b := T.ne_of_adj hab
        have hv₁_l₁ : v₁ ≠ l₁ := T.ne_of_adj ((hl₁ v₁).mpr rfl).symm
        by_cases ha1 : a = v₁
        · subst ha1
          rw [dif_pos rfl]
          rcases (hv₁ b).mp hab with rfl | rfl
          · rw [dif_neg hr₀_v₁, dif_neg hr₀_l₁, if_pos rfl]
            exact hr₀_w₁
          · rw [dif_neg hv₁_l₁.symm, dif_pos rfl]
            exact hr₀_w₂
        · rw [dif_neg ha1]
          by_cases hb1 : b = v₁
          · subst hb1
            rw [dif_pos rfl]
            rcases (hv₁ a).mp hab.symm with rfl | rfl
            · rw [dif_neg hr₀_l₁, if_pos rfl]
              exact hr₀_w₁.symm
            · rw [dif_pos rfl]
              exact hr₀_w₂.symm
          · rw [dif_neg hb1]
            by_cases ha2 : a = l₁
            · exact False.elim (hb1 ((hl₁ b).mp (ha2 ▸ hab)))
            · rw [dif_neg ha2]
              by_cases hb2 : b = l₁
              · exact False.elim (ha1 ((hl₁ a).mp (hb2 ▸ hab.symm)))
              · rw [dif_neg hb2]
                by_cases har : a = r₀
                · subst har
                  have hbr : b ≠ a := hab_ne.symm
                  rw [if_pos rfl, if_neg hbr]
                  exact hr₀_nb ⟨b, ⟨hb1, hb2⟩⟩ hab
                · rw [if_neg har]
                  by_cases hbr : b = r₀
                  · subst hbr
                    rw [if_pos rfl]
                    exact (hr₀_nb ⟨a, ⟨ha1, ha2⟩⟩ hab.symm).symm
                  · rw [if_neg hbr]
                    exact φ.toHom.map_adj hab }
  injective' := by
    intro a b hab
    dsimp at hab
    let r₀' : {y : V | y ≠ v₁ ∧ y ≠ l₁} := ⟨r₀, ⟨hr₀_v₁, hr₀_l₁⟩⟩
    by_cases ha1 : a = v₁ <;> by_cases hb1 : b = v₁
    · exact ha1.trans hb1.symm
    · rw [dif_pos ha1, dif_neg hb1] at hab
      by_cases hb2 : b = l₁
      · rw [dif_pos hb2] at hab
        exact False.elim (hw₂ ⟨r₀', hab⟩)
      · rw [dif_neg hb2] at hab
        by_cases hbr : b = r₀
        · rw [if_pos hbr] at hab
          exact False.elim (hw₁ ⟨r₀', hab⟩)
        · rw [if_neg hbr] at hab
          exact False.elim (hbr (congrArg Subtype.val (φ.injective hab)).symm)
    · rw [dif_neg ha1, dif_pos hb1] at hab
      by_cases ha2 : a = l₁
      · rw [dif_pos ha2] at hab
        exact False.elim (hw₂ ⟨r₀', hab.symm⟩)
      · rw [dif_neg ha2] at hab
        by_cases har : a = r₀
        · rw [if_pos har] at hab
          exact False.elim (hw₁ ⟨r₀', hab.symm⟩)
        · rw [if_neg har] at hab
          exact False.elim (har (congrArg Subtype.val (φ.injective hab)))
    · rw [dif_neg ha1, dif_neg hb1] at hab
      by_cases ha2 : a = l₁ <;> by_cases hb2 : b = l₁
      · exact ha2.trans hb2.symm
      · rw [dif_pos ha2, dif_neg hb2] at hab
        by_cases hbr : b = r₀
        · rw [if_pos hbr] at hab
          exact False.elim (hw_ne hab.symm)
        · rw [if_neg hbr] at hab
          exact False.elim (hw₂ ⟨⟨b, ⟨hb1, hb2⟩⟩, hab.symm⟩)
      · rw [dif_neg ha2, dif_pos hb2] at hab
        by_cases har : a = r₀
        · rw [if_pos har] at hab
          exact False.elim (hw_ne hab)
        · rw [if_neg har] at hab
          exact False.elim (hw₂ ⟨⟨a, ⟨ha1, ha2⟩⟩, hab⟩)
      · rw [dif_neg ha2, dif_neg hb2] at hab
        by_cases har : a = r₀ <;> by_cases hbr : b = r₀
        · exact har.trans hbr.symm
        · rw [if_pos har, if_neg hbr] at hab
          exact False.elim (hw₁ ⟨⟨b, ⟨hb1, hb2⟩⟩, hab.symm⟩)
        · rw [if_neg har, if_pos hbr] at hab
          exact False.elim (hw₁ ⟨⟨a, ⟨ha1, ha2⟩⟩, hab⟩)
        · rw [if_neg har, if_neg hbr] at hab
          exact congrArg Subtype.val (φ.injective hab)

/-- Existence form of `extendCopyOfRootCrossSwap`. -/
theorem isContained_of_root_cross_swap {V W : Type*} [DecidableEq V] {T : SimpleGraph V}
    {G : SimpleGraph W} {v₁ l₁ r₀ : V}
    (hl₁ : ∀ w : V, T.Adj l₁ w ↔ w = v₁)
    (hv₁ : ∀ w : V, T.Adj v₁ w ↔ w = r₀ ∨ w = l₁)
    (hr₀_v₁ : r₀ ≠ v₁) (hr₀_l₁ : r₀ ≠ l₁)
    (φ : Copy (T.induce {y : V | y ≠ v₁ ∧ y ≠ l₁}) G)
    {w₁ w₂ : W} (hw_ne : w₁ ≠ w₂) (hw₁ : w₁ ∉ Set.range φ) (hw₂ : w₂ ∉ Set.range φ)
    (hr₀_w₁ : G.Adj (φ ⟨r₀, ⟨hr₀_v₁, hr₀_l₁⟩⟩) w₁)
    (hr₀_w₂ : G.Adj (φ ⟨r₀, ⟨hr₀_v₁, hr₀_l₁⟩⟩) w₂)
    (hr₀_nb : ∀ u : {y : V | y ≠ v₁ ∧ y ≠ l₁}, T.Adj r₀ u.val → G.Adj w₁ (φ u)) :
    T.IsContained G :=
  ⟨extendCopyOfRootCrossSwap hl₁ hv₁ hr₀_v₁ hr₀_l₁ φ hw_ne hw₁ hw₂ hr₀_w₁ hr₀_w₂ hr₀_nb⟩

/-- **High-Degree Neighborhood Branch Reduction:**
If `v₁` is a core-leaf of `T` with parent `r₀` and leaf set `L₁`, `w : Fin n` has
`Fintype.card V ≤ G.degree w + 1`, and the pruned tree `T \ ({v₁} ∪ L₁)` embeds in the induced
subgraph `G.induce (G.neighborSet w)`, then `T` embeds in `G` (by mapping `v₁ ↦ w` and `L₁` into
the remaining neighbors of `w`). -/
theorem isContained_of_branch_neighborSet {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ r₀ : V} (L₁ : Finset V) (hv₁_notMem : v₁ ∉ L₁)
    (hr₀_ne : r₀ ≠ v₁) (hr₀_notMem : r₀ ∉ L₁)
    (hL₁ : ∀ l ∈ L₁, ∀ u : V, T.Adj l u ↔ u = v₁)
    (hv₁ : ∀ u : V, T.Adj v₁ u ↔ u = r₀ ∨ u ∈ L₁)
    {w : Fin n} (hdeg : Fintype.card V ≤ G.degree w + 1)
    (hcont : (T.induce {x : V | x ≠ v₁ ∧ x ∉ L₁}).IsContained (G.induce (G.neighborSet w))) :
    T.IsContained G := by
  rcases hcont with ⟨φ₀⟩
  let ι : Copy (G.induce (G.neighborSet w)) G :=
    { toHom := SimpleGraph.Embedding.induce (G.neighborSet w) |>.toHom
      injective' := Subtype.val_injective }
  let φ : Copy (T.induce {x : V | x ≠ v₁ ∧ x ∉ L₁}) G := ι.comp φ₀
  have hw_notMem : w ∉ Finset.univ.image φ := by
    intro hw
    rcases Finset.mem_image.mp hw with ⟨u, _, hu⟩
    have hadj : G.Adj w (φ u) := (φ₀ u).property
    rw [hu] at hadj
    exact G.loopless.irrefl w hadj
  have hw_adj : G.Adj (φ ⟨r₀, ⟨hr₀_ne, hr₀_notMem⟩⟩) w :=
    ((φ₀ ⟨r₀, ⟨hr₀_ne, hr₀_notMem⟩⟩).property).symm
  have himg_card : (Finset.univ.image φ).card + (L₁.card + 1) ≤ Fintype.card V := by
    have hle : (Finset.univ.image φ).card ≤ Fintype.card {x : V | x ≠ v₁ ∧ x ∉ L₁} :=
      Finset.card_image_le.trans (by rw [Finset.card_univ])
    have hcard_sub : Fintype.card {x : V | x ≠ v₁ ∧ x ∉ L₁} + (insert v₁ L₁).card = Fintype.card V := by
      have heq : Fintype.card {x : V | x ≠ v₁ ∧ x ∉ L₁} = Fintype.card {x : V | x ∉ insert v₁ L₁} := by
        apply Fintype.card_congr
        exact Equiv.subtypeEquivRight (fun x => by simp [Finset.mem_insert])
      rw [heq]
      exact card_subtype_notMem (insert v₁ L₁)
    rw [Finset.card_insert_of_notMem hv₁_notMem] at hcard_sub
    omega
  have hcard : L₁.card ≤ (G.neighborFinset w \ Finset.univ.image φ).card := by
    have hsdiff := Finset.le_card_sdiff (Finset.univ.image φ) (G.neighborFinset w)
    rw [G.card_neighborFinset_eq_degree w] at hsdiff
    omega
  exact ⟨extendCopyOfBranchStar L₁ hv₁_notMem hr₀_ne hr₀_notMem hL₁ hv₁ φ hw_notMem hw_adj hcard⟩

/-- **Two-Star Shadow Witness Theorem (`★★★_TWO-STAR-SHADOW`):**
In a minimal counterexample `G` at `(n, k)`, if `T` has two disjoint leaf-stars `L₁, L₂` attached to
`v₁, v₂ ∉ L₁ ∪ L₂` (`v₁ ≠ v₂`), and `S` is a nonempty set of vertices `w = φ ⟨v₁, hv₁⟩` realized by
copies `φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G` satisfying
`L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card`, then there exists
such a copy `φ` with `w = φ ⟨v₁, hv₁⟩ ∈ S` and `W₀ = (Finset.univ.image φ).erase w` satisfying:
`(W₀ \ G.neighborFinset w).card + L₂.card + 2 ≤ ((G.neighborFinset w ∩ W₀) \ S).card + L₁.card`. -/
theorem two_star_shadow_witness {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hcardV : Fintype.card V = k + 1) (hnot : ¬ T.IsContained G)
    {v₁ v₂ : V} (L₁ L₂ : Finset V) (hdisj : Disjoint L₁ L₂)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂) (hv_ne : v₁ ≠ v₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (S : Finset (Fin n)) (hS : S.Nonempty)
    (hS_realiz : ∀ w ∈ S, ∃ φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      φ ⟨v₁, hv₁⟩ = w ∧
      L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card) :
    ∃ φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      φ ⟨v₁, hv₁⟩ ∈ S ∧
      L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card ∧
      (G.neighborFinset (φ ⟨v₁, hv₁⟩) \ Finset.univ.image φ).card < L₁.card ∧
      ((Finset.univ.image φ).erase (φ ⟨v₁, hv₁⟩) \ G.neighborFinset (φ ⟨v₁, hv₁⟩)).card +
        L₂.card + 2 ≤
        ((G.neighborFinset (φ ⟨v₁, hv₁⟩) ∩ (Finset.univ.image φ).erase (φ ⟨v₁, hv₁⟩)) \ S).card +
          L₁.card := by
  obtain ⟨w, hwS, hkw⟩ := heartsuit_exists hG S hS
  obtain ⟨φ, rfl, hcard₂⟩ := hS_realiz w hwS
  have hB_lt : (G.neighborFinset (φ ⟨v₁, hv₁⟩) \ Finset.univ.image φ).card < L₁.card :=
    two_star_shadow_sdiff_card_lt hnot L₁ L₂ hv₁ hv₂ hL₁ hL₂ φ hcard₂
  refine ⟨φ, hwS, hcard₂, hB_lt, ?_⟩
  set w₀ := φ ⟨v₁, hv₁⟩
  set I := Finset.univ.image φ
  set W₀ := I.erase w₀
  set N := G.neighborFinset w₀
  have hw₀_mem : w₀ ∈ I := Finset.mem_image_of_mem φ (Finset.mem_univ _)
  have hw₀_not_N : w₀ ∉ N := by simp [N, SimpleGraph.mem_neighborFinset]
  have hN_inter_eq : N ∩ I = N ∩ W₀ := by
    ext z
    simp only [Finset.mem_inter, W₀, Finset.mem_erase]
    refine ⟨fun ⟨hzN, hzI⟩ => ⟨hzN, ⟨fun hzw => hw₀_not_N (hzw ▸ hzN), hzI⟩⟩,
      fun ⟨hzN, ⟨_, hzI⟩⟩ => ⟨hzN, hzI⟩⟩
  have hN_split : (N ∩ W₀).card + (N \ I).card = G.degree w₀ := by
    rw [← hN_inter_eq, Finset.card_inter_add_card_sdiff, G.card_neighborFinset_eq_degree]
  have hW₀_split : (N ∩ W₀).card + (W₀ \ N).card = W₀.card := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
  have hNS_sub : N \ S ⊆ ((N ∩ W₀) \ S) ∪ (N \ I) := by
    intro z hz
    rw [Finset.mem_sdiff] at hz
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hzI : z ∈ I
    · left
      have hzW₀ : z ∈ W₀ := Finset.mem_erase.mpr ⟨fun hzw => hw₀_not_N (hzw ▸ hz.1), hzI⟩
      exact ⟨⟨hz.1, hzW₀⟩, hz.2⟩
    · right
      exact ⟨hz.1, hzI⟩
  have hNS_le : (N \ S).card ≤ ((N ∩ W₀) \ S).card + (N \ I).card :=
    (Finset.card_le_card hNS_sub).trans (Finset.card_union_le _ _)
  have hI_card : I.card ≤ Fintype.card {x : V | x ∉ L₁ ∪ L₂} :=
    Finset.card_image_le.trans (by rw [Finset.card_univ])
  have hcard_sub := card_subtype_notMem (L₁ ∪ L₂)
  rw [Finset.card_union_of_disjoint hdisj] at hcard_sub
  have hW₀_card : W₀.card + 1 = I.card := by
    have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨w₀, hw₀_mem⟩
    have herase : W₀.card = I.card - 1 := Finset.card_erase_of_mem hw₀_mem
    omega
  have hv₂_mem_W₀ : φ ⟨v₂, hv₂⟩ ∈ W₀ := by
    rw [Finset.mem_erase]
    refine ⟨fun h => hv_ne (Subtype.ext_iff.mp (φ.injective h.symm)),
      Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩
  have hW₀_pos : 1 ≤ W₀.card := Finset.card_pos.mpr ⟨φ ⟨v₂, hv₂⟩, hv₂_mem_W₀⟩
  omega

end Erdos548
