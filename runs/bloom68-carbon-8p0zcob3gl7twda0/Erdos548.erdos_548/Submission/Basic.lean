import FormalConjecturesUtil

/-!
# Foundational Graph & Tree Embedding Lemmas for Erdős Problem 548
-/

open SimpleGraph Function

namespace Erdos548

lemma isTree_induce_compl_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v : V} (hv : T.degree v = 1) :
    (T.induce ({v}ᶜ : Set V)).IsTree := by
  refine ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, ?_⟩
  let emb : T.induce ({v}ᶜ : Set V) ↪g T := Embedding.induce ({v}ᶜ : Set V)
  intro w p hp
  exact hT.isAcyclic (p.map emb.toHom) (hp.map emb.injective)

/-- Extending a rooted copy of `T - {v}` to `T` when `v ≠ r` has degree 1 in `T` and the image of
its unique neighbor `p` has degree at least `Fintype.card V - 1` in `G`. -/
lemma copy_extend_leaf_rooted {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {T : SimpleGraph V} [DecidableRel T.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
    {v p r : V} (hvp : v ≠ p) (hvr : v ≠ r) (hadj : T.Adj v p)
    (huniq : ∀ z, T.Adj v z → z = p)
    (f : Copy (T.induce ({v}ᶜ : Set V)) G)
    (hdeg : Fintype.card V - 1 ≤ G.degree (f ⟨p, by simp [hvp.symm]⟩)) :
    ∃ g : Copy T G, g r = f ⟨r, by simp [hvr.symm]⟩ := by
  let p' : ({v}ᶜ : Set V) := ⟨p, by simp [hvp.symm]⟩
  let used : Finset W := Finset.univ.image (⇑f)
  have hcard_compl : Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
    rw [Fintype.card_compl_set]; simp
  have hcard_used : used.card = Fintype.card V - 1 := by
    have hinj : Injective (⇑f) := f.injective
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, hcard_compl]
  have hp_mem_used : f p' ∈ used := Finset.mem_image_of_mem (⇑f) (Finset.mem_univ p')
  have hcardV : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨v, p, hvp⟩
  have hdeg' : Fintype.card V - 1 ≤ G.degree (f p') := hdeg
  have hcard_sdiff : (used.erase (f p')).card < (G.neighborFinset (f p')).card := by
    rw [Finset.card_erase_of_mem hp_mem_used, hcard_used, G.card_neighborFinset_eq_degree]
    omega
  have hex : ((G.neighborFinset (f p')) \ (used.erase (f p'))).Nonempty := by
    apply Finset.nonempty_of_ne_empty
    intro hemp
    have hsub : G.neighborFinset (f p') ⊆ used.erase (f p') :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hcard_sdiff)
  obtain ⟨w₀, hw₀⟩ := hex
  rw [Finset.mem_sdiff, G.mem_neighborFinset] at hw₀
  have hw₀_not_used : w₀ ∉ used := by
    intro hmem
    by_cases heq : w₀ = f p'
    · subst heq; exact G.loopless.irrefl _ hw₀.1
    · exact hw₀.2 (Finset.mem_erase.mpr ⟨heq, hmem⟩)
  let gfn : V → W := fun x ↦ if hx : x = v then w₀ else f ⟨x, by simp [hx]⟩
  have hg_inj : Injective gfn := by
    intro x y hxy
    dsimp [gfn] at hxy
    split_ifs at hxy with hxv hyv
    · rw [hxv, hyv]
    · exact absurd (hxy ▸ Finset.mem_image_of_mem (⇑f) (Finset.mem_univ _)) hw₀_not_used
    · exact absurd (hxy.symm ▸ Finset.mem_image_of_mem (⇑f) (Finset.mem_univ _)) hw₀_not_used
    · simpa using f.injective hxy
  refine ⟨⟨⟨gfn, ?_⟩, hg_inj⟩, ?_⟩
  · intro x y hxy
    dsimp [gfn]
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · subst hxv hyv; exact absurd hxy (T.loopless.irrefl _)
    · subst hxv
      rw [dif_pos rfl, dif_neg hyv]
      have hyp : y = p := huniq y hxy
      subst hyp; exact hw₀.1.symm
    · subst hyv
      rw [dif_neg hxv, dif_pos rfl]
      have hxp : x = p := huniq x hxy.symm
      subst hxp; exact hw₀.1
    · rw [dif_neg hxv, dif_neg hyv]
      exact f.toHom.map_adj hxy
  · change gfn r = _
    dsimp [gfn]
    rw [dif_neg hvr.symm]

/-- Rooted greedy embedding: if every vertex of `G` has degree at least `Fintype.card V - 1`,
then any tree `T` on `V` embeds in `G` mapping a chosen root `r` to a chosen `u₀ : W`. -/
lemma isTree_copy_rooted_of_forall_degree_ge :
    ∀ (n : ℕ) {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (_hn : Fintype.card V = n) {T : SimpleGraph V} [DecidableRel T.Adj] (_hT : T.IsTree)
      {G : SimpleGraph W} [DecidableRel G.Adj] (r : V) (u₀ : W)
      (_hdeg : ∀ w : W, n - 1 ≤ G.degree w),
      ∃ f : Copy T G, f r = u₀
  | 0, _, _, _, _, _, _, hn, _, _, _, _, _, r, _, _ => by
      exact absurd (Fintype.card_pos_iff.mpr ⟨r⟩) (by omega)
  | 1, V, _, _, _, _, _, hn, T, _, _, _, _, r, u₀, _ => by
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      let g : V → _ := fun _ ↦ u₀
      have hinj : Injective g := fun x y _ ↦ hsub.elim x y
      refine ⟨⟨⟨g, fun {x y} h ↦ absurd (hsub.elim x y) h.ne⟩, hinj⟩, rfl⟩
  | n + 2, V, _, _, _, _, _, hn, T, _, hT, _, _, r, u₀, hdeg => by
      have _hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, v, huv, hu1, hv1⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : V, l ≠ r ∧ T.degree l = 1 := by
        by_cases hur : u = r
        · exact ⟨v, fun hvr ↦ huv (hur.trans hvr.symm), hv1⟩
        · exact ⟨u, hur, hu1⟩
      obtain ⟨l, hlr, hl1⟩ := hex_leaf
      obtain ⟨p, hadj, huniq⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hl1
      have hlp : l ≠ p := hadj.ne
      have hT' : (T.induce ({l}ᶜ : Set V)).IsTree := isTree_induce_compl_singleton hT hl1
      have hcard' : Fintype.card ({l}ᶜ : Set V) = n + 1 := by
        rw [Fintype.card_compl_set]; simp [hn]
      obtain ⟨f', hf'r⟩ := isTree_copy_rooted_of_forall_degree_ge (n + 1) hcard' hT'
        ⟨r, by simp [hlr.symm]⟩ u₀ (fun w ↦ le_trans (by omega) (hdeg w))
      obtain ⟨g, hgr⟩ := copy_extend_leaf_rooted hlp hlr hadj
        (fun z hz ↦ huniq z hz) f' (by rw [hn]; exact hdeg _)
      exact ⟨g, hgr.trans hf'r⟩

lemma rat_edge_bound_to_nat {n k : ℕ} (hk : 1 ≤ k) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ)) :
    (k - 1) * n < 2 * G.edgeFinset.card := by
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hncard] at H
  have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  rw [← hk1] at H
  have H2 : ((k - 1 : ℕ) : ℚ) * n + 2 ≤ 2 * (G.edgeFinset.card : ℚ) := by linarith
  exact_mod_cast (by linarith : ((k - 1 : ℕ) : ℚ) * n < 2 * (G.edgeFinset.card : ℚ))

/-- In any graph `G` on `n` vertices satisfying `(k - 1) * n < 2 * #G.edgeFinset` (with `k ≥ 1`),
there exists a vertex of degree at least `k`. -/
lemma exists_vertex_degree_ge {n k : ℕ} (hk : 1 ≤ k) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hedges : (k - 1) * n < 2 * G.edgeFinset.card) :
    ∃ u : Fin n, k ≤ G.degree u := by
  by_contra! hlt
  have hsum : ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, (k - 1) := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have := hlt v
    omega
  rw [G.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm] at hsum
  linarith

/-- Base case `k = 0`: every 1-vertex tree embeds in any graph on `n ≥ 1` vertices. -/
lemma erdos_548_zero (n : ℕ) (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (T : SimpleGraph (Fin 1)) : T.IsContained G := by
  let u₀ : Fin n := ⟨0, hn⟩
  let g : Fin 1 → Fin n := fun _ ↦ u₀
  have hinj : Injective g := fun x y _ ↦ Subsingleton.elim x y
  exact ⟨⟨⟨g, fun {x y} h ↦ absurd (Subsingleton.elim x y) h.ne⟩, hinj⟩⟩

/-- Base case `k = 1`: every 2-vertex tree embeds in any graph with `(1 - 1) * n < 2 * #E(G)`. -/
lemma erdos_548_one (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hedges : 0 < 2 * G.edgeFinset.card)
    (T : SimpleGraph (Fin 2)) (hT : T.IsTree) : T.IsContained G := by
  classical
  obtain ⟨u₀, hu₀⟩ := exists_vertex_degree_ge (k := 1) le_rfl (by simpa using hedges)
  obtain ⟨l, hl1⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, hadj, huniq⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hl1
  have hlp : l ≠ p := hadj.ne
  have hT' : (T.induce ({l}ᶜ : Set (Fin 2))).IsTree := isTree_induce_compl_singleton hT hl1
  have hcard' : Fintype.card ({l}ᶜ : Set (Fin 2)) = 1 := by
    rw [Fintype.card_compl_set]; simp
  obtain ⟨f', hf'p⟩ := isTree_copy_rooted_of_forall_degree_ge 1 hcard' hT' (G := G)
    ⟨p, by simp [hlp.symm]⟩ u₀ (fun _ ↦ Nat.zero_le _)
  have hdeg_p : Fintype.card (Fin 2) - 1 ≤ G.degree (f' ⟨p, by simp [hlp.symm]⟩) := by
    rw [Fintype.card_fin, hf'p]; exact hu₀
  obtain ⟨g, _⟩ := copy_extend_leaf_rooted hlp hlp hadj (fun z hz ↦ huniq z hz) f' hdeg_p
  exact ⟨g⟩

/-- Base case `k = 2`: every 3-vertex tree embeds in any graph with `1 * n < 2 * #E(G)`. -/
lemma erdos_548_two (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hedges : 1 * n < 2 * G.edgeFinset.card)
    (T : SimpleGraph (Fin 3)) (hT : T.IsTree) : T.IsContained G := by
  classical
  obtain ⟨u₀, hu₀⟩ := exists_vertex_degree_ge (k := 2) (by omega) hedges
  obtain ⟨l, hl1⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, hadj, huniq⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hl1
  have hlp : l ≠ p := hadj.ne
  have hnb_nonempty : (G.neighborFinset u₀).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]; omega
  obtain ⟨w₁, hw₁⟩ := hnb_nonempty
  rw [G.mem_neighborFinset] at hw₁
  let p' : ({l}ᶜ : Set (Fin 3)) := ⟨p, by simp [hlp.symm]⟩
  let fn' : ({l}ᶜ : Set (Fin 3)) → Fin n := fun x ↦ if x = p' then u₀ else w₁
  have hfn'_inj : Injective fn' := by
    intro x y hxy
    dsimp [fn'] at hxy
    by_cases hxp : x = p' <;> by_cases hyp : y = p'
    · rw [hxp, hyp]
    · rw [if_pos hxp, if_neg hyp] at hxy
      exact absurd (hxy ▸ hw₁) (G.loopless.irrefl _)
    · rw [if_neg hxp, if_pos hyp] at hxy
      exact absurd (hxy.symm ▸ hw₁) (G.loopless.irrefl _)
    · have : x.1 = y.1 := by
        have hxl : x.1 ≠ l := Set.mem_compl_singleton_iff.mp x.2
        have hyl : y.1 ≠ l := Set.mem_compl_singleton_iff.mp y.2
        have hxp' : x.1 ≠ p := fun h ↦ hxp (Subtype.ext h)
        have hyp' : y.1 ≠ p := fun h ↦ hyp (Subtype.ext h)
        omega
      exact Subtype.ext this
  have hf'_hom : ∀ {x y : ({l}ᶜ : Set (Fin 3))}, (T.induce ({l}ᶜ : Set (Fin 3))).Adj x y →
      G.Adj (fn' x) (fn' y) := by
    intro x y hxy
    dsimp [fn']
    by_cases hxp : x = p' <;> by_cases hyp : y = p'
    · subst hxp hyp; exact absurd hxy ((T.induce _).loopless.irrefl _)
    · rw [if_pos hxp, if_neg hyp]; exact hw₁
    · rw [if_neg hxp, if_pos hyp]; exact hw₁.symm
    · exfalso
      have hxl : x.1 ≠ l := Set.mem_compl_singleton_iff.mp x.2
      have hyl : y.1 ≠ l := Set.mem_compl_singleton_iff.mp y.2
      have hxp' : x.1 ≠ p := fun h ↦ hxp (Subtype.ext h)
      have hyp' : y.1 ≠ p := fun h ↦ hyp (Subtype.ext h)
      have hxy_eq : x.1 = y.1 := by omega
      exact hxy.ne (Subtype.ext hxy_eq)
  let f' : Copy (T.induce ({l}ᶜ : Set (Fin 3))) G := ⟨⟨fn', hf'_hom⟩, hfn'_inj⟩
  have hf'p : f' p' = u₀ := by
    change fn' p' = u₀; simp [fn']
  have hdeg_p : Fintype.card (Fin 3) - 1 ≤ G.degree (f' ⟨p, by simp [hlp.symm]⟩) := by
    rw [Fintype.card_fin]; change 2 ≤ G.degree (f' p'); rw [hf'p]; exact hu₀
  obtain ⟨g, _⟩ := copy_extend_leaf_rooted hlp hlp hadj (fun z hz ↦ huniq z hz) f' hdeg_p
  exact ⟨g⟩

end Erdos548
