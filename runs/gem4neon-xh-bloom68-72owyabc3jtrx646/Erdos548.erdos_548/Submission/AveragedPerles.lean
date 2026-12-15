import Submission.Gluing
import Submission.TreeSplit

/-!
# Averaged Perles Theorem for All Trees and Proof of the Erdős–Sós Conjecture

This file proves the Averaged Perles Theorem (`averaged_perles`) by strong induction on the
number of edges `k ≥ 1` of an arbitrary finite tree `T`, using the Universal Sequence Gluing
Corollary (`sum_perm_concat_fail_le`) for internal edges and the direct clockwise-arc splitting
bound for leaf edges.

As an immediate corollary (`erdos_548_proof`), we deduce the full Erdős–Sós Conjecture: every
graph on `n ≥ k + 1` vertices with at least `(k - 1)/2 * n + 1` edges contains every tree on
`k + 1` vertices.
-/

namespace Erdos548

section DirEdges

/-- Directed edges of a simple graph `G` on `Fin n`, as a finset of ordered pairs. -/
noncomputable def dirEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  @Finset.filter (Fin n × Fin n) (fun e => G.Adj e.1 e.2)
    (fun _ => Classical.propDecidable _) Finset.univ

/-- Neighborhood finset of a vertex `v` in `G`. -/
noncomputable def nbhd {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun u => G.Adj v u)
    (fun _ => Classical.propDecidable _) Finset.univ

@[simp] lemma mem_dirEdges {n : ℕ} {G : SimpleGraph (Fin n)} {e : Fin n × Fin n} :
    e ∈ dirEdges G ↔ G.Adj e.1 e.2 := by
  simp [dirEdges]

@[simp] lemma mem_nbhd {n : ℕ} {G : SimpleGraph (Fin n)} {v u : Fin n} :
    u ∈ nbhd G v ↔ G.Adj v u := by
  simp [nbhd]

lemma sum_dirEdges_eq_sum_nbhd {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin n → ℕ) :
    ∑ e ∈ dirEdges G, f e.1 e.2 = ∑ v : Fin n, ∑ u ∈ nbhd G v, f v u := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij (fun e => ⟨e.1, e.2⟩) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_sigma, Finset.mem_univ, mem_nbhd, true_and]
    exact mem_dirEdges.mp he
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    cases h; rfl
  · rintro ⟨v, u⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, mem_nbhd, true_and] at h
    exact ⟨(v, u), mem_dirEdges.mpr h, rfl⟩
  · intro e _; rfl

lemma sum_dirEdges_swap {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin n → ℕ) :
    ∑ e ∈ dirEdges G, f e.1 e.2 = ∑ e ∈ dirEdges G, f e.2 e.1 := by
  refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
  · intro e he
    exact mem_dirEdges.mpr (mem_dirEdges.mp he).symm
  · intro e₁ _ e₂ _ h
    exact Prod.swap_injective h
  · intro e he
    exact ⟨e.swap, mem_dirEdges.mpr (mem_dirEdges.mp he).symm, Prod.swap_swap e⟩
  · intro e _; rfl

lemma card_dirEdges_eq_two_mul_ncard {n : ℕ} (G : SimpleGraph (Fin n)) :
    (dirEdges G).card = 2 * G.edgeSet.ncard := by
  classical
  have h1 : (dirEdges G).card = ∑ v : Fin n, (nbhd G v).card := by
    have := sum_dirEdges_eq_sum_nbhd G (fun _ _ => 1)
    simpa using this
  have hdeg : ∀ v : Fin n, (nbhd G v).card = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  have hsum : ∑ v : Fin n, (nbhd G v).card = 2 * G.edgeFinset.card := by
    simp_rw [hdeg]
    exact G.sum_degrees_eq_twice_card_edges
  have hedge : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, hsum, hedge]

lemma eq_of_cwDist_eq {n : ℕ} (π : Equiv.Perm (Fin n)) {v u₁ u₂ : Fin n}
    (h : cwDist π v u₁ = cwDist π v u₂) : u₁ = u₂ := by
  apply π.symm.injective
  apply Fin.ext
  rw [← add_cwDist_mod π v u₁, ← add_cwDist_mod π v u₂, h]

/-- Bijection on `Equiv.Perm (Fin n)` given by reversing the cyclic order via `Fin.revPerm`. -/
def revPermEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun π := Fin.revPerm.trans π
  invFun π := Fin.revPerm.trans π
  left_inv π := by ext i; simp
  right_inv π := by ext i; simp

end DirEdges

section AveragedPerles

/-- The property satisfied by a good arc predicate for a rooted-edge tree `(T, r, r₁)`
in a host graph `G : SimpleGraph (Fin n)` with `k` edges (`Fintype.card V = k + 1`). -/
def GoodPredSpec {n : ℕ} (G : SimpleGraph (Fin n)) {V : Type}
    (T : SimpleGraph V) (r r₁ : V) (k : ℕ)
    (Good : Fin n → Fin n → List (Fin n) → Prop) : Prop :=
  (∀ v u W₁ W₂, W₁.Sublist W₂ → Good v u W₁ → Good v u W₂) ∧
  (∀ v u W, G.Adj v u → W.Nodup → v ∉ W → u ∉ W → Good v u W →
    ∃ φ : T.Copy G, φ r = v ∧ φ r₁ = u ∧ ∀ x : V, φ x ∈ v :: u :: W) ∧
  (∑ π : Equiv.Perm (Fin n), ∑ e ∈ dirEdges G, failInd (Good e.1 e.2 (arc π e.1 e.2)) ≤
    Fintype.card (Equiv.Perm (Fin n)) * (k - 1) * n)

/-- Base case `k = 1` (single edge tree `r ~ r₁`). -/
private lemma base_case_spec {n : ℕ} (G : SimpleGraph (Fin n)) {V : Type}
    [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    {r r₁ : V} (hrr₁ : T.Adj r r₁)
    [Fintype (leftSide T r r₁)] [Fintype (rightSide T r r₁)]
    (hcL : Fintype.card (leftSide T r r₁) = 1)
    (hcR : Fintype.card (rightSide T r r₁) = 1) :
    GoodPredSpec G T r r₁ 1 (fun _ _ _ => True) := by
  refine ⟨fun _ _ _ _ _ _ => trivial, ?_, ?_⟩
  · intro v u W hvu _ _ _ _
    have hmem : ∀ x : V, x = r ∨ x = r₁ := by
      intro x
      rcases mem_leftSide_or_rightSide hT hrr₁ x with hxL | hxR
      · left
        have hsub : Subsingleton (leftSide T r r₁) :=
          Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (Subsingleton.elim ⟨x, hxL⟩ ⟨r, left_mem_leftSide T r r₁⟩)
      · right
        have hsub : Subsingleton (rightSide T r r₁) :=
          Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (Subsingleton.elim ⟨x, hxR⟩ ⟨r₁, right_mem_rightSide T r r₁⟩)
    let f : V → Fin n := fun x => if x = r then v else u
    have hf_r : f r = v := by simp [f]
    have hf_r1 : f r₁ = u := by simp [f, hrr₁.ne.symm]
    have hf_hom : ∀ ⦃x y : V⦄, T.Adj x y → G.Adj (f x) (f y) := by
      intro x y hxy
      rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl
      · exact absurd rfl hxy.ne
      · simpa [hf_r, hf_r1] using hvu
      · simpa [hf_r, hf_r1] using hvu.symm
      · exact absurd rfl hxy.ne
    have hf_inj : Function.Injective f := by
      intro x y hxy
      rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl
      · rfl
      · simp [hf_r, hf_r1] at hxy; exact absurd hxy hvu.ne
      · simp [hf_r, hf_r1] at hxy; exact absurd hxy.symm hvu.ne
      · rfl
    refine ⟨⟨⟨f, @hf_hom⟩, hf_inj⟩, hf_r, hf_r1, fun x => ?_⟩
    rcases hmem x with rfl | rfl
    · simp [hf_r]
    · simp [hf_r1]
  · simp

/-- Leaf step: when `r₁` is a leaf (`|rightSide| = 1`) and `|leftSide| = k ≥ 2`,
lift a good predicate for `(T.induce leftSide, r, r₂)` to `(T, r, r₁)`. -/
private lemma leaf_case_spec {n k : ℕ} (G : SimpleGraph (Fin n)) {V : Type}
    [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (hk : 2 ≤ k) {r r₁ : V} (hrr₁ : T.Adj r r₁)
    [Fintype (leftSide T r r₁)] [Fintype (rightSide T r r₁)]
    (hcR : Fintype.card (rightSide T r r₁) = 1)
    {r₂ : leftSide T r r₁}
    {GoodL : Fin n → Fin n → List (Fin n) → Prop}
    (hL : GoodPredSpec G (T.induce (leftSide T r r₁)) ⟨r, left_mem_leftSide T r r₁⟩ r₂ (k - 1) GoodL) :
    ∃ Good, GoodPredSpec G T r r₁ k Good := by
  rcases hL with ⟨hMonoL, hSoundL, hBoundL⟩
  let Good : Fin n → Fin n → List (Fin n) → Prop :=
    fun v _ W => ∃ W₁ w W₂, W = W₁ ++ [w] ++ W₂ ∧ G.Adj v w ∧ GoodL v w W₁
  refine ⟨Good, ?_, ?_, ?_⟩
  · -- Monotonicity under Sublist
    rintro v u W W' hsub ⟨W₁, w, W₂, rfl, hvw, hGL⟩
    obtain ⟨A, W₂', rfl, hA, _⟩ := List.append_sublist_iff.mp hsub
    obtain ⟨W₁', B, rfl, hW₁, hB⟩ := List.append_sublist_iff.mp hA
    have hwB : w ∈ B := List.singleton_sublist.mp hB
    obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hwB
    refine ⟨W₁' ++ B₁, w, B₂ ++ W₂', by simp [List.append_assoc], hvw, ?_⟩
    exact hMonoL v w W₁ (W₁' ++ B₁) (hW₁.trans (List.sublist_append_left W₁' B₁)) hGL
  · -- Soundness
    rintro v u W hvu hnd hvW huW ⟨W₁, w, W₂, rfl, hvw, hGL⟩
    have hnd1 : (W₁ ++ [w]).Nodup := (List.nodup_append.mp hnd).1
    have hW1_nd : W₁.Nodup := (List.nodup_append.mp hnd1).1
    have hw_not_W1 : w ∉ W₁ := by
      have hdisj := (List.nodup_append.mp hnd1).2.2
      exact fun hw => hdisj w hw w (List.mem_singleton_self w) rfl
    have hv_not_W1 : v ∉ W₁ := fun hv => hvW (by simp [hv])
    have hu_not_W1 : u ∉ W₁ := fun hu => huW (by simp [hu])
    have hu_ne_w : u ≠ w := fun h => huW (by simp [h])
    obtain ⟨φL, hφL_r, _, hφL_mem⟩ := hSoundL v w W₁ hvw hW1_nd hv_not_W1 hw_not_W1 hGL
    have hφL_ne_u : ∀ x : leftSide T r r₁, φL x ≠ u := by
      intro x hxu
      have hmem := hφL_mem x
      rw [hxu] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with huv | huw | hu1
      · exact hvu.ne huv.symm
      · exact hu_ne_w huw
      · exact hu_not_W1 hu1
    let f : V → Fin n := fun x =>
      if hx : x = r₁ then u
      else φL ⟨x, mem_leftSide_of_card_rightSide_eq_one hT hrr₁ hcR hx⟩
    have hf_r : f r = v := by
      simp only [f, dif_neg hrr₁.ne]
      exact hφL_r
    have hf_r1 : f r₁ = u := by simp [f]
    have hf_hom : ∀ ⦃x y : V⦄, T.Adj x y → G.Adj (f x) (f y) := by
      intro x y hxy
      by_cases hx : x = r₁
      · subst hx
        have hyr : y = r := eq_left_of_adj_right_of_card_rightSide_eq_one hT hrr₁ hcR hxy.symm
        subst hyr
        rw [hf_r1, hf_r]
        exact hvu.symm
      · by_cases hy : y = r₁
        · subst hy
          have hxr : x = r := eq_left_of_adj_right_of_card_rightSide_eq_one hT hrr₁ hcR hxy
          subst hxr
          rw [hf_r, hf_r1]
          exact hvu
        · simp only [f, dif_neg hx, dif_neg hy]
          exact φL.toHom.map_rel (SimpleGraph.induce_adj.mpr hxy)
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_cases hx : x = r₁ <;> by_cases hy : y = r₁
      · rw [hx, hy]
      · simp only [f, dif_pos hx, dif_neg hy] at hxy
        exact absurd hxy.symm (hφL_ne_u _)
      · simp only [f, dif_neg hx, dif_pos hy] at hxy
        exact absurd hxy (hφL_ne_u _)
      · simp only [f, dif_neg hx, dif_neg hy] at hxy
        exact congrArg Subtype.val (φL.injective' hxy)
    refine ⟨⟨⟨f, @hf_hom⟩, hf_inj⟩, hf_r, hf_r1, fun x => ?_⟩
    change f x ∈ v :: u :: (W₁ ++ [w] ++ W₂)
    by_cases hx : x = r₁
    · simp [f, hx]
    · simp only [f, dif_neg hx]
      have hmem := hφL_mem ⟨x, mem_leftSide_of_card_rightSide_eq_one hT hrr₁ hcR hx⟩
      simp only [List.mem_cons] at hmem ⊢
      rcases hmem with h1 | h2 | h3
      · left; exact h1
      · right; right; simp [h2]
      · right; right; simp [h3]
  · -- Bound: for each fixed π and v, failures increase by at most 1
    classical
    have hstep_π : ∀ π : Equiv.Perm (Fin n),
        ∑ e ∈ dirEdges G, failInd (Good e.1 e.2 (arc π e.1 e.2)) ≤
          (∑ e ∈ dirEdges G, failInd (GoodL e.1 e.2 (arc π e.1 e.2))) + n := by
      intro π
      rw [sum_dirEdges_eq_sum_nbhd G (fun v u => failInd (Good v u (arc π v u))),
          sum_dirEdges_eq_sum_nbhd G (fun v u => failInd (GoodL v u (arc π v u)))]
      suffices hsum_v :
          ∑ v : Fin n, ∑ u ∈ nbhd G v, failInd (Good v u (arc π v u)) ≤
            ∑ v : Fin n, ((∑ u ∈ nbhd G v, failInd (GoodL v u (arc π v u))) + 1) by
        simpa [Finset.sum_add_distrib] using hsum_v
      apply Finset.sum_le_sum
      intro v _
      let S := (nbhd G v).filter (fun w => GoodL v w (arc π v w))
      by_cases hS : S.Nonempty
      · obtain ⟨w₀, hw₀S, hw₀min⟩ := Finset.exists_min_image S (fun w => cwDist π v w) hS
        have hw₀_nb : w₀ ∈ nbhd G v := (Finset.mem_filter.mp hw₀S).1
        have hw₀_adj : G.Adj v w₀ := mem_nbhd.mp hw₀_nb
        have hw₀_GL : GoodL v w₀ (arc π v w₀) := (Finset.mem_filter.mp hw₀S).2
        have hpoint : ∀ u ∈ (nbhd G v).erase w₀,
            failInd (Good v u (arc π v u)) ≤ failInd (GoodL v u (arc π v u)) := by
          intro u hu
          have hne : u ≠ w₀ := (Finset.mem_erase.mp hu).1
          have hu_nb : u ∈ nbhd G v := Finset.mem_of_mem_erase hu
          have hu_adj : G.Adj v u := mem_nbhd.mp hu_nb
          have hd_ne : cwDist π v u ≠ cwDist π v w₀ :=
            fun hEq => hne (eq_of_cwDist_eq π hEq)
          rcases lt_or_gt_of_ne hd_ne with hlt | hgt
          · have hnotGL : ¬ GoodL v u (arc π v u) := by
              intro hGL
              have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu_nb, hGL⟩
              have hle := hw₀min u huS
              omega
            rw [failInd_of_neg hnotGL]
            exact failInd_le_one _
          · obtain ⟨rest, hsplit⟩ := arc_split_of_cwDist_lt π hw₀_adj.ne hu_adj.ne hgt
            have hGu : Good v u (arc π v u) := ⟨arc π v w₀, w₀, rest, hsplit, hw₀_adj, hw₀_GL⟩
            rw [failInd_of_pos hGu]
            exact Nat.zero_le _
        calc
          ∑ u ∈ nbhd G v, failInd (Good v u (arc π v u))
              = failInd (Good v w₀ (arc π v w₀)) +
                ∑ u ∈ (nbhd G v).erase w₀, failInd (Good v u (arc π v u)) :=
                (Finset.add_sum_erase _ _ hw₀_nb).symm
          _ ≤ 1 + ∑ u ∈ (nbhd G v).erase w₀, failInd (GoodL v u (arc π v u)) :=
                Nat.add_le_add (failInd_le_one _) (Finset.sum_le_sum hpoint)
          _ ≤ 1 + ∑ u ∈ nbhd G v, failInd (GoodL v u (arc π v u)) :=
                Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) 1
          _ = (∑ u ∈ nbhd G v, failInd (GoodL v u (arc π v u))) + 1 := Nat.add_comm _ _
      · have hSempty : ∀ u ∈ nbhd G v, ¬ GoodL v u (arc π v u) := by
          intro u hu hGL
          exact hS ⟨u, Finset.mem_filter.mpr ⟨hu, hGL⟩⟩
        calc
          ∑ u ∈ nbhd G v, failInd (Good v u (arc π v u))
              ≤ ∑ u ∈ nbhd G v, failInd (GoodL v u (arc π v u)) := by
                apply Finset.sum_le_sum
                intro u hu
                rw [failInd_of_neg (hSempty u hu)]
                exact failInd_le_one _
          _ ≤ (∑ u ∈ nbhd G v, failInd (GoodL v u (arc π v u))) + 1 := Nat.le_add_right _ 1
    calc
      ∑ π : Equiv.Perm (Fin n), ∑ e ∈ dirEdges G, failInd (Good e.1 e.2 (arc π e.1 e.2))
          ≤ ∑ π : Equiv.Perm (Fin n),
              ((∑ e ∈ dirEdges G, failInd (GoodL e.1 e.2 (arc π e.1 e.2))) + n) :=
            Finset.sum_le_sum fun π _ => hstep_π π
      _ = (∑ π : Equiv.Perm (Fin n), ∑ e ∈ dirEdges G, failInd (GoodL e.1 e.2 (arc π e.1 e.2))) +
            Fintype.card (Equiv.Perm (Fin n)) * n := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ Fintype.card (Equiv.Perm (Fin n)) * (k - 1 - 1) * n +
            Fintype.card (Equiv.Perm (Fin n)) * n := Nat.add_le_add_right hBoundL _
      _ = Fintype.card (Equiv.Perm (Fin n)) * (k - 1) * n := by
            have hk1 : k - 1 - 1 + 1 = k - 1 := by omega
            calc
              Fintype.card (Equiv.Perm (Fin n)) * (k - 1 - 1) * n +
                  Fintype.card (Equiv.Perm (Fin n)) * n
                  = Fintype.card (Equiv.Perm (Fin n)) * ((k - 1 - 1) + 1) * n := by ring
              _ = Fintype.card (Equiv.Perm (Fin n)) * (k - 1) * n := by rw [hk1]

/-- Symmetry step: reverse the directed root edge `(r, r₁) ↦ (r₁, r)` by reversing arcs. -/
private lemma reverse_edge_spec {n k : ℕ} (G : SimpleGraph (Fin n)) {V : Type}
    (T : SimpleGraph V) {r r₁ : V}
    {GoodRev : Fin n → Fin n → List (Fin n) → Prop}
    (hRev : GoodPredSpec G T r₁ r k GoodRev) :
    GoodPredSpec G T r r₁ k (fun v u W => GoodRev u v W.reverse) := by
  rcases hRev with ⟨hMonoRev, hSoundRev, hBoundRev⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v u W₁ W₂ hsub hG
    exact hMonoRev u v W₁.reverse W₂.reverse hsub.reverse hG
  · intro v u W hvu hnd hvW huW hG
    have hndR : W.reverse.Nodup := List.nodup_reverse.mpr hnd
    have huR : u ∉ W.reverse := by simpa using huW
    have hvR : v ∉ W.reverse := by simpa using hvW
    obtain ⟨φ, hφ1, hφr, hφmem⟩ := hSoundRev u v W.reverse hvu.symm hndR huR hvR hG
    refine ⟨φ, hφr, hφ1, fun x => ?_⟩
    have hm := hφmem x
    simp only [List.mem_cons, List.mem_reverse] at hm ⊢
    tauto
  · calc
      ∑ π : Equiv.Perm (Fin n), ∑ e ∈ dirEdges G,
          failInd (GoodRev e.2 e.1 (arc π e.1 e.2).reverse)
          = ∑ π : Equiv.Perm (Fin n), ∑ e ∈ dirEdges G,
              failInd (GoodRev e.2 e.1 (arc (Fin.revPerm.trans π) e.2 e.1)) := by
            apply Finset.sum_congr rfl; intro π _
            apply Finset.sum_congr rfl; intro e he
            have hne : e.1 ≠ e.2 := (mem_dirEdges.mp he).ne
            rw [← arc_revPerm π hne]
      _ = ∑ π : Equiv.Perm (Fin n), ∑ e ∈ dirEdges G,
              failInd (GoodRev e.1 e.2 (arc (Fin.revPerm.trans π) e.1 e.2)) := by
            apply Finset.sum_congr rfl; intro π _
            exact sum_dirEdges_swap G (fun a b => failInd (GoodRev b a (arc (Fin.revPerm.trans π) b a)))
      _ = ∑ π : Equiv.Perm (Fin n), ∑ e ∈ dirEdges G,
              failInd (GoodRev e.1 e.2 (arc π e.1 e.2)) :=
            Equiv.sum_comp (revPermEquiv n)
              (fun π => ∑ e ∈ dirEdges G, failInd (GoodRev e.1 e.2 (arc π e.1 e.2)))
      _ ≤ Fintype.card (Equiv.Perm (Fin n)) * (k - 1) * n := hBoundRev

/-- Internal-edge gluing step: when both `leftSide` and `rightSide` have size ≥ 2,
glue `GoodL` (for `leftPlus`) and `GoodR` (for `rightPlus`) using `concatPred` and
`sum_perm_concat_fail_le`. -/
private lemma internal_case_spec {n k cL cR : ℕ} (G : SimpleGraph (Fin n)) {V : Type}
    [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    {r r₁ : V} (hrr₁ : T.Adj r r₁)
    (hcL : 2 ≤ cL) (hcR : 2 ≤ cR) (hsum : cL + cR = k + 1)
    {GoodL GoodR : Fin n → Fin n → List (Fin n) → Prop}
    (hL : GoodPredSpec G (T.induce (leftPlus T r r₁))
      ⟨r, left_mem_leftPlus T r r₁⟩ ⟨r₁, right_mem_leftPlus T r r₁⟩ cL GoodL)
    (hR : GoodPredSpec G (T.induce (rightPlus T r r₁))
      ⟨r, left_mem_rightPlus T r r₁⟩ ⟨r₁, right_mem_rightPlus T r r₁⟩ cR GoodR) :
    GoodPredSpec G T r r₁ k (fun v u W => concatPred (GoodL v u) (GoodR v u) W) := by
  classical
  rcases hL with ⟨hMonoL, hSoundL, hBoundL⟩
  rcases hR with ⟨hMonoR, hSoundR, hBoundR⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Monotonicity under Sublist
    rintro v u W W' hsub ⟨W₁, W₂, rfl, hGL, hGR⟩
    obtain ⟨W₁', W₂', rfl, h1, h2⟩ := List.append_sublist_iff.mp hsub
    exact ⟨W₁', W₂', rfl, hMonoL v u W₁ W₁' h1 hGL, hMonoR v u W₂ W₂' h2 hGR⟩
  · -- Soundness: glue φL|_{leftSide} and φR|_{rightSide}
    rintro v u W hvu hnd hvW huW ⟨W₁, W₂, rfl, hGL, hGR⟩
    have hnd_app := List.nodup_append.mp hnd
    have hnd1 : W₁.Nodup := hnd_app.1
    have hnd2 : W₂.Nodup := hnd_app.2.1
    have hdisj12 : ∀ a ∈ W₁, ∀ b ∈ W₂, a ≠ b := hnd_app.2.2
    have hv1 : v ∉ W₁ := fun h => hvW (List.mem_append_left W₂ h)
    have hv2 : v ∉ W₂ := fun h => hvW (List.mem_append_right W₁ h)
    have hu1 : u ∉ W₁ := fun h => huW (List.mem_append_left W₂ h)
    have hu2 : u ∉ W₂ := fun h => huW (List.mem_append_right W₁ h)
    obtain ⟨φL, hφL_r, hφL_r1, hφL_mem⟩ := hSoundL v u W₁ hvu hnd1 hv1 hu1 hGL
    obtain ⟨φR, hφR_r, hφR_r1, hφR_mem⟩ := hSoundR v u W₂ hvu hnd2 hv2 hu2 hGR
    have hL_range : ∀ x (hx : x ∈ leftSide T r r₁),
        φL ⟨x, Set.mem_insert_of_mem r₁ hx⟩ ∈ v :: W₁ := by
      intro x hx
      have hne_r1 : (⟨x, Set.mem_insert_of_mem r₁ hx⟩ : leftPlus T r r₁) ≠
          ⟨r₁, right_mem_leftPlus T r r₁⟩ := by
        intro hEq
        have hxr1 : x = r₁ := congrArg Subtype.val hEq
        exact right_not_mem_leftSide hT hrr₁ (hxr1 ▸ hx)
      have hne_u : φL ⟨x, Set.mem_insert_of_mem r₁ hx⟩ ≠ u := by
        rw [← hφL_r1]
        exact fun h => hne_r1 (φL.injective' h)
      have hm := hφL_mem ⟨x, Set.mem_insert_of_mem r₁ hx⟩
      simp only [List.mem_cons] at hm ⊢
      rcases hm with h1 | h2 | h3
      · left; exact h1
      · exact absurd h2 hne_u
      · right; exact h3
    have hR_range : ∀ y (hy : y ∈ rightSide T r r₁),
        φR ⟨y, Set.mem_insert_of_mem r hy⟩ ∈ u :: W₂ := by
      intro y hy
      have hne_r : (⟨y, Set.mem_insert_of_mem r hy⟩ : rightPlus T r r₁) ≠
          ⟨r, left_mem_rightPlus T r r₁⟩ := by
        intro hEq
        have hyr : y = r := congrArg Subtype.val hEq
        exact left_not_mem_rightSide hT hrr₁ (hyr ▸ hy)
      have hne_v : φR ⟨y, Set.mem_insert_of_mem r hy⟩ ≠ v := by
        rw [← hφR_r]
        exact fun h => hne_r (φR.injective' h)
      have hm := hφR_mem ⟨y, Set.mem_insert_of_mem r hy⟩
      simp only [List.mem_cons] at hm ⊢
      rcases hm with h1 | h2 | h3
      · exact absurd h1 hne_v
      · left; exact h2
      · right; exact h3
    have hdisj_sides : ∀ z, z ∈ v :: W₁ → z ∈ u :: W₂ → False := by
      intro z hz1 hz2
      simp only [List.mem_cons] at hz1 hz2
      rcases hz1 with rfl | h1 <;> rcases hz2 with rfl | h2
      · exact hvu.ne rfl
      · exact hv2 h2
      · exact hu1 h1
      · exact hdisj12 z h1 z h2 rfl
    let f : V → Fin n := fun x =>
      if hx : x ∈ leftSide T r r₁ then
        φL ⟨x, Set.mem_insert_of_mem r₁ hx⟩
      else
        φR ⟨x, Set.mem_insert_of_mem r ((mem_leftSide_or_rightSide hT hrr₁ x).resolve_left hx)⟩
    have hf_r : f r = v := by
      simp only [f, dif_pos (left_mem_leftSide T r r₁)]
      exact hφL_r
    have hf_r1 : f r₁ = u := by
      simp only [f, dif_neg (right_not_mem_leftSide hT hrr₁)]
      exact hφR_r1
    have hf_hom : ∀ ⦃x y : V⦄, T.Adj x y → G.Adj (f x) (f y) := by
      intro x y hxy
      by_cases hx : x ∈ leftSide T r r₁ <;> by_cases hy : y ∈ leftSide T r r₁
      · simp only [f, dif_pos hx, dif_pos hy]
        exact φL.toHom.map_rel (SimpleGraph.induce_adj.mpr hxy)
      · have hyR : y ∈ rightSide T r r₁ := (mem_leftSide_or_rightSide hT hrr₁ y).resolve_left hy
        obtain ⟨rfl, rfl⟩ := eq_of_adj_leftSide_rightSide hT hrr₁ hx hyR hxy
        rw [hf_r, hf_r1]; exact hvu
      · have hxR : x ∈ rightSide T r r₁ := (mem_leftSide_or_rightSide hT hrr₁ x).resolve_left hx
        obtain ⟨rfl, rfl⟩ := eq_of_adj_leftSide_rightSide hT hrr₁ hy hxR hxy.symm
        rw [hf_r1, hf_r]; exact hvu.symm
      · simp only [f, dif_neg hx, dif_neg hy]
        exact φR.toHom.map_rel (SimpleGraph.induce_adj.mpr hxy)
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_cases hx : x ∈ leftSide T r r₁ <;> by_cases hy : y ∈ leftSide T r r₁
      · simp only [f, dif_pos hx, dif_pos hy] at hxy
        exact congrArg Subtype.val (φL.injective' hxy)
      · simp only [f, dif_pos hx, dif_neg hy] at hxy
        have h1 := hL_range x hx
        have h2 := hR_range y ((mem_leftSide_or_rightSide hT hrr₁ y).resolve_left hy)
        rw [← hxy] at h2
        exact absurd h2 (hdisj_sides _ h1)
      · simp only [f, dif_neg hx, dif_pos hy] at hxy
        have h1 := hL_range y hy
        have h2 := hR_range x ((mem_leftSide_or_rightSide hT hrr₁ x).resolve_left hx)
        rw [hxy] at h2
        exact absurd h2 (hdisj_sides _ h1)
      · simp only [f, dif_neg hx, dif_neg hy] at hxy
        exact congrArg Subtype.val (φR.injective' hxy)
    refine ⟨⟨⟨f, @hf_hom⟩, hf_inj⟩, hf_r, hf_r1, fun x => ?_⟩
    change f x ∈ v :: u :: (W₁ ++ W₂)
    by_cases hx : x ∈ leftSide T r r₁
    · simp only [f, dif_pos hx]
      have hm := hL_range x hx
      simp only [List.mem_cons, List.mem_append] at hm ⊢
      tauto
    · simp only [f, dif_neg hx]
      have hm := hR_range x ((mem_leftSide_or_rightSide hT hrr₁ x).resolve_left hx)
      simp only [List.mem_cons, List.mem_append] at hm ⊢
      tauto
  · -- Bound via edge-by-edge Universal Sequence Gluing Corollary
    calc
      ∑ π : Equiv.Perm (Fin n), ∑ e ∈ dirEdges G,
          failInd (concatPred (GoodL e.1 e.2) (GoodR e.1 e.2) (arc π e.1 e.2))
          = ∑ e ∈ dirEdges G, ∑ π : Equiv.Perm (Fin n),
              failInd (concatPred (GoodL e.1 e.2) (GoodR e.1 e.2) (arc π e.1 e.2)) :=
            Finset.sum_comm
      _ ≤ ∑ e ∈ dirEdges G,
            ((∑ π : Equiv.Perm (Fin n), failInd (GoodL e.1 e.2 (arc π e.1 e.2))) +
             (∑ π : Equiv.Perm (Fin n), failInd (GoodR e.1 e.2 (arc π e.1 e.2)))) := by
            apply Finset.sum_le_sum
            intro e he
            have hne : e.1 ≠ e.2 := (mem_dirEdges.mp he).ne
            exact sum_perm_concat_fail_le hne
              (PrefixMono.sublist (hMonoL e.1 e.2))
              (PrefixMono.sublist (hMonoR e.1 e.2))
      _ = (∑ π : Equiv.Perm (Fin n), ∑ e ∈ dirEdges G, failInd (GoodL e.1 e.2 (arc π e.1 e.2))) +
          (∑ π : Equiv.Perm (Fin n), ∑ e ∈ dirEdges G, failInd (GoodR e.1 e.2 (arc π e.1 e.2))) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm, @Finset.sum_comm _ _ _ _ (dirEdges G)]
      _ ≤ Fintype.card (Equiv.Perm (Fin n)) * (cL - 1) * n +
          Fintype.card (Equiv.Perm (Fin n)) * (cR - 1) * n :=
            Nat.add_le_add hBoundL hBoundR
      _ = Fintype.card (Equiv.Perm (Fin n)) * (k - 1) * n := by
            have hsub : (cL - 1) + (cR - 1) = k - 1 := by omega
            calc
              Fintype.card (Equiv.Perm (Fin n)) * (cL - 1) * n +
                  Fintype.card (Equiv.Perm (Fin n)) * (cR - 1) * n
                  = Fintype.card (Equiv.Perm (Fin n)) * ((cL - 1) + (cR - 1)) * n := by ring
              _ = Fintype.card (Equiv.Perm (Fin n)) * (k - 1) * n := by rw [hsub]

/-- **Averaged Perles Theorem for All Trees**:
For any graph `G` on `Fin n`, any `k ≥ 1`, any finite tree `T` on `k + 1` vertices, and any
directed edge `r ~ r₁` of `T`, there exists a sublist-monotone, embedding-sound arc predicate
`Good` whose total failure count over all cyclic orderings `π ∈ S_n` and all directed edges of `G`
is at most `n! * (k - 1) * n`. -/
theorem averaged_perles {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V),
        T.IsTree → Fintype.card V = k + 1 →
        ∀ (r r₁ : V), T.Adj r r₁ →
        ∃ Good, GoodPredSpec G T r r₁ k Good := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk V _ _ T hT hcard r r₁ hrr₁
    classical
    set cL := Fintype.card (leftSide T r r₁)
    set cR := Fintype.card (rightSide T r r₁)
    have h1L : 1 ≤ cL := one_le_card_leftSide T r r₁
    have h1R : 1 ≤ cR := one_le_card_rightSide T r r₁
    have hsum : cL + cR = k + 1 := by
      rw [← hcard]
      exact card_leftSide_add_rightSide hT hrr₁
    by_cases hL1 : cL = 1
    · by_cases hR1 : cR = 1
      · -- Case 1: single edge (k = 1)
        have hk1 : k = 1 := by omega
        subst hk1
        exact ⟨fun _ _ _ => True, base_case_spec G T hT hrr₁ hL1 hR1⟩
      · -- Case 3: r is a leaf (cL = 1, cR ≥ 2); reverse to (r₁, r)
        have hk2 : 2 ≤ k := by omega
        have hcR2 : 2 ≤ cR := by omega
        have hTR : (T.induce (leftSide T r₁ r)).IsTree := isTree_induce_leftSide hT
        have hcard_L' : Fintype.card (leftSide T r₁ r) = cR := by
          simp only [cR, rightSide_eq_leftSide_symm]
        have hcard_R' : Fintype.card (rightSide T r₁ r) = 1 := by
          have : rightSide T r₁ r = leftSide T r r₁ := rightSide_eq_leftSide_symm T r₁ r
          simpa only [this] using hL1
        obtain ⟨r₂, hr₂⟩ := exists_adj_of_connected_of_two_le_card hTR.connected
          (by omega : 2 ≤ Fintype.card (leftSide T r₁ r)) ⟨r₁, left_mem_leftSide T r₁ r⟩
        obtain ⟨GoodSub, hSub⟩ := ih (k - 1) (by omega) (by omega)
          (leftSide T r₁ r) (T.induce (leftSide T r₁ r)) hTR (by omega)
          ⟨r₁, left_mem_leftSide T r₁ r⟩ r₂ hr₂
        obtain ⟨GoodRev, hRev⟩ :=
          leaf_case_spec G T hT hk2 hrr₁.symm hcard_R' hSub
        exact ⟨fun v u W => GoodRev u v W.reverse, reverse_edge_spec G T hRev⟩
    · by_cases hR1 : cR = 1
      · -- Case 2: r₁ is a leaf (cL ≥ 2, cR = 1)
        have hk2 : 2 ≤ k := by omega
        have hcL2 : 2 ≤ cL := by omega
        have hTL : (T.induce (leftSide T r r₁)).IsTree := isTree_induce_leftSide hT
        obtain ⟨r₂, hr₂⟩ := exists_adj_of_connected_of_two_le_card hTL.connected
          hcL2 ⟨r, left_mem_leftSide T r r₁⟩
        obtain ⟨GoodSub, hSub⟩ := ih (k - 1) (by omega) (by omega)
          (leftSide T r r₁) (T.induce (leftSide T r r₁)) hTL (by omega)
          ⟨r, left_mem_leftSide T r r₁⟩ r₂ hr₂
        exact leaf_case_spec G T hT hk2 hrr₁ hR1 hSub
      · -- Case 4: internal edge (cL ≥ 2, cR ≥ 2)
        have hcL2 : 2 ≤ cL := by omega
        have hcR2 : 2 ≤ cR := by omega
        have hTLp : (T.induce (leftPlus T r r₁)).IsTree := isTree_induce_leftPlus hT hrr₁
        have hTRp : (T.induce (rightPlus T r r₁)).IsTree := isTree_induce_rightPlus hT hrr₁
        have hcardLp : Fintype.card (leftPlus T r r₁) = cL + 1 := card_leftPlus hT hrr₁
        have hcardRp : Fintype.card (rightPlus T r r₁) = cR + 1 := card_rightPlus hT hrr₁
        have hadjLp : (T.induce (leftPlus T r r₁)).Adj
            ⟨r, left_mem_leftPlus T r r₁⟩ ⟨r₁, right_mem_leftPlus T r r₁⟩ :=
          SimpleGraph.induce_adj.mpr hrr₁
        have hadjRp : (T.induce (rightPlus T r r₁)).Adj
            ⟨r, left_mem_rightPlus T r r₁⟩ ⟨r₁, right_mem_rightPlus T r r₁⟩ :=
          SimpleGraph.induce_adj.mpr hrr₁
        obtain ⟨GoodL, hL⟩ := ih cL (by omega) (by omega)
          (leftPlus T r r₁) (T.induce (leftPlus T r r₁)) hTLp hcardLp
          ⟨r, left_mem_leftPlus T r r₁⟩ ⟨r₁, right_mem_leftPlus T r r₁⟩ hadjLp
        obtain ⟨GoodR, hR⟩ := ih cR (by omega) (by omega)
          (rightPlus T r r₁) (T.induce (rightPlus T r r₁)) hTRp hcardRp
          ⟨r, left_mem_rightPlus T r r₁⟩ ⟨r₁, right_mem_rightPlus T r r₁⟩ hadjRp
        exact ⟨fun v u W => concatPred (GoodL v u) (GoodR v u) W,
          internal_case_spec G T hT hrr₁ hcL2 hcR2 hsum hL hR⟩

/-- **Erdős–Sós Conjecture (`Erdos548.erdos_548`)**:
For `n ≥ k + 1`, every graph `G` on `n` vertices with at least `((k - 1)/2) * n + 1` edges
contains every tree `T` on `k + 1` vertices. -/
theorem erdos_548_proof (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  by_cases hk0 : k = 0
  · subst hk0
    have hn : 0 < n := by omega
    let f : Fin 1 → Fin n := fun _ => ⟨0, hn⟩
    have hf_hom : ∀ ⦃x y : Fin 1⦄, T.Adj x y → G.Adj (f x) (f y) := by
      intro x y hxy
      exact absurd (Subsingleton.elim x y) hxy.ne
    have hf_inj : Function.Injective f := Function.injective_of_subsingleton f
    exact ⟨⟨⟨f, @hf_hom⟩, hf_inj⟩⟩
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    obtain ⟨r, r₁, hrr₁⟩ :=
      exists_adj_of_isTree_of_two_le_card hT (by simp; omega : 2 ≤ Fintype.card (Fin (k + 1)))
    obtain ⟨Good, _, hSound, hBound⟩ :=
      averaged_perles G k hk1 (Fin (k + 1)) T hT (Fintype.card_fin (k + 1)) r r₁ hrr₁
    -- Convert edge count lower bound from ℚ to ℕ: (k - 1) * n < (dirEdges G).card
    have hedge_q : ((k - 1 : ℕ) : ℚ) * (n : ℚ) + 2 ≤ 2 * (G.edgeSet.ncard : ℚ) := by
      have hsub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub hk1
      rw [hsub]
      linarith
    have hedge_nat : (k - 1) * n + 2 ≤ 2 * G.edgeSet.ncard := by
      exact_mod_cast hedge_q
    have hdir_gt : (k - 1) * n < (dirEdges G).card := by
      rw [card_dirEdges_eq_two_mul_ncard]
      omega
    have hperm_pos : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    have hstrict :
        ∑ π : Equiv.Perm (Fin n), ∑ e ∈ dirEdges G, failInd (Good e.1 e.2 (arc π e.1 e.2)) <
          ∑ _π : Equiv.Perm (Fin n), ∑ _e ∈ dirEdges G, (1 : ℕ) := by
      calc
        ∑ π : Equiv.Perm (Fin n), ∑ e ∈ dirEdges G, failInd (Good e.1 e.2 (arc π e.1 e.2))
            ≤ Fintype.card (Equiv.Perm (Fin n)) * (k - 1) * n := hBound
        _ = Fintype.card (Equiv.Perm (Fin n)) * ((k - 1) * n) := by ring
        _ < Fintype.card (Equiv.Perm (Fin n)) * (dirEdges G).card :=
            Nat.mul_lt_mul_of_pos_left hdir_gt hperm_pos
        _ = ∑ _π : Equiv.Perm (Fin n), ∑ _e ∈ dirEdges G, (1 : ℕ) := by
            simp [Finset.sum_const, smul_eq_mul]
    have hexists : ∃ π : Equiv.Perm (Fin n), ∃ e ∈ dirEdges G, Good e.1 e.2 (arc π e.1 e.2) := by
      by_contra hnone
      push Not at hnone
      have hge :
          ∑ _π : Equiv.Perm (Fin n), ∑ _e ∈ dirEdges G, (1 : ℕ) ≤
            ∑ π : Equiv.Perm (Fin n), ∑ e ∈ dirEdges G,
              failInd (Good e.1 e.2 (arc π e.1 e.2)) := by
        apply Finset.sum_le_sum; intro π _
        apply Finset.sum_le_sum; intro e he
        rw [failInd_of_neg (hnone π e he)]
      omega
    obtain ⟨π, ⟨v, u⟩, he, hGood⟩ := hexists
    have hvu : G.Adj v u := mem_dirEdges.mp he
    obtain ⟨φ, _, _, _⟩ :=
      hSound v u (arc π v u) hvu (arc_nodup π hvu.ne)
        (left_not_mem_arc π hvu.ne) (right_not_mem_arc π hvu.ne) hGood
    exact ⟨φ⟩

end AveragedPerles

end Erdos548
