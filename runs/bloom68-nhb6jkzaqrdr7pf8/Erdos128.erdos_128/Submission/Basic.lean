import FormalConjecturesUtil

/-!
# Erdős Problem 128 — Basic Lemmas and Quadratic Weight Rounding

*Reference:* [erdosproblems.com/128](https://www.erdosproblems.com/128)

This module develops the quadratic edge weight `twoQuadWeight`, the two-variable concavity
shift lemma, the fractional-to-integral rounding theorem `exists_sparse_half_of_twoQuadWeight`,
and basic triangle-free graph lemmas including Regimes Ia and II for Erdős Problem 128.
-/

namespace Erdos128

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Twice the quadratic edge weight of `μ : V → ℝ`, defined as the ordered double sum
over adjacent pairs `(u, v)`. -/
def twoQuadWeight (μ : V → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, if G.Adj u v then μ u * μ v else 0

/-- For the indicator function of a finset `S : Finset V`, `twoQuadWeight` equals twice the
number of edges in the induced subgraph `G.induce (S : Set V)`. -/
theorem twoQuadWeight_ind (S : Finset V) :
    twoQuadWeight G (fun v => if v ∈ S then 1 else 0) =
      2 * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) := by
  let H : SimpleGraph S := G.induce (S : Set V)
  have hdeg : ∀ u : S, (H.degree u : ℝ) =
      ∑ v : S, if G.Adj u.1 v.1 then (1 : ℝ) else 0 := by
    intro u
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    simp [H]
  have hsum_S :
      (∑ u : V, ∑ v : V,
        if G.Adj u v then (if u ∈ S then (1 : ℝ) else 0) * (if v ∈ S then 1 else 0) else 0) =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (1 : ℝ) else 0 := by
    have h1 : ∀ u : V,
        (∑ v : V,
          if G.Adj u v then (if u ∈ S then (1 : ℝ) else 0) * (if v ∈ S then 1 else 0) else 0) =
        if u ∈ S then ∑ v ∈ S, if G.Adj u v then (1 : ℝ) else 0 else 0 := by
      intro u
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte, one_mul]
        have hinner : ∀ v : V,
            (if G.Adj u v then (if v ∈ S then (1 : ℝ) else 0) else 0) =
            if v ∈ S then (if G.Adj u v then (1 : ℝ) else 0) else 0 := by
          intro v; split_ifs <;> rfl
        simp_rw [hinner, ← Finset.sum_filter, Finset.filter_univ_mem]
      · simp [hu]
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_univ_mem]
  rw [twoQuadWeight, hsum_S]
  rw [← Finset.sum_coe_sort S]
  have h2 : (∑ u : S, ∑ v ∈ S, if G.Adj u.1 v then (1 : ℝ) else 0) =
      ∑ u : S, (H.degree u : ℝ) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_coe_sort S, hdeg u]
  rw [h2, ← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hncard : (G.induce (S : Set V)).edgeSet.ncard = H.edgeFinset.card := by
    change H.edgeSet.ncard = H.edgeFinset.card
    rw [← SimpleGraph.coe_edgeFinset H, Set.ncard_coe_finset]
  rw [hncard]
  push_cast
  ring

/-- Helper expansion for shifting a weight function `μ` by `+t` at `u₁` and `-t` at `u₂`. -/
theorem twoQuadWeight_shift_eq (μ : V → ℝ) {u₁ u₂ : V} (h12 : u₁ ≠ u₂) (t : ℝ) :
    let μ' : V → ℝ := fun v => if v = u₁ then μ u₁ + t else if v = u₂ then μ u₂ - t else μ v
    let c : V → ℝ := fun u => ∑ v : V, if G.Adj u v then μ v else 0
    twoQuadWeight G μ' - twoQuadWeight G μ =
      2 * t * (c u₁ - c u₂) - 2 * t ^ 2 * (if G.Adj u₁ u₂ then 1 else 0) := by
  intro μ' c
  let δ : V → ℝ := fun v => (if v = u₁ then t else 0) + (if v = u₂ then -t else 0)
  have hμ' : ∀ v : V, μ' v = μ v + δ v := by
    intro v
    dsimp [μ', δ]
    by_cases hv1 : v = u₁
    · subst hv1; simp [h12]
    · by_cases hv2 : v = u₂
      · subst hv2; simp [hv1]; ring
      · simp [hv1, hv2]
  have hδ_sum : ∀ X : V → ℝ, (∑ v : V, δ v * X v) = t * (X u₁ - X u₂) := by
    intro X
    have hpt : ∀ v : V,
        δ v * X v = (if v = u₁ then t * X v else 0) + (if v = u₂ then -t * X v else 0) := by
      intro v; dsimp [δ]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hB : ∀ f g : V → ℝ,
      (∑ u : V, ∑ v : V, if G.Adj u v then f u * g v else 0) =
        ∑ u : V, f u * (∑ v : V, if G.Adj u v then g v else 0) := by
    intro f g
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hB_symm : ∀ f g : V → ℝ,
      (∑ u : V, ∑ v : V, if G.Adj u v then f u * g v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then g u * f v else 0) := by
    intro f g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj v u
    · have h' : G.Adj u v := h.symm
      simp [h, h', mul_comm]
    · have h' : ¬ G.Adj u v := fun huv => h huv.symm
      simp [h, h']
  have h_expand :
      twoQuadWeight G μ' =
        twoQuadWeight G μ +
        2 * (∑ u : V, ∑ v : V, if G.Adj u v then δ u * μ v else 0) +
        (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp only [twoQuadWeight, hμ']
    have hpt : ∀ u v : V,
        (if G.Adj u v then (μ u + δ u) * (μ v + δ v) else 0) =
          (if G.Adj u v then μ u * μ v else 0) +
          (if G.Adj u v then δ u * μ v else 0) +
          (if G.Adj u v then μ u * δ v else 0) +
          (if G.Adj u v then δ u * δ v else 0) := by
      intro u v; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [hB_symm μ δ]
    ring
  have h_cross : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * μ v else 0) = t * (c u₁ - c u₂) := by
    rw [hB δ μ]
    exact hδ_sum c
  have h_quad :
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        - 2 * t ^ 2 * (if G.Adj u₁ u₂ then 1 else 0) := by
    rw [hB δ δ, hδ_sum]
    have hcδ : ∀ u : V,
        (∑ v : V, if G.Adj u v then δ v else 0) =
          t * ((if G.Adj u u₁ then 1 else 0) - (if G.Adj u u₂ then 1 else 0)) := by
      intro u
      have h1 : (∑ v : V, if G.Adj u v then δ v else 0) =
          ∑ v : V, δ v * (if G.Adj u v then 1 else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      rw [h1, hδ_sum]
    rw [hcδ u₁, hcδ u₂]
    have hloop1 : ¬ G.Adj u₁ u₁ := G.loopless.irrefl u₁
    have hloop2 : ¬ G.Adj u₂ u₂ := G.loopless.irrefl u₂
    have hadj_symm : (if G.Adj u₂ u₁ then (1 : ℝ) else 0) = if G.Adj u₁ u₂ then 1 else 0 := by
      by_cases h : G.Adj u₁ u₂
      · simp [h, h.symm]
      · have h' : ¬ G.Adj u₂ u₁ := fun h21 => h h21.symm
        simp [h, h']
    simp only [hloop1, hloop2, ↓reduceIte, hadj_symm]
    ring
  linarith

/-- Two-variable concavity shift lemma: if `μ` has two distinct fractional coordinates `u₁ ≠ u₂`
in `(0, 1)`, we can shift `(μ u₁, μ u₂)` by `(+t, -t)` so that `μ'` stays in `[0, 1]`,
preserves `∑ v, μ v`, does not increase `twoQuadWeight`, and strictly decreases the number
of fractional coordinates in `(0, 1)`. -/
theorem twoQuadWeight_concavity_shift
    (μ : V → ℝ) (h0 : ∀ v, 0 ≤ μ v) (h1 : ∀ v, μ v ≤ 1)
    {u₁ u₂ : V} (h12 : u₁ ≠ u₂)
    (hu₁0 : 0 < μ u₁) (hu₁1 : μ u₁ < 1) (hu₂0 : 0 < μ u₂) (hu₂1 : μ u₂ < 1) :
    ∃ t : ℝ,
      let μ' : V → ℝ := fun v => if v = u₁ then μ u₁ + t else if v = u₂ then μ u₂ - t else μ v
      (∀ v, 0 ≤ μ' v ∧ μ' v ≤ 1) ∧
      (∑ v, μ' v = ∑ v, μ v) ∧
      twoQuadWeight G μ' ≤ twoQuadWeight G μ ∧
      (Finset.univ.filter (fun v => 0 < μ' v ∧ μ' v < 1)).card <
        (Finset.univ.filter (fun v => 0 < μ v ∧ μ v < 1)).card := by
  let c : V → ℝ := fun u => ∑ v : V, if G.Adj u v then μ v else 0
  have hsum_eq : ∀ t : ℝ,
      (∑ v : V, (if v = u₁ then μ u₁ + t else if v = u₂ then μ u₂ - t else μ v)) =
        ∑ v : V, μ v := by
    intro t
    have hpt : ∀ v : V,
        (if v = u₁ then μ u₁ + t else if v = u₂ then μ u₂ - t else μ v) =
          μ v + (if v = u₁ then t else 0) + (if v = u₂ then -t else 0) := by
      intro v
      by_cases hv1 : v = u₁
      · subst hv1; simp [h12]
      · by_cases hv2 : v = u₂
        · subst hv2; simp [hv1]; ring
        · simp [hv1, hv2]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hsub_filter : ∀ t : ℝ,
      let μ' : V → ℝ := fun v => if v = u₁ then μ u₁ + t else if v = u₂ then μ u₂ - t else μ v
      Finset.univ.filter (fun v => 0 < μ' v ∧ μ' v < 1) ⊆
        Finset.univ.filter (fun v => 0 < μ v ∧ μ v < 1) := by
    intro t μ' v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    by_cases hv1 : v = u₁
    · subst hv1; exact ⟨hu₁0, hu₁1⟩
    · by_cases hv2 : v = u₂
      · subst hv2; exact ⟨hu₂0, hu₂1⟩
      · simpa [μ', hv1, hv2] using hv
  have hadj_nonneg : 0 ≤ (if G.Adj u₁ u₂ then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  by_cases hc : c u₁ ≤ c u₂
  · refine ⟨min (1 - μ u₁) (μ u₂), ?_⟩
    set t := min (1 - μ u₁) (μ u₂)
    let μ' : V → ℝ := fun v => if v = u₁ then μ u₁ + t else if v = u₂ then μ u₂ - t else μ v
    have ht_pos : 0 < t := lt_min (sub_pos.mpr hu₁1) hu₂0
    have ht_le1 : t ≤ 1 - μ u₁ := min_le_left _ _
    have ht_le2 : t ≤ μ u₂ := min_le_right _ _
    refine ⟨?_, hsum_eq t, ?_, ?_⟩
    · intro v
      by_cases hv1 : v = u₁
      · subst hv1; simp only [↓reduceIte]; constructor <;> linarith
      · by_cases hv2 : v = u₂
        · subst hv2; simp only [hv1, ↓reduceIte]; constructor <;> linarith
        · simp only [hv1, hv2, ↓reduceIte]; exact ⟨h0 v, h1 v⟩
    · have hshift := twoQuadWeight_shift_eq G μ h12 t
      have hterm1 : 2 * t * (c u₁ - c u₂) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hc)
      have hterm2 : 0 ≤ 2 * t ^ 2 * (if G.Adj u₁ u₂ then (1 : ℝ) else 0) := by positivity
      linarith
    · refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (hsub_filter t)).2 ?_)
      rcases le_total (1 - μ u₁) (μ u₂) with hmin | hmin
      · refine ⟨u₁, ?_, ?_⟩
        · simp [hu₁0, hu₁1]
        · have ht_eq : t = 1 - μ u₁ := min_eq_left hmin
          simp [ht_eq]
      · refine ⟨u₂, ?_, ?_⟩
        · simp [hu₂0, hu₂1]
        · have ht_eq : t = μ u₂ := min_eq_right hmin
          simp [h12.symm, ht_eq]
  · have hc' : c u₂ < c u₁ := not_le.mp hc
    refine ⟨-min (μ u₁) (1 - μ u₂), ?_⟩
    set t := -min (μ u₁) (1 - μ u₂)
    have hmin_pos : 0 < min (μ u₁) (1 - μ u₂) := lt_min hu₁0 (sub_pos.mpr hu₂1)
    have ht_neg : t < 0 := neg_lt_zero.mpr hmin_pos
    have ht_ge1 : -μ u₁ ≤ t := neg_le_neg (min_le_left _ _)
    have ht_ge2 : -(1 - μ u₂) ≤ t := neg_le_neg (min_le_right _ _)
    refine ⟨?_, hsum_eq t, ?_, ?_⟩
    · intro v
      by_cases hv1 : v = u₁
      · subst hv1; simp only [↓reduceIte]; constructor <;> linarith
      · by_cases hv2 : v = u₂
        · subst hv2; simp only [hv1, ↓reduceIte]; constructor <;> linarith
        · simp only [hv1, hv2, ↓reduceIte]; exact ⟨h0 v, h1 v⟩
    · have hshift := twoQuadWeight_shift_eq G μ h12 t
      have hterm1 : 2 * t * (c u₁ - c u₂) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have hterm2 : 0 ≤ 2 * t ^ 2 * (if G.Adj u₁ u₂ then (1 : ℝ) else 0) := by positivity
      linarith
    · refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (hsub_filter t)).2 ?_)
      rcases le_total (μ u₁) (1 - μ u₂) with hmin | hmin
      · refine ⟨u₁, ?_, ?_⟩
        · simp [hu₁0, hu₁1]
        · have ht_eq : t = -μ u₁ := by simp [t, min_eq_left hmin]
          simp [ht_eq]
      · refine ⟨u₂, ?_, ?_⟩
        · simp [hu₂0, hu₂1]
        · have ht_eq : t = -(1 - μ u₂) := by simp [t, min_eq_right hmin]
          simp [h12.symm, ht_eq]

omit [DecidableEq V] in
/-- Monotonicity of `twoQuadWeight` with respect to pointwise nonnegative bounds. -/
theorem twoQuadWeight_mono {μ₁ μ₂ : V → ℝ}
    (h0 : ∀ v, 0 ≤ μ₁ v) (hle : ∀ v, μ₁ v ≤ μ₂ v) :
    twoQuadWeight G μ₁ ≤ twoQuadWeight G μ₂ := by
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  split_ifs
  · exact mul_le_mul (hle u) (hle v) (h0 v) (le_trans (h0 u) (hle u))
  · exact le_rfl

/-- Main fractional-to-integral rounding theorem: any weight function `μ : V → [0, 1]` with
`∑ v, μ v ≥ |V| / 2` and `25 * twoQuadWeight G μ ≤ |V|^2` yields an induced subgraph on
`V'` with `2 * |V'| + 1 ≥ |V|` and `50 * |E(G[V'])| ≤ |V|^2`. -/
theorem exists_sparse_half_of_twoQuadWeight
    (μ : V → ℝ) (h0 : ∀ v, 0 ≤ μ v) (h1 : ∀ v, μ v ≤ 1)
    (hsum : (Fintype.card V : ℝ) ≤ 2 * (∑ v : V, μ v))
    (hQ : 25 * twoQuadWeight G μ ≤ (Fintype.card V : ℝ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  suffices h_ind : ∀ k : ℕ, ∀ μ : V → ℝ,
      (Finset.univ.filter (fun v => 0 < μ v ∧ μ v < 1)).card = k →
      (∀ v, 0 ≤ μ v) → (∀ v, μ v ≤ 1) →
      (Fintype.card V : ℝ) ≤ 2 * (∑ v : V, μ v) →
      25 * twoQuadWeight G μ ≤ (Fintype.card V : ℝ) ^ 2 →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 by
    exact h_ind _ μ rfl h0 h1 hsum hQ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro μ hk h0 h1 hsum hQ
    let F := Finset.univ.filter (fun v => 0 < μ v ∧ μ v < 1)
    have hFk : F.card = k := hk
    by_cases hk1 : 1 < k
    · have hF_card : 1 < F.card := by omega
      obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := Finset.one_lt_card.mp hF_card
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      obtain ⟨t, hμ'01, hμ'sum, hμ'Q, hμ'card⟩ :=
        twoQuadWeight_concavity_shift G μ h0 h1 h12 hu₁.1 hu₁.2 hu₂.1 hu₂.2
      let μ' : V → ℝ := fun v => if v = u₁ then μ u₁ + t else if v = u₂ then μ u₂ - t else μ v
      have hlt : (Finset.univ.filter (fun v => 0 < μ' v ∧ μ' v < 1)).card < k := by
        simpa [hk] using hμ'card
      exact ih _ hlt μ' rfl (fun v => (hμ'01 v).1) (fun v => (hμ'01 v).2)
        (by linarith) (by linarith)
    · let S := Finset.univ.filter (fun v => μ v = 1)
      refine ⟨(S : Set V), ?_, ?_⟩
      · have hS_ncard : (S : Set V).ncard = S.card := Set.ncard_coe_finset S
        rw [hS_ncard]
        have hdisj : Disjoint S F := by
          rw [Finset.disjoint_filter]
          intro v _ hvS hvF
          linarith [hvF.2]
        have hsum_split : (∑ v : V, μ v) = (S.card : ℝ) + ∑ v ∈ F, μ v := by
          have h_union : (∑ v : V, μ v) = ∑ v ∈ S ∪ F, μ v := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
            simp only [S, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              not_or, not_and] at hv
            have h0v := h0 v
            have h1v := h1 v
            by_cases hpos : 0 < μ v
            · have hge1 : 1 ≤ μ v := not_lt.mp (hv.2 hpos)
              exact absurd (le_antisymm h1v hge1) hv.1
            · linarith
          rw [h_union, Finset.sum_union hdisj]
          have hS_sum : (∑ v ∈ S, μ v) = (S.card : ℝ) := by
            have hS1 : ∀ v ∈ S, μ v = 1 := by
              intro v hv; simpa [S] using hv
            rw [Finset.sum_congr rfl hS1, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hS_sum]
        have hF_lt_one : (∑ v ∈ F, μ v) < 1 := by
          rcases F.eq_empty_or_nonempty with hF_empty | hF_nonempty
          · simp [hF_empty]
          · calc
              (∑ v ∈ F, μ v) < ∑ _v ∈ F, (1 : ℝ) := by
                refine Finset.sum_lt_sum_of_nonempty hF_nonempty fun v hv => ?_
                simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hv
                exact hv.2
              _ = (F.card : ℝ) := by simp
              _ ≤ 1 := by
                have hF_le : F.card ≤ 1 := by omega
                exact_mod_cast hF_le
        have h_lt : (Fintype.card V : ℝ) < 2 * (S.card : ℝ) + 2 := by linarith
        have h_nat : Fintype.card V < 2 * S.card + 2 := by exact_mod_cast h_lt
        omega
      · let indS : V → ℝ := fun v => if v ∈ S then 1 else 0
        have hind0 : ∀ v, 0 ≤ indS v := fun v => by dsimp [indS]; split_ifs <;> norm_num
        have hind_le : ∀ v, indS v ≤ μ v := by
          intro v
          dsimp [indS]
          split_ifs with hv
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            linarith
          · exact h0 v
        have hQ_ind : twoQuadWeight G indS ≤ twoQuadWeight G μ :=
          twoQuadWeight_mono G hind0 hind_le
        have h_ind_eq := twoQuadWeight_ind G S
        have h_edge_real :
            50 * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
          linarith
        exact_mod_cast h_edge_real

/-- In a triangle-free graph, adjacent vertices have disjoint neighborhoods. -/
theorem adj_disjoint_neighborFinset
    (hG : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rw [SimpleGraph.mem_neighborFinset] at hwu hwv
  exact hG {u, v, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hwu, hwv⟩)

omit [DecidableEq V] in
/-- In a triangle-free graph, the neighborhood of any vertex is an independent set. -/
theorem neighborFinset_indep (hG : G.CliqueFree 3) (v : V)
    {x y : V} (hx : x ∈ G.neighborFinset v) (hy : y ∈ G.neighborFinset v) :
    ¬ G.Adj x y := by
  classical
  intro hxy
  rw [SimpleGraph.mem_neighborFinset] at hx hy
  exact hG {v, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A finset `I : Finset V` is an independent set in `G` if no two vertices in `I` are adjacent. -/
def IsIndepFinset (I : Finset V) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y

omit [DecidableEq V] in
/-- In a triangle-free graph, `G.neighborFinset v` is an independent finset. -/
theorem isIndepFinset_neighborFinset (hG : G.CliqueFree 3) (v : V) :
    IsIndepFinset G (G.neighborFinset v) :=
  fun _ hx _ hy => neighborFinset_indep G hG v hx hy

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Any subset of an independent finset is an independent finset. -/
theorem IsIndepFinset.mono {I J : Finset V} (hJ : IsIndepFinset G J) (hIJ : I ⊆ J) :
    IsIndepFinset G I :=
  fun x hx y hy => hJ x (hIJ hx) y (hIJ hy)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Every finset `S : Finset V` contains a maximum independent subset `I ⊆ S`. -/
theorem exists_max_indep_subset (S : Finset V) :
    ∃ I ⊆ S, IsIndepFinset G I ∧ ∀ J ⊆ S, IsIndepFinset G J → J.card ≤ I.card := by
  classical
  let F := S.powerset.filter (IsIndepFinset G)
  have hF_nonempty : F.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [F, IsIndepFinset]
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image F Finset.card hF_nonempty
  simp only [F, Finset.mem_filter, Finset.mem_powerset] at hI_mem
  refine ⟨I, hI_mem.1, hI_mem.2, fun J hJS hJ_ind => hI_max J ?_⟩
  simp [F, hJS, hJ_ind]

/-- If `G` is triangle-free and `I ⊆ S` is a maximum independent subset of `S`, then every
vertex `v` has at most `I.card` neighbors in `S`. -/
theorem card_neighborFinset_inter_le_of_max_indep (hG : G.CliqueFree 3)
    {S I : Finset V} (hI_max : ∀ J ⊆ S, IsIndepFinset G J → J.card ≤ I.card) (v : V) :
    (G.neighborFinset v ∩ S).card ≤ I.card := by
  refine hI_max (G.neighborFinset v ∩ S) Finset.inter_subset_right ?_
  exact (isIndepFinset_neighborFinset G hG v).mono G Finset.inter_subset_left

/-- Regime II (`α(G) ≤ 4n/25`): in a triangle-free graph whose maximum independent set `A`
satisfies `25 * |A| ≤ 4 * |V|`, the uniform weight `μ ≡ 1/2` yields an induced subgraph on
`V'` with `2 * |V'| + 1 ≥ |V|` and `50 * |E(G[V'])| ≤ |V|^2`. -/
theorem regime_small_alpha (hG : G.CliqueFree 3)
    (A : Finset V) (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (hA_card : 25 * A.card ≤ 4 * Fintype.card V) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let μ : V → ℝ := fun _ => (1 / 2 : ℝ)
  have h0 : ∀ v, 0 ≤ μ v := fun _ => by norm_num [μ]
  have h1 : ∀ v, μ v ≤ 1 := fun _ => by norm_num [μ]
  have hsum : (Fintype.card V : ℝ) ≤ 2 * (∑ v : V, μ v) := by
    simp [μ]
    linarith
  have hdeg_le : ∀ u : V, (G.neighborFinset u).card ≤ A.card :=
    fun u => hA_max (G.neighborFinset u) (isIndepFinset_neighborFinset G hG u)
  have hQ_le : twoQuadWeight G μ ≤ (Fintype.card V : ℝ) * ((A.card : ℝ) / 4) := by
    rw [twoQuadWeight]
    have hinner : ∀ u : V,
        (∑ v : V, if G.Adj u v then μ u * μ v else 0) ≤ (A.card : ℝ) / 4 := by
      intro u
      have h_eq : (∑ v : V, if G.Adj u v then μ u * μ v else 0) =
          ((G.neighborFinset u).card : ℝ) / 4 := by
        rw [SimpleGraph.neighborFinset_eq_filter]
        have hpt : ∀ v : V,
            (if G.Adj u v then μ u * μ v else 0) =
              (1 / 4 : ℝ) * (if G.Adj u v then 1 else 0) := by
          intro v; dsimp [μ]; split_ifs <;> ring
        simp_rw [hpt, ← Finset.mul_sum]
        simp
        ring
      rw [h_eq]
      have h_cast : ((G.neighborFinset u).card : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast hdeg_le u
      linarith
    calc
      (∑ u : V, ∑ v : V, if G.Adj u v then μ u * μ v else 0)
        ≤ ∑ _u : V, ((A.card : ℝ) / 4) := Finset.sum_le_sum fun u _ => hinner u
      _ = (Fintype.card V : ℝ) * ((A.card : ℝ) / 4) := by simp
  have hQ : 25 * twoQuadWeight G μ ≤ (Fintype.card V : ℝ) ^ 2 := by
    have hA_real : 25 * (A.card : ℝ) ≤ 4 * (Fintype.card V : ℝ) := by exact_mod_cast hA_card
    have hn_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact exists_sparse_half_of_twoQuadWeight G μ h0 h1 hsum hQ

/-- Regime Ia (`α(G) ≥ n/2`): if `G` has an independent set `A` with `|V| ≤ 2 * |A|`, then
there is an induced subgraph on `V'` with `2 * |V'| + 1 ≥ |V|` and `50 * |E(G[V'])| ≤ |V|^2`. -/
theorem regime_half_alpha
    (A : Finset V) (hA_indep : IsIndepFinset G A)
    (hA_card : Fintype.card V ≤ 2 * A.card) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let μ : V → ℝ := fun v => if v ∈ A then 1 else 0
  have h0 : ∀ v, 0 ≤ μ v := fun v => by dsimp [μ]; split_ifs <;> norm_num
  have h1 : ∀ v, μ v ≤ 1 := fun v => by dsimp [μ]; split_ifs <;> norm_num
  have hsum : (Fintype.card V : ℝ) ≤ 2 * (∑ v : V, μ v) := by
    have hμ_sum : (∑ v : V, μ v) = (A.card : ℝ) := by
      simp [μ]
    rw [hμ_sum]
    exact_mod_cast hA_card
  have hQ_zero : twoQuadWeight G μ = 0 := by
    rw [twoQuadWeight]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    dsimp [μ]
    split_ifs with huv hu hv
    · exfalso; exact hA_indep u hu v hv huv
    · ring
    · ring
    · ring
    · rfl
  have hQ : 25 * twoQuadWeight G μ ≤ (Fintype.card V : ℝ) ^ 2 := by
    rw [hQ_zero, mul_zero]
    positivity
  exact exists_sparse_half_of_twoQuadWeight G μ h0 h1 hsum hQ

/-- For `B : Finset V`, the set of vertices outside `B` having strictly more than `|B| / 2`
neighbors in `B`. -/
def highDegSet (B : Finset V) : Finset V :=
  Finset.univ.filter (fun z => z ∉ B ∧ B.card < 2 * (G.neighborFinset z ∩ B).card)

/-- In a triangle-free graph, the set `highDegSet G B` of vertices with more than `|B| / 2`
neighbors in `B` is an independent set. -/
theorem isIndepFinset_high_degree (hG : G.CliqueFree 3) (B : Finset V) :
    IsIndepFinset G (highDegSet G B) := by
  intro x hx y hy hxy
  simp only [highDegSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have hdisj : Disjoint (G.neighborFinset x ∩ B) (G.neighborFinset y ∩ B) :=
    (adj_disjoint_neighborFinset G hG hxy).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsub : (G.neighborFinset x ∩ B) ∪ (G.neighborFinset y ∩ B) ⊆ B :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hcard : (G.neighborFinset x ∩ B).card + (G.neighborFinset y ∩ B).card ≤ B.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  omega

omit [Fintype V] [DecidableEq V] in
/-- Twice the number of edges induced by `B : Finset V`, counted as ordered adjacent pairs in `B`. -/
def natTwoEdges (B : Finset V) : ℕ :=
  ∑ u ∈ B, ∑ v ∈ B, if G.Adj u v then 1 else 0

omit [Fintype V] [DecidableEq V] in
/-- An independent finset has `natTwoEdges = 0`. -/
theorem natTwoEdges_eq_zero_of_isIndepFinset {A : Finset V} (hA : IsIndepFinset G A) :
    natTwoEdges G A = 0 := by
  rw [natTwoEdges]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
  have h := hA u hu v hv
  simp [h]

/-- Adding a vertex `u₀ ∉ B` increases `natTwoEdges` by `2 * |N(u₀) ∩ B|`. -/
theorem natTwoEdges_insert (B : Finset V) {u₀ : V} (hu₀ : u₀ ∉ B) :
    natTwoEdges G (insert u₀ B) = natTwoEdges G B + 2 * (G.neighborFinset u₀ ∩ B).card := by
  simp only [natTwoEdges, Finset.sum_insert hu₀]
  have hloop : ¬ G.Adj u₀ u₀ := G.loopless.irrefl u₀
  have h1 : (∑ v ∈ B, if G.Adj u₀ v then 1 else 0) = (G.neighborFinset u₀ ∩ B).card := by
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : (∑ u ∈ B, ((if G.Adj u u₀ then 1 else 0) + ∑ v ∈ B, if G.Adj u v then 1 else 0)) =
      (∑ u ∈ B, if G.Adj u u₀ then 1 else 0) + ∑ u ∈ B, ∑ v ∈ B, if G.Adj u v then 1 else 0 :=
    Finset.sum_add_distrib
  have h3 : (∑ u ∈ B, if G.Adj u u₀ then 1 else 0) = (∑ v ∈ B, if G.Adj u₀ v then 1 else 0) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : G.Adj u u₀
    · simp [h, h.symm]
    · have h' : ¬ G.Adj u₀ u := fun h' => h h'.symm
      simp [h, h']
  simp only [hloop, ↓reduceIte, zero_add, h2, h3, h1]
  omega

/-- Casting `natTwoEdges G B` to `ℝ` gives `twoQuadWeight` of the indicator of `B`. -/
theorem natTwoEdges_cast_eq_twoQuadWeight (B : Finset V) :
    (natTwoEdges G B : ℝ) = twoQuadWeight G (fun v => if v ∈ B then 1 else 0) := by
  rw [twoQuadWeight, natTwoEdges]
  push_cast
  have h1 : ∀ u : V,
      (∑ v : V,
        if G.Adj u v then (if u ∈ B then (1 : ℝ) else 0) * (if v ∈ B then 1 else 0) else 0) =
      if u ∈ B then ∑ v ∈ B, if G.Adj u v then (1 : ℝ) else 0 else 0 := by
    intro u
    by_cases hu : u ∈ B
    · simp only [hu, ↓reduceIte, one_mul]
      have hinner : ∀ v : V,
          (if G.Adj u v then (if v ∈ B then (1 : ℝ) else 0) else 0) =
          if v ∈ B then (if G.Adj u v then (1 : ℝ) else 0) else 0 := by
        intro v; split_ifs <;> rfl
      simp_rw [hinner, ← Finset.sum_filter, Finset.filter_univ_mem]
    · simp [hu]
  simp_rw [h1, ← Finset.sum_filter, Finset.filter_univ_mem]

/-- `natTwoEdges G B` equals twice the number of edges in the induced subgraph on `B`. -/
theorem natTwoEdges_eq_two_mul_ncard_edgeSet (B : Finset V) :
    natTwoEdges G B = 2 * (G.induce (B : Set V)).edgeSet.ncard := by
  have h : (natTwoEdges G B : ℝ) = 2 * ((G.induce (B : Set V)).edgeSet.ncard : ℝ) := by
    rw [natTwoEdges_cast_eq_twoQuadWeight, twoQuadWeight_ind]
  exact_mod_cast h

/-- By iteratively adding low-degree vertices outside `B`, we can grow `A` by `k` vertices to a
set `B` of size `|A| + k` satisfying `2 * natTwoEdges G B + |A|^2 ≤ (|A| + k)^2`, provided
`2 * (|A| + k) ≤ |V| + 1`. -/
theorem exists_finset_natTwoEdges_le (hG : G.CliqueFree 3)
    (A : Finset V) (hA_indep : IsIndepFinset G A)
    (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (k : ℕ) (hk : 2 * (A.card + k) ≤ Fintype.card V + 1) :
    ∃ B : Finset V, B.card = A.card + k ∧
      2 * natTwoEdges G B + A.card ^ 2 ≤ (A.card + k) ^ 2 := by
  induction k with
  | zero =>
    refine ⟨A, by simp, ?_⟩
    rw [natTwoEdges_eq_zero_of_isIndepFinset G hA_indep]
    simp
  | succ k ih =>
    obtain ⟨B, hB_card, hB_edges⟩ := ih (by omega)
    let C := highDegSet G B
    have hC_indep : IsIndepFinset G C := isIndepFinset_high_degree G hG B
    have hC_card : C.card ≤ A.card := hA_max C hC_indep
    have hBC_card : (B ∪ C).card < (Finset.univ : Finset V).card := by
      have h_union : (B ∪ C).card ≤ B.card + C.card := Finset.card_union_le B C
      rw [Finset.card_univ]
      omega
    have h_sdiff : (Finset.univ \ (B ∪ C)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h_empty
      have h_sub : (Finset.univ : Finset V) ⊆ B ∪ C := Finset.sdiff_eq_empty_iff_subset.mp h_empty
      have h_le : (Finset.univ : Finset V).card ≤ (B ∪ C).card := Finset.card_le_card h_sub
      omega
    obtain ⟨u₀, hu₀⟩ := h_sdiff
    simp only [C, highDegSet, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
      Finset.mem_filter, true_and, not_or, not_and, not_lt] at hu₀
    have hu₀_not_B : u₀ ∉ B := hu₀.1
    have hu₀_deg : 2 * (G.neighborFinset u₀ ∩ B).card ≤ B.card := hu₀.2 hu₀_not_B
    refine ⟨insert u₀ B, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hu₀_not_B, hB_card]
      omega
    · rw [natTwoEdges_insert G B hu₀_not_B]
      have h_sq : (A.card + (k + 1)) ^ 2 = (A.card + k) ^ 2 + 2 * (A.card + k) + 1 := by ring
      nlinarith

/-- Regime Ib (`α(G) ≥ √0.17 n`): in a triangle-free graph whose maximum independent set `A`
satisfies `17 * |V|^2 ≤ 100 * |A|^2`, there is an induced subgraph on `V'` with
`2 * |V'| + 1 ≥ |V|` and `50 * |E(G[V'])| ≤ |V|^2`. -/
theorem regime_large_alpha (hG : G.CliqueFree 3)
    (A : Finset V) (hA_indep : IsIndepFinset G A)
    (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (hA_card : 17 * Fintype.card V ^ 2 ≤ 100 * A.card ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_cases h_half : Fintype.card V ≤ 2 * A.card
  · exact regime_half_alpha G A hA_indep h_half
  · have hA_le_half : A.card ≤ Fintype.card V / 2 := by omega
    let k := Fintype.card V / 2 - A.card
    have hAk : A.card + k = Fintype.card V / 2 := by omega
    have hk_bound : 2 * (A.card + k) ≤ Fintype.card V + 1 := by omega
    obtain ⟨B, hB_card, hB_edges⟩ :=
      exists_finset_natTwoEdges_le G hG A hA_indep hA_max k hk_bound
    rw [hAk] at hB_card hB_edges
    refine ⟨(B : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset]
      omega
    · have h_two_edges := natTwoEdges_eq_two_mul_ncard_edgeSet G B
      have h2B : 2 * (Fintype.card V / 2) ≤ Fintype.card V := Nat.mul_div_le (Fintype.card V) 2
      have h2B_sq : (2 * (Fintype.card V / 2)) ^ 2 ≤ Fintype.card V ^ 2 :=
        Nat.pow_le_pow_left h2B 2
      nlinarith

end Erdos128
