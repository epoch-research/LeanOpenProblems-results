import Submission.Rectangles

/-! ## Edge-mass estimates for graphs in the class -/

open SimpleGraph Finset Filter Asymptotics Topology

namespace Erdos713

variable {q : ℕ} {H : SimpleGraph (Fin q)} {α c ε : ℝ}
    {G : (n : ℕ) → SimpleGraph (Fin n)} [∀ n, DecidableRel (G n).Adj]

/-- The degree sum of sublinear vertex sets is negligible, uniformly over `H`-free graphs. -/
lemma tendsto_degree_mass (hc : 0 < c) (ha : 1 < α)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α))
    (hG : ∀ n, H.Free (G n)) (S : (n : ℕ) → Finset (Fin n))
    (hS : Tendsto (fun n : ℕ => ((S n).card : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ v ∈ S n, ((G n).degree v : ℝ)) / (n : ℝ)^α)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := uniform_upper hc hf
  have ht := (hS.rpow_const (.inr (sub_pos.mpr ha).le)).const_mul (2 * C * (2:ℝ)^α)
  rw [Real.zero_rpow (sub_pos.mpr ha).ne', mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards with n
    positivity
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h' := sum_degrees_bound (G n) hC.le ha h (hG n) (S n)
  rw [Fintype.card_fin] at h'
  refine (div_le_div_of_nonneg_right h' (by positivity : 0 ≤ (n:ℝ)^α)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_sub_one (x := (n:ℝ)) (by positivity)]
  field_simp

open scoped Classical in
noncomputable def largeVertices (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (α ε : ℝ) (n : ℕ) : Finset (Fin n) :=
  univ.filter (fun v => (n : ℝ)^(α - 1 + ε) < (G n).degree v)

lemma tendsto_largeVertices (hc : 0 < c) (he : 0 < ε)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α))
    (hG : ∀ n, H.Free (G n)) :
    Tendsto (fun n : ℕ => ((largeVertices G α ε n).card : ℝ) / n) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := uniform_upper hc hf
  have ht := ((tendsto_rpow_neg_atTop he).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2*C)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards with n
    positivity
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let S := largeVertices G α ε n
  have hm : (S.card : ℝ) * (n : ℝ) ^ (α-1+ε) ≤ 2 * (C * (n : ℝ)^α) := by
    have hu := card_edgeFinset_le_extremalNumber (hG n)
    rw [Fintype.card_fin] at hu
    calc
      _ = ∑ _v ∈ S, (n : ℝ) ^ (α-1+ε) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ S, ((G n).degree v : ℝ) := by
        refine sum_le_sum fun v hv => ?_
        exact le_of_lt (mem_filter.mp hv).2
      _ ≤ ∑ v, ((G n).degree v : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ = 2 * ((G n).edgeFinset.card : ℝ) := by
        exact_mod_cast (G n).sum_degrees_eq_twice_card_edges
      _ ≤ _ := by gcongr; exact (Nat.cast_le.mpr hu).trans (h n hn)
  change (S.card : ℝ) / n ≤ 2*C*(n : ℝ) ^ (-ε)
  rw [Real.rpow_add hn', Real.rpow_sub_one hn'.ne'] at hm
  rw [Real.rpow_neg hn'.le]
  field_simp at hm ⊢
  linarith

open scoped Classical in
/-- Vertices where the exponent of the degree lies outside the prescribed tolerance. -/
noncomputable def atypical (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (α ε : ℝ) (n : ℕ) : Finset (Fin n) :=
  univ.filter (fun v => ((G n).degree v : ℝ) < (n:ℝ) ^ (α-1-ε) ∨
    (n : ℝ)^(α - 1 + ε) < (G n).degree v)

/-- Only `o(n^α)` edges can have an endpoint outside the degree band, for every fixed `ε>0`.
No extremality of the individual graphs is required. -/
lemma tendsto_atypical_degree_sum (hc : 0 < c) (ha : 1 < α) (he : 0 < ε)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) (hG : ∀ n, H.Free (G n)) :
    Tendsto (fun n : ℕ => (∑ v ∈ atypical G α ε n, ((G n).degree v : ℝ)) / (n:ℝ)^α)
      atTop (𝓝 0) := by
  have ht := tendsto_degree_mass hc ha hf hG (largeVertices G α ε)
    (tendsto_largeVertices hc he hf hG)
  have hb := ((tendsto_rpow_neg_atTop he).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).add ht
  rw [add_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards with n
    positivity
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let T := atypical G α ε n
  let S := largeVertices G α ε n
  have hs : S ⊆ T := fun _ hv => mem_filter.mpr ⟨mem_univ _, .inr (mem_filter.mp hv).2⟩
  have low : (∑ v ∈ T \ S, ((G n).degree v : ℝ)) ≤ (n:ℝ) * (n:ℝ) ^ (α-1-ε) := by
    calc
      _ ≤ ∑ _v ∈ T \ S, (n:ℝ) ^ (α-1-ε) := by
        apply sum_le_sum
        intro v hv
        have hv' := mem_sdiff.mp hv
        exact le_of_lt ((mem_filter.mp hv'.1).2.resolve_right
          (fun h => hv'.2 (mem_filter.mpr ⟨mem_univ _,h⟩)))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hcard : (T \ S).card ≤ n := by simpa using (T \ S).card_le_univ
        gcongr
  rw [← sum_sdiff hs, add_div]
  refine add_le_add_left ((div_le_div_of_nonneg_right low (by positivity)).trans_eq ?_) _
  simp only [Function.comp_apply]
  rw [Real.rpow_sub hn', Real.rpow_sub_one hn'.ne', Real.rpow_neg hn'.le]
  field_simp

end Erdos713
