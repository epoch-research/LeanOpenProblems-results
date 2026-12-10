import Submission.Proof713.Twins713.Matching
import Submission.Proof713.Twins713.Quotient
import Submission.Proof713.Twins713.QuotientLimit

/-!
# The sequence of full-block quotients

`quotient_sequence` gives a `QuotientSeqResult` for the explicit `seqQuotient G t`.
Its fields are `twice_order_ratio`, `grows`, `flags_lim`, `excess_lim`, `maxDegree_lim`,
and `contained`. With bundled inputs use `QuotientSeqHypotheses.quotient` instead.

The lower flag bound uses the finite flag-loss estimate. For the upper bound we
count at most `m Δ` ordered flags and use the *half*-cap `2 Δ ≤ D`. We normalize
first by `n √n`, then change scale to `m √m`; neither order is assumed positive
at the initial indices. The containment is unconditional, even at those indices.
-/

namespace Erdos713.Twins
open Filter Finset SimpleGraph
open scoped Classical Topology
noncomputable section

/-- The two lifts of each neighbor give the sharp degree cap, including for an empty quotient. -/
theorem two_mul_maxDegree_quotient_le {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V) (hf : Function.Involutive f)
    (D : ℕ) (hd : ∀ v, G.degree v ≤ D) : 2 * (quotientGraph G f).maxDegree ≤ D := by
  have hm := (quotientGraph G f).maxDegree_le_of_forall_degree_le (D / 2) fun a ↦ by
    have h := (two_mul_degree_quotient_le G f hf a).trans (hd a.val)
    omega
  omega

private theorem flags_le_order_mul_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : #(flags G) ≤ Fintype.card V * G.maxDegree := by
  rw [card_flags_eq_twice_edges, ← G.sum_degrees_eq_twice_card_edges]
  calc
    _ ≤ ∑ _v : V, G.maxDegree := sum_le_sum fun v _ ↦ G.degree_le_maxDegree v
    _ = _ := by simp

variable {n : ℕ → ℕ}

/-- The copy uses `lift (seqMatching G t k)` on every index, not just eventually. -/
theorem seqQuotient_contained (G : (k : ℕ) → SimpleGraph (Fin (n k))) (t : ℕ → ℕ) (k : ℕ) :
    (seqQuotient G t k).comap (Prod.fst : Rep (seqMatching G t k) × Fin 2 → _) ⊑ G k :=
  ⟨quotientCopy (G k) (seqMatching G t k) (twinMatching_involutive _ _)⟩

/-- Normalization and lift of the canonical quotient. `seqQuotientOrder G t k` is
literally `Fintype.card (Rep (twinMatching (G k) (t k)))`. -/
structure QuotientSeqResult (G : (k : ℕ) → SimpleGraph (Fin (n k)))
    [∀ k, DecidableRel (G k).Adj] (t : ℕ → ℕ) : Prop where
  twice_order_ratio : Tendsto (fun k ↦ 2 * (seqQuotientOrder G t k : ℝ) / n k) atTop (𝓝 1)
  grows : Tendsto (seqQuotientOrder G t) atTop atTop
  flags_lim : Tendsto (fun k ↦ (#(flags (seqQuotient G t k)) : ℝ) /
    ((seqQuotientOrder G t k : ℝ) * √(seqQuotientOrder G t k))) atTop (𝓝 1)
  excess_lim : Tendsto (fun k ↦ (excess (seqQuotient G t k) 1 : ℝ) /
    (seqQuotientOrder G t k : ℝ)^2) atTop (𝓝 0)
  maxDegree_lim : Tendsto (fun k ↦ ((seqQuotient G t k).maxDegree : ℝ) /
    √(seqQuotientOrder G t k)) atTop (𝓝 1)
  contained : ∀ k, (seqQuotient G t k).comap (Prod.fst : Rep (seqMatching G t k) × Fin 2 → _) ⊑ G k

namespace QuotientSeqHypotheses
variable {G : (k : ℕ) → SimpleGraph (Fin (n k))} [∀ k, DecidableRel (G k).Adj]
variable {D t : ℕ → ℕ} (H : QuotientSeqHypotheses G D t)
include H

local notation "m" => seqQuotientOrder G t
local notation "J" => seqQuotient G t

private theorem order_half : Tendsto (fun k ↦ (m k : ℝ) / n k) atTop (𝓝 (1/2 : ℝ)) := by
  apply (H.twice_order_ratio.div_const 2).congr' (.of_forall fun k ↦ ?_)
  ring

theorem quotient_grows : Tendsto m atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply (H.order_half.pos_mul_atTop (by norm_num) H.grows_real).congr'
  filter_upwards [H.eventually_order_pos] with k hn
  exact div_mul_cancel₀ _ hn.ne'

private theorem quotient_order_pos : ∀ᶠ k in atTop, 0 < (m k : ℝ) :=
  (tendsto_natCast_atTop_atTop.comp H.quotient_grows).eventually_gt_atTop (0 : ℝ)

private theorem order_scale : Tendsto (fun k ↦ (n k : ℝ) / m k) atTop (𝓝 2) := by
  simpa only [inv_div, div_one] using H.order_half.inv₀ (by norm_num)

private theorem root_scale : Tendsto (fun k ↦ √(n k) / √(m k)) atTop (𝓝 (√2)) := by
  simpa only [Real.sqrt_div (Nat.cast_nonneg _)] using H.order_scale.sqrt

theorem quotient_half_cap : ∀ᶠ k in atTop, 2 * (J k).maxDegree ≤ D k :=
  H.degree_le.mono fun k hd ↦ two_mul_maxDegree_quotient_le (G k) (seqMatching G t k)
    (twinMatching_involutive _ _) (D k) hd

/-- Squeeze the four lifts of the quotient flags between the flags retained after
paying the error and the total capacity from the quotient degree bound. -/
private theorem four_flags_ratio :
    Tendsto (fun k ↦ 4 * (#(flags (J k)) : ℝ) / ((n k : ℝ) * √(n k))) atTop (𝓝 (√2)) := by
  have hlo := H.flags_lim.sub H.flag_error_ratio
  have hup := H.twice_order_ratio.mul H.cap_lim
  simp only [sub_zero] at hlo
  simp only [one_mul] at hup
  apply hlo.squeeze' hup
  · filter_upwards [H.degree_le] with k hd
    have h := quotient_flags_le (G k) (seqMatching G t k) (twinMatching_involutive _ _)
      (t k) (D k) (twinMatching_codegree _ _) hd
    rw [Fintype.card_fin] at h
    have hr := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at hr
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [hr]) (by positivity)
  · filter_upwards [H.quotient_half_cap] with k hcap
    have h : 4 * #(flags (J k)) ≤ 2 * m k * D k := calc
      _ ≤ 4 * (m k * (J k).maxDegree) := Nat.mul_le_mul_left _ (flags_le_order_mul_maxDegree (J k))
      _ = 2 * m k * (2 * (J k).maxDegree) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcap
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem quotient_flags_lim :
    Tendsto (fun k ↦ (#(flags (J k)) : ℝ) / ((m k : ℝ) * √(m k))) atTop (𝓝 1) := by
  have h := ((H.four_flags_ratio.mul H.order_scale).mul H.root_scale).div_const 4
  have hc : √2 * 2 * √2 / 4 = (1 : ℝ) := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [hc] at h
  apply h.congr'
  filter_upwards [H.eventually_order_pos, H.quotient_order_pos] with k hn hm
  have hs := Real.sqrt_pos.mpr hn
  have hs' := Real.sqrt_pos.mpr hm
  field_simp

theorem quotient_excess_lim :
    Tendsto (fun k ↦ (excess (J k) 1 : ℝ) / (m k : ℝ)^2) atTop (𝓝 0) := by
  have hu := H.excess_lim.mul (H.order_scale.pow 2)
  simp only [zero_mul] at hu
  apply (tendsto_const_nhds (x := (0 : ℝ))).squeeze' hu (.of_forall fun k ↦ by positivity)
  filter_upwards [H.eventually_order_pos, H.quotient_order_pos] with k hn hm
  have h := quotient_excess_le (G k) (seqMatching G t k) (twinMatching_involutive _ _)
  calc
    _ ≤ (excess (G k) 2 : ℝ) / (m k : ℝ)^2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
    _ = _ := by field_simp

theorem quotient_maxDegree_lim :
    Tendsto (fun k ↦ ((J k).maxDegree : ℝ) / √(m k)) atTop (𝓝 1) := by
  have hu := (H.cap_lim.mul H.root_scale).div_const 2
  rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_self (two_ne_zero' ℝ)] at hu
  apply H.quotient_flags_lim.squeeze' hu
  · filter_upwards [H.quotient_order_pos] with k hm
    have hs := Real.sqrt_pos.mpr hm
    calc
      _ ≤ ((m k : ℝ) * (J k).maxDegree) / ((m k : ℝ) * √(m k)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast flags_le_order_mul_maxDegree (J k)) (by positivity)
      _ = _ := by field_simp
  · filter_upwards [H.quotient_half_cap, H.eventually_order_pos, H.quotient_order_pos] with k hc hn hm
    have hs := Real.sqrt_pos.mpr hn
    have hs' := Real.sqrt_pos.mpr hm
    have hcap : 2 * ((J k).maxDegree : ℝ) ≤ D k := by exact_mod_cast hc
    calc
      _ ≤ ((D k : ℝ) / 2) / √(m k) :=
        div_le_div_of_nonneg_right (by linarith only [hcap]) (Real.sqrt_nonneg _)
      _ = _ := by field_simp

/-- All six conclusions, for the specified matching and quotient rather than an
unspecified sequence of graphs with the same asymptotic properties. -/
theorem quotient : QuotientSeqResult G t :=
  ⟨H.twice_order_ratio, H.quotient_grows, H.quotient_flags_lim, H.quotient_excess_lim,
    H.quotient_maxDegree_lim, seqQuotient_contained G t⟩

end QuotientSeqHypotheses

/-- Unbundled input interface to `QuotientSeqHypotheses.quotient`. -/
theorem quotient_sequence (G : (k : ℕ) → SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj]
    (D t : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hF : Tendsto (fun k ↦ (#(flags (G k)) : ℝ) / ((n k : ℝ) * √(n k))) atTop (𝓝 (√2)))
    (hB : Tendsto (fun k ↦ (excess (G k) 2 : ℝ) / (n k : ℝ)^2) atTop (𝓝 0))
    (hD : Tendsto (fun k ↦ (D k : ℝ) / √(n k)) atTop (𝓝 (√2)))
    (ht : Tendsto (fun k ↦ (t k : ℝ) / √(n k)) atTop (𝓝 (√2)))
    (hd : ∀ᶠ k in atTop, ∀ v, (G k).degree v ≤ D k)
    (hg : Tendsto (fun k ↦ (#(goodPairs (G k) (t k)) : ℝ) / (n k : ℝ)^2) atTop (𝓝 1)) :
    QuotientSeqResult G t :=
  QuotientSeqHypotheses.quotient (D := D) ⟨hn, hF, hB, hD, ht, hd, hg⟩

end
end Erdos713.Twins
