import Submission.NonFano.Signal
import Submission.NonFano.StarRich
import Submission.NonFano.GroupWireSep

/-! # Sharp excess at a fixed maximum-degree cap

First test richness at the *fixed* cutoff 10: a positive density would give
more rich samples than there are failures of separation. Only after choosing
a UI cutoff do we choose how small a density to test. This lets the strict
UI tail and the bounded middle range both be small in unscaled codegree mass.
-/

namespace NonFano.StarTest
open Finset Filter ThickUI
universe u

/-- Uniform sparsity of ordered off-diagonal pairs at cutoff 10. -/
theorem fixedCap_richPairs_small (K z β : ℝ) (hz : 0 < z) (hβ : 0 < β) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → NoGroupWire 23 4 1000 G → NoRichSample G →
      (G.maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card V) → z*(Fintype.card V : ℝ)^2 ≤ Z G →
      ((richPairs G univ 10).card : ℝ) < β*(Fintype.card V : ℝ)^2 := by
  let c := richBound 23 4 β (K^2)
  obtain ⟨N,hN⟩ := prob_not_separated_small_of_noGroupWire.{u} 23 4 23 4 1000 K z c hz
    (richBound_pos _ _ hβ)
  refine ⟨max N 1, fun {V} _ _ G _ hn hw hnr hD hZ => ?_⟩
  have hn' : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr ((le_max_right ..).trans hn)
  have hZ' : 0 < Z G := lt_of_lt_of_le (by positivity) hZ
  have hd := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) G.maxDegree) hD 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hd
  have hc : Z G ≤ K^2 * (Fintype.card V : ℝ)^2 := calc
    _ ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ)^2 := sep_Z_le G
    _ ≤ (Fintype.card V : ℝ) * (K^2 * Fintype.card V) := by gcongr
    _ = _ := by ring
  by_contra! hdense
  have hr := richBound_le_prob_of_offDiag G 23 4 hβ.le (by decide : 1 ≤ 10) hZ' hc hdense
  exact (not_lt_of_ge hr) <| lt_of_le_of_lt
    (prob_mono G (fun a (ha : Rich G a 10) (hs : Separated G a) => hnr a hs ha))
    (hN G ((le_max_left ..).trans hn) hw hD hZ)

/-- Split the excess at `B`: the middle range costs at most `B` for each
cutoff-10 pair, and above `B` we may pay the full strict tail. -/
theorem excess_le_richPairs_add_tail {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ) :
    excess G 9 ≤ B * (richPairs G univ 10).card + richMass G (B+1) := by
  rw [excess, richMass_succ_eq_sum_strict, richPairs, univ_product_univ, card_eq_sum_ones]
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_le_sum; intro p _
  by_cases he : p.1 = p.2
  · simp [he]
  · by_cases hr : 10 ≤ codeg G p.1 p.2 <;> by_cases hb : B < codeg G p.1 p.2 <;>
      simp [he, hr, hb] <;> omega

/-- The cap and positive lower second moment are fixed *before* the host is
chosen. No degree regularity or a priori sharp edge bound is required. -/
theorem fixedCap_excess_small (K z ε : ℝ) (hz : 0 < z) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → NoGroupWire 23 4 1000 G → NoRichSample G →
      (G.maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card V) → z*(Fintype.card V : ℝ)^2 ≤ Z G →
      (excess G 9 : ℝ) ≤ ε*(Fintype.card V : ℝ)^2 := by
  obtain ⟨B,N₁,h₁⟩ := codegree_uniform_integrability_groupwire.{u} 23 4 1000 K (ε/2) (half_pos hε)
  let β : ℝ := (ε/2) / ((B : ℝ)+1)
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨N₂,h₂⟩ := fixedCap_richPairs_small.{u} K z β hz hβ
  refine ⟨max N₁ N₂, fun {V} _ _ G _ hn hw hnr hD hZ => ?_⟩
  have ht := h₁ G ((le_max_left ..).trans hn) hw hD
  have hm := (h₂ G ((le_max_right ..).trans hn) hw hnr hD hZ).le
  have hsplit : (excess G 9 : ℝ) ≤ (B : ℝ) * (richPairs G univ 10).card + richMass G (B+1) := by
    exact_mod_cast excess_le_richPairs_add_tail G B
  have hcoeff : ((B : ℝ)+1)*β = ε/2 := by dsimp [β]; field_simp
  calc
    _ ≤ _ := hsplit
    _ ≤ ((B : ℝ)+1) * (β*(Fintype.card V : ℝ)^2) + (ε/2)*(Fintype.card V : ℝ)^2 := by gcongr; linarith
    _ = _ := by rw [← mul_assoc, hcoeff]; ring

section Families
variable {I : Type*} {V : I → Type u} [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (V i)]
variable (l : Filter I) (G : (i : I) → SimpleGraph (V i)) [(i : I) → DecidableRel (G i).Adj]
variable {K z : ℝ} (hz : 0 < z) (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
variable (hD : ∀ᶠ i in l, ((G i).maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card (V i)))
variable (hZ : ∀ᶠ i in l, z*(Fintype.card (V i) : ℝ)^2 ≤ Z (G i))
variable (hw : ∀ᶠ i in l, NoGroupWire 23 4 1000 (G i)) (hnr : ∀ᶠ i in l, NoRichSample (G i))
include hz hn hD hZ hw hnr

theorem tendsto_richPairs_fixedCap : Tendsto
    (fun i => ((richPairs (G i) univ 10).card : ℝ)/(Fintype.card (V i) : ℝ)^2) l (nhds 0) := by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨N,H⟩ := fixedCap_richPairs_small.{u} K z ε hz hε
  filter_upwards [hn.eventually_ge_atTop N, hn.eventually_ge_atTop 1, hD, hZ, hw, hnr]
    with i hi hpos hd hZ' hw' hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀ (pow_pos (Nat.cast_pos.mpr hpos) 2)).mpr (H (G i) hi hw' hr hd hZ')

theorem tendsto_excess_fixedCap : Tendsto
    (fun i => (excess (G i) 9 : ℝ)/(Fintype.card (V i) : ℝ)^2) l (nhds 0) := by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨N,H⟩ := fixedCap_excess_small.{u} K z (ε/2) hz (half_pos hε)
  filter_upwards [hn.eventually_ge_atTop N, hn.eventually_ge_atTop 1, hD, hZ, hw, hnr]
    with i hi hpos hd hZ' hw' hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact ((div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hpos) 2)).mpr
    (H (G i) hi hw' hr hd hZ')).trans_lt (half_lt_self hε)

end Families
end NonFano.StarTest
