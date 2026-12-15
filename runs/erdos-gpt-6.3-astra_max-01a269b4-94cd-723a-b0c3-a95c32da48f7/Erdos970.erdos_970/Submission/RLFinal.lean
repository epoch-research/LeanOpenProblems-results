import Submission.Base
import Submission.RLargeDef
import Submission.RSmallDef
import Submission.PrEst
import Submission.RLFinalUniform

/-!
# Exceptional primes with prescribed rational residue

For large heights it suffices to work on the initial part of the block.
It contains at least a tenth of all the primes in the block, while only a
negligible number of these initial primes can pass the large-value test.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Real Finset Filter

namespace FinalCount

/-- Subtract the two theta estimates at the *actual* endpoints of `initial`.
Both here and in `block` the left endpoint is excluded. -/
private lemma initial_primes : ∀ᶠ R : ℝ in atTop,
    0.1 * ((block R).card:ℝ) ≤ ((pr R (1.2*R)).card:ℝ) := by
  have hscale : Tendsto (fun R : ℝ ↦ 1.2*R) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_id
  filter_upwards [PrEst.theta_estimate 1, hscale.eventually (PrEst.theta_estimate 1),
    blocks, eventually_gt_atTop 0, tendsto_log_atTop.eventually_ge_atTop 1000]
    with R hθ₁ hθ₂ hB hR hl
  have hR' : R ≤ 1.2*R := by linarith
  have herr (x : ℝ) (hx : R ≤ x) : x / (log x)^1 ≤ 0.001*x := by
    have hlx := hl.trans (log_le_log hR hx)
    rw [pow_one, div_le_iff₀ (by linarith : 0 < log x)]
    nlinarith only [hR.trans_le hx, hlx]
  have he := PrEst.sum_pr_split (fun p ↦ log p) hR.le hR'
  have hsum : 0.19*R ≤ ∑ p ∈ pr R (1.2*R), log p := by
    linarith only [hR, he, (abs_le.mp (hθ₁.trans (herr _ le_rfl))).2,
      (abs_le.mp (hθ₂.trans (herr _ hR'))).1]
  have hub : ∑ p ∈ pr R (1.2*R), log p ≤ ((pr R (1.2*R)).card:ℝ) * (1.1 * log R) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨_, hp₁, hp₂⟩ := mem_pr.mp hp
    apply (log_le_log (hR.trans hp₁) (show (p:ℝ) ≤ 2*R by linarith)).trans
    rw [log_mul (by norm_num) hR.ne']
    linarith only [hl, log_two_lt_d9]
  apply (mul_le_mul_iff_left₀ (show 0 < log R by linarith)).mp
  linarith only [hR, hsum, hub, hB.2]

/-- A test value of size `y^0.95` costs `y^1.9` in the second moment.
The resulting `y^0.2` saving pays for counting all integers instead of
just primes in the variance estimate. -/
private lemma initial_exceptions {R y : ℝ} (hl : 1000 ≤ log R) (hy : 1 < y)
    (hlo : (log R)^50 ≤ y) (e : ℕ → Prop) [DecidablePred e] {f : ℕ → ℝ}
    (hdet : ∀ r ∈ initial R, r.Prime → e r → y^(0.95:ℝ) ≤ f r)
    (hvar : ∑ r ∈ initial R, (f r)^2 ≤ R*y^(1.7:ℝ)) :
    (((pr R (1.2*R)).filter e).card:ℝ) * log R ≤ 0.01 * R := by
  let S := (pr R (1.2*R)).filter e
  have hS : S ⊆ initial R := by
    intro r hr
    obtain ⟨hp, hrlo, hrhi⟩ := mem_pr.mp (mem_filter.mp hr).1
    exact mem_sdiff.mpr ⟨mem_seg.mpr ⟨hp.pos, hrhi⟩,
      fun h ↦ hrlo.not_ge (mem_seg.mp h).2⟩
  have hy0 := zero_lt_one.trans hy
  have hN : (S.card:ℝ) * y^(0.2:ℝ) ≤ R := by
    apply (mul_le_mul_iff_left₀ (rpow_pos_of_pos hy0 (1.7:ℝ))).mp
    rw [mul_assoc, ← rpow_add hy0,
      show (0.2:ℝ)+1.7 = 0.95 * (↑(2:ℕ):ℝ) by norm_num,
      rpow_mul_natCast hy0.le, ← nsmul_eq_mul, ← sum_const]
    calc
      _ ≤ ∑ r ∈ S, (f r)^2 := by
        refine sum_le_sum fun r hr ↦ pow_le_pow_left₀ (by positivity) ?_ _
        exact hdet r (hS hr) (mem_pr.mp (mem_filter.mp hr).1).1 (mem_filter.mp hr).2
      _ ≤ ∑ r ∈ initial R, (f r)^2 :=
        sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ _ := hvar
  have hl1 : 1 ≤ log R := by linarith
  have hl0 := zero_le_one.trans hl1
  have hsav : 100 * log R ≤ y^(0.2:ℝ) := by
    calc
      _ ≤ (log R)^2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by linarith) hl0
      _ ≤ (log R)^10 := pow_le_pow_right₀ hl1 (by decide)
      _ = ((log R)^50)^(0.2:ℝ) := by
        rw [← rpow_natCast_mul hl0, ← rpow_natCast (log R) 10]
        congr 1
        norm_num
      _ ≤ _ := rpow_le_rpow (by positivity) hlo (by norm_num)
  change (S.card:ℝ) * log R ≤ _
  linarith only [hN, mul_le_mul_of_nonneg_left hsav (Nat.cast_nonneg (α := ℝ) S.card)]

/-- Allow every prime outside `P` to be exceptional. -/
private lemma count_outside {P B : Finset ℕ} (hPB : P ⊆ B)
    (e : ℕ → Prop) [DecidablePred e] :
    ((B.filter e).card:ℝ) + P.card ≤ (B.card:ℝ) + (P.filter e).card := by
  have hsub : B.filter e ⊆ (B \ P) ∪ P.filter e := by
    intro r hr
    obtain ⟨hr, he⟩ := mem_filter.mp hr
    by_cases hp : r ∈ P
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp, he⟩))
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hr, hp⟩))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h' := Nat.add_le_add_right h P.card
  rw [add_right_comm, card_sdiff_add_card_eq_card hPB] at h'
  exact_mod_cast h'

end FinalCount

open FinalCount

/-- Combine the small-height bound and the large-height second moment. -/
theorem rat_bound (hs : SmallCase) (hv : Variance) (hd : Detect) : RatBound := by
  intro C
  filter_upwards [hs C, hv C, hd C, initial_primes, blocks, eventually_gt_atTop 0,
    tendsto_log_atTop.eventually_ge_atTop 1000] with R hsmall hvar hdetect hpr hB hR hl
  intro y z a U V h
  by_cases hlarge : y^100 < (V:ℝ) ∨ R*y^1000 < |(U:ℝ)|
  · -- Detection gives a common choice of weights, so the variance bounds
    -- the number of exceptions simultaneously over all initial primes.
    obtain ⟨w, hw, htest⟩ := hdetect y z a U V h
    have hN := initial_exceptions hl h.hy h.hlo (exceptional R y z a U V) htest
      (hvar y z a U V h hlarge w hw)
    have hcard : (((pr R (1.2*R)).filter (exceptional R y z a U V)).card:ℝ) ≤
        0.05 * (block R).card := by
      apply (mul_le_mul_iff_left₀ (show 0 < log R by linarith)).mp
      linarith only [hN, hR, hB.1]
    have hsub : pr R (1.2*R) ⊆ block R := by
      intro r hr
      obtain ⟨hp, hlo, hhi⟩ := mem_pr.mp hr
      exact mem_pr.mpr ⟨hp, hlo, by linarith only [hhi, hR]⟩
    linarith only [hpr, hcard, count_outside hsub (exceptional R y z a U V)]
  · simp only [not_or, not_lt] at hlarge
    exact hsmall y z a U V h hlarge.1 hlarge.2

end E970.RatCol
