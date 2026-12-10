import Submission.Proof.JointEndpoint

/-! # The two-sided price of losing private sites

Counts of private sites refer to the supplied word on the completed cube
seed. If a site has exactly two hits it fails both privacy tests but
contributes just one excess hit. Mixing raw and private deficits retains
the full price of omissions without overcharging those double hits.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Joint
open Finset Real Filter
noncomputable section

def shared (x n : ℕ) (a : ℤ) := (seed x a).filter fun j => hits x n j ≠ 1

/-- Portion of a row's raw count that is not uniquely owned, whether or
not the label was actually purchased. Used only at purchased labels below. -/
def unalone (x n : ℕ) (a : ℤ) (p : ℕ) : ℕ := ((shared x n a).filter fun j => p ∣ j.natAbs).card

/-- The truly privately owned seed sites at an original label. -/
def oneRow (x n : ℕ) (a : ℤ) (p : ℕ) : ℝ := if p ∈ n.primeFactors then
    (((seed x a).filter (fun j => p ∣ j.natAbs ∧ hits x n j = 1)).card : ℝ) else 0

theorem unalone_card (x n : ℕ) (a : ℤ) :
    (∑ p ∈ used x n, unalone x n a p) + (∑ p ∈ farSet x n, unalone x n a p) ≤ 2 * extra x n a := by
  have hf (S : Finset ℕ) : (∑ p ∈ S, unalone x n a p) =
      ∑ j ∈ shared x n a, (S.filter (· ∣ j.natAbs)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (p:ℕ) (j:ℤ) => p ∣ j.natAbs)
  rw [hf, hf, ← sum_add_distrib]
  change (∑ j ∈ shared x n a, hits x n j) ≤ _
  unfold shared extra; rw [sum_filter, mul_sum]
  apply sum_le_sum
  intro j _
  split_ifs <;> omega

private theorem oneRow_split {x n p : ℕ} (a : ℤ) (hp : p ∈ n.primeFactors) :
    oneRow x n a p + unalone x n a p = row x a p := by
  rw [oneRow, if_pos hp, unalone, shared, row]; exact_mod_cast (show
      ((seed x a).filter (fun j => p ∣ j.natAbs ∧ hits x n j = 1)).card +
        (((seed x a).filter (fun j => hits x n j ≠ 1)).filter (fun j => p ∣ j.natAbs)).card =
        ((seed x a).filter (fun j => p ∣ j.natAbs)).card from by
    convert! card_filter_add_card_filter_not (s := (seed x a).filter fun j => p ∣ j.natAbs)
      (fun j => hits x n j = 1) using 2 <;> congr 1 <;> ext j <;> simp only [mem_filter] <;> tauto)

/-- Actual middle-label bill mixing the two counts on each label. The
correction is zero at an absent prime; it is half the nonprivate row at
an installed prime. -/
def midMixed (x n : ℕ) (a : ℤ) (p : ℕ) : ℝ :=
  (midLoss x n a p + (cap ((x:ℝ)^2) p - oneRow x n a p))/2

def farMixed (x n : ℕ) (a : ℤ) (p : ℕ) : ℝ :=
  (farLoss x a p + (farCap x p - oneRow x n a p))/2

theorem mixed_le_bill (x n : ℕ) (a : ℤ) (d : ℕ) :
    deeper (x^2) a d + (∑ p ∈ middle x, midMixed x n a p) + (∑ p ∈ farSet x n, farMixed x n a p) ≤
      bill x n a d := by
  have hmid (p) : midMixed x n a p = midLoss x n a p +
      (if p ∈ n.primeFactors then (unalone x n a p : ℝ) else 0)/2 := by
    unfold midMixed midLoss
    split_ifs with hp
    · linarith only [oneRow_split a hp (x:=x)]
    · rw [oneRow, if_neg hp]; ring
  have hfar (p) (hp : p ∈ farSet x n) : farMixed x n a p = farLoss x a p + (unalone x n a p : ℝ)/2 := by
    unfold farMixed farLoss
    linarith only [oneRow_split a (mem_filter.mp hp).1 (x:=x)]
  have hc : (∑ p ∈ used x n, (unalone x n a p:ℝ)) + (∑ p ∈ farSet x n, (unalone x n a p:ℝ)) ≤
      2 * (extra x n a:ℝ) := by exact_mod_cast unalone_card x n a
  rw [sum_congr rfl (fun p _ => hmid p), sum_congr rfl hfar, sum_add_distrib, sum_add_distrib,
    ← sum_div, ← sum_div, ← sum_filter, ← used, bill]
  linarith only [hc]

/-- At a fixed cover, all true private tests on the original labels share
the matched budget, including tests on primes above the square cutoff. -/
theorem covered_private_budget : ∃ C : ℝ, ∀ᶠ x : ℕ in atTop, ∀ {D k n : ℕ}, 0 < D → D*k ≤ x →
    (D:ℝ) ≤ log x → 0 < n → n.primeFactors.card ≤ k → ∀ a : ℤ, Sharp.Covered n a (x^2) →
    ∀ d : ℕ, (deeper (x^2) a d + (∑ p ∈ middle x, midMixed x n a p) +
      (∑ p ∈ farSet x n, farMixed x n a p)) / (8 * secondaryUnit ((x:ℝ)^2)) ≤
      log (log x) - log D + C := by
  obtain ⟨C,h⟩ := covered_bill
  refine ⟨C, ?_⟩
  filter_upwards [h] with x hb D k n hD hs hl hn hk a hcov d
  exact (div_le_div_of_nonneg_right (mixed_le_bill ..) (by unfold secondaryUnit; positivity)).trans
    (hb hD hs hl hn hk a hcov d)

private theorem mid_le_mixed {x p : ℕ} (n : ℕ) (hx : 1 < x) (a : ℤ) (hp : p ∈ middle x) :
    (cap ((x:ℝ)^2) p - oneRow x n a p)/2 ≤ midMixed x n a p := by
  unfold midMixed
  linarith only [midLoss_nonneg (n:=n) hx hp a]

private theorem mm_nn {x p : ℕ} (n : ℕ) (hx : 1 < x) (a : ℤ) (hp : p ∈ middle x) :
    0 ≤ midMixed x n a p := by
  have hl := midLoss_nonneg (n:=n) hx hp a
  unfold midMixed
  by_cases hi : p ∈ n.primeFactors
  · have he := oneRow_split a hi (x:=x)
    rw [midLoss, if_pos hi] at hl
    linarith only [hl, he, Nat.cast_nonneg (α:=ℝ) (unalone x n a p),
      midLoss_nonneg (n:=n) hx hp a]
  · simp only [midLoss, oneRow, if_neg hi, sub_zero] at hl ⊢
    linarith only [hl]

private theorem fm_nn {x n p : ℕ} (hx : 1 < x) (a : ℤ) (hp : p ∈ farSet x n) :
    0 ≤ farMixed x n a p := by
  have hl := farLoss_nonneg hx hp a
  have he := oneRow_split a (mem_filter.mp hp).1 (x:=x)
  unfold farMixed farLoss at *
  linarith only [hl, he, Nat.cast_nonneg (α:=ℝ) (unalone x n a p)]

/-- Price an entire selected set of poor private labels at once, with a
relative threshold that can itself depend on the hypothetical cover. -/
theorem covered_thin_private : ∃ C : ℝ, ∀ᶠ x : ℕ in atTop, ∀ {D k n : ℕ}, 0 < D → D*k ≤ x →
    (D:ℝ) ≤ log x → 0 < n → n.primeFactors.card ≤ k → ∀ a : ℤ, Sharp.Covered n a (x^2) →
    ∀ {ε : ℝ}, 0 ≤ ε → ∀ S ⊆ middle x,
      (∀ p ∈ S, oneRow x n a p ≤ (1-ε) * cap ((x:ℝ)^2) p) →
      (3/8:ℝ) * ε * log x * (∑ p ∈ S, (p:ℝ)⁻¹) ≤ log (log x) - log D + C := by
  obtain ⟨C,h⟩ := covered_private_budget
  refine ⟨C, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1:ℕ),
    (tendsto_pow_atTop (α:=ℕ) (by decide : 2 ≠ 0)).eventually deeper_nonneg]
    with x hb hx hdep D k n hD hl hlog hn hk a hc ε hε S hS hpoor
  have hx' : 1 < (x:ℝ) := Nat.one_lt_cast.mpr hx
  have hx₀ := zero_lt_one.trans hx'
  have h₀ := log_pos hx'
  have hv : 0 < 8*secondaryUnit ((x:ℝ)^2) := by unfold secondaryUnit; rw [log_pow]; positivity
  have hsub : ∑ p ∈ S, midMixed x n a p ≤ ∑ p ∈ middle x, midMixed x n a p :=
    sum_le_sum_of_subset_of_nonneg hS (fun p hp _ => mm_nn n hx a hp)
  have hf := sum_nonneg (fun p (hp : p ∈ farSet x n) => fm_nn hx a hp)
  have hsum : (ε * 3 * primaryUnit ((x:ℝ)^2) / 2) * (∑ p ∈ S, (p:ℝ)⁻¹) ≤
      ∑ p ∈ S, midMixed x n a p := by
    rw [mul_sum]; apply sum_le_sum; intro p hp
    have hr := Pressure.cap_three (one_lt_pow₀ hx' (by decide : 2 ≠ 0)) (hS hp)
    have hsec : 0 ≤ secondaryUnit ((x:ℝ)^2/p) := div_nonneg (by positivity) (sq_nonneg _)
    have hle : 3 * primaryUnit ((x:ℝ)^2) * (p:ℝ)⁻¹ ≤ cap ((x:ℝ)^2) p := by
      unfold cap; linarith only [hr,hsec]
    apply le_trans _ (mid_le_mixed n hx a (hS hp))
    linarith only [mul_le_mul_of_nonneg_left hle hε, hpoor p hp]
  apply le_trans _ (hb hD hl hlog hn hk a hc 0)
  apply (le_div_iff₀ hv).mpr
  have he : (3/8:ℝ) * ε * log x * (∑ p ∈ S, (p:ℝ)⁻¹) * (8*secondaryUnit ((x:ℝ)^2)) =
      (ε * 3 * primaryUnit ((x:ℝ)^2) / 2) * (∑ p ∈ S, (p:ℝ)⁻¹) := by
    rw [secondaryUnit, primaryUnit, log_pow]; push_cast
    field_simp [h₀.ne']
  rw [he]
  linarith only [hsum, hsub, hf, hdep a 0]

end
end Erdos970.Research.Brun.Edge.Buffer.Joint
