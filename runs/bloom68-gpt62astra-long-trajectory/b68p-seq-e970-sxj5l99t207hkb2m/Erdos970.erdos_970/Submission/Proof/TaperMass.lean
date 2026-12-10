import Submission.Proof.TaperDefs

/-! # An additive upper bound for the sieve mass

Attach to each squarefree denominator a harmonic cofactor coprime to the
sieving primes. With no sieving primes this gives the ordinary harmonic sum.
Adjoining `p` acts on the mixed sum by `I + a * (T - T²)`, where `T` divides
the cutoff by `p` and `a = 1/(p*(p-1))`. The difference of the two shifts
of the logarithm costs at most `log p`, not `log Q`. Thus the accumulated
error is bounded by a convergent product, independently of both cutoffs and
prime sets.
-/

namespace Erdos970.Research.Brun.Sharp.Taper
open Finset
noncomputable section

private def coprimes (d Q : ℕ) : Finset ℕ := (Icc 1 Q).filter d.Coprime

private def siftH (d Q : ℕ) : ℝ := ∑ n ∈ coprimes d Q, (n : ℝ)⁻¹

private theorem siftH_nonneg (d Q : ℕ) : 0 ≤ siftH d Q :=
  sum_nonneg fun _ _ => by positivity

private theorem one_le_siftH (d : ℕ) {Q : ℕ} (hQ : 0 < Q) : 1 ≤ siftH d Q := by
  have h : 1 ∈ coprimes d Q := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hQ⟩, Nat.coprime_one_right d⟩
  simpa only [siftH, Nat.cast_one, inv_one] using
    (single_le_sum (f := fun n : ℕ => (n : ℝ)⁻¹) (fun n _ => by positivity) h)

/-- Removing multiples of a new prime subtracts a dilated copy of the old sum. -/
private theorem siftH_mul {p d : ℕ} (hp : p.Prime) (hc : d.Coprime p) (Q : ℕ) :
    siftH (p*d) Q = siftH d Q - (p : ℝ)⁻¹ * siftH d (Q/p) := by
  have hit : (coprimes d Q).filter (p ∣ ·) = (coprimes d (Q/p)).image (p * ·) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hm, k, rfl⟩ := mem_filter.mp hn
      obtain ⟨hI, hcop⟩ := mem_filter.mp hm
      obtain ⟨hpos, hle⟩ := mem_Icc.mp hI
      refine mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩,
        (Nat.coprime_mul_iff_right.mp hcop).2⟩, rfl⟩
      · by_contra! hz
        have : k = 0 := by omega
        simp [this] at hpos
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa only [mul_comm] using hle)
    · intro hn
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
      obtain ⟨hI, hcop⟩ := mem_filter.mp hk
      obtain ⟨hpos, hle⟩ := mem_Icc.mp hI
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hpos,
        by simpa only [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hle⟩,
        Nat.coprime_mul_iff_right.mpr ⟨hc, hcop⟩⟩, dvd_mul_right ..⟩
  have skip : (coprimes d Q).filter (fun n => ¬p ∣ n) = coprimes (p*d) Q := by
    ext n
    simp only [coprimes, mem_filter, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd]
    tauto
  have hh : (∑ n ∈ coprimes d Q with p ∣ n, (n : ℝ)⁻¹) = (p : ℝ)⁻¹ * siftH d (Q/p) := by
    rw [hit, sum_image (fun _ _ _ _ h => Nat.mul_left_cancel hp.pos h), siftH, mul_sum]
    exact sum_congr rfl fun n _ => by simp [mul_comm]
  have h := sum_filter_add_sum_filter_not (coprimes d Q) (p ∣ ·) (fun n => (n : ℝ)⁻¹)
  rw [hh, skip] at h
  change _ + siftH (p*d) Q = siftH d Q at h
  linarith only [h]

/-- Allow a squarefree factor from `s` and a harmonic cofactor coprime to `d`. -/
private def blend (s : Finset ℕ) (d Q : ℕ) : ℝ :=
  ∑ A ∈ s.powerset, wt A * siftH d (Q / denom A)

private theorem blend_insert {p : ℕ} {s : Finset ℕ} (hps : p ∉ s) (d Q : ℕ) :
    blend (insert p s) d Q = blend s d Q + ((p : ℝ)-1)⁻¹ * blend s d (Q/p) := by
  unfold blend
  rw [sum_powerset_insert hps, mul_sum]
  congr 1
  refine sum_congr rfl fun A hA => ?_
  have hpA : p ∉ A := fun hp => hps (mem_powerset.mp hA hp)
  simp only [wt, denom, prod_insert hpA, Nat.div_div_eq_div_mul, mul_assoc]

private theorem blend_mul {p d : ℕ} (hp : p.Prime) (hc : d.Coprime p) (s : Finset ℕ) (Q : ℕ) :
    blend s (p*d) Q = blend s d Q - (p : ℝ)⁻¹ * blend s d (Q/p) := by
  simp only [blend, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [siftH_mul hp hc, Nat.div_right_comm Q (denom A) p]
  ring

private def mixed (s : Finset ℕ) (Q : ℕ) := blend s (denom s) Q

private def coeff (p : ℕ) : ℝ := 1 / ((p : ℝ) * ((p : ℝ) - 1))

private theorem mixed_insert {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (hps : p ∉ s)
    (hs : ∀ q ∈ s, q.Prime) (Q : ℕ) :
    mixed (insert p s) Q = mixed s Q + coeff p * (mixed s (Q/p) - mixed s (Q/p/p)) := by
  have hc : (denom s).Coprime p := Nat.Coprime.prod_left fun q hq =>
    (Nat.coprime_primes (hs q hq) hp).mpr (fun he => hps (he ▸ hq))
  have hd : denom (insert p s) = p * denom s := prod_insert hps
  simp only [mixed, hd, blend_insert hps, blend_mul hp hc, coeff]
  have hpr : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  field_simp [(sub_pos.mpr hpr).ne', (zero_lt_one.trans hpr).ne']
  ring

/-- The term with cofactor `1` is precisely the requested truncated mass. -/
private theorem mass_le_mixed {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (Q : ℕ) :
    mass s Q ≤ mixed s Q := by
  calc
    mass s Q ≤ ∑ A ∈ family s Q, wt A * siftH (denom s) (Q / denom A) := by
      refine sum_le_sum fun A hA => ?_
      obtain ⟨hsub, hle⟩ := mem_family.mp hA
      have hA : ∀ p ∈ A, p.Prime := fun p hp => hs p (hsub hp)
      apply le_mul_of_one_le_right (wt_pos hA).le
      apply one_le_siftH
      exact Nat.div_pos hle (prod_pos fun p hp => (hA p hp).pos)
    _ ≤ mixed s Q := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun A hA _ =>
      mul_nonneg (wt_pos (fun p hp => hs p (mem_powerset.mp hA hp))).le (siftH_nonneg ..)

private def mainLog (Q : ℕ) := Real.log (Q+1 : ℕ)

private theorem mixed_empty (Q : ℕ) : |mixed ∅ Q - mainLog Q| ≤ 1 := by
  have he : mixed ∅ Q = (harmonic Q : ℝ) := by
    simp [mixed, blend, wt, denom, siftH, coprimes, harmonic_eq_sum_Icc]
  have hlo : mainLog Q ≤ (harmonic Q : ℝ) := log_add_one_le_harmonic Q
  rw [he, abs_of_nonneg (sub_nonneg.mpr hlo)]
  by_cases hQ : Q = 0
  · simp [hQ, mainLog]
  have hlog : Real.log Q ≤ mainLog Q := Real.log_le_log (by positivity) (by exact_mod_cast Q.le_succ)
  linarith only [harmonic_le_one_add_log Q, hlog]

/-- A change of scale by `p` costs only `log p`, uniformly down to cutoff zero. -/
private theorem mainLog_shift (n : ℕ) {p : ℕ} (hp : 0 < p) :
    |mainLog n - mainLog (n/p)| ≤ Real.log p := by
  have hm : mainLog (n/p) ≤ mainLog n := Real.log_le_log (by positivity)
    (by exact_mod_cast Nat.succ_le_succ (Nat.div_le_self n p))
  rw [abs_of_nonneg (sub_nonneg.mpr hm), sub_le_iff_le_add]
  calc
    _ ≤ Real.log ((p : ℝ) * ((n/p + 1 : ℕ) : ℝ)) := Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.lt_mul_div_succ n hp)
    _ = _ := Real.log_mul (by positivity) (by positivity)

/-- A summable majorant for the local error, including its log moment. -/
private def delta (p : ℕ) : ℝ := 8 * (p : ℝ) ^ (-(3/2) : ℝ)

private theorem delta_nonneg (p : ℕ) : 0 ≤ delta p := by unfold delta; positivity

private theorem coeff_le_delta {p : ℕ} (hp : p.Prime) :
    coeff p * (2 + Real.log p) ≤ delta p := by
  have hx : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx0 : (0 : ℝ) < p := by positivity
  have hc : coeff p ≤ 2 / (p : ℝ)^2 := by
    apply (div_le_div_iff₀ (mul_pos hx0 (by linarith : 0 < (p : ℝ) - 1)) (by positivity)).mpr
    nlinarith only [mul_nonneg hx0.le (sub_nonneg.mpr hx)]
  have hlo := Real.log_le_rpow_div hx0.le (by norm_num : 0 < (1/2 : ℝ))
  have hone := Real.one_le_rpow (show (1 : ℝ) ≤ p by linarith) (by norm_num : 0 ≤ (1/2 : ℝ))
  calc
    _ ≤ (2 / (p : ℝ)^2) * (4 * (p : ℝ)^(1/2 : ℝ)) :=
      mul_le_mul hc (by linarith only [hlo, hone]) (by linarith [Real.log_natCast_nonneg p])
        (by positivity)
    _ = delta p := by
      rw [delta, show (-(3/2) : ℝ) = 1/2 - 2 by norm_num, Real.rpow_sub hx0, Real.rpow_two]
      ring

private def budget (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 + delta p)

private theorem one_le_budget (s : Finset ℕ) : 1 ≤ budget s :=
  one_le_prod fun p _ => le_add_of_nonneg_right (delta_nonneg p)

private theorem mixed_error {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (Q : ℕ) :
    |mixed s Q - mainLog Q| ≤ budget s := by
  induction s using Finset.induction_on generalizing Q with
  | empty => simpa [budget] using mixed_empty Q
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self ..)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hpr : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hc : 0 ≤ coeff p := div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg p) (by linarith))
    let u := Q/p
    let v := u/p
    have hdiff : |mixed s u - mixed s v| ≤ (2 + Real.log p) * budget s := by
      have h₁ := abs_sub_le (mixed s u) (mainLog u) (mixed s v)
      have h₂ := abs_sub_le (mainLog u) (mainLog v) (mixed s v)
      rw [abs_sub_comm (mainLog v)] at h₂
      have h₃ : |mainLog u - mainLog v| ≤ Real.log p := mainLog_shift u hp.pos
      nlinarith only [h₁, h₂, h₃, ih hs' u, ih hs' v,
        mul_nonneg (Real.log_natCast_nonneg p) (sub_nonneg.mpr (one_le_budget s))]
    calc
      |mixed (insert p s) Q - mainLog Q| = |(mixed s Q - mainLog Q) + coeff p * (mixed s u - mixed s v)| := by
        rw [mixed_insert hp hps hs', add_sub_right_comm]
      _ ≤ |mixed s Q - mainLog Q| + |coeff p * (mixed s u - mixed s v)| := abs_add_le ..
      _ ≤ budget s + coeff p * ((2 + Real.log p) * budget s) := by
        rw [abs_mul, abs_of_nonneg hc]
        exact add_le_add (ih hs' Q) (mul_le_mul_of_nonneg_left hdiff hc)
      _ ≤ budget (insert p s) := by
        have hb : budget (insert p s) = (1 + delta p) * budget s := prod_insert hps
        rw [← mul_assoc, hb, add_mul, one_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (coeff_le_delta hp)
          (zero_le_one.trans (one_le_budget s))) _

/-- The sieve mass has logarithmic upper bound with leading coefficient one
and an absolute additive constant, for every finite set of primes. -/
theorem mass_upper : ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (Q : ℕ),
    (∀ p ∈ s, p.Prime) → 0 < Q → mass s Q ≤ Real.log Q + C := by
  refine ⟨Real.log 2 + Real.exp (∑' p, delta p), by positivity, ?_⟩
  intro s Q hs hQ
  have hsum : Summable delta :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2) : ℝ) < -1)).mul_left 8
  have hbudget : budget s ≤ Real.exp (∑' p, delta p) :=
    (Real.prod_one_add_le_exp_sum s delta_nonneg).trans
      (Real.exp_le_exp.mpr (hsum.sum_le_tsum s (fun p _ => delta_nonneg p)))
  have hlog : mainLog Q ≤ Real.log Q + Real.log 2 := calc
    _ ≤ Real.log ((Q : ℝ) * 2) := Real.log_le_log (by positivity)
      (by exact_mod_cast (show Q+1 ≤ Q*2 by omega))
    _ = _ := Real.log_mul (by positivity) (by norm_num)
  linarith only [mass_le_mixed hs Q, (abs_le.mp (mixed_error hs Q)).2, hbudget, hlog]

end
end Erdos970.Research.Brun.Sharp.Taper
