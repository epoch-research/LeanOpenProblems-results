import FormalConjecturesUtil

/-!
# Finite Euler products for the economical rational graph

Here `m : ℕ` is the absolute value of the possibly negative cofactor. On an
unaligned prime dividing `m` the hit is impossible; on any other unaligned prime
the forbidden mass is `1/p` at a denominator prime and `1/(p-1)` otherwise.
The graph has `(m,b) = 1`, so the denominator and cofactor cases cannot overlap.
The parity condition ensures that `2` never contributes a forbidden unit class
of mass one. All products below are finite; there is no distributional assumption
on the prime slopes.
-/

namespace Erdos970.MarkedSmall

open Finset Filter
open scoped Topology

/-- The ordinary Euler survival fraction `V(F)`. -/
noncomputable def eulerV (F : Finset ℕ) : ℝ := ∏ p ∈ F, (1 - 1 / (p : ℝ))

/-- Excluded mass at one *unaligned* prime; `m` is the absolute cofactor. -/
noncomputable def unalignedWeight (b m p : ℕ) : ℝ :=
  if p ∣ m then 0 else if p ∣ b then 1 / (p : ℝ) else 1 / ((p : ℝ) - 1)

/-- Finite conditional survival product on the unaligned primes. -/
noncomputable def unalignedSurvival (b m : ℕ) (U : Finset ℕ) : ℝ :=
  ∏ p ∈ U, (1 - unalignedWeight b m p)

@[simp] theorem unalignedWeight_dvd_cofactor {b m p : ℕ} (h : p ∣ m) :
    unalignedWeight b m p = 0 := if_pos h

/-- A denominator prime excludes one lift. Coprimality rules out the cofactor case. -/
theorem unalignedWeight_dvd_base {b m p : ℕ} (hm : m.Coprime b) (hp : p.Prime) (hb : p ∣ b) :
    unalignedWeight b m p = 1 / (p : ℝ) := by
  have hpm : ¬ p ∣ m := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h, hb⟩) hm
  simp [unalignedWeight, hpm, hb]

/-- A prime dividing neither parameter excludes one nonzero residue class. -/
theorem unalignedWeight_not_dvd {b m p : ℕ} (h : ¬ p ∣ b * m) :
    unalignedWeight b m p = 1 / ((p : ℝ) - 1) := by
  have hm : ¬ p ∣ m := fun hd => h (hd.trans (dvd_mul_left m b))
  have hb : ¬ p ∣ b := fun hd => h (hd.trans (dvd_mul_right b m))
  simp [unalignedWeight, hm, hb]

private theorem ordinary_factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr h)

theorem eulerV_pos {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) : 0 < eulerV F :=
  prod_pos fun p hp => ordinary_factor_pos (hF p hp)

theorem eulerV_union {A U : Finset ℕ} (hd : Disjoint A U) :
    eulerV (A ∪ U) = eulerV A * eulerV U := prod_union hd

/-- Removing primes cannot decrease the ordinary survival fraction. -/
theorem eulerV_antitone {S T : Finset ℕ} (hST : S ⊆ T) (hT : ∀ p ∈ T, p.Prime) :
    eulerV T ≤ eulerV S :=
  prod_le_prod_of_subset_of_le_one hST (fun p hp => (ordinary_factor_pos (hT p hp)).le)
    (fun _ _ _ => sub_le_self _ (by positivity))

/- The finite correction product. -/

/-- Exact telescoping product, also valid for the empty interval at `N = 1`. -/
theorem prod_one_sub_inv_sq_Icc {N : ℕ} (hN : 1 ≤ N) :
    (∏ n ∈ Icc 2 N, (1 - 1 / (n : ℝ) ^ 2)) = ((N : ℝ) + 1) / (2 * N) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega : 2 ≤ n + 1), ih, Nat.cast_add_one]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    field_simp
    ring

/-- Any finite subset of the integers at least two costs at most a factor of two. -/
theorem half_le_prod_one_sub_inv_sq {D : Finset ℕ} (hD : ∀ n ∈ D, 2 ≤ n) :
    (1 / 2 : ℝ) ≤ ∏ n ∈ D, (1 - 1 / (n : ℝ) ^ 2) := by
  let N := D.sup id + 1
  have hN : 1 ≤ N := Nat.le_add_left 1 _
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsub : D ⊆ Icc 2 N := by
    intro n hn
    exact mem_Icc.mpr ⟨hD n hn, (le_sup (f := id) hn).trans (Nat.le_succ _)⟩
  calc
    (1 / 2 : ℝ) ≤ ((N : ℝ) + 1) / (2 * N) := by rw [le_div_iff₀ (by positivity)]; linarith
    _ = ∏ n ∈ Icc 2 N, (1 - 1 / (n : ℝ) ^ 2) := (prod_one_sub_inv_sq_Icc hN).symm
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_le_one hsub _ (fun _ _ _ => sub_le_self _ (by positivity))
      intro n hn
      have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := (mem_Icc.mp hn).1; omega)
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ h))

/-- The distinct `p-1` form such a subset as soon as `p > 2`. -/
theorem half_le_prod_pred_correction {S : Finset ℕ} (hS : ∀ p ∈ S, 2 < p) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  let D := S.image (fun p => p - 1)
  have hD : ∀ n ∈ D, 2 ≤ n := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
    have := hS p hp
    omega
  apply (half_le_prod_one_sub_inv_sq hD).trans_eq
  dsimp only [D]
  rw [prod_image]
  · exact prod_congr rfl fun p hp => by rw [Nat.cast_pred (by have := hS p hp; omega)]
  · intro p hp q hq heq
    have := hS p hp
    have := hS q hq
    dsimp at heq
    omega

private theorem unit_survival_eq {p : ℕ} (hp : p.Prime) :
    1 - 1 / ((p : ℝ) - 1) = (1 - 1 / (p : ℝ)) * (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  field_simp [ne_of_gt (sub_pos.mpr h), ne_of_gt (zero_lt_one.trans h)]
  ring

/-- Exact factorization. Primes dividing `m` have survival one; only primes
outside `bm` carry a two-point correction. No parity hypothesis is needed here. -/
theorem unalignedSurvival_eq {U : Finset ℕ} {b m : ℕ} (hU : ∀ p ∈ U, p.Prime) :
    unalignedSurvival b m U = eulerV (U.filter (fun p => ¬ p ∣ m)) *
      ∏ p ∈ U with ¬ p ∣ b * m, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  rw [unalignedSurvival, eulerV, prod_filter, prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  by_cases hm : p ∣ m
  · simp [hm, hm.trans (dvd_mul_left m b)]
  by_cases hb : p ∣ b
  · simp [unalignedWeight, hm, hb, hb.trans (dvd_mul_right b m)]
  have hbm : ¬ p ∣ b * m := fun h => ((hU p hp).dvd_mul.mp h).elim hb hm
  simpa only [unalignedWeight, if_neg hm, if_neg hb, if_pos hbm, if_pos hm] using
    unit_survival_eq (hU p hp)

/-- The inner unaligned product is uniformly at least `V(U)/2`. The parity
condition is only required if `2 ∈ U` and `2 ∤ b`. -/
theorem unalignedSurvival_lower {U : Finset ℕ} {b m : ℕ} (hU : ∀ p ∈ U, p.Prime)
    (hpar : 2 ∈ U → ¬ 2 ∣ b → 2 ∣ m) :
    (1 / 2 : ℝ) * eulerV U ≤ unalignedSurvival b m U := by
  have hcorr := half_le_prod_pred_correction (S := U.filter (fun p => ¬ p ∣ b * m)) (by
    intro p hp
    obtain ⟨hp, hbm⟩ := mem_filter.mp hp
    have h2 := (hU p hp).two_le
    by_contra! hsmall
    obtain rfl : p = 2 := by omega
    have hb : ¬ 2 ∣ b := fun h => hbm (h.trans (dvd_mul_right b m))
    exact hbm ((hpar hp hb).trans (dvd_mul_left m b)))
  rw [unalignedSurvival_eq hU, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul (eulerV_antitone (filter_subset _ _) hU) hcorr (by norm_num)
    (eulerV_pos (fun p hp => hU p (mem_filter.mp hp).1)).le

/- Aligned primes and cancellation of the base modulus. -/

/-- Euler's totient product, as a real survival fraction for a positive `b`. -/
theorem eulerV_primeFactors {b : ℕ} (hb : 0 < b) :
    eulerV b.primeFactors = (b.totient : ℝ) / b := by
  have h := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors b)
  push_cast at h
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hb.ne')).mpr
  simpa only [eulerV, one_div, mul_comm] using h.symm

/-- Adding the aligned inner primes to the denominator primes gives exactly
`(φ(b)/b) V(A)` when the two sets are disjoint. -/
theorem eulerV_primeFactors_union {A : Finset ℕ} {b : ℕ} (hb : 0 < b)
    (hBA : Disjoint b.primeFactors A) :
    eulerV (b.primeFactors ∪ A) = (b.totient : ℝ) / b * eulerV A := by
  rw [eulerV_union hBA, eulerV_primeFactors hb]

/-- The Jacobian's `b` and the unit-class `1/φ(b)` cancel, leaving the inner
Euler product. Denominator primes are *allowed* in `U`. -/
theorem eulerV_recombine {A U : Finset ℕ} {b : ℕ} (hb : 0 < b)
    (hBA : Disjoint b.primeFactors A) (hAU : Disjoint A U) :
    (b : ℝ) * eulerV (b.primeFactors ∪ A) * eulerV U / b.totient = eulerV (A ∪ U) := by
  rw [eulerV_primeFactors_union hb hBA, eulerV_union hAU]
  field_simp [Nat.cast_ne_zero.mpr hb.ne', Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hb).ne']

/-- Recombination with the actual unaligned survival product loses at most `2`. -/
theorem unalignedSurvival_recombine_lower {A U : Finset ℕ} {b m : ℕ} (hb : 0 < b)
    (hBA : Disjoint b.primeFactors A) (hAU : Disjoint A U)
    (hA : ∀ p ∈ A, p.Prime) (hU : ∀ p ∈ U, p.Prime) (hpar : 2 ∈ U → ¬ 2 ∣ b → 2 ∣ m) :
    (1 / 2 : ℝ) * eulerV (A ∪ U) ≤
      (b : ℝ) * eulerV (b.primeFactors ∪ A) * unalignedSurvival b m U / b.totient := by
  have hF : 0 ≤ eulerV (b.primeFactors ∪ A) := (eulerV_pos (by
    intro p hp
    exact (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors (hA p))).le
  rw [← eulerV_recombine hb hBA hAU]
  calc
    _ = (b : ℝ) * eulerV (b.primeFactors ∪ A) * ((1 / 2) * eulerV U) / b.totient := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (unalignedSurvival_lower hU hpar) (by positivity)) (by positivity)

/- Discarding unusable large marks. -/

/-- Marks left in the unaligned branch after excluding the prime divisors of `bm`. -/
def retainedMarks (b m : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter (fun s => ¬ s ∣ b * m)

@[simp] theorem mem_retainedMarks {b m s : ℕ} {S : Finset ℕ} :
    s ∈ retainedMarks b m S ↔ s ∈ S ∧ ¬ s ∣ b * m := mem_filter

/-- For any positive exponent `θ`, the reciprocal loss from prime divisors of
`0 < n ≤ Q^B` above `Q^θ` is at most `(B/θ) Q^(-θ)`. The product of these
*distinct* primes divides `n`; counting individual divisors without this fact
would not give a constant uniform in `Q`. -/
theorem large_prime_divisor_mass_le {S : Finset ℕ} {n : ℕ} {Q B θ : ℝ}
    (hQ : 1 < Q) (hθ : 0 < θ) (hn : 0 < n) (hnQ : (n : ℝ) ≤ Q ^ B)
    (hS : ∀ s ∈ S, s.Prime) (hbig : ∀ s ∈ S, Q ^ θ < s) :
    (∑ s ∈ S with s ∣ n, 1 / (s : ℝ)) ≤ B / θ * Q ^ (-θ) := by
  let D := S.filter (· ∣ n)
  have hQpos := zero_lt_one.trans hQ
  have hsub : D ⊆ n.primeFactors := by
    intro s hs
    obtain ⟨hs, hd⟩ := mem_filter.mp hs
    exact (hS s hs).mem_primeFactors hd hn.ne'
  have hdvd : (∏ s ∈ D, s) ∣ n :=
    (prod_dvd_prod_of_subset D n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)
  have hcard : (D.card : ℝ) ≤ B / θ := by
    have hpow : Q ^ (θ * D.card) ≤ Q ^ B := calc
      _ = (Q ^ θ) ^ D.card := Real.rpow_mul_natCast hQpos.le _ _
      _ = ∏ _s ∈ D, Q ^ θ := (prod_const _).symm
      _ ≤ ∏ s ∈ D, (s : ℝ) := prod_le_prod (fun _ _ => Real.rpow_nonneg hQpos.le _)
        (fun s hs => (hbig s (mem_filter.mp hs).1).le)
      _ ≤ (n : ℝ) := by
        rw [← Nat.cast_prod (R := ℝ) (fun s : ℕ => s) D]
        exact_mod_cast Nat.le_of_dvd hn hdvd
      _ ≤ Q ^ B := hnQ
    exact (le_div_iff₀ hθ).mpr (by simpa only [mul_comm θ] using (Real.rpow_le_rpow_left_iff hQ).mp hpow)
  calc
    (∑ s ∈ D, 1 / (s : ℝ)) ≤ D.card • (Q ^ (-θ)) := by
      apply sum_le_card_nsmul
      intro s hs
      rw [Real.rpow_neg hQpos.le, ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hQpos θ) (hbig s (mem_filter.mp hs).1).le
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hQpos.le _)

/-- Specialization to the unaligned-mark window: the explicit constant is `8B/3`. -/
theorem unalignedMark_loss_le {S : Finset ℕ} {b m : ℕ} {Q B : ℝ}
    (hQ : 1 < Q) (hbm : 0 < b * m) (hbound : (↑(b * m) : ℝ) ≤ Q ^ B)
    (hS : ∀ s ∈ S, s.Prime) (hbig : ∀ s ∈ S, Q ^ (3 / 8 : ℝ) < s) :
    (∑ s ∈ S with s ∣ b * m, 1 / (s : ℝ)) ≤ (8 * B / 3) * Q ^ (-(3 / 8) : ℝ) := by
  rw [← show B / (3 / 8) = 8 * B / 3 by ring]
  exact large_prime_divisor_mass_le hQ (by norm_num) hbm hbound hS hbig

/-- A deterministic lower bound for the remaining reciprocal mass. -/
theorem retainedMarks_mass_lower {S : Finset ℕ} {b m : ℕ} {Q B : ℝ}
    (hQ : 1 < Q) (hbm : 0 < b * m) (hbound : (↑(b * m) : ℝ) ≤ Q ^ B)
    (hS : ∀ s ∈ S, s.Prime) (hbig : ∀ s ∈ S, Q ^ (3 / 8 : ℝ) < s) :
    (∑ s ∈ S, 1 / (s : ℝ)) - (8 * B / 3) * Q ^ (-(3 / 8) : ℝ) ≤
      ∑ s ∈ retainedMarks b m S, 1 / (s : ℝ) := by
  unfold retainedMarks
  linarith only [sum_filter_add_sum_filter_not S (· ∣ b * m) (fun s => 1 / (s : ℝ)),
    unalignedMark_loss_le hQ hbm hbound hS hbig]

/-- The threshold depends only on `B, τ`, not on the modulus, the (absolute)
cofactor, or the set of unaligned marks. -/
theorem eventually_retainedMarks_mass (B : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ Q : ℝ in atTop, ∀ (b m : ℕ) (S : Finset ℕ), 0 < b * m → (↑(b * m) : ℝ) ≤ Q ^ B →
      (∀ s ∈ S, s.Prime) → (∀ s ∈ S, Q ^ (3 / 8 : ℝ) < s) →
      τ / 3 ≤ (∑ s ∈ S, 1 / (s : ℝ)) → τ / 4 ≤ ∑ s ∈ retainedMarks b m S, 1 / (s : ℝ) := by
  have hlim : Tendsto (fun Q : ℝ => (8 * B / 3) * Q ^ (-(3 / 8) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 8 : ℝ))).const_mul (8 * B / 3)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlim.eventually_lt_const (show 0 < τ / 12 by positivity)]
    with Q hQ hsmall
  intro b m S hbm hbound hS hbig hmass
  linarith only [retainedMarks_mass_lower hQ hbm hbound hS hbig, hmass, hsmall]

/- The drop between the two unaligned Euler mains. -/

/-- On active marks the weight is `1/(s-1) ≥ 1/s`. Their joint miss
product is therefore at most the exponential of minus their reciprocal mass. -/
theorem unalignedMark_survival_upper {T : Finset ℕ} {b m : ℕ}
    (hT : ∀ s ∈ T, s.Prime) (hactive : ∀ s ∈ T, ¬ s ∣ b * m) :
    unalignedSurvival b m T ≤ Real.exp (-(∑ s ∈ T, 1 / (s : ℝ))) := by
  rw [← sum_neg_distrib, Real.exp_sum, unalignedSurvival]
  have hden (s : ℕ) (hs : s ∈ T) : 1 ≤ (s : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ s := by exact_mod_cast (hT s hs).two_le
    linarith
  apply Finset.prod_le_prod
  · intro s hs
    rw [unalignedWeight_not_dvd (hactive s hs)]
    exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le (hden s hs))).mpr (hden s hs))
  · intro s hs
    rw [unalignedWeight_not_dvd (hactive s hs)]
    exact (sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans_le (hden s hs))
      (sub_le_self _ zero_le_one)) 1).trans (Real.one_sub_le_exp_neg _)

/-- A quantitative gap in the inner miss product after adjoining disjoint active
marks of reciprocal mass `≥ δ`. For `δ > 0` the coefficient of `V(U)` is positive. -/
theorem unalignedSurvival_gap_lower {U T : Finset ℕ} {b m : ℕ} {δ : ℝ}
    (hU : ∀ p ∈ U, p.Prime) (hpar : 2 ∈ U → ¬ 2 ∣ b → 2 ∣ m)
    (hT : ∀ s ∈ T, s.Prime) (hactive : ∀ s ∈ T, ¬ s ∣ b * m) (hUT : Disjoint U T)
    (hδ : 0 ≤ δ) (hmass : δ ≤ ∑ s ∈ T, 1 / (s : ℝ)) :
    (1 - Real.exp (-δ)) * ((1 / 2) * eulerV U) ≤
      unalignedSurvival b m U - unalignedSurvival b m (U ∪ T) := by
  have hsurv := unalignedSurvival_lower hU hpar
  have hnonneg : 0 ≤ unalignedSurvival b m U :=
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (eulerV_pos hU).le).trans hsurv
  have hprod : unalignedSurvival b m (U ∪ T) = unalignedSurvival b m U * unalignedSurvival b m T :=
    prod_union hUT
  calc
    _ ≤ (1 - Real.exp (-δ)) * unalignedSurvival b m U := mul_le_mul_of_nonneg_left hsurv
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ)))
    _ = unalignedSurvival b m U - unalignedSurvival b m U * Real.exp (-δ) := by ring
    _ ≤ _ := by
      rw [hprod]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left ((unalignedMark_survival_upper hT hactive).trans
        (Real.exp_le_exp.mpr (neg_le_neg hmass))) hnonneg) _

/-- One-call unaligned-mark bound at large `Q`. Only the original `τ/3` mass
is an input; no lower bound for the retained marks is assumed. -/
theorem eventually_unalignedSurvival_gap (B : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ Q : ℝ in atTop, ∀ (b m : ℕ) (U S : Finset ℕ), 0 < b * m → (↑(b * m) : ℝ) ≤ Q ^ B →
      (∀ p ∈ U, p.Prime) → (2 ∈ U → ¬ 2 ∣ b → 2 ∣ m) → Disjoint U S →
      (∀ s ∈ S, s.Prime) → (∀ s ∈ S, Q ^ (3 / 8 : ℝ) < s) → τ / 3 ≤ (∑ s ∈ S, 1 / (s : ℝ)) →
      (1 - Real.exp (-(τ / 4))) * ((1 / 2) * eulerV U) ≤
        unalignedSurvival b m U - unalignedSurvival b m (U ∪ retainedMarks b m S) := by
  filter_upwards [eventually_retainedMarks_mass B hτ] with Q hrem
  intro b m U S hbm hbound hU hpar hUS hS hbig hmass
  exact unalignedSurvival_gap_lower hU hpar (fun s hs => hS s (mem_retainedMarks.mp hs).1)
    (fun _ hs => (mem_retainedMarks.mp hs).2) (hUS.mono_right (filter_subset _ _)) (by positivity)
    (hrem b m S hbm hbound hS hbig hmass)

end Erdos970.MarkedSmall
