import Submission.Proof.KernelCoeff1

/-! Exact near-level coefficients for the masked, unnormalised Selberg kernel. The cutoff
uses the real prelength `X / lcm d e`, not the (rounded) number of slots in the row. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.TinyCoeff19
open Finset SelMass1 KernelCoeff1
open scoped Classical

/-- The one-sided panel geometry does not require coprimality of the two moduli. -/
theorem level_div_le_prelength {d e R : ℕ} {X : ℝ} (hd : 0 < d) (he : 0 < e)
    (heR : e ≤ R) (hR : (R : ℝ)^2 ≤ X) : (R : ℝ)/d ≤ X/(Nat.lcm d e : ℝ) := by
  have hl : 0 < (Nat.lcm d e : ℝ) := by exact_mod_cast Nat.lcm_pos hd he
  have hu : (Nat.lcm d e : ℝ) ≤ (d : ℝ)*R := by
    exact_mod_cast (Nat.lcm_le_mul hd he).trans (Nat.mul_le_mul_left d heR)
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hd) hl).mpr
  calc
    _ ≤ (R : ℝ)*(d*R) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (R : ℝ)^2*d := by ring
    _ ≤ X*d := mul_le_mul_of_nonneg_right hR (by positivity)

/-- A real panel cap implies the actual natural quotient cap used in `residual_weight`. -/
theorem cut_of_panel {d e R W : ℕ} {X : ℝ} (hd : 0 < d) (he : 0 < e) (heR : e ≤ R)
    (hR : (R : ℝ)^2 ≤ X) (hn : X/(Nat.lcm d e : ℝ) ≤ W) : R/d ≤ W := by
  exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := R) (n := d)).trans
    ((level_div_le_prelength hd he heR hR).trans hn)

/-- In the original weight sum, not only its majorant, the only superset index is `t`
(the residual cofactor is `1`). -/
theorem supersets_singleton (P t : Finset ℕ) (R W : ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hrough : ∀ p ∈ P, W < p) (ht : t ∈ support P R) (hcut : R/prodIdx t ≤ W) :
    ((support P R).filter fun s => t ⊆ s) = {t} := by
  have htP := mem_powerset.mp (mem_filter.mp ht).1
  have ht0 := prodIdx_pos t fun p hp => hP p (htP hp)
  ext s
  rw [mem_singleton, mem_filter]
  constructor
  · rintro ⟨hs, hts⟩
    have hsP := mem_powerset.mp (mem_filter.mp hs).1
    refine Subset.antisymm ?_ hts
    by_contra hsnt
    obtain ⟨p, hp⟩ := sdiff_nonempty.mpr hsnt
    have hpP := hsP (sdiff_subset hp)
    have hco : prodIdx (s \ t) ≤ R/prodIdx t := by
      apply (Nat.le_div_iff_mul_le ht0).mpr
      rw [show prodIdx (s \ t) * prodIdx t = prodIdx s from prod_sdiff hts]
      exact (mem_filter.mp hs).2
    have hco0 := prodIdx_pos (s \ t) fun q hq => hP q (hsP (sdiff_subset hq))
    exact (hrough p hpP).not_ge ((Nat.le_of_dvd hco0 (dvd_prod_of_mem id hp)).trans (hco.trans hcut))
  · rintro rfl
    exact ⟨ht, Subset.rfl⟩

/-- Euler's exact ratio, also valid for nonsquarefree `d`. -/
theorem factor_totient (P : Finset ℕ) {d : ℕ} (hd : 0 < d) (hP : d.primeFactors ⊆ P) :
    (prodIdx d.primeFactors : ℝ)*vol P d.primeFactors = (d : ℝ)/d.totient := by
  rw [vol_prod _ _ hP, prod_inv_distrib, ← div_eq_mul_inv]
  have hpos : 0 < ∏ p ∈ d.primeFactors, ((p : ℝ)-1) :=
    prod_pos fun p hp => sub_pos.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
  apply (div_eq_div_iff hpos.ne' (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd).ne')).mpr
  have hprod : (∏ p ∈ d.primeFactors, ((p : ℝ)-1)) = ↑(∏ p ∈ d.primeFactors, (p-1)) := by
    rw [Nat.cast_prod]
    apply prod_congr rfl; intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  rw [hprod, prodIdx, mul_comm _ (d.totient : ℝ)]
  exact_mod_cast Nat.totient_mul_prod_primeFactors d

/-- The sign and the size of the actual Dirichlet coefficient (f208 normalisation). -/
theorem weight_eq_of_cut (P : Finset ℕ) (R W : ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hrough : ∀ p ∈ P, W < p) {d : ℕ} (hd : d ∈ moduli P R) (hcut : R/d ≤ W) :
    weight P R d.primeFactors = (-1 : ℝ)^d.primeFactors.card * ((d : ℝ)/d.totient) := by
  obtain ⟨hd0, _, ht, hidx⟩ := moduli_spec P R hP hd
  rw [weight, supersets_singleton P _ R W hP hrough ht (by rwa [hidx]), sum_singleton,
    mul_assoc, factor_totient P hd0 (mem_powerset.mp (mem_filter.mp ht).1)]

/-- One elementary bound for the number of distinct prime factors; no prime counting. -/
theorem cardFactors_mul_log_two_le {d R : ℕ} (hd : 0 < d) (hdR : d ≤ R) :
    (d.primeFactors.card : ℝ)*Real.log 2 ≤ Real.log R := by
  have h2 : 2^d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p := by
    simpa only [prod_const, id_eq] using
      (prod_le_prod' (s := d.primeFactors) (f := fun _ => 2) (g := id)
        fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2R := h2.trans ((Nat.le_of_dvd hd d.prod_primeFactors_dvd).trans hdR)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2^d.primeFactors.card)
    (by exact_mod_cast h2R : (2 : ℝ)^d.primeFactors.card ≤ R)
  rwa [Real.log_pow] at hlog

/-- `exp 2` is an absolute constant; in fact `log R ≤ W` is enough. This result
only assumes `d` itself rough, without assuming squarefreeness or a kernel bank. -/
theorem totient_ratio_le (R W : ℕ) {d : ℕ} (hd : 0 < d) (hdR : d ≤ R) (hW : 0 < W)
    (hrough : ∀ p ∈ d.primeFactors, W < p) (hlog : Real.log R ≤ W) :
    (d : ℝ)/d.totient ≤ Real.exp 2 := by
  rw [← factor_totient d.primeFactors hd Subset.rfl]
  refine (factor_bound _ _ W Subset.rfl hW hrough).trans (Real.exp_le_exp.mpr ?_)
  apply (div_le_iff₀ (Nat.cast_pos.mpr hW : (0 : ℝ) < W)).mpr
  have hh := (cardFactors_mul_log_two_le hd hdR).trans hlog
  have h2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [hh, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) d.primeFactors.card)]

/-- The requested log-power hypothesis implies the weaker condition of `totient_ratio_le`,
including small `R` (the panel itself will ensure `W` positive). -/
theorem log_le_of_logpow {R W : ℕ} (hW : 0 < W)
    (hpow : (Real.log R)^(11/10 : ℝ) ≤ W) : Real.log R ≤ W := by
  by_cases h : 1 ≤ Real.log R
  · exact (Real.self_le_rpow_of_one_le h (by norm_num : (1 : ℝ) ≤ 11/10)).trans hpow
  · exact (le_of_not_ge h).trans (by exact_mod_cast hW : (1 : ℝ) ≤ W)

/-- Both hypotheses are literal moduli of f208; the cap on the real prelength may
be supplied via `le_trans hn hw` with `hn : X/lcm ≤ w^c` and `hw : w^c ≤ W`.
The same result for the second coefficient is obtained by swapping `d,e`. -/
theorem panel_weight (P : Finset ℕ) (R W : ℕ) {X : ℝ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hrough : ∀ p ∈ P, W < p) {d e : ℕ} (hd : d ∈ moduli P R) (he : e ∈ moduli P R)
    (hR : (R : ℝ)^2 ≤ X) (hn : X/(Nat.lcm d e : ℝ) ≤ W)
    (hpow : (Real.log R)^(11/10 : ℝ) ≤ W) :
    G P (R/d) = 1 ∧ weight P R d.primeFactors = (-1 : ℝ)^d.primeFactors.card * ((d : ℝ)/d.totient) ∧
      |weight P R d.primeFactors| = (d : ℝ)/d.totient ∧ (d : ℝ)/d.totient ≤ Real.exp 2 := by
  obtain ⟨hd0, hdR, hm, _⟩ := moduli_spec P R hP hd
  obtain ⟨he0, heR, _⟩ := moduli_spec P R hP he
  have hcut := cut_of_panel hd0 he0 heR hR hn
  have hr := Nat.div_pos hdR hd0
  have hW := hr.trans_le hcut
  have hwt := weight_eq_of_cut P R W hP hrough hd hcut
  refine ⟨G_small P _ hr hP (fun p hp => hcut.trans_lt (hrough p hp)), hwt, ?_,
    totient_ratio_le R W hd0 hdR hW (fun p hp => hrough p ((mem_powerset.mp (mem_filter.mp hm).1) hp))
      (log_le_of_logpow hW hpow)⟩
  rw [hwt, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]

end Erdos970.TinyCoeff19
