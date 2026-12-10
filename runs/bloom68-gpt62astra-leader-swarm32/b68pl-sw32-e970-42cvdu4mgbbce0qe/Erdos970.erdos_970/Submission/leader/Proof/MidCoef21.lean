import Submission.Proof.KernelCoeff1
import Submission.Proof.Raw21

/-! # The actual Selberg coefficients on the natural-modulus box

`KernelCoeff1.weight` is the signed, **unnormalized** coefficient used in
`KernelCoeff1.masked`. Its sign is constant in the sum over supersets of
`d.primeFactors`, and `prodIdx` bijects those supersets with the multiples
of `d` in the original modulus bank. Thus its magnitude is exactly `star`.
The density callback below uses this identity without dividing by `G`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


noncomputable section
open Finset Filter SelMass1 KernelCoeff1
open scoped Classical
namespace Erdos970.Box21

private lemma support_subset {P s : Finset ℕ} {R : ℕ} (hs : s ∈ support P R) : s ⊆ P :=
  mem_powerset.mp (mem_filter.mp hs).1

private lemma support_factors {P s : Finset ℕ} {R : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hs : s ∈ support P R) : (prodIdx s).primeFactors = s :=
  Nat.primeFactors_prod fun p hp ↦ hP p (support_subset hs hp)

private lemma prod_squarefree {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : Squarefree (prodIdx s) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq ↦ ?_) fun p hp ↦ (hs p hp).squarefree
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs _ hp) (hs _ hq)).mpr hpq)

/-- Each actual modulus is squarefree, positive, at most `R`, and only uses primes in `P`. -/
theorem mid_moduli_spec {P : Finset ℕ} {R d : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hd : d ∈ moduli P R) : Squarefree d ∧ 0 < d ∧ d ≤ R ∧ d.primeFactors ⊆ P := by
  obtain ⟨hd0, hdR, hs, _⟩ := moduli_spec P R hP hd
  refine ⟨?_, hd0, hdR, support_subset hs⟩
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
  exact prod_squarefree fun p hp ↦ hP p (support_subset ht hp)

/-- The exact `hD` requested by `raw_receipt`, on every modulus, not only on a chosen row. -/
theorem mid_moduli_rough {P : Finset ℕ} {W R d : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hW : ∀ p ∈ P, W < p) (hd : d ∈ moduli P R) : 0 < d ∧ d ≤ R ∧ avoids W.primesLE d := by
  obtain ⟨_, hd0, hdR, hs⟩ := mid_moduli_spec hP hd
  refine ⟨hd0, hdR, fun p hp hpd ↦ ?_⟩
  exact (hW p (hs ((Nat.mem_primeFactors_of_ne_zero hd0.ne').mpr ⟨Nat.prime_of_mem_primesLE hp, hpd⟩))).not_ge
    (Nat.le_of_mem_primesLE hp)

private lemma support_vol {P s : Finset ℕ} {R : ℕ} (hP : ∀ p ∈ P, p.Prime) (hs : s ∈ support P R) :
    SelMass1.vol P s = ((prodIdx s).totient : ℝ)⁻¹ := by
  have hf := support_factors hP hs
  have hsf := prod_squarefree fun p hp ↦ hP p (support_subset hs hp)
  have hsub : (prodIdx s).primeFactors ⊆ P := by rw [hf]; exact support_subset hs
  simpa only [hf] using SelMass1.vol_factors P hsf hsub

/-- Reindex the *actual* signed Selberg coefficient onto its distinct original natural multiples. -/
theorem weight_eq_signed_star {P : Finset ℕ} {R d : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hd : d ∈ moduli P R) :
    weight P R d.primeFactors = (-1 : ℝ)^d.primeFactors.card * star (moduli P R) d := by
  obtain ⟨_, _, _, hprod⟩ := moduli_spec P R hP hd
  have hsum : (∑ s ∈ support P R with d.primeFactors ⊆ s, SelMass1.vol P s) =
      ∑ v ∈ (moduli P R).filter (fun v ↦ d ∣ v), (v.totient : ℝ)⁻¹ := by
    refine sum_nbij' prodIdx Nat.primeFactors ?_ ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hs, hdsub⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨mem_image_of_mem _ hs, ?_⟩
      rw [← hprod]
      exact Finset.prod_dvd_prod_of_subset _ _ id hdsub
    · intro v hv
      obtain ⟨hm, hdv⟩ := mem_filter.mp hv
      obtain ⟨hv0, _, hvs, _⟩ := moduli_spec P R hP hm
      exact mem_filter.mpr ⟨hvs, Nat.primeFactors_mono hdv hv0.ne'⟩
    · exact fun s hs ↦ support_factors hP (mem_filter.mp hs).1
    · exact fun v hv ↦ (moduli_spec P R hP (mem_filter.mp hv).1).2.2.2
    · exact fun s hs ↦ support_vol hP (mem_filter.mp hs).1
  rw [weight, hprod, hsum, star, mul_assoc]

/-- The all-moduli envelope for f320's weight; no cutoff inequality, apart from membership,
is needed. Both occurrences in the quadratic error are these same unnormalized coefficients. -/
theorem abs_weight_eq_star {P : Finset ℕ} {R d : ℕ} (hP : ∀ p ∈ P, p.Prime) (hd : d ∈ moduli P R) :
    |weight P R d.primeFactors| = star (moduli P R) d := by
  rw [weight_eq_signed_star hP hd, abs_mul, abs_neg_one_pow, one_mul]
  exact abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ by positivity))

/-- If one *instead* uses a unit-at-one normalization by `G`, its magnitude is also
bounded by `star`. The kernel error and the box receipt do not use this normalization. -/
theorem abs_weight_div_G_le_star {P : Finset ℕ} {R d : ℕ} (hP : ∀ p ∈ P, p.Prime) (hd : d ∈ moduli P R) :
    |weight P R d.primeFactors / G P R| ≤ star (moduli P R) d := by
  obtain ⟨hd0, hdR, _⟩ := moduli_spec P R hP hd
  have hR : 1 ≤ R := hd0.trans_le hdR
  have he : ∅ ∈ support P R := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa [prodIdx] using hR⟩
  have hG : 1 ≤ G P R := by
    have hn (s) (hs : s ∈ support P R) : 0 ≤ SelMass1.vol P s := by rw [support_vol hP hs]; positivity
    simpa [SelMass1.vol, b₀, G] using single_le_sum hn he
  rw [abs_div, abs_of_nonneg (zero_le_one.trans hG), ← abs_weight_eq_star hP hd]
  exact div_le_self (abs_nonneg _) hG

/-- `raw_receipt` specialized to the f208/f320 signed coefficients. The raw discrepancy is on
the *same* true pair set `B` as the resulting dense box; no bound on individual errors,
and no coefficient/rough-modulus hypothesis, is passed in by the caller. -/
theorem mid_raw_receipt {K : ℝ} (hK : 0 ≤ K) (hcap : DyadicCap K) (hvol : LowerVolume)
    (T s : ℕ) (hs : 0 < s) (η : ℝ) (hη : 0 < η) :
    ∃ α > (0 : ℝ), α ≤ 1 ∧ ∀ᶠ w : ℕ in atTop, ∀ (W Y R : ℕ) (A : ℤ) (P : Finset ℕ) (B : Finset Pair),
      w ≤ W → R^2 ≤ Y → 0 < R → 4*Real.log R ≤ W →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, W < p) → B ⊆ moduli P R ×ˢ moduli P R →
      (∀ x ∈ B, (w : ℝ)^(1/(s : ℝ)) ≤ (Y : ℝ)/(x.1.lcm x.2 : ℝ) ∧ (Y : ℝ)/(x.1.lcm x.2 : ℝ) ≤ (w : ℝ)^T) →
      η*(Y*vol w) ≤ ∑ x ∈ B, weight P R x.1.primeFactors * weight P R x.2.primeFactors * delta A Y W (x.1.lcm x.2) →
      ∃ t, Dense B R (depth w T) (avoids W.primesLE) α t := by
  obtain ⟨α, ha, ha1, hev⟩ := raw_receipt hK hcap hvol T s hs η hη
  refine ⟨α, ha, ha1, ?_⟩
  filter_upwards [hev] with w hw W Y R A P B hwW hY hR hsize hP hrough hB hn hraw
  exact hw W Y R A (moduli P R) B (fun d ↦ weight P R d.primeFactors) (fun d ↦ weight P R d.primeFactors)
    hwW hY hR hsize (fun _ hd ↦ mid_moduli_rough hP hrough hd) hB hn
    (fun _ hd ↦ ⟨(abs_weight_eq_star hP hd).le, (abs_weight_eq_star hP hd).le⟩) hraw

end Erdos970.Box21
