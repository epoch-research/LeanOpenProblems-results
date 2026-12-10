import Submission.SmoothGap

/-!
# Logarithmic control of common divisors

Pairwise large gcds force a large gcd of a supported-sum set. Conversely,
primitivity of an ambient supported-sum set bounds the common divisor of a
large subset in a logarithmically narrow interval.
-/

namespace SumSupport

open scoped BigOperators

namespace Gcd

/-- Expand the logarithm over any finite set supporting the prime factors. -/
lemma log_eq_sum_factorization (S : Finset ℕ) {n : ℕ} (hs : Supported S n) :
    Real.log (n : ℝ) = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  change (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ)) = _
  apply Finset.sum_subset hs.primeFactors_subset
  intro p _ hp
  have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [hz]

/-- A single prime-power contribution cannot exceed the whole logarithm. -/
lemma factorization_log_le (p : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (n.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ n.factorization p := by
    exact_mod_cast Nat.ordProj_pos n p
  have hle : (p : ℝ) ^ n.factorization p ≤ (n : ℝ) := by
    exact_mod_cast Nat.ordProj_le p hn
  simpa only [Real.log_pow] using Real.log_le_log hpos hle

/-- Loss at one prime is at most the logarithm of the full quotient. -/
lemma factorization_log_sub_le {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hdiv : d ∣ n) (p : ℕ) :
    ((n.factorization p : ℝ) - (d.factorization p : ℝ)) * Real.log (p : ℝ) ≤
      Real.log (n : ℝ) - Real.log (d : ℝ) := by
  have hq : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdiv) hd).ne'
  have hfac : d.factorization p ≤ n.factorization p :=
    (Nat.factorization_le_iff_dvd hd.ne' hn.ne').mpr hdiv p
  have h := factorization_log_le p hq
  rw [Nat.factorization_div hdiv, Finsupp.tsub_apply, Nat.cast_sub hfac,
    Nat.cast_div_charZero hdiv, Real.log_div (by positivity) (by positivity)] at h
  exact h

/-- For each prime, the valuation of a nonempty finite gcd is attained by a member. -/
lemma exists_factorization_eq_gcd (B : Finset ℕ) (hpos : Positive B)
    (hB : B.Nonempty) {p : ℕ} (hp : p.Prime) :
    ∃ b ∈ B, b.factorization p = (B.gcd id).factorization p := by
  obtain ⟨b, hb, hmin⟩ := B.exists_min_image (fun b => b.factorization p) hB
  have hG : B.gcd id ≠ 0 :=
    Finset.gcd_ne_zero_iff.mpr ⟨b, hb, (hpos b hb).ne'⟩
  refine ⟨b, hb, le_antisymm ?_ ?_⟩
  · apply (hp.pow_dvd_iff_le_factorization hG).mp
    apply Finset.dvd_gcd
    intro a ha
    exact (hp.pow_dvd_iff_le_factorization (hpos a ha).ne').mpr (hmin a ha)
  · exact (Nat.factorization_le_iff_dvd hG (hpos b hb).ne').mpr
      (Finset.gcd_dvd hb) p

end Gcd

/-- Large pairwise gcds with a pivot force a large gcd of the whole subset.
The extra `K` accounts for prime factors of the pivot outside `S`. -/
theorem log_gcd_lower (B S : Finset ℕ) (a : ℕ) (K : ℝ)
    (hpos : Positive B) (hS : PrimeSet S) (hsup : SumSupported B S)
    (ha : a ∈ B) (hcard : 2 ≤ B.card) (hK : 0 ≤ K)
    (hpair : ∀ b ∈ B, Real.log (a : ℝ) - K ≤ Real.log (Nat.gcd a b : ℝ)) :
    Real.log (a : ℝ) - ((S.card : ℝ) + 1) * K ≤
      Real.log ((B.gcd id : ℕ) : ℝ) := by
  classical
  obtain ⟨b₀, hb₀, hb₀a⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) a
  let P := Nat.gcd a b₀
  let G := B.gcd id
  have ha0 := hpos a ha
  have hP : 0 < P := Nat.gcd_pos_of_pos_left b₀ ha0
  have hG : 0 < G := Nat.pos_of_ne_zero
    (Finset.gcd_ne_zero_iff.mpr ⟨a, ha, ha0.ne'⟩)
  have hGP : G ∣ P := Nat.dvd_gcd (Finset.gcd_dvd ha) (Finset.gcd_dvd hb₀)
  have hPsup : Supported S P :=
    (hsup a ha b₀ hb₀ hb₀a.symm).of_dvd
      (Nat.dvd_add (Nat.gcd_dvd_left a b₀) (Nat.gcd_dvd_right a b₀))
  have hGsup : Supported S G := hPsup.of_dvd hGP
  have hPlower : Real.log (a : ℝ) - K ≤ Real.log (P : ℝ) := hpair b₀ hb₀
  have hloss : ∀ p ∈ S,
      ((P.factorization p : ℝ) - (G.factorization p : ℝ)) * Real.log (p : ℝ) ≤ K := by
    intro p hpS
    by_cases heq : P.factorization p = G.factorization p
    · simpa only [heq, sub_self, zero_mul] using hK
    obtain ⟨b, hb, hbmin⟩ := Gcd.exists_factorization_eq_gcd B hpos ⟨a, ha⟩ (hS p hpS)
    have hba : b.factorization p ≤ a.factorization p := by
      rw [hbmin]
      exact (Nat.factorization_le_iff_dvd hG.ne' ha0.ne').mpr (Finset.gcd_dvd ha) p
    have hgfac : (Nat.gcd a b).factorization p = G.factorization p := by
      rw [Nat.factorization_gcd ha0.ne' (hpos b hb).ne', Finsupp.inf_apply]
      change min (a.factorization p) (b.factorization p) = G.factorization p
      rw [min_eq_right hba]
      exact hbmin
    have hPa : (P.factorization p : ℝ) ≤ (a.factorization p : ℝ) := by
      exact_mod_cast (Nat.factorization_le_iff_dvd hP.ne' ha0.ne').mpr
        (Nat.gcd_dvd_left a b₀) p
    have hsingle := Gcd.factorization_log_sub_le ha0
      (Nat.gcd_pos_of_pos_left b ha0) (Nat.gcd_dvd_left a b) p
    rw [hgfac] at hsingle
    have hlogp := Real.log_natCast_nonneg p
    have hcmp := mul_le_mul_of_nonneg_right
      (sub_le_sub_right hPa (G.factorization p : ℝ)) hlogp
    linarith [hpair b hb]
  have hsum : Real.log (P : ℝ) - Real.log (G : ℝ) ≤ (S.card : ℝ) * K := by
    rw [Gcd.log_eq_sum_factorization S hPsup, Gcd.log_eq_sum_factorization S hGsup,
      ← Finset.sum_sub_distrib]
    calc
      (∑ p ∈ S, ((P.factorization p : ℝ) * Real.log (p : ℝ) -
          (G.factorization p : ℝ) * Real.log (p : ℝ))) ≤ ∑ _p ∈ S, K := by
        apply Finset.sum_le_sum
        intro p hp
        simpa only [sub_mul] using hloss p hp
      _ = (S.card : ℝ) * K := by simp
  change Real.log (a : ℝ) - ((S.card : ℝ) + 1) * K ≤ Real.log (G : ℝ)
  nlinarith [hK]

/-- In a primitive supported-sum set, a large subset cannot have too large
of a common divisor compared to the width of its logarithmic interval.
`G` need only be a positive common divisor, not the greatest one. -/
theorem primitive_common_divisor_log_bound (A B S : Finset ℕ) (G X : ℕ) (t : ℝ)
    (hpos : Positive A) (hS : PrimeSet S) (hsup : SumSupported A S)
    (hprim : Primitive A) (hBA : B ⊆ A) (hcard : S.card < B.card)
    (hSsize : 1 ≤ S.card) (hG : 0 < G) (hdvd : ∀ a ∈ B, G ∣ a)
    (hX : ∀ a ∈ B, a ≤ X) (hmin : ∀ a ∈ B, t ≤ Real.log (a : ℝ)) :
    Real.log (X : ℝ) ≤
      ((S.card : ℝ) ^ 2 - (S.card : ℝ) + 1) *
          (Real.log (X : ℝ) - Real.log (G : ℝ)) +
        (S.card : ℝ) * (Real.log (X : ℝ) - t) := by
  classical
  have hB : B.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  obtain ⟨a₀, ha₀⟩ := hB
  have hposB : Positive B := hpos.mono hBA
  have hGX : G ≤ X :=
    (Nat.le_of_dvd (hposB a₀ ha₀) (hdvd a₀ ha₀)).trans (hX a₀ ha₀)
  have hXpos : 0 < X := hG.trans_le hGX
  have hlogGX : Real.log (G : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast hG) (by exact_mod_cast hGX)
  have htX : t ≤ Real.log (X : ℝ) := (hmin a₀ ha₀).trans
    (Real.log_le_log (by exact_mod_cast hposB a₀ ha₀) (by exact_mod_cast hX a₀ ha₀))
  let R := ((S.card : ℝ) - 1) * (Real.log (X : ℝ) - Real.log (G : ℝ)) +
    (Real.log (X : ℝ) - t)
  have hR : 0 ≤ R := by
    have hs : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSsize
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hlogGX))
      (sub_nonneg.mpr htX)
  have hGsup : Supported S G := by
    obtain ⟨a₁, ha₁, hne⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) a₀
    exact (hsup a₀ (hBA ha₀) a₁ (hBA ha₁) hne.symm).of_dvd
      (Nat.dvd_add (hdvd a₀ ha₀) (hdvd a₁ ha₁))
  have hprime : ∀ p ∈ S, (G.factorization p : ℝ) * Real.log (p : ℝ) ≤ R := by
    intro p hpS
    have hp := hS p hpS
    by_cases hpG : p ∣ G
    · have hw : ∃ b ∈ A, ¬p ∣ b := by
        by_contra! h
        have hdiv : p ∣ A.gcd id := Finset.dvd_gcd h
        have hprim' : A.gcd id = 1 := hprim
        rw [hprim'] at hdiv
        exact hp.not_dvd_one hdiv
      obtain ⟨b, hb, hpb⟩ := hw
      have hbnot : b ∉ B := fun hbB => hpb (hpG.trans (hdvd b hbB))
      have hsumb : ∀ a ∈ B, Supported S (b + a) := by
        intro a ha
        apply hsup b hb a (hBA ha)
        intro heq
        exact hbnot (heq ▸ ha)
      obtain ⟨a, ha, hgap⟩ := exists_sum_le_gcd_mul_pow B S G X b hS hposB
        hcard hG hdvd hX (hpos b hb) hsumb
      let q := Nat.gcd b G
      have hq : 0 < q := Nat.gcd_pos_of_pos_right b hG
      have hqfac : q.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd
          (fun hpq => hpb (hpq.trans (Nat.gcd_dvd_left b G)))
      have hloss := Gcd.factorization_log_sub_le hG hq (Nat.gcd_dvd_right b G) p
      rw [hqfac, Nat.cast_zero, sub_zero] at hloss
      have hagap : (a : ℝ) ≤ (q : ℝ) * ((X : ℝ) / (G : ℝ)) ^ S.card := by
        calc
          (a : ℝ) ≤ ((q * (X / G) ^ S.card : ℕ) : ℝ) := by
            exact_mod_cast (Nat.le_add_left a b).trans hgap
          _ = (q : ℝ) * ((X / G : ℕ) : ℝ) ^ S.card := by push_cast; rfl
          _ ≤ (q : ℝ) * ((X : ℝ) / (G : ℝ)) ^ S.card :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg _) Nat.cast_div_le S.card) (Nat.cast_nonneg _)
      have hloga := Real.log_le_log (by exact_mod_cast hposB a ha) hagap
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_div (by positivity) (by positivity)] at hloga
      dsimp [R]
      nlinarith only [hloss, hloga, hmin a ha]
    · simpa only [Nat.factorization_eq_zero_of_not_dvd hpG, Nat.cast_zero, zero_mul] using hR
  have hsum : Real.log (G : ℝ) ≤ (S.card : ℝ) * R := by
    rw [Gcd.log_eq_sum_factorization S hGsup]
    calc
      (∑ p ∈ S, (G.factorization p : ℝ) * Real.log (p : ℝ)) ≤ ∑ _p ∈ S, R :=
        Finset.sum_le_sum hprime
      _ = (S.card : ℝ) * R := by simp
  dsimp [R] at hsum
  nlinarith only [hsum]

end SumSupport
