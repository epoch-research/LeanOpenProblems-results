import Submission.Metric

/-!
# Using the valuation-energy bound to control heights

After extracting a bound on every distance from bounds on row sums, use
primitivity to compare the height of the maximal element to the diameter.
-/

namespace Erdos126

private lemma lognat_le {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : Real.log a ≤ Real.log b :=
  Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

/-- The numerator of a reduced ratio has log at most the distance. -/
private lemma log_div_gcd_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a / a.gcd b : ℕ) ≤ distLog a b := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left ..
  have hdiv : 0 < a/g := Nat.div_pos (Nat.le_of_dvd ha hga) hg
  have hprod : Real.log a = Real.log (a/g : ℕ) + Real.log g := by
    rw [← Nat.div_mul_cancel hga, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    rw [Nat.div_mul_cancel hga]
  have hgb := lognat_le hg (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b))
  change Real.log (a/g : ℕ) ≤ Real.log a + Real.log b - 2 * Real.log g
  linarith

/-- In a primitive smooth-sum set, most of each element that is common to any other
element is composed only of primes in `S`. Its log is at most `|S|` times the diameter. -/
theorem norm_height_le (A S : Finset ℕ) (M : ℕ) (hM : M ∈ A)
    (hcard : 1 < A.card) (hpos : ∀ a ∈ A, 0 < a)
    (hnorm : ∀ p ∈ S, ∃ x ∈ A, ¬p ∣ x) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hsmooth : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S)
    (D : ℝ) (hD : ∀ x ∈ A, distLog M x ≤ D) :
    Real.log M ≤ (S.card + 1 : ℝ) * D := by
  have hMpos := hpos M hM
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨a, ha, hMa⟩ : ∃ a ∈ A, M ≠ a := by
    by_cases h : M = x
    · exact ⟨y, hy, h ▸ hne⟩
    · exact ⟨x, hx, h⟩
  let g := M.gcd a
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hMpos
  have hga : g ∣ a := Nat.gcd_dvd_right ..
  have hgM : g ∣ M := Nat.gcd_dvd_left ..
  have hSg : g.primeFactors ⊆ S :=
    (Nat.primeFactors_mono (Nat.dvd_add hgM hga) (by omega)).trans (hsmooth M hM a ha hMa)
  have hgfac := (Nat.factorization_le_iff_dvd hg.ne' hMpos.ne').2 hgM
  have hweight (p : ℕ) (hp : p ∈ S) : (g.factorization p : ℝ) * Real.log p ≤ D := by
    obtain ⟨b, hb, hbp⟩ := hnorm p hp
    let q := M.gcd b
    let v := M/q
    have hq : 0 < q := Nat.gcd_pos_of_pos_left _ hMpos
    have hqM : q ∣ M := Nat.gcd_dvd_left ..
    have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hMpos hqM) hq
    have hfac : v.factorization p = M.factorization p := by
      rw [show v = M/q from rfl, Nat.factorization_div hqM, Finsupp.tsub_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ q from
          fun hh => hbp (hh.trans (Nat.gcd_dvd_right ..))), Nat.sub_zero]
    have hple : p ^ M.factorization p ≤ v := by
      rw [← hfac]
      exact Nat.le_of_dvd hv (Nat.ordProj_dvd v p)
    have hp0 := (hprime p hp).pos
    have hw := lognat_le (Nat.pow_pos hp0) hple
    rw [Nat.cast_pow, Real.log_pow] at hw
    calc
      (g.factorization p : ℝ) * Real.log p ≤ (M.factorization p : ℝ) * Real.log p := by
        gcongr
        exact hgfac p
      _ ≤ Real.log v := hw
      _ ≤ distLog M b := log_div_gcd_le hMpos (hpos b hb)
      _ ≤ D := hD b hb
  have hlogg : Real.log g ≤ (S.card : ℝ)*D := by
    rw [log_nat_sum_over hSg]
    simpa using Finset.sum_le_sum hweight
  have hDg : Real.log (M/g : ℕ) ≤ D := (log_div_gcd_le hMpos (hpos a ha)).trans (hD a ha)
  have hdiv : 0 < M/g := Nat.div_pos (Nat.le_of_dvd hMpos hgM) hg
  have hc : Real.log M = Real.log (M/g : ℕ) + Real.log g := by
    conv_lhs => rw [← Nat.div_mul_cancel hgM]
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  linarith

/-- Bounds on all row sums of the excess valuations bound the diameter. -/
theorem pair_dist_bound (A S : Finset ℕ) (hpos : ∀ x ∈ A, 0 < x)
    (hsmooth : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S) (C : ℝ)
    (hrow : ∀ a ∈ A, ∀ p ∈ S,
      ∑ b ∈ A, (((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ) * Real.log p ≤ C)
    (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) :
    (A.card : ℝ) * distLog x y ≤ 8 * S.card * C := by
  let w (a b p : ℕ) : ℝ := (((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ) * Real.log p
  have h (a : ℕ) (ha : a ∈ A) : ∑ b ∈ A, distLog a b ≤ 4 * S.card * C := by
    calc
      ∑ b ∈ A, distLog a b ≤ ∑ b ∈ A, 4 * ∑ p ∈ S, w a b p := by
        apply Finset.sum_le_sum; intro b hb
        by_cases h : a = b
        · subst b; simp [w, two_mul]
        · exact distLog_le_four_sum (hpos a ha) (hpos b hb) h (hsmooth a ha b hb h)
      _ = 4 * ∑ p ∈ S, ∑ b ∈ A, w a b p := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 4 * (∑ _p ∈ S, C) := by gcongr with p hp; exact hrow a ha p hp
      _ = _ := by simp; ring
  have htri := Finset.sum_le_sum (fun z (hz : z ∈ A) =>
    distLog_triangle (a := x) (b := z) (c := y) (hpos x hx) (hpos z hz) (hpos y hy))
  rw [Finset.sum_add_distrib] at htri
  simp only [Finset.sum_const, nsmul_eq_mul] at htri
  conv at htri => rhs; rhs; arg 2; intro z; rw [distLog_comm]
  linarith only [htri, h x hx, h y hy]

/-- A polynomial cardinality bound, assuming the row-sum energy estimate. -/
theorem norm_card_le (A S : Finset ℕ) (M : ℕ) (hM : M ∈ A) (hM2 : 2 ≤ M)
    (hcard : 1 < A.card) (hpos : ∀ a ∈ A, 0 < a)
    (hnorm : ∀ p ∈ S, ∃ x ∈ A, ¬p ∣ x) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hsmooth : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S)
    (hrow : ∀ a ∈ A, ∀ p ∈ S,
      ∑ b ∈ A, (((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ) * Real.log p
        ≤ (S.card + 1 : ℝ) * Real.sqrt A.card * Real.log (2*M : ℕ)) :
    (A.card : ℝ) ≤ 256 * (S.card + 1 : ℝ)^6 := by
  let N : ℝ := A.card
  let k : ℝ := S.card
  let Q := Real.sqrt N
  let L := Real.log (2*M : ℕ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < A.card)
  have hk : 0 ≤ k := by positivity
  have hL : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hLbd : L ≤ 2 * Real.log M := by
    simp only [L, Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num) (by positivity)]
    have hh := lognat_le (by decide : 0 < 2) hM2
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh]
  have hQ : 0 < Q := Real.sqrt_pos.2 hN
  have hQeq : Q^2 = N := Real.sq_sqrt hN.le
  let D := 8 * k * ((k+1)*Q*L)/N
  have hD (x : ℕ) (hx : x ∈ A) : distLog M x ≤ D := by
    apply (le_div_iff₀ hN).2
    rw [mul_comm]
    exact pair_dist_bound A S hpos hsmooth _ hrow M hM x hx
  have hdiam := norm_height_le A S M hM hcard hpos hnorm hprime hsmooth D hD
  change Real.log M ≤ (k+1)*(8*k*((k+1)*Q*L)/N) at hdiam
  rw [← mul_div_assoc, le_div_iff₀ hN] at hdiam
  have hcap : (k+1)*(8*k*((k+1)*Q*L)) ≤ (16*(k+1)^3) * Q * Real.log M := by
    calc
      _ ≤ (k+1)*(8*(k+1)*((k+1)*Q*(2*Real.log M))) := by gcongr; linarith
      _ = _ := by ring
  have hsmall : Q ≤ 16 * (k+1)^3 := by
    apply le_of_mul_le_mul_right (a := Q * Real.log M) _ (by positivity)
    calc
      Q * (Q * Real.log M) = Real.log M * N := by rw [← hQeq]; ring
      _ ≤ _ := hdiam.trans hcap |>.trans_eq (by ring)
  change N ≤ 256 * (k+1)^6
  calc
    N = Q^2 := hQeq.symm
    _ ≤ (16*(k+1)^3)^2 := by gcongr
    _ = _ := by ring

end Erdos126
