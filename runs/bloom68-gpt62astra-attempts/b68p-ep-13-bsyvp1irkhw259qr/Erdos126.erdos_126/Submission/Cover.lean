import Submission.Base

/-! # Detecting a large excess valuation at one of two anchors -/

namespace Erdos126

private theorem ht_scale (a b : ℕ) {c : ℕ} (hc : 0 < c) : ht (a * c) (b * c) = ht a b := by
  rw [ht, Nat.mul_max_mul_right, Nat.gcd_mul_right, Nat.mul_div_mul_right _ _ hc, ht]

private theorem ht_pos {a b : ℕ} (ha : 0 < a) : 0 < ht a b :=
  Nat.div_pos ((Nat.gcd_le_left b ha).trans (le_max_left ..)) (Nat.gcd_pos_of_pos_left b ha)

/-- Multiply the two reduced fractions for `a/x` and `x/b`, then reduce again. -/
private theorem ht_triangle (a b : ℕ) {x : ℕ} (hx : 0 < x) : ht a b ≤ ht a x * ht b x := by
  obtain ⟨g, u, v, hg, huv, hau, hxv⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right a hx)
  obtain ⟨k, s, t, hk, hst, hbs, hxt⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right b hx)
  have h₁ : ht a x = max u v := by rw [hau, hxv, ht_scale _ _ hg, ht, huv.gcd_eq_one, Nat.div_one]
  have h₂ : ht b x = max s t := by rw [hbs, hxt, ht_scale _ _ hk, ht, hst.gcd_eq_one, Nat.div_one]
  calc
    ht a b = ht (a * x) (b * x) := (ht_scale _ _ hx).symm
    _ = ht ((u * t) * (g * k)) ((v * s) * (g * k)) := by
      congr 1
      · rw [hau, hxt]; ring
      · rw [hbs, hxv]; ring
    _ = ht (u * t) (v * s) := ht_scale _ _ (Nat.mul_pos hg hk)
    _ ≤ max (u * t) (v * s) := Nat.div_le_self ..
    _ ≤ max u v * max s t := max_le
      (Nat.mul_le_mul (le_max_left ..) (le_max_right ..))
      (Nat.mul_le_mul (le_max_right ..) (le_max_left ..))
    _ = ht a x * ht b x := by rw [h₁, h₂]

/-- The sum after dividing out its common factor with the doubled anchor. -/
private def coverQuot (a x : ℕ) : ℕ := (a + x) / (a + x).gcd (2 * a)

private theorem ht_le_quot_sq {a x : ℕ} (ha : 0 < a) (hx : 0 < x) :
    ht a x ≤ coverQuot a x ^ 2 := by
  let g := a.gcd x
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  -- A common divisor of a + x and 2a also divides gcd(2(a + x), 2a) = 2g.
  have hd : (a + x).gcd (2 * a) ∣ 2 * g := by
    have h := Nat.gcd_dvd_gcd_mul_left_left (a + x) (2 * a) 2
    simpa only [Nat.gcd_mul_left, Nat.gcd_self_add_left, Nat.gcd_comm x a, g] using h
  have hsum : max a x + g ≤ a + x := by
    have h₁ : g ≤ a := Nat.gcd_le_left x ha
    have h₂ : g ≤ x := Nat.gcd_le_right a hx
    omega
  have hmul : (ht a x + 1) * g ≤ (2 * coverQuot a x) * g := calc
    (ht a x + 1) * g ≤ max a x + g := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    _ ≤ a + x := hsum
    _ = coverQuot a x * (a + x).gcd (2 * a) := (Nat.div_mul_cancel (Nat.gcd_dvd_left ..)).symm
    _ ≤ coverQuot a x * (2 * g) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hd)
    _ = (2 * coverQuot a x) * g := by ring
  have h := Nat.le_of_mul_le_mul_right hmul hg
  have hsq : 2 * coverQuot a x ≤ (coverQuot a x) ^ 2 + 1 := by
    simpa using two_mul_le_add_sq (coverQuot a x) 1
  omega

/-- Gcd takes the minimum of the two valuations, so Q has precisely the excess valuations. -/
private theorem log_coverQuot {S : Finset ℕ} {a x : ℕ} (ha : 0 < a)
    (hsum : (a + x).primeFactors ⊆ S) :
    Real.log (coverQuot a x : ℝ) = ∑ p ∈ S, (excess a x p : ℝ) * Real.log (p : ℝ) := by
  have hn : a + x ≠ 0 := by omega
  have hsQ : (coverQuot a x).primeFactors ⊆ S :=
    Finset.Subset.trans (Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)) hn) hsum
  have hval (p : ℕ) : (coverQuot a x).factorization p = excess a x p := by
    rw [coverQuot, Nat.factorization_div (Nat.gcd_dvd_left ..),
      Nat.factorization_gcd hn (by positivity), Finsupp.tsub_apply, Finsupp.inf_apply, excess]
    omega
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hsQ _ (by simp)]
  simp_rw [hval]

/-- At one of the anchors `H,b`, a single prime carries a large excess valuation. -/
theorem prime_cover {S : Finset ℕ} {H b x : ℕ} (hH : 2 ≤ H) (hb : 0 < b) (hx : 0 < x)
    (hHx : (H + x).primeFactors ⊆ S) (hbx : (b + x).primeFactors ⊆ S) (hs : ∀ p ∈ S, p.Prime)
    (hfar : Real.log (H : ℝ) ≤ ((S.card : ℝ) + 1) * Real.log (ht H b : ℝ)) :
    ∃ a ∈ ({H, b} : Finset ℕ), ∃ p ∈ S,
      Real.log (2 * (H : ℝ)) ≤ ((8 * S.card * (S.card + 1) : ℕ) : ℝ) * (excess a x p : ℝ) *
        Real.log (p : ℝ) := by
  have hHpos : 0 < H := by omega
  obtain ⟨a, ham, hmax⟩ := Finset.exists_max_image ({H, b} : Finset ℕ) (fun n => ht n x) (by simp)
  have ⟨ha, hsum⟩ : 0 < a ∧ (a + x).primeFactors ⊆ S := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ham
    rcases ham with rfl | rfl
    · exact ⟨hHpos, hHx⟩
    · exact ⟨hb, hbx⟩
  have hsq := ht_le_quot_sq ha hx
  have hbound : ht H b ≤ (coverQuot a x) ^ 4 := calc
    _ ≤ ht H x * ht b x := ht_triangle H b hx
    _ ≤ (coverQuot a x) ^ 2 * (coverQuot a x) ^ 2 :=
      Nat.mul_le_mul ((hmax H (by simp)).trans hsq) ((hmax b (by simp)).trans hsq)
    _ = _ := by ring
  let w (p : ℕ) : ℝ := (excess a x p : ℝ) * Real.log (p : ℝ)
  have hS : S.Nonempty := Finset.Nonempty.mono hHx (Nat.nonempty_primeFactors.mpr (by omega))
  -- The largest excess prime power also has the largest logarithmic weight.
  obtain ⟨p, hp, hmaxp⟩ := Finset.exists_max_image S (fun q => q ^ excess a x q) hS
  have hweights (q : ℕ) (hq : q ∈ S) : w q ≤ w p := by
    simp only [w, ← Real.log_pow]
    exact Real.log_le_log (pow_pos (by exact_mod_cast (hs q hq).pos) _)
      (by exact_mod_cast hmaxp q hq)
  have hlogQ : Real.log (coverQuot a x : ℝ) ≤ (S.card : ℝ) * w p := by
    rw [log_coverQuot ha hsum]
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul S w (w p) hweights
  have hlog : Real.log (ht H b : ℝ) ≤ 4 * ((S.card : ℝ) * w p) := calc
    _ ≤ Real.log ((coverQuot a x : ℝ) ^ 4) :=
      Real.log_le_log (by exact_mod_cast ht_pos (b := b) hHpos) (by exact_mod_cast hbound)
    _ = 4 * Real.log (coverQuot a x : ℝ) := by norm_num [Real.log_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlogQ (by norm_num)
  refine ⟨a, ham, p, hp, ?_⟩
  calc
    Real.log (2 * (H : ℝ)) = Real.log 2 + Real.log H :=
      Real.log_mul (by norm_num) (by exact_mod_cast hHpos.ne')
    _ ≤ Real.log H + Real.log H := by gcongr; exact_mod_cast hH
    _ = 2 * Real.log H := (two_mul _).symm
    _ ≤ 2 * (((S.card : ℝ) + 1) * (4 * ((S.card : ℝ) * w p))) :=
      mul_le_mul_of_nonneg_left (hfar.trans (mul_le_mul_of_nonneg_left hlog (by positivity)))
        (by norm_num)
    _ = _ := by dsimp [w]; push_cast; ring

end Erdos126
