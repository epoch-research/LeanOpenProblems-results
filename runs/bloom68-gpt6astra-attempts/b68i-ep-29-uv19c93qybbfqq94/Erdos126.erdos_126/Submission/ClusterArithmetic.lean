import FormalConjecturesUtil

/-!
# Reduced pair-sum denominators and prime-depth arithmetic

The cluster calculation is performed without dividing the vertices by a common
prime power.  If `k = (2 * H).factorization p`, all internal sums have valuation
exactly `k`, and all internal differences have valuation at least `k + e`.
-/

namespace Erdos126Aux

/-- The reduced denominator of `2a / (a+b)`. -/
def sumDen (a b : ℕ) : ℕ := (a + b) / Nat.gcd (a + b) (2 * a)

theorem sumDen_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < sumDen a b := by
  apply Nat.div_pos
  · exact Nat.gcd_le_left _ (by omega)
  · exact Nat.gcd_pos_of_pos_left _ (by omega)

theorem sumDen_dvd_add (a b : ℕ) : sumDen a b ∣ a + b :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem sumDen_primeFactors_subset (a b : ℕ) :
    (sumDen a b).primeFactors ⊆ (a + b).primeFactors := by
  by_cases h : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb, sumDen]
  · exact Nat.primeFactors_mono (sumDen_dvd_add a b) h

@[simp] theorem sumDen_self {a : ℕ} (ha : 0 < a) : sumDen a a = 1 := by
  rw [sumDen, ← two_mul, Nat.gcd_self, Nat.div_self (by omega : 0 < 2 * a)]

theorem sumDen_eq_rat_den {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    sumDen a b = (2 * (a : ℚ) / ((a : ℚ) + b)).den := by
  have hs : a + b ≠ 0 := by omega
  have heq : 2 * (a : ℚ) / ((a : ℚ) + b) = mkRat (↑(2 * a)) (a + b) := by
    rw [Rat.mkRat_eq_div]
    push_cast
    rfl
  rw [heq, Rat.den_mkRat, if_neg hs, Int.natAbs_natCast]
  rfl

theorem sumDen_mul_left {g : ℕ} (hg : 0 < g) (a b : ℕ) :
    sumDen (g * a) (g * b) = sumDen a b := by
  unfold sumDen
  rw [← Nat.mul_add, show 2 * (g * a) = g * (2 * a) by ring,
    Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hg]

theorem sumDen_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    sumDen a b = (a + b) / Nat.gcd (a + b) 2 := by
  have hc : Nat.Coprime a (a + b) := by simpa using hab
  unfold sumDen
  rw [Nat.gcd_comm (a + b) (2 * a), hc.gcd_mul_right_cancel,
    Nat.gcd_comm 2 (a + b)]

/-- The elementary off-diagonal denominator/height inequality. -/
theorem div_gcd_le_sumDen_sq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    a / Nat.gcd a b ≤ (sumDen a b) ^ 2 := by
  let g := Nat.gcd a b
  let u := a / g
  let v := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hgu : g * u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hgv : g * v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  have huv : u ≠ v := by
    intro h
    apply hab
    rw [← hgu, ← hgv, h]
  have hc : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have hd : sumDen a b = (u + v) / Nat.gcd (u + v) 2 := by
    rw [← hgu, ← hgv, sumDen_mul_left hg, sumDen_of_coprime hc]
  let c := Nat.gcd (u + v) 2
  let d := (u + v) / c
  have hcpos : 0 < c := Nat.gcd_pos_of_pos_right (u + v) (by decide)
  have hcle : c ≤ 2 := Nat.gcd_le_right _ (by decide)
  have hcd : c * d = u + v := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hdpos : 0 < d := Nat.div_pos (Nat.gcd_le_left _ (by omega)) hcpos
  have hsum : 3 ≤ u + v := by omega
  have hdge : 2 ≤ d := by nlinarith
  change u ≤ (sumDen a b) ^ 2
  rw [hd]
  change u ≤ d ^ 2
  nlinarith

/-- Prime exponents in the reduced denominator are the excess over `2a`. -/
theorem sumDen_factorization {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (sumDen a b).factorization p = (a + b).factorization p - (2 * a).factorization p := by
  have hs : a + b ≠ 0 := by omega
  have h2 : 2 * a ≠ 0 := by omega
  simp only [sumDen, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hs h2, Finsupp.tsub_apply, Finsupp.inf_apply]
  omega

/-- Positive denominator depth forces divisibility of the original sum. -/
theorem cluster_neighbor_dvd {H a p e : ℕ} (hp : p.Prime)
    (hH : 0 < H) (ha : 0 < a) (he : 1 ≤ e)
    (hdepth : e ≤ (sumDen H a).factorization p) :
    p ^ ((2 * H).factorization p + e) ∣ H + a := by
  rw [sumDen_factorization hH ha p] at hdepth
  apply (hp.pow_dvd_iff_le_factorization (by omega : H + a ≠ 0)).mpr
  omega

/-- Internal differences in a denominator-depth cluster have high divisibility. -/
theorem cluster_pair_diff_dvd {H a b p e : ℕ} (hp : p.Prime)
    (hH : 0 < H) (ha : 0 < a) (hb : 0 < b) (he : 1 ≤ e)
    (hda : e ≤ (sumDen H a).factorization p)
    (hdb : e ≤ (sumDen H b).factorization p) :
    p ^ ((2 * H).factorization p + e) ∣ b - a := by
  have hd := Nat.dvd_sub (cluster_neighbor_dvd hp hH hb he hdb)
    (cluster_neighbor_dvd hp hH ha he hda)
  simpa only [Nat.add_sub_add_left] using hd

/-- Internal sums have the exact valuation of `2H`, uniformly even at `p=2`. -/
theorem cluster_pair_sum_factorization {H a b p e : ℕ} (hp : p.Prime)
    (hH : 0 < H) (ha : 0 < a) (hb : 0 < b) (he : 1 ≤ e)
    (hda : e ≤ (sumDen H a).factorization p)
    (hdb : e ≤ (sumDen H b).factorization p) :
    (a + b).factorization p = (2 * H).factorization p := by
  let k := (2 * H).factorization p
  have hH0 : 2 * H ≠ 0 := by omega
  have hs0 : a + b ≠ 0 := by omega
  have hbig : p ^ (k + e) ∣ (a + b) + 2 * H := by
    have hd := Nat.dvd_add (cluster_neighbor_dvd hp hH ha he hda)
      (cluster_neighbor_dvd hp hH hb he hdb)
    convert hd using 1
    ring
  have hkH : p ^ k ∣ 2 * H := Nat.ordProj_dvd _ _
  have hks : p ^ k ∣ a + b := (Nat.dvd_add_iff_left hkH).mpr
    ((pow_dvd_pow p (by omega : k ≤ k + e)).trans hbig)
  have hlo : k ≤ (a + b).factorization p := (hp.pow_dvd_iff_le_factorization hs0).mp hks
  have hhi : (a + b).factorization p < k + 1 := by
    by_contra h
    have hds : p ^ (k + 1) ∣ a + b :=
      (hp.pow_dvd_iff_le_factorization hs0).mpr (by omega)
    have hdH : p ^ (k + 1) ∣ 2 * H := (Nat.dvd_add_iff_right hds).mpr
      ((pow_dvd_pow p (by omega : k + 1 ≤ k + e)).trans hbig)
    have := (hp.pow_dvd_iff_le_factorization hH0).mp hdH
    change k + 1 ≤ k at this
    omega
  change (a + b).factorization p = k
  omega

end Erdos126Aux
