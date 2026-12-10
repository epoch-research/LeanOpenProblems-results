import Submission.EnergyCount
import Submission.ResiduePSD

/-! # Upper bound for the signed collision energy -/

open scoped BigOperators

namespace Erdos126

private theorem coll_of_le {x y : ℕ} (q : ℕ) (hxy : x ≤ y) :
    coll q x y = (if q ∣ y - x then 1 else 0) - (if q ∣ x + y then 1 else 0) := by
  have heq : (x : ZMod q) = (y : ZMod q) ↔ q ∣ y - x :=
    (ZMod.natCast_eq_natCast_iff x y q).trans (Nat.modEq_iff_dvd' hxy)
  have hopp : (x : ZMod q) = -(y : ZMod q) ↔ q ∣ x + y := by
    rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  simp only [coll, heq, hopp]

private theorem coll_comm (q x y : ℕ) : coll q x y = coll q y x := by
  simp only [coll, ← add_eq_zero_iff_eq_neg, add_comm, eq_comm]

private noncomputable def pairEnergy (S : Finset ℕ) (H x y : ℕ) : ℝ :=
  ∑ p ∈ S, (∑ t ∈ Finset.Icc 1 (Nat.log p H), coll (p ^ t) x y) * Real.log p

private theorem pairEnergy_diag (S : Finset ℕ) {H : ℕ} (x : ℕ) (hH : 0 < H)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    pairEnergy S H x x ≤ (S.card : ℝ) * Real.log H := by
  have hle (q : ℕ) : coll q x x ≤ 1 := by
    unfold coll
    rw [if_pos rfl]
    exact sub_le_self _ (by split <;> norm_num)
  unfold pairEnergy
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro p hp
  refine le_trans ?_ (log_end_mul_le (hprime p hp) hH)
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] using
    Finset.sum_le_card_nsmul (Finset.Icc 1 (Nat.log p H)) (fun t => coll (p ^ t) x x)
      (1 : ℝ) (fun t _ => hle (p ^ t))

private theorem pairEnergy_of_lt (S : Finset ℕ) {H x y : ℕ} (hxy : x < y)
    (hH : x + y ≤ H) (hprime : ∀ p ∈ S, Nat.Prime p) (hs : (x+y).primeFactors ⊆ S) :
    pairEnergy S H x y ≤ 0 := by
  have hd : 0 < y - x := Nat.sub_pos_of_lt hxy
  have hsum : 0 < x + y := by omega
  have hle : y - x ≤ x + y := by omega
  have levels (p : ℕ) (hp : p ∈ S) :
      (∑ t ∈ Finset.Icc 1 (Nat.log p H), coll (p ^ t) x y) =
        ((y-x).factorization p : ℝ) - (x+y).factorization p := by
    simp_rw [coll_of_le _ hxy.le]
    rw [Finset.sum_sub_distrib, sum_lev_dvd (hprime p hp) hd (hle.trans hH),
      sum_lev_dvd (hprime p hp) hsum hH]
  unfold pairEnergy
  calc
    _ = ∑ p ∈ S, (((y-x).factorization p : ℝ) - (x+y).factorization p) * Real.log p :=
      Finset.sum_congr rfl fun p hp => by rw [levels p hp]
    _ = (∑ p ∈ S, ((y-x).factorization p : ℝ) * Real.log p) - Real.log (x+y : ℕ) := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, sum_log_factors_eq S _ hs]
    _ ≤ Real.log (y-x : ℕ) - Real.log (x+y : ℕ) :=
      sub_le_sub_right (sum_log_factors_le S (y-x)) _
    _ ≤ 0 := sub_nonpos.mpr (Real.log_le_log (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr hle))

/-- After summing over primes and levels, only diagonal pairs can contribute positively. -/
theorem sum_energy_le (B S : Finset ℕ) (M : ℕ) (hMpos : 0<M)
    (hM : ∀ x ∈ B, x ≤ M) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hsmooth : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x+y).primeFactors ⊆ S) :
    (∑ p ∈ S, (∑ t ∈ Finset.Icc 1 (Nat.log p (2*M)), (∑ x ∈ B, ∑ y ∈ B, coll (p^t) x y)) * Real.log p)
      ≤ (B.card : ℝ) * S.card * Real.log (2*M : ℕ) := by
  classical
  have swap (s : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
      (∑ i ∈ s, ∑ x ∈ B, ∑ y ∈ B, f i x y) = ∑ x ∈ B, ∑ y ∈ B, ∑ i ∈ s, f i x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have regroup (p : ℕ) :
      (∑ t ∈ Finset.Icc 1 (Nat.log p (2*M)), ∑ x ∈ B, ∑ y ∈ B, coll (p^t) x y) * Real.log p =
      ∑ x ∈ B, ∑ y ∈ B, (∑ t ∈ Finset.Icc 1 (Nat.log p (2*M)), coll (p^t) x y) * Real.log p := by
    simp only [Finset.sum_mul]
    exact swap _ _
  have bound (x : ℕ) (hx : x ∈ B) (y : ℕ) (hy : y ∈ B) :
      pairEnergy S (2*M) x y ≤ if x = y then (S.card : ℝ) * Real.log (2*M : ℕ) else 0 := by
    by_cases he : x = y
    · subst y
      rw [if_pos rfl]
      exact pairEnergy_diag S x (by omega) hprime
    · rw [if_neg he]
      have hxM := hM x hx
      have hyM := hM y hy
      rcases Nat.lt_or_gt_of_ne he with h | h
      · exact pairEnergy_of_lt S h (by omega) hprime (hsmooth x hx y hy he)
      · have h' := pairEnergy_of_lt S (H := 2*M) h (by omega) hprime (hsmooth y hy x hx h.ne)
        simpa only [pairEnergy, coll_comm _ y x] using h'
  calc
    _ = ∑ x ∈ B, ∑ y ∈ B, pairEnergy S (2*M) x y := by
      simp_rw [regroup]
      exact swap S _
    _ ≤ ∑ x ∈ B, ∑ y ∈ B, if x = y then (S.card : ℝ) * Real.log (2*M : ℕ) else 0 :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => bound x hx y hy
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

end Erdos126
