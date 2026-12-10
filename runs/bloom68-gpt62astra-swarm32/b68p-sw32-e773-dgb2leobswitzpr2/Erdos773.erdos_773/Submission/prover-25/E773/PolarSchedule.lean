import Submission.E773.PolarAPI
import Submission.E773.LocalK

/-! # Placing fixed-index rays at the prescribed powers of the level -/

namespace E773.Polar7

open scoped Pointwise

-- The level powers in `bigN` and the schedule have exponents up to 100000.
set_option exponentiation.threshold 100000

private theorem ray_mono_budget {P M B B' : ℕ} {u : ℤ} {A : Finset Plane}
    (h : HasRay P M B u A) (hB : B ≤ B') : HasRay P M B' u A := by
  obtain ⟨q, hq, hqB, α, β, F, hF, hcard, hh⟩ := h
  refine ⟨q, hq, hqB.trans hB, α, β, F, hF, hcard.trans (Nat.mul_le_mul_right _ hB), ?_⟩
  intro e he
  obtain ⟨z, hz, herr⟩ := hh e he
  exact ⟨z, hz, herr.trans (div_le_div_of_nonneg_right (by exact_mod_cast hB) (Nat.cast_nonneg P))⟩

private theorem nat_of_mem_pos {R : ℕ} {z : ℤ} (hz : z ∈ pos R) :
    ∃ n : ℕ, z = (n : ℤ) ∧ 0 < n ∧ n ≤ R := by
  obtain ⟨hp, hR⟩ := Finset.mem_Icc.mp hz
  exact ⟨z.toNat, (Int.toNat_of_nonneg (by omega : 0 ≤ z)).symm, by omega, by omega⟩

/-- Use a physical window of length `R * height l` to get a popular positive
integer index of size `R` up to the loss `K^10`, with no rounding loss. -/
private theorem popular_index {l K P R : ℕ} {X Y Z : Finset Plane}
    (h : syncData l K P X Y Z) (hK : 2 ≤ K) (hl : 0 < l)
    (hRlo : K ^ 9 ≤ R) (hRhi : R ≤ l ^ 99996) :
    ∃ k : ℕ, 0 < k ∧ k ≤ R ∧ R ≤ K ^ 10 * k ∧ ∃ E : Finset Ang,
      framesOK l (K ^ 11) E ∧
      ∀ a ∈ E, hitErr (2 / (P : ℝ)) a k (X - X) (Y - Y) (Z - Z) := by
  obtain ⟨_, _, hall⟩ := h.popularLocalK_multiscale hK
  have hH : 0 < height l := Nat.pow_pos hl
  have hdiv := Nat.mul_div_cancel R hH
  have hsize : R * height l ≤ bigN l :=
    (Nat.mul_le_mul_right _ hRhi).trans_eq (pow_add l 99996 4).symm
  obtain ⟨k, hk, hlarge, E, _, hE, hh⟩ := hall (R * height l) (hRlo.trans_eq hdiv.symm) hsize
  rw [hdiv] at hk
  obtain ⟨k, rfl, hkp, hkR⟩ := nat_of_mem_pos hk
  refine ⟨k, hkp, hkR, ?_, E, hE, hh⟩
  apply Nat.le_of_mul_le_mul_right (c := height l) _ hH
  simpa only [Int.natAbs_natCast, mul_right_comm (K ^ 10) (height l) k] using hlarge

/-- For the first three powers, use the smallest index window and let the row
window grow from `K^1375`. Thereafter keep the full row window and grow the index
window. Their product covers the requested scale in both regimes. -/
private theorem schedule_windows {l K t : ℕ} (hK : 2 ≤ K) (hl : K ^ 50000 ≤ l)
    (ht : t ≤ 99998) :
    ∃ S R : ℕ, (K ^ 11) ^ 125 ≤ S ∧ S ≤ short l ∧ K ^ 9 ≤ R ∧ R ≤ l ^ 99996 ∧
      l ^ t ≤ S * R ∧ S * R ≤ K ^ 1384 * l ^ t := by
  have hKp : 0 < K := by omega
  have hlp : 0 < l := (Nat.pow_pos hKp).trans_le hl
  have hbase : (K ^ 11) ^ 125 = K ^ 1375 := (pow_mul K 11 125).symm
  have hsmall (n : ℕ) (hn : n ≤ 50000) : K ^ n ≤ l := (Nat.pow_le_pow_right hKp hn).trans hl
  have hS : K ^ 1375 ≤ short l := (hsmall _ (by decide)).trans (Nat.le_self_pow (by decide : 2 ≠ 0) l)
  have hR : K ^ 9 ≤ l := hsmall _ (by decide)
  by_cases he : t ≤ 2
  · let S := max (K ^ 1375) (l ^ t)
    have hlow : l ^ t ≤ S := le_max_right ..
    have hup : S ≤ K ^ 1375 * l ^ t := max_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos hlp))
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos hKp))
    refine ⟨S, K ^ 9, hbase.le.trans (le_max_left ..), max_le hS (Nat.pow_le_pow_right hlp he),
      le_rfl, hR.trans (Nat.le_self_pow (by decide) _),
      hlow.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hKp)), ?_⟩
    calc
      S * K ^ 9 ≤ (K ^ 1375 * l ^ t) * K ^ 9 := Nat.mul_le_mul_right _ hup
      _ = (K ^ 1375 * K ^ 9) * l ^ t := mul_right_comm ..
      _ = K ^ 1384 * l ^ t := by rw [← pow_add]
  · have hsplit : short l * l ^ (t - 2) = l ^ t := by
      rw [short, ← pow_add, show 2 + (t - 2) = t by omega]
    exact ⟨short l, l ^ (t - 2), hbase.le.trans hS, le_rfl,
      hR.trans (Nat.le_self_pow (by omega) _), Nat.pow_le_pow_right hlp (by omega),
      hsplit.ge, hsplit.le.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hKp))⟩

/-- A sharp ray for a fixed index on a dense frame graph yields positive natural
strides at every required scale, without changing the ambient layer or resolution. -/
theorem scaleLaw_of_fixed : FixedLaw → ScaleLaw := by
  intro fixed
  refine ⟨50000, ?_⟩
  intro l K P X Y Z hK hl hP hsync t ht
  let J := K ^ 11
  have hKp : 0 < K := by omega
  have hlp : 0 < l := (Nat.pow_pos hKp).trans_le hl
  have hKJ : K ≤ J := Nat.le_self_pow (by decide : 11 ≠ 0) K
  have hbudget : J ^ 1938 ≤ K ^ 50000 :=
    (pow_mul K 11 1938).symm.le.trans (Nat.pow_le_pow_right hKp (by decide))
  have hJl : J ^ 1938 ≤ l := hbudget.trans hl
  have hM : J ^ 1938 ≤ short l := hJl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) l)
  have hwidth : J ^ 1938 * (short l) ^ 6 ≤ P := calc
    J ^ 1938 * (short l) ^ 6 ≤ l * (l ^ 2) ^ 6 := Nat.mul_le_mul_right _ hJl
    _ = l ^ 13 := by rw [← pow_mul, ← pow_succ']
    _ ≤ bigN l := Nat.pow_le_pow_right hlp (by decide : 13 ≤ 100000)
    _ ≤ P := hP
  obtain ⟨S, R, hSlo, hShi, hRlo, hRhi, htarget, hcap⟩ := schedule_windows hK hl ht
  obtain ⟨k, hkp, hkR, hR, E, hE, hh⟩ := popular_index hsync hK hlp hRlo hRhi
  have hboard : E ⊆ pos (short l) ×ˢ pos (short l) := by
    intro a ha
    obtain ⟨hy, hyx, hx, _⟩ := hE.2 a ha
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hy.trans hyx, hx⟩,
      Finset.mem_Icc.mpr ⟨hy, hyx.le.trans hx⟩⟩
  have hcard : (short l) ^ 2 ≤ J * E.card := by
    simpa only [short, height, ← pow_mul] using hE.1
  obtain ⟨v, hv, hSv, hray⟩ := fixed (J := J) (S := S) X Y Z (k : ℤ) E
    (Nat.pow_pos hlp) hKJ (hK.trans hKJ) hSlo hShi hM hwidth hboard hcard hh
  obtain ⟨v, rfl, hvp, hvS⟩ := nat_of_mem_pos hv
  have hS : S ≤ J ^ 125 * v := by exact_mod_cast hSv
  have hcost : J ^ 125 * K ^ 10 ≤ K ^ 50000 := by
    rw [show J ^ 125 = K ^ 1375 from (pow_mul K 11 125).symm, ← pow_add]
    exact Nat.pow_le_pow_right hKp (by decide)
  have htwo : 2 * K ^ 1384 ≤ K ^ 50000 :=
    ((Nat.mul_le_mul_right _ hK).trans_eq (pow_succ' K 1384).symm).trans
      (Nat.pow_le_pow_right hKp (by decide))
  refine ⟨2 * v * k, by positivity, ?_, ?_, ?_⟩
  · calc
      2 * v * k = 2 * (v * k) := Nat.mul_assoc ..
      _ ≤ 2 * (S * R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hvS hkR)
      _ ≤ 2 * (K ^ 1384 * l ^ t) := Nat.mul_le_mul_left _ hcap
      _ = (2 * K ^ 1384) * l ^ t := (Nat.mul_assoc ..).symm
      _ ≤ K ^ 50000 * l ^ t := Nat.mul_le_mul_right _ htwo
  · calc
      l ^ t ≤ S * R := htarget
      _ ≤ (J ^ 125 * v) * (K ^ 10 * k) := Nat.mul_le_mul hS hR
      _ = (J ^ 125 * K ^ 10) * (v * k) := by ac_rfl
      _ ≤ K ^ 50000 * (2 * v * k) := Nat.mul_le_mul hcost
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using ray_mono_budget hray hbudget

end E773.Polar7
