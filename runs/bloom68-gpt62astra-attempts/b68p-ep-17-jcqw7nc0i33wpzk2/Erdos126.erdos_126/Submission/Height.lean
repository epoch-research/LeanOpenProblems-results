import Submission.Defs

/-! # Heights of reduced fractions -/

namespace Erdos126.Smooth

theorem num_pos {x y : ℕ} (hx : 0 < x) : 0 < num x y :=
  Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)) (Nat.gcd_pos_of_pos_left y hx)

private theorem gcd_mul_num (x y : ℕ) : x.gcd y * num x y = x :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)

private theorem gcd_mul_num_swap (x y : ℕ) : x.gcd y * num y x = y := by
  rw [Nat.gcd_comm x y, gcd_mul_num]

theorem rsum_dvd_add {x y : ℕ} : rsum x y ∣ x + y := by
  refine ⟨x.gcd y, ?_⟩
  rw [Nat.mul_comm, rsum, Nat.mul_add, gcd_mul_num, gcd_mul_num_swap]

private theorem bounds_of_ne {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    0 < rdiff x y ∧ 2 ≤ ht x y := by
  have hnum : num x y ≠ num y x := by
    intro he
    apply hne
    calc
      x = x.gcd y * num x y := (gcd_mul_num x y).symm
      _ = x.gcd y * num y x := by rw [he]
      _ = y := gcd_mul_num_swap x y
  have hx' := num_pos (y := y) hx
  have hy' := num_pos (y := x) hy
  unfold rdiff ht
  constructor <;> omega

theorem rdiff_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) : 0 < rdiff x y :=
  (bounds_of_ne hx hy hne).1

/-- The reduced numerator is the factor needed for `x` to divide a multiple of `y`. -/
private theorem num_dvd_iff {x y t : ℕ} (hx : 0 < x) : num x y ∣ t ↔ x ∣ y * t := by
  rw [num, Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left x y) (Nat.gcd_pos_of_pos_left y hx),
    Nat.dvd_gcd_mul_iff_dvd_mul]

private theorem num_le_mul {x y z : ℕ} (hx : 0 < x) (hz : 0 < z) :
    num x y ≤ num x z * num z y := by
  apply Nat.le_of_dvd (Nat.mul_pos (num_pos hx) (num_pos hz))
  apply (num_dvd_iff hx).2
  calc
    x ∣ z * num x z := (num_dvd_iff hx).1 dvd_rfl
    _ ∣ (y * num z y) * num x z := Nat.mul_dvd_mul_right ((num_dvd_iff hz).1 dvd_rfl) _
    _ = y * (num x z * num z y) := by ac_rfl

private theorem ht_le_mul {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ht x y ≤ ht x z * ht y z := by
  apply max_le
  · exact (num_le_mul hx hz).trans (Nat.mul_le_mul (le_max_left ..) (le_max_right ..))
  · rw [Nat.mul_comm]
    exact (num_le_mul hy hz).trans (Nat.mul_le_mul (le_max_left ..) (le_max_right ..))

private theorem ht_pos {x y : ℕ} (hx : 0 < x) : 0 < ht x y :=
  (num_pos hx).trans_le (le_max_left ..)

private theorem ht_self {x : ℕ} (hx : 0 < x) : ht x x = 1 := by
  simp [ht, num, Nat.div_self hx]

/-- A pair of maximal height supplies an anchor at logarithmic distance at least
half the diameter from every point. -/
theorem height_anchors {X : Finset ℕ} (hpos : ∀ x ∈ X, 0 < x) (hn : 2 ≤ X.card) :
    ∃ (H a b : ℕ), 2 ≤ H ∧ a ∈ X ∧ b ∈ X ∧ (∀ x ∈ X, ∀ y ∈ X, ht x y ≤ H) ∧
      (∀ z ∈ X, (a ≠ z ∧ Real.log (H : ℝ) / 2 ≤ Real.log (ht a z : ℝ)) ∨
        (b ≠ z ∧ Real.log (H : ℝ) / 2 ≤ Real.log (ht b z : ℝ))) := by
  obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp hn
  have hX : X.Nonempty := ⟨u, hu⟩
  obtain ⟨⟨a, b⟩, hab, hm⟩ := (X.product X).exists_max_image (fun p => ht p.1 p.2)
    (hX.product hX)
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  have hbound (x : ℕ) (hx : x ∈ X) (y : ℕ) (hy : y ∈ X) : ht x y ≤ ht a b :=
    hm (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  have htwo := (bounds_of_ne (hpos _ hu) (hpos _ hv) huv).2.trans (hbound _ hu _ hv)
  refine ⟨ht a b, a, b, htwo, ha, hb, hbound, ?_⟩
  intro z hz
  have hH : 1 < (ht a b : ℝ) := by exact_mod_cast (show 1 < ht a b from htwo)
  have haz : 0 < (ht a z : ℝ) := by exact_mod_cast ht_pos (y := z) (hpos a ha)
  have hbz : 0 < (ht b z : ℝ) := by exact_mod_cast ht_pos (y := z) (hpos b hb)
  have hprod : (ht a b : ℝ) ≤ (ht a z : ℝ) * (ht b z : ℝ) := by
    exact_mod_cast ht_le_mul (hpos _ ha) (hpos _ hb) (hpos _ hz)
  have hlog := Real.log_le_log (zero_lt_one.trans hH) hprod
  rw [Real.log_mul haz.ne' hbz.ne'] at hlog
  have ne_of_far {c : ℕ} (h : Real.log (ht a b : ℝ) / 2 ≤ Real.log (ht c z : ℝ)) : c ≠ z := by
    intro he
    rw [he, ht_self (hpos z hz), Nat.cast_one, Real.log_one] at h
    linarith only [h, Real.log_pos hH]
  by_cases h : Real.log (ht a b : ℝ) / 2 ≤ Real.log (ht a z : ℝ)
  · exact Or.inl ⟨ne_of_far h, h⟩
  · have h' : Real.log (ht a b : ℝ) / 2 ≤ Real.log (ht b z : ℝ) := by linarith only [h, hlog]
    exact Or.inr ⟨ne_of_far h', h'⟩

/-- The reduced sum is at least the height plus one, hence at least twice its square root. -/
theorem log_ht_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (ht x y : ℝ) / 2 ≤ Real.log (rsum x y : ℝ) - Real.log 2 := by
  have hs : ht x y + 1 ≤ rsum x y := by
    have hx' := num_pos (y := y) hx
    have hy' := num_pos (y := x) hy
    unfold ht rsum
    omega
  have hs' : (ht x y : ℝ) + 1 ≤ (rsum x y : ℝ) := by exact_mod_cast hs
  have hh : 0 < (ht x y : ℝ) := by exact_mod_cast ht_pos (y := y) hx
  have hsq : (2 : ℝ) ^ 2 * (ht x y : ℝ) ≤ (rsum x y : ℝ) ^ 2 := calc
    _ ≤ ((ht x y : ℝ) + 1) ^ 2 := by nlinarith only [sq_nonneg ((ht x y : ℝ) - 1)]
    _ ≤ (rsum x y : ℝ) ^ 2 := by gcongr
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ 2 * (ht x y : ℝ)) hsq
  rw [Real.log_mul (by norm_num) hh.ne', Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  linarith only [hlog]

end Erdos126.Smooth
