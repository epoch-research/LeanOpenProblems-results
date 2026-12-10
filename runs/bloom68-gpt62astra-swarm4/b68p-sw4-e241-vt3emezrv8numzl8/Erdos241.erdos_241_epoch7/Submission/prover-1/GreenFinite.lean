import Submission.GreenEnergy
import Submission.GreenHolder
import Submission.GreenTest

/-! # A finite error bound from the centered packet estimate -/

namespace Erdos241.Green

open Finset

private lemma finite_mass_le_card (A : Finset ℕ) (K j : ℕ) :
    mass A K j ≤ (A.card : ℝ) := by
  have hphase (a : ℕ) : 2 * (Real.pi : ℂ) * Complex.I * a * j / K =
      ((2 * Real.pi * a * j / K : ℝ) : ℂ) * Complex.I := by push_cast; ring
  unfold mass
  exact (norm_sum_le ..).trans_eq (by
    simp only [hphase, Complex.norm_exp_ofReal_mul_I, sum_const, nsmul_eq_mul, mul_one])

-- For H = m² the loss in a single centered, windowed summand is O(m⁷).
private lemma centered_term_error {m x b d : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x)
    (hxm : x ≤ m) (hb : b ≤ m ^ 2) (hloss : m ^ 2 - b ≤ d * m) (hd : 0 ≤ d) :
    x ^ 4 * m ^ 4 ≤ (x ^ 2 - m) ^ 2 * b ^ 2 + 2 * (d + 1) * m ^ 7 := by
  have hx2 := pow_le_pow_left₀ hx hxm 2
  have hdiff : x ^ 2 * m ^ 2 - (x ^ 2 - m) * b ≤ (d + 1) * m ^ 3 := calc
    _ = x ^ 2 * (m ^ 2 - b) + m * b := by ring
    _ ≤ m ^ 2 * (d * m) + m * m ^ 2 := add_le_add
      (mul_le_mul hx2 hloss (sub_nonneg.mpr hb) (sq_nonneg m))
      (mul_le_mul_of_nonneg_left hb hm)
    _ = _ := by ring
  have hprod := mul_le_mul_of_nonneg_right hx2 (sq_nonneg m)
  -- u² - v² ≤ 2u(u-v), also when the centered coefficient is negative.
  linarith only [sq_nonneg (x ^ 2 * m ^ 2 - (x ^ 2 - m) * b),
    mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 2 * (x ^ 2 * m ^ 2) by positivity),
    mul_le_mul_of_nonneg_right hprod (show 0 ≤ 2 * ((d + 1) * m ^ 3) by positivity)]

/-- A uniform all-scales cubic bound, with a quadratic error in the size of
`A`. The window is `|A|²`; its finite loss is retained rather than absorbed
into a fixed multiple of `N`. -/
theorem card_cube_upper_with_error :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Icc 1 N →
      IntervalCounting.Unique A → (A.card : ℝ)^3 ≤ (7/2 : ℝ)*N + B*(A.card : ℝ)^2 := by
  classical
  obtain ⟨S, w, hS, hcos, hw⟩ := exists_test
  let J := S.sup id
  let d : ℝ := 8 * Real.pi * J
  let e : ℝ := 2 * (d + 1)
  let B : ℝ := 12 + 2 * J + 2 * (S.card : ℝ) * e
  have hJ {j : ℕ} (hj : j ∈ S) : j ≤ J := le_sup (f := id) hj
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h0 : 0 ≤ (S.card : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) he
  have hBJ : 12 + 2 * (J : ℝ) ≤ B := by dsimp only [B]; linarith only [h0]
  have hcoef : (7/8 : ℝ) * (6 + 2 * (S.card : ℝ) * e) ≤ B := by
    dsimp only [B]; linarith only [h0, Nat.cast_nonneg (α := ℝ) J]
  refine ⟨B, hB, ?_⟩
  intro N A hA hU
  let m : ℝ := A.card
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  change m ^ 3 ≤ (7/2 : ℝ) * N + B * m ^ 2
  by_cases hsmall : m ≤ B
  · linarith only [mul_le_mul_of_nonneg_right hsmall (sq_nonneg m), hn]
  by_cases heasy : m ^ 3 ≤ (7/2 : ℝ) * N
  · linarith only [heasy, mul_nonneg hB (sq_nonneg m)]
  have hNm : (N : ℝ) ≤ m ^ 3 := by linarith only [heasy, hn]
  have hm12 : 12 ≤ m := by linarith only [hsmall, hBJ, Nat.cast_nonneg (α := ℝ) J]
  have hmpos : 0 < m := by linarith only [hm12]
  have hjm : 2 * J < A.card := by
    have h : 2 * (J : ℝ) < m := by linarith only [hsmall, hBJ]
    dsimp only [m] at h
    exact_mod_cast h
  let H := A.card ^ 2
  let K := 2 * N + H
  have hHm : A.card ≤ H := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have hNK : 2 * N ≤ K := Nat.le_add_right ..
  have hHK : H ≤ K := Nat.le_add_left ..
  have hK : 0 < K := by omega
  have hs : ∀ j ∈ S, 2*j < K := by intro j hj; have := hJ hj; omega
  have hHr : (H : ℝ) = m ^ 2 := by simp [H, m]
  have hKr : (K : ℝ) = 2 * N + m ^ 2 := by simp [K, hHr]
  have hcount : m ^ 3 ≤ 4 * N + 6 * m ^ 2 := by
    dsimp only [m]
    exact_mod_cast IntervalCounting.card_cube_bound A hA hU
  have hden : m ^ 3 ≤ 4 * (K : ℝ) := by
    rw [hKr]; linarith only [hcount, mul_le_mul_of_nonneg_right hm12 (sq_nonneg m), sq_nonneg m]
  have hratio : m ^ 4 / K ≤ 4 * m := by
    apply (div_le_iff₀ (by exact_mod_cast hK : 0 < (K : ℝ))).mpr
    linarith only [mul_le_mul_of_nonneg_right hden hm]
  let x := mass A K
  let b := mass (range H) K
  have hloss (j : ℕ) (hj : j ∈ S) : m ^ 2 - b j ≤ d * m := by
    have hjr : (j : ℝ) ≤ J := by exact_mod_cast hJ hj
    have hδ : 2 * Real.pi * j * (m ^ 4 / K) ≤ d * m := calc
      _ ≤ 2 * Real.pi * J * (4 * m) := mul_le_mul
        (mul_le_mul_of_nonneg_left hjr (by positivity)) hratio (by positivity) (by positivity)
      _ = _ := by dsimp [d]; ring
    have hwin := window_mass_lower H K j
    rw [hHr] at hwin
    change m ^ 2 - mass (range H) K j ≤ d * m
    simp only [div_eq_mul_inv] at hwin hδ
    linarith only [hwin, hδ]
  let M := ∑ j ∈ S, x j ^ 4
  let W := ∑ j ∈ S, (x j ^ 2 - m) ^ 2 * b j ^ 2
  have hsum : M * m ^ 4 ≤ W + (S.card : ℝ) * (e * m ^ 7) := calc
    _ = ∑ j ∈ S, x j ^ 4 * m ^ 4 := sum_mul ..
    _ ≤ ∑ j ∈ S, ((x j ^ 2 - m) ^ 2 * b j ^ 2 + e * m ^ 7) := by
      refine sum_le_sum fun j hj ↦ centered_term_error hm (norm_nonneg _) (finite_mass_le_card A K j)
        ?_ (hloss j hj) hd
      simpa only [b, card_range, hHr] using finite_mass_le_card (range H) K j
    _ = _ := by simp [W, sum_add_distrib]
  have hlower : m ^ 4 ≤ 14 * M := packetMass_fourth_lower S w hS hcos hw
    (by norm_num) hNK hK A hA
  have hpacket := centered_packet_bound (H := H) S (fun h ↦ (lt_irrefl 0) (hS _ h)) hs hK
    (le_refl (2 * N + H)) A hA hU
  change (m ^ 2 - m) ^ 2 * (H : ℝ) ^ 2 + 2 * W ≤
    (K : ℝ) * (2 * m * (H : ℝ) ^ 2 + m ^ 2 * H) at hpacket
  rw [hHr, hKr] at hpacket
  -- Divide by m⁵. The Hölder gain is 1 + 2/14 = 8/7 on the left,
  -- while the leading term on the right is 4 N; the m⁶ terms cancel.
  apply (mul_le_mul_iff_left₀ (pow_pos hmpos 5)).mp
  linarith only [hpacket, hsum, mul_le_mul_of_nonneg_right hlower (pow_nonneg hm 4),
    mul_le_mul_of_nonneg_right hNm (pow_nonneg hm 4),
    mul_le_mul_of_nonneg_right hcoef (pow_nonneg hm 7)]

end Erdos241.Green
