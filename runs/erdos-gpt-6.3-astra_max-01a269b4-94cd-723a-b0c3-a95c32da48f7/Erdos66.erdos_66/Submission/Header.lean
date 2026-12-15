import Submission.Code
import Submission.Sites

/-! The three coordinates of a target header range over small finite sets. -/
namespace Erdos66.Book
open Real Finset Filter

variable {B : Book} {q : Params} {b : ℕ}

private lemma target_bounds {n : ℤ} (hn : n ∈ targets b) :
    exp b ≤ (n : ℝ) ∧ (n : ℝ) < 6 * exp b := by
  obtain ⟨hl, hu⟩ := mem_targets.mp hn
  rw [exp_add] at hu
  refine ⟨hl, ?_⟩
  linarith only [hu, mul_le_mul_of_nonneg_left exp_one_lt_three.le (exp_pos (b:ℝ)).le]

private lemma header_low (B : Book) (b : ℕ) (n : ℤ) : B.low b n ∈ range (B.C b) := by
  rw [mem_range, low]
  have hc := B.C_pos b
  have := Int.emod_lt_of_pos n (Int.natCast_pos.mpr hc)
  omega

/-- Below the window the digit modulus divides the low modulus. This also
covers the last digit when the active interval is empty and `hi b > 0`. -/
private lemma header_digit (w : B.Window q b b) {i : ℕ} (hi : i ≤ B.hi b) :
    (B.D i : ℝ) ≤ exp (101/100 * q.β * b) := by
  have hp : 0 < (B.D i : ℝ) := Nat.cast_pos.mpr (B.prime i).pos
  rw [← log_le_iff_le_exp hp]
  rcases lt_or_ge i (B.lo b) with hl | hl
  · have hd : B.D i ∣ B.C b := dvd_prod_of_mem B.D (mem_range.mpr hl)
    exact (log_le_log hp (Nat.cast_le.mpr (Nat.le_of_dvd (B.C_pos b) hd))).trans w.lowHi
  · refine (w.digit i (mem_Icc.mpr ⟨hl, hi⟩)).trans ?_
    unfold Params.α
    linarith only [mul_nonneg q.hb.le (Nat.cast_nonneg (α := ℝ) b)]

/-- Rounding is close on all integers, not just on the gate. Dividing a
rounded target by the top modulus therefore gives a small positive height. -/
private lemma header_high (w : B.Window q b b) (s : B.Sites q b) {n : ℤ} (hn : n ∈ targets b) :
    B.high b n ∈ Ico (0:ℤ) ⌈7 * exp (101/100 * q.α * b)⌉ := by
  have hp : 0 < (B.P b : ℝ) := Nat.cast_pos.mpr (B.P_pos b)
  have he : exp b ≤ exp (101/100 * q.α * b) * B.P b := by
    rw [← le_log_iff_exp_le (mul_pos (exp_pos _) hp), log_mul (exp_pos _).ne' hp.ne', log_exp]
    exact sub_le_iff_le_add.mp w.topHi
  have hz := (s.zone b (q.refl b) none).close n
  rw [rounded, Int.cast_mul, Int.cast_natCast, mul_comm (B.P b : ℝ)] at hz
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  obtain ⟨hnl, hnu⟩ := target_bounds hn
  have hd := mul_le_mul_of_nonneg_right q.hd' (exp_pos (b:ℝ)).le
  rw [mem_Ico, Int.lt_ceil]
  constructor
  · have h : (0:ℝ) ≤ B.high b n := by
      apply le_of_mul_le_mul_right _ hp
      rw [zero_mul]
      linarith only [hl, hnl, hd, exp_pos (b:ℝ)]
    exact_mod_cast h
  · apply lt_of_mul_lt_mul_right _ hp.le
    rw [mul_assoc]
    linarith only [hu, hnu, hd, he, exp_pos (b:ℝ)]

/-- An interval bound used both at block scale and at the smaller height scale. -/
private lemma height_card {x : ℝ} (hx : 8 ≤ exp x) :
    (#(Ico (0:ℤ) ⌈7 * exp x⌉) : ℝ) ≤ exp (2 * x) := by
  rw [Int.card_Ico, sub_zero, ← Int.cast_natCast,
    Int.toNat_of_nonneg (Int.ceil_nonneg (by positivity)), two_mul, exp_add]
  linarith only [Int.ceil_lt_add_one (7 * exp x), hx, mul_le_mul_of_nonneg_right hx (exp_pos x).le]

theorem targets_le : ∀ᶠ b : ℕ in atTop, ((targets b).card : ℝ) ≤ exp (2 * b) := by
  have ht : Tendsto (fun b : ℕ ↦ exp b) atTop atTop :=
    tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 8] with b hb
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans (height_card hb)
  intro n hn
  obtain ⟨hl, hu⟩ := target_bounds hn
  have hz : (0:ℝ) ≤ n := (exp_pos _).le.trans hl
  rw [mem_Ico, Int.lt_ceil]
  exact ⟨by exact_mod_cast hz, by linarith only [hu, exp_pos (b:ℝ)]⟩

/-- Uniformly over valid books, the number of headers is exponentially
smaller than the number of possible targets. -/
theorem header_count (q : Params) : ∀ᶠ b : ℕ in atTop, ∀ (B : Book), B.Valid q b →
    (((targets b).image (B.header b)).card : ℝ) ≤ exp (10*q.β*b) := by
  have hα : 0 < 101/100 * q.α := mul_pos (by norm_num) q.hα
  have ht : Tendsto (fun b : ℕ ↦ exp (101/100 * q.α * b)) atTop atTop :=
    tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop)
  filter_upwards [sites q, ht.eventually_ge_atTop 8] with b hs hb
  intro B v
  have w := v b (q.refl b)
  have hsub : (targets b).image (B.header b) ⊆
      range (B.C b) ×ˢ Ico (0:ℤ) ⌈7 * exp (101/100 * q.α * b)⌉ ×ˢ range (B.D (B.hi b - 1)) := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨header_low B b n,
      mem_product.mpr ⟨header_high w (hs B v) hn, mem_range.mpr (ZMod.val_lt _)⟩⟩
  have hc := (log_le_iff_le_exp (Nat.cast_pos.mpr (B.C_pos b))).mp w.lowHi
  have hd := header_digit w (Nat.sub_le (B.hi b) 1)
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [card_product, card_product, card_range, card_range, Nat.cast_mul, Nat.cast_mul]
  refine (mul_le_mul hc (mul_le_mul (height_card hb) hd (Nat.cast_nonneg _) (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  unfold Params.α
  linarith only [mul_nonneg q.hb.le (Nat.cast_nonneg (α := ℝ) b)]

end Erdos66.Book
