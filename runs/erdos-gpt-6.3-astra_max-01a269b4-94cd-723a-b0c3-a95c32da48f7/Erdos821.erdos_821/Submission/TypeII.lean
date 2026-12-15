import Submission.Hyper

/-! From dyadic hyperbolic strips to the full Type II sum. -/
noncomputable section
namespace E821.Frame
open Finset Real
open scoped Classical
variable {a : Frame} {D : Finset ℕ}

private lemma rough_mul_iff (Y n m : ℕ) : rough Y (n*m) ↔ rough Y n ∧ rough Y m := by
  constructor
  · rintro ⟨h, hr⟩
    exact ⟨⟨Nat.pos_of_mul_pos_right h, fun p hp hy hd => hr p hp hy (dvd_mul_of_dvd_left hd _)⟩,
      ⟨Nat.pos_of_mul_pos_left h, fun p hp hy hd => hr p hp hy (dvd_mul_of_dvd_right hd _)⟩⟩
  · rintro ⟨hn, hm⟩
    exact ⟨Nat.mul_pos hn.1 hm.1, fun p hp hy hd =>
      (hp.dvd_mul.mp hd).elim (hn.2 p hp hy) (hm.2 p hp hy)⟩

private def clipII (a : Frame) (α : ℕ → ℝ) (n : ℕ) :=
  if n ∈ Ioc a.U a.X then α n else 0

private lemma small_clipII {α : ℕ → ℝ} (ha : a.fit α) (N : ℕ) : a.Small N (a.clipII α) := by
  intro n _
  rw [clipII]
  split
  · exact ha n ‹_›
  · rw [abs_zero]
    exact mul_nonneg a.kr.le (tau_nonneg n)

/-- Each rough integer in the interval occurs in exactly one pool. -/
private lemma sum_rough_dyads (a : Frame) (f : ℕ → ℝ) :
    (∑ n ∈ (Ioc a.U a.X).filter (rough a.Y), f n) =
      ∑ N ∈ dyads a.K, ∑ n ∈ a.pool N, if n ∈ Ioc a.U a.X then f n else 0 := by
  calc
    _ = ∑ n ∈ Ioc a.U a.X, ∑ N ∈ dyads a.K, if n ∈ a.pool N then f n else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hu, hx⟩ := mem_Ioc.mp hn
      obtain ⟨N, ⟨hN, hd⟩, uniq⟩ := dyads_unique a.K n (Nat.zero_lt_of_lt hu) (hx.trans_lt a.xk)
      rw [sum_eq_single_of_mem N hN]
      · simp only [pool, mem_filter, hd, true_and]
      · exact fun M hM hne => if_neg fun hm => hne (uniq M ⟨hM, a.pool_dy _ hm⟩)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun N _ => ?_
      rw [sum_ite_mem, sum_ite_mem, inter_comm]

private lemma wide_dyads (a : Frame) (D : Finset ℕ) (α β : ℕ → ℝ) :
    a.wide D α β = ∑ N ∈ dyads a.K, ∑ M ∈ dyads a.K, ∑ n ∈ a.pool N, ∑ m ∈ a.pool M,
      if n*m ∈ a.zone then a.clipII α n * a.clipII β m * a.delta D (n*m) else 0 := by
  calc
    _ = ∑ n ∈ (Ioc a.U a.X).filter (rough a.Y), ∑ m ∈ (Ioc a.U a.X).filter (rough a.Y),
        if n*m ∈ a.zone then α n * β m * a.delta D (n*m) else 0 := by
      rw [wide, sum_filter]
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : rough a.Y n
      · rw [if_pos hn, sum_filter]
        refine sum_congr rfl fun m _ => ?_
        by_cases hm : rough a.Y m <;> simp [patch, rough_mul_iff, hn, hm]
      · simp [patch, rough_mul_iff, hn]
    _ = _ := by
      simp_rw [sum_rough_dyads a]
      refine sum_congr rfl fun N _ => ?_
      rw [sum_comm (s := dyads a.K)]
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : n ∈ Ioc a.U a.X
      · rw [if_pos hn]
        refine sum_congr rfl fun M _ => sum_congr rfl fun m _ => ?_
        by_cases hm : m ∈ Ioc a.U a.X <;> simp [clipII, hn, hm]
      · simp [clipII, hn]

/-- A pair surviving both coordinate cutoffs and the product cutoff lies in a tile. -/
private lemma tile_of_zone {N M n m : ℕ} (hN : N ∈ dyads a.K) (hM : M ∈ dyads a.K)
    (hn : n ∈ a.pool N) (hm : m ∈ a.pool M) (hun : n ∈ Ioc a.U a.X)
    (hum : m ∈ Ioc a.U a.X) (hz : n*m ∈ a.zone) : a.Tile N M := by
  obtain ⟨hnl, hnu⟩ := mem_Ico.mp (a.pool_dy _ hn)
  obtain ⟨hml, hmu⟩ := mem_Ico.mp (a.pool_dy _ hm)
  obtain ⟨hl, hu⟩ := mem_Ico.mp hz
  refine ⟨hN, hM, ?_, (Nat.mul_le_mul hnl hml).trans hu.le,
    ((mem_Ioc.mp hun).1.trans hnu).le, ((mem_Ioc.mp hum).1.trans hmu).le⟩
  have h : a.X / 16 < 4 * (N*M) := calc
    _ ≤ n*m := hl
    _ < 2*N*(2*M) := Nat.mul_lt_mul_of_lt_of_lt hnu hmu
    _ = 4 * (N*M) := by ring
  rw [mul_assoc]
  omega

/-- The full Type II bound, summing the hyperbolic estimate over at most `K²` boxes. -/
theorem typeII (hD : a.Arrange D) (α β : ℕ → ℝ) (ha : a.fit α) (hb : a.fit β) :
    |a.wide D α β| ≤ (a.X:ℝ)/a.K^200 := by
  have hk := a.kr
  have hx := a.xpos
  rw [wide_dyads, ← sum_product']
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ ((a.X:ℝ)/a.K^230) ?_).trans ?_)
  · rintro ⟨N, M⟩ hp
    obtain ⟨hN, hM⟩ := mem_product.mp hp
    by_cases s : a.Tile N M
    · exact hyper hD s _ _ (small_clipII ha N) (small_clipII hb M)
    rw [sum_eq_zero, abs_zero]
    · positivity
    intro n hn
    refine sum_eq_zero fun m hm => ?_
    by_cases hun : n ∈ Ioc a.U a.X
    · by_cases hum : m ∈ Ioc a.U a.X
      · exact if_neg fun hz => s (tile_of_zone hN hM hn hm hun hum hz)
      · simp [clipII, hum]
    · simp [clipII, hun]
  · rw [nsmul_eq_mul, card_product]
    have hcard := Nat.mul_le_mul (dyads_card a.K) (dyads_card a.K)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans ?_
    rw [Nat.cast_mul]
    grow [a.k2]

end E821.Frame
