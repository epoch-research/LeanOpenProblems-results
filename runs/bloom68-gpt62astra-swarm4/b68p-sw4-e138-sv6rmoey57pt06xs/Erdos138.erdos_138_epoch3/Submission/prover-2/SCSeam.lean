import Mathlib

/-!
# A seam detector for a slow clock

At scale `j` take the fractions of `n / 2^j` for `-2k ≤ n ≤ 2k`.
One extra cut at `1/2` distinguishes the two sides of the seam. If the
trajectory wraps, every sample is within `k * |h|` of the crossed integer.
At a scale with `1 ≤ |h| * 2^j < 2` this takes fewer than `2k` mesh steps,
while two distinct samples on the same side are at least one mesh step apart.
-/

namespace SC138

noncomputable section

/-- Dyadic seam cuts down to resolution `1 / 2^J`, all reduced modulo one. -/
def slowClockCutsAt (k J : ℕ) : Finset ℝ :=
  insert (1 / 2 : ℝ) <|
    (Finset.range (J + 1) ×ˢ Finset.Icc (-(2 * (k : ℤ))) (2 * (k : ℤ))).image
      (fun r : ℕ × ℤ => Int.fract ((r.2 : ℝ) / (2 : ℝ) ^ r.1))

/-- Canonical cuts for denominator `p`, using the ceiling binary logarithm. -/
def slowClockCuts (k p : ℕ) : Finset ℝ := slowClockCutsAt k (Nat.clog 2 p)

theorem slowClockCutsAt_card_le (k J : ℕ) :
    (slowClockCutsAt k J).card ≤ (4 * k + 1) * (J + 1) + 1 := by
  have hI : (Finset.Icc (-(2 * (k : ℤ))) (2 * (k : ℤ))).card = 4 * k + 1 := by
    rw [Int.card_Icc]; omega
  unfold slowClockCutsAt
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_product, Finset.card_range, hI, Nat.mul_comm])

theorem slowClockCuts_card_le (k p : ℕ) :
    (slowClockCuts k p).card ≤ (4 * k + 1) * (Nat.clog 2 p + 1) + 1 :=
  slowClockCutsAt_card_le _ _

/-- The canonical family also obeys the explicit-depth bound for *any* upper bound `2^J`. -/
theorem slowClockCuts_card_le_of_le_pow {k p J : ℕ} (hpJ : p ≤ 2 ^ J) :
    (slowClockCuts k p).card ≤ (4 * k + 1) * (J + 1) + 1 := by
  have hJ : Nat.clog 2 p ≤ J := Nat.clog_le_of_le_pow hpJ
  exact (slowClockCuts_card_le _ _).trans (by gcongr)

/-- The uniform size estimate in the form `C*(k+1)*(J+1)+C`, with `C = 4`. -/
theorem slowClockCuts_card_bound {k p J : ℕ} (hpJ : p ≤ 2 ^ J) :
    (slowClockCuts k p).card ≤ 4 * (k + 1) * (J + 1) + 4 := by
  apply (slowClockCuts_card_le_of_le_pow hpJ).trans
  have h : 4 * k + 1 ≤ 4 * (k + 1) := by omega
  exact Nat.add_le_add (Nat.mul_le_mul_right (J + 1) h) (by decide)

/-- In particular, for a fixed natural base `B` the cut count is quadratic in `k`
throughout the range `p ≤ B^(2*k)`. -/
theorem slowClockCuts_card_le_of_le_base_pow {k p B : ℕ} (hpB : p ≤ B ^ (2 * k)) :
    (slowClockCuts k p).card ≤ (4 * k + 1) * (Nat.clog 2 B * (2 * k) + 1) + 1 := by
  apply slowClockCuts_card_le_of_le_pow
  rw [pow_mul]
  exact hpB.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) B) _)

theorem slowClockCutsAt_mem_Ico {k J : ℕ} {c : ℝ} (hc : c ∈ slowClockCutsAt k J) :
    c ∈ Set.Ico (0 : ℝ) 1 := by
  rcases Finset.mem_insert.mp hc with rfl | h
  · constructor <;> norm_num
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private theorem mesh_mem {k J j : ℕ} {n : ℤ} (hj : j ≤ J)
    (hlo : -(2 * (k : ℤ)) ≤ n) (hhi : n ≤ 2 * (k : ℤ)) :
    Int.fract ((n : ℝ) / (2 : ℝ) ^ j) ∈ slowClockCutsAt k J := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨(j, n), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩, rfl⟩

private abbrev seamRank (S : Finset ℝ) (x : ℝ) : ℕ := (S.filter (· ≤ x)).card

private theorem rank_lt_of_cut {S : Finset ℝ} {x c y : ℝ} (hc : c ∈ S) (hx : x < c) (hy : c ≤ y) :
    seamRank S x < seamRank S y := by
  apply Finset.card_lt_card
  have hsub : S.filter (· ≤ x) ⊆ S.filter (· ≤ y) := by
    intro a ha
    obtain ⟨haS, hax⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨haS, hax.trans (hx.le.trans hy)⟩
  exact (Finset.ssubset_iff_of_subset hsub).mpr
    ⟨c, Finset.mem_filter.mpr ⟨hc, hy⟩, fun h => hx.not_ge (Finset.mem_filter.mp h).2⟩

private theorem fract_negative {x : ℝ} (hlo : -1 ≤ x) (hhi : x < 0) :
    Int.fract x = x + 1 := by
  rw [← Int.fract_add_one x]
  exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

/-- Separation in signed coordinates around the seam, at a single mesh scale. -/
private theorem mesh_separates {k J j : ℕ} (hj : j ≤ J) {x y : ℝ}
    (hx : -(1 / 4 : ℝ) < x) (hy : y < 1 / 4)
    (hgap : x * 2 ^ j + 1 ≤ y * 2 ^ j) (hb : |y * 2 ^ j| ≤ 2 * (k : ℝ)) :
    seamRank (slowClockCutsAt k J) (Int.fract x) ≠ seamRank (slowClockCutsAt k J) (Int.fract y) := by
  let s := (2 : ℝ) ^ j
  let n := ⌊y * s⌋
  let w := (n : ℝ) / s
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨hlo, hhi⟩ := abs_le.mp hb
  have hnlo : -(2 * (k : ℤ)) ≤ n := Int.le_floor.mpr (by push_cast; exact hlo)
  have hnhi : n ≤ 2 * (k : ℤ) := by
    have h : (n : ℝ) ≤ 2 * (k : ℝ) := (Int.floor_le (y * s)).trans hhi
    exact_mod_cast h
  have hw : Int.fract w ∈ slowClockCutsAt k J := mesh_mem hj hnlo hnhi
  change x * s + 1 ≤ y * s at hgap
  have hxw : x < w := (lt_div_iff₀ hs).mpr (by linarith only [hgap, Int.lt_floor_add_one (y * s)])
  have hwy : w ≤ y := (div_le_iff₀ hs).mpr (Int.floor_le _)
  by_cases hxneg : x < 0
  · have fx := fract_negative (by linarith : -1 ≤ x) hxneg
    by_cases hyneg : y < 0
    · have fw := fract_negative (by linarith : -1 ≤ w) (hwy.trans_lt hyneg)
      have fy := fract_negative (by linarith : -1 ≤ y) hyneg
      exact (rank_lt_of_cut hw (by rw [fx, fw]; linarith) (by rw [fw, fy]; linarith)).ne
    · have fy := Int.fract_eq_self.mpr ⟨le_of_not_gt hyneg, (by linarith : y < 1)⟩
      have hmid : (1 / 2 : ℝ) ∈ slowClockCutsAt k J := Finset.mem_insert_self _ _
      exact (rank_lt_of_cut hmid (by rw [fy]; linarith) (by rw [fx]; linarith)).ne'
  · have hx0 := le_of_not_gt hxneg
    have fx := Int.fract_eq_self.mpr ⟨hx0, (by linarith : x < 1)⟩
    have fw := Int.fract_eq_self.mpr ⟨hx0.trans hxw.le, (by linarith : w < 1)⟩
    have fy := Int.fract_eq_self.mpr ⟨(hx0.trans hxw.le).trans hwy, (by linarith : y < 1)⟩
    exact (rank_lt_of_cut hw (by rwa [fx, fw]) (by rwa [fw, fy])).ne

private theorem choose_mesh {d : ℝ} (hd : d < 2) (J : ℕ) (hJ : 1 ≤ d * 2 ^ J) :
    ∃ j ≤ J, 1 ≤ d * 2 ^ j ∧ d * 2 ^ j < 2 := by
  induction J with
  | zero => exact ⟨0, le_rfl, hJ, by simpa using hd⟩
  | succ J ih =>
    by_cases h : 1 ≤ d * 2 ^ J
    · obtain ⟨j, hj, hlo, hhi⟩ := ih h
      exact ⟨j, hj.trans (Nat.le_succ _), hlo, hhi⟩
    · exact ⟨J + 1, le_rfl, hJ, by rw [pow_succ, ← mul_assoc]; linarith⟩

private theorem unfract_grid {p : ℕ} {y : ℝ} (hg : ∃ a : ℤ, (p : ℝ) * Int.fract y = a) :
    ∃ b : ℤ, (p : ℝ) * y = b := by
  obtain ⟨a, ha⟩ := hg
  refine ⟨a + (p : ℤ) * ⌊y⌋, ?_⟩
  push_cast
  rw [← ha, ← mul_add, Int.fract_add_floor]

/-- Consecutive sampled grid points force every nonzero step to have size at least `1/p`. -/
private theorem grid_step {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) {y0 h : ℝ} (hne : h ≠ 0)
    (hg : ∀ t : Fin k, ∃ a : ℤ, (p : ℝ) * Int.fract (y0 + (t : ℝ) * h) = a) :
    1 ≤ (p : ℝ) * |h| := by
  obtain ⟨a, ha⟩ := unfract_grid (hg ⟨0, by omega⟩)
  obtain ⟨b, hb⟩ := unfract_grid (hg ⟨1, by omega⟩)
  simp only [Nat.cast_zero, zero_mul, add_zero] at ha
  simp only [Nat.cast_one, one_mul] at hb
  have hab : (p : ℝ) * h = ((b - a : ℤ) : ℝ) := by
    push_cast; linarith only [ha, hb]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : b - a ≠ 0 := Int.cast_ne_zero.mp (hab ▸ mul_ne_zero hp0 hne)
  have h₁ : (1 : ℝ) ≤ |((b - a : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rwa [← hab, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)] at h₁

private theorem time_diff_le {k : ℕ} (u v : Fin k) : |(u : ℝ) - (v : ℝ)| ≤ (k : ℝ) := by
  have hu : (u : ℝ) ≤ k := by exact_mod_cast u.isLt.le
  have hv : (v : ℝ) ≤ k := by exact_mod_cast v.isLt.le
  exact abs_le.mpr ⟨by linarith [show 0 ≤ (u : ℝ) by positivity],
    by linarith [show 0 ≤ (v : ℝ) by positivity]⟩

private theorem time_diff_ge {k : ℕ} {u v : Fin k} (huv : u ≠ v) : 1 ≤ |(u : ℝ) - (v : ℝ)| := by
  have h : (u.val : ℤ) - v.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne huv)
  exact_mod_cast Int.one_le_abs h

/-- A wrap brackets an integer between two samples. The diameter bound then places
*every* sample in a short interval around that same integer. -/
private theorem exists_seam {k : ℕ} (hk : 0 < k) {y0 h : ℝ} (hy0 : 0 ≤ y0) (hy1 : y0 < 1)
    (hw : ¬ ∀ t : Fin k, Int.fract (y0 + (t : ℝ) * h) = y0 + (t : ℝ) * h) :
    ∃ c : ℤ, ∀ t : Fin k, |y0 + (t : ℝ) * h - (c : ℝ)| ≤ (k : ℝ) * |h| := by
  let f (t : Fin k) := y0 + (t : ℝ) * h
  let o : Fin k := ⟨0, hk⟩
  have ho : f o = y0 := by simp [f, o]
  have hD (u v : Fin k) : |f u - f v| ≤ (k : ℝ) * |h| := by
    rw [show f u - f v = ((u : ℝ) - (v : ℝ)) * h by dsimp [f]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (time_diff_le u v) (abs_nonneg h)
  have bracket (c : ℤ) (a b : Fin k) (ha : f a ≤ c) (hb : (c : ℝ) ≤ f b) (t : Fin k) :
      |f t - (c : ℝ)| ≤ (k : ℝ) * |h| :=
    abs_le.mpr ⟨by linarith only [(abs_le.mp (hD t b)).1, hb],
      by linarith only [(abs_le.mp (hD t a)).2, ha]⟩
  obtain ⟨b, hb⟩ := Classical.not_forall.mp hw
  change Int.fract (f b) ≠ f b at hb
  by_cases hb0 : f b < 0
  · exact ⟨0, bracket 0 b o (by simpa using hb0.le) (by simpa [ho] using hy0)⟩
  · have hb1 : 1 ≤ f b := le_of_not_gt (fun hl => hb (Int.fract_eq_self.mpr ⟨le_of_not_gt hb0, hl⟩))
    exact ⟨1, bracket 1 o b (by simpa [ho] using hy1.le) (by simpa using hb1)⟩

private theorem injective_near_seam {k J j : ℕ} {y0 h : ℝ} (hj : j ≤ J)
    (hlo : 1 ≤ |h| * 2 ^ j) (hhi : |h| * 2 ^ j < 2) (hslow : (k : ℝ) * |h| < 1 / 4)
    (c : ℤ) (hc : ∀ t : Fin k, |y0 + (t : ℝ) * h - (c : ℝ)| ≤ (k : ℝ) * |h|) :
    Function.Injective (fun t : Fin k => seamRank (slowClockCutsAt k J) (Int.fract (y0 + (t : ℝ) * h))) := by
  let s := (2 : ℝ) ^ j
  let z (t : Fin k) := y0 + (t : ℝ) * h - (c : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsmall (t : Fin k) : |z t| < 1 / 4 := (hc t).trans_lt hslow
  have hbox (t : Fin k) : |z t * s| ≤ 2 * (k : ℝ) := calc
    |z t * s| = |z t| * s := by rw [abs_mul, abs_of_pos hs]
    _ ≤ ((k : ℝ) * |h|) * s := mul_le_mul_of_nonneg_right (hc t) hs.le
    _ = (k : ℝ) * (|h| * s) := mul_assoc _ _ _
    _ ≤ (k : ℝ) * 2 := mul_le_mul_of_nonneg_left hhi.le (Nat.cast_nonneg k)
    _ = 2 * (k : ℝ) := mul_comm _ _
  intro u v he
  by_contra huv
  have he' : seamRank (slowClockCutsAt k J) (Int.fract (z u)) =
      seamRank (slowClockCutsAt k J) (Int.fract (z v)) := by
    simpa only [z, Int.fract_sub_intCast] using he
  have hstep : |h| ≤ |z u - z v| := by
    rw [show z u - z v = ((u : ℝ) - (v : ℝ)) * h by dsimp [z]; ring, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg h) (time_diff_ge huv)
  have hgap : 1 ≤ |(z u - z v) * s| := by
    rw [abs_mul, abs_of_pos hs]
    exact hlo.trans (mul_le_mul_of_nonneg_right hstep hs.le)
  rcases le_abs.mp hgap with hpos | hneg
  · have hg : z v * s + 1 ≤ z u * s := by linarith only [hpos]
    exact mesh_separates hj (abs_lt.mp (hsmall v)).1 (abs_lt.mp (hsmall u)).2 hg (hbox u) he'.symm
  · have hg : z u * s + 1 ≤ z v * s := by linarith only [hneg]
    exact mesh_separates hj (abs_lt.mp (hsmall u)).1 (abs_lt.mp (hsmall v)).2 hg (hbox v) he'

/-- Explicit-depth detector: for any `p ≤ 2^J`, a slow grid trajectory is either its
original real affine lift at every sample, or has pairwise distinct cut tags. -/
theorem slowClock_affine_or_injective_at {k p J : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) (hpJ : p ≤ 2 ^ J)
    {y0 h : ℝ} (hy0 : 0 ≤ y0) (hy1 : y0 < 1) (hslow : (k : ℝ) * |h| < 1 / 4)
    (hgrid : ∀ t : Fin k, ∃ a : ℤ, (p : ℝ) * Int.fract (y0 + (t : ℝ) * h) = a) :
    (∀ t : Fin k, Int.fract (y0 + (t : ℝ) * h) = y0 + (t : ℝ) * h) ∨
    Function.Injective (fun t : Fin k =>
      ((slowClockCutsAt k J).filter (· ≤ Int.fract (y0 + (t : ℝ) * h))).card) := by
  by_cases hA : ∀ t : Fin k, Int.fract (y0 + (t : ℝ) * h) = y0 + (t : ℝ) * h
  · exact Or.inl hA
  right
  have hne : h ≠ 0 := by
    rintro rfl
    exact hA (fun t => by simpa only [mul_zero, add_zero] using Int.fract_eq_self.mpr ⟨hy0, hy1⟩)
  have hJ : 1 ≤ |h| * (2 : ℝ) ^ J := calc
    1 ≤ (p : ℝ) * |h| := grid_step hk hp hne hgrid
    _ = |h| * p := mul_comm _ _
    _ ≤ |h| * (2 : ℝ) ^ J := mul_le_mul_of_nonneg_left (by exact_mod_cast hpJ) (abs_nonneg h)
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hd : |h| < 2 := by linarith only [le_mul_of_one_le_left (abs_nonneg h) hk1, hslow]
  obtain ⟨j, hj, hlo, hhi⟩ := choose_mesh hd J hJ
  obtain ⟨c, hc⟩ := exists_seam (by omega : 0 < k) hy0 hy1 hA
  exact injective_near_seam hj hlo hhi hslow c hc

/-- Slow-clock seam detector with the canonical cuts depending only on `k` and `p`.
See `slowClockCuts_card_le` for their size. -/
theorem slowClock_affine_or_injective {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p)
    {y0 h : ℝ} (hy0 : 0 ≤ y0) (hy1 : y0 < 1) (hslow : (k : ℝ) * |h| < 1 / 4)
    (hgrid : ∀ t : Fin k, ∃ a : ℤ, (p : ℝ) * Int.fract (y0 + (t : ℝ) * h) = a) :
    (∀ t : Fin k, Int.fract (y0 + (t : ℝ) * h) = y0 + (t : ℝ) * h) ∨
    Function.Injective (fun t : Fin k =>
      ((slowClockCuts k p).filter (· ≤ Int.fract (y0 + (t : ℝ) * h))).card) :=
  slowClock_affine_or_injective_at hk hp (Nat.le_pow_clog (by decide) p) hy0 hy1 hslow hgrid

end

end SC138
