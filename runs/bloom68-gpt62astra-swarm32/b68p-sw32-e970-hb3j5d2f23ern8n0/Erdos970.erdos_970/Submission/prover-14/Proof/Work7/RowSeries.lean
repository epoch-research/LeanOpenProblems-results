import Submission.Proof.Work13.Cofactor

/-!
# Summing a physical row over the integer lattice

For a weight vanishing outside `(0,1)`, the row sum at scale `X` is the sum over
all lattice points `b + d*j`, with no normalization of the representative `b`.
-/

set_option autoImplicit false

namespace Smooth7

open Finset

/-- A divisibility test with residue `b` gives the canonical physical row at `-b`.
Only the tests at natural offsets are needed. -/
theorem row_eq_of_dvd_iff_modEq {A b : ℤ} {d : ℕ} (X : ℕ)
    (h : ∀ n : ℕ, (d : ℤ) ∣ A + n ↔ (n : ℤ) ≡ b [ZMOD (d : ℤ)]) :
    Cof13.row A X d = Cof13.row (-b) X d := by
  ext n
  simp only [Cof13.mem_row, h]
  rw [Int.modEq_comm, Int.modEq_iff_dvd, sub_eq_neg_add]

/-- The row sum of a weight vanishing off `(0,1)` equals its full lattice series.
The same statement applies to complex and real weights: the series has finite support. -/
theorem sum_row_eq_tsum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {X d : ℕ} (hX : 0 < X) (hd : 0 < d) (b : ℤ) (f : ℝ → E)
    (hf : ∀ x ∉ Set.Ioo (0 : ℝ) 1, f x = 0) :
    ∑ n ∈ Cof13.row (-b) X d, f ((n : ℝ) / X) =
      ∑' j : ℤ, f (((b : ℝ) + (d : ℝ) * j) / X) := by
  let q (n : ℕ) : ℤ := (-b + n) / d
  have recover (n : ℕ) (hn : n ∈ Cof13.row (-b) X d) : b + (d : ℤ) * q n = n := by
    simp only [q, Int.mul_ediv_cancel' ((Cof13.mem_row ..).mp hn).2.2, add_neg_cancel_left]
  have hinj : Set.InjOn q (Cof13.row (-b) X d : Set ℕ) := by
    intro m hm n hn heq
    have he := recover m hm
    rw [heq, recover n hn] at he
    exact Int.natCast_inj.mp he.symm
  rw [tsum_eq_sum (s := (Cof13.row (-b) X d).image q)]
  · rw [sum_image hinj]
    refine sum_congr rfl fun n hn => ?_
    rw [show (b : ℝ) + (d : ℝ) * q n = (n : ℝ) by exact_mod_cast recover n hn]
  · intro j hj
    apply hf
    intro h
    let z : ℤ := b + (d : ℤ) * j
    have hz : (z : ℝ) / X ∈ Set.Ioo (0 : ℝ) 1 := by simpa [z] using h
    have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
    have hz₀ : 0 < z := by exact_mod_cast (div_pos_iff_of_pos_right hXR).mp hz.1
    have hzX : z < X := by exact_mod_cast (div_lt_one hXR).mp hz.2
    have hcast := Int.toNat_of_nonneg hz₀.le
    apply hj
    refine mem_image.mpr ⟨z.toNat, (Cof13.mem_row ..).mpr ⟨by omega, by omega, ?_⟩, ?_⟩
    · rw [hcast]; simp [z]
    · simp only [q, hcast]
      simp [z, hd.ne']

/-- Use a residue test at a signed origin directly, without changing the weight. -/
theorem sum_row_eq_tsum_of_dvd_iff_modEq {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {A b : ℤ} {X d : ℕ} (hX : 0 < X) (hd : 0 < d)
    (h : ∀ n : ℤ, (d : ℤ) ∣ A + n ↔ n ≡ b [ZMOD (d : ℤ)]) (f : ℝ → E)
    (hf : ∀ x ∉ Set.Ioo (0 : ℝ) 1, f x = 0) :
    ∑ n ∈ Cof13.row A X d, f ((n : ℝ) / X) =
      ∑' j : ℤ, f (((b : ℝ) + (d : ℝ) * j) / X) := by
  rw [row_eq_of_dvd_iff_modEq X (fun n => h n)]
  exact sum_row_eq_tsum hX hd b f hf

end Smooth7
