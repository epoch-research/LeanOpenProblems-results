import Submission.Rigidity713.DenseCounts

/-! # Simultaneous control of degrees and missing joins

At a vertex we charge the squared deviation of its degree from `r = √n`
plus its number of omitted points. The second moment in the two charges
cancels, so their sum is determined by the degree sum alone.
-/

open Finset SimpleGraph
open scoped Classical

namespace Rigidity713.Dense

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- Nonnegative local error; its two terms have the same scale. -/
noncomputable def energy (r : ℝ) (a : Fin n) : ℝ :=
  ((G.degree a : ℝ) - r)^2 + (omitted G a).card

theorem energy_nonneg (r : ℝ) (a : Fin n) : 0 ≤ energy G r a := by
  unfold energy; positivity

theorem energy_identity (hl : Linear G) {r : ℝ} (hr : r^2 = n) :
    ∑ a, energy G r a = 2 * (n : ℝ)^2 - (2*r - 1) * ∑ a, (G.degree a : ℝ) := by
  have hc : (∑ a, ((omitted G a).card : ℝ)) + (∑ a, (G.degree a : ℝ)^2) =
      (n : ℝ)^2 + ∑ a, (G.degree a : ℝ) := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using second_moment_count G hl)
  simp only [energy, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hr]
  linarith only [hc]

/-- The density hypothesis in degree-sum units. -/
theorem volume_lower
    (he : ((10 : ℝ)^120 - 1) * n * Real.sqrt n ≤ (10 : ℝ)^120 * 2 * G.edgeFinset.card) :
    (1 - 1e-120) * n * Real.sqrt n ≤ ∑ a, (G.degree a : ℝ) := by
  have hd : ∑ a, (G.degree a : ℝ) = 2 * G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  linarith only [hd, he]

theorem sqrt_lower (hn : 10^120 ≤ n) : (10 : ℝ)^60 ≤ Real.sqrt n := by
  apply Real.le_sqrt_of_sq_le
  calc
    _ = (10 : ℝ)^120 := by norm_num
    _ ≤ _ := by exact_mod_cast hn

/-- The finite-size term is of order `n*r`; even with that term, the total
error is well below the cutoff used to discard bad vertices. -/
theorem sum_energy_le (hl : Linear G) {r : ℝ} (hr : 10^60 ≤ r) (h2 : r^2 = n)
    (he : (1 - 1e-120) * n * r ≤ ∑ a, (G.degree a : ℝ)) :
    ∑ a, energy G r a ≤ 1e-50 * (n : ℝ)^2 := by
  rw [energy_identity G hl h2]
  have hr₀ : 0 ≤ r := by linarith only [hr]
  have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*r - 1 by linarith only [hr])
  have hnrr : (n : ℝ)*r^2 = (n : ℝ)^2 := by rw [h2, pow_two]
  have hnr := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr₀
  have hsmall : (n : ℝ)*r ≤ 1e-60*(n : ℝ)^2 := by
    have h := mul_nonneg (show 0 ≤ 1e-60*r - 1 by linarith only [hr]) hnr
    linarith only [h, hnrr]
  linarith only [hm, hnrr, hsmall, sq_nonneg (n : ℝ), hnr]

/-- The cutoff `10⁻⁴⁸ n` gives relative degree error at most `10⁻²⁴`. -/
noncomputable def good (r : ℝ) : Finset (Fin n) :=
  univ.filter fun a => energy G r a ≤ 1e-48 * n

theorem good_bounds {r : ℝ} (hr₀ : 0 ≤ r) (h2 : r^2 = n) {a : Fin n}
    (ha : a ∈ good G r) :
    (G.degree a : ℝ) ≤ (1 + 1e-24)*r ∧ ((omitted G a).card : ℝ) ≤ 1e-48*n := by
  have he := (mem_filter.mp ha).2
  change ((G.degree a : ℝ) - r)^2 + (omitted G a).card ≤ 1e-48*n at he
  have hsq : ((G.degree a : ℝ)-r)^2 ≤ (1e-24*r)^2 := by
    linarith only [he, Nat.cast_nonneg (α := ℝ) (omitted G a).card, h2]
  have hd := (abs_le_of_sq_le_sq' hsq (by positivity)).2
  constructor
  · linarith only [hd]
  · linarith only [he, sq_nonneg ((G.degree a : ℝ)-r)]

/-- Markov bound for the number of excluded vertices. -/
theorem bad_card_le {r : ℝ} (hn : 0 < (n : ℝ))
    (hE : ∑ a, energy G r a ≤ 1e-50 * (n : ℝ)^2) :
    (((good G r)ᶜ.card : ℕ) : ℝ) ≤ 0.01*n := by
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < 1e-48*(n : ℝ))).mp
  calc
    _ = ∑ _a ∈ (good G r)ᶜ, (1e-48*(n : ℝ)) := by simp
    _ ≤ ∑ a ∈ (good G r)ᶜ, energy G r a := by
      apply sum_le_sum
      intro a ha
      exact le_of_not_ge (fun h => (mem_compl.mp ha) (mem_filter.mpr ⟨mem_univ _, h⟩))
    _ ≤ ∑ a, energy G r a := sum_le_univ_sum_of_nonneg (energy_nonneg G r)
    _ ≤ _ := hE.trans_eq (by ring)

/-- Bounding the *incidences* at excluded vertices is essential: merely
counting the excluded vertices would not exclude high-degree exceptions. -/
theorem bad_volume_le {r : ℝ} (hr : 0 < r) (h2 : r^2 = n)
    (hE : ∑ a, energy G r a ≤ 1e-50 * (n : ℝ)^2) :
    (∑ a ∈ (good G r)ᶜ, (G.degree a : ℝ)) ≤ 0.1*n*r := by
  have hn : 0 < (n : ℝ) := h2 ▸ sq_pos_of_pos hr
  have hc := bad_card_le G hn hE
  -- The pointwise quadratic majorant avoids a square root in Cauchy-Schwarz.
  have major (a : Fin n) : r * (G.degree a : ℝ) ≤ 2*n + energy G r a := by
    unfold energy
    linarith only [sq_nonneg ((G.degree a : ℝ) - 1.5*r), sq_nonneg r,
      Nat.cast_nonneg (α := ℝ) (omitted G a).card, h2]
  apply (mul_le_mul_iff_right₀ hr).mp
  calc
    _ = ∑ a ∈ (good G r)ᶜ, r * (G.degree a : ℝ) := mul_sum ..
    _ ≤ ∑ a ∈ (good G r)ᶜ, (2*(n : ℝ) + energy G r a) := sum_le_sum fun a _ => major a
    _ = ((good G r)ᶜ.card : ℝ)*(2*n) + ∑ a ∈ (good G r)ᶜ, energy G r a := by
      simp [sum_add_distrib]
    _ ≤ (0.01*n)*(2*n) + 1e-50*(n : ℝ)^2 := by
      apply add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
      exact (sum_le_univ_sum_of_nonneg (energy_nonneg G r)).trans hE
    _ ≤ _ := by
      have h : (n : ℝ)*r^2 = (n : ℝ)^2 := by rw [h2, pow_two]
      linarith only [h, sq_nonneg (n : ℝ)]

end Rigidity713.Dense
