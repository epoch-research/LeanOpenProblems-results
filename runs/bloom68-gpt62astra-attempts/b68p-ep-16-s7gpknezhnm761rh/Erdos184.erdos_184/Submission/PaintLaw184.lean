import Submission.Label184

/-! The common five-color law and the failure estimate for one palette list. -/
namespace EG184.Painting

noncomputable section
open Finset Label184
set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096

abbrev bias : ℝ := 1 / 10^12

def colors : Law (Fin 5) := Examples.coreLaw (1 / 10^12) (by norm_num) (by norm_num)

abbrev paintLaw (V : Type*) [Fintype V] : Law (V → Fin 5) := Law.pi (fun _ : V => colors)

theorem mass_zero : colors.mass 0 = bias := by norm_num [colors, Examples.coreLaw, Law.ofRat, bias]

theorem mass_other {i : Fin 5} (hi : i ≠ 0) : colors.mass i = (1 - bias) / 4 := by
  norm_num [colors, Examples.coreLaw, Law.ofRat, bias, hi]

theorem mass_ge_bias (i : Fin 5) : bias ≤ colors.mass i := by
  by_cases h : i = 0
  · simp [h, mass_zero]
  · rw [mass_other h]; norm_num [bias]

/-- A common (deliberately loose) exponential bound for all tests. -/
def decay (t : ℕ) : ℝ := Real.exp (-((t : ℝ)^200 / 10^26))

theorem prob_mono {Ω : Type*} [Fintype Ω] (p : Law Ω) {B C : Ω → Prop}
    (h : ∀ x, B x → C x) : p.prob B ≤ p.prob C := by
  apply p.mean_mono
  intro x
  by_cases hb : B x
  · simp [hb, h x hb]
  · by_cases hc : C x <;> simp [hb, hc]

def ListGood {V : Type*} (s : Finset V) (i : Fin 5) (x : V → Fin 5) : Prop :=
  colors.mass i * s.card / 2 ≤ (paletteCount s (fun _ y => y = i) x : ℝ)

/-- Keeping half of the expected count has exponentially small failure probability,
including for the much rarer active color. -/
theorem list_tail {V : Type*} [Fintype V] {t : ℕ} (ht : 0 < t) (s : Finset V)
    (hs : t^200 ≤ s.card) (i : Fin 5) :
    (paintLaw V).prob (fun x => ¬ ListGood s i x) ≤ decay t := by
  let q := colors.mass i
  let n : ℝ := s.card
  have hq : 0 ≤ q := colors.nonneg i
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (pow_pos ht 200).trans_le hs
  have h := palette_lowerTail (fun _ : V => colors) s (fun _ y => y = i)
    (ε := q * n / 2) (by positivity)
  simp only [Law.prob_eq_mass, sum_const, nsmul_eq_mul] at h
  apply (prob_mono _ (C := fun x => q*n/2 ≤ n*q - paletteCount s (fun _ y => y = i) x) ?_).trans
    (h.trans (Real.exp_le_exp.mpr ?_))
  · intro x hx
    change ¬ q*n/2 ≤ (paletteCount s (fun _ y => y = i) x : ℝ) at hx
    change q*n/2 ≤ n*q - (paletteCount s (fun _ y => y = i) x : ℝ)
    linarith only [lt_of_not_ge hx]
  · change -2 * (q*n/2)^2 / n ≤ -((t : ℝ)^200 / 10^26)
    have hc : (1 / 10^26 : ℝ) ≤ q^2/2 := calc
      _ ≤ bias^2/2 := by norm_num [bias]
      _ ≤ _ := by gcongr; exact mass_ge_bias i
    have hd : (t : ℝ)^200 ≤ n := by dsimp [n]; exact_mod_cast hs
    have hm := mul_le_mul hc hd (by positivity) (by positivity)
    calc
      _ = -(q^2/2 * n) := by field_simp
      _ ≤ _ := by linarith only [hm]

end
end EG184.Painting
