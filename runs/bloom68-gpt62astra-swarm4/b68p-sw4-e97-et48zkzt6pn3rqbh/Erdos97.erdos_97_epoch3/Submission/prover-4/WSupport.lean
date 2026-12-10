import Submission.WData
import Submission.WSupportTables

/-! # Strict supporting functionals for the 168-point configuration

After multiplying the coordinates by `10¹⁴`, the uncertainty in each variable is at most
`10`. Each point coordinate has coefficient mass at most `4`, so the projection onto an
integer normal `(a,b)` has scaled error at most `40 * (|a| + |b|)`. The finite certificate
separates the center projections by strictly more than twice this error.
-/

namespace E97Cert
namespace SupportCert

private theorem variable_error (u : V)
    (hb : ∀ t, |u t - (center t : ℝ)| ≤ (radius : ℝ)) (t : Fin 56) :
    |100000000000000 * u t - (centerInt t : ℝ)| ≤ 10 := by
  calc
    _ = |(100000000000000 : ℝ) * (u t - (center t : ℝ))| := by
      congr 1
      norm_num [center]; ring
    _ ≤ 100000000000000 * (radius : ℝ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100000000000000)]
      exact mul_le_mul_of_nonneg_left (hb t) (by norm_num)
    _ = 10 := by norm_num [radius]

private theorem row_error (u : V) (hb : ∀ t, |u t - (center t : ℝ)| ≤ (radius : ℝ))
    (l : LForm) :
    |100000000000000 * val u l - (evalInt centerInt l : ℝ)| ≤ 10 * (massInt l : ℝ) := by
  induction l with
  | nil => simp [val, evalInt, massInt]
  | cons p l ih =>
    obtain ⟨a,t⟩ := p
    simp only [val, evalInt, massInt, Int.cast_add, Int.cast_mul, Int.cast_abs]
    rw [show (100000000000000 : ℝ) * (a * u t + val u l) -
            (a * (centerInt t : ℝ) + (evalInt centerInt l : ℝ)) =
          (a : ℝ) * (100000000000000 * u t - (centerInt t : ℝ)) +
            (100000000000000 * val u l - (evalInt centerInt l : ℝ)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, mul_add, mul_comm (10 : ℝ) |(a : ℝ)|]
    exact add_le_add (mul_le_mul_of_nonneg_left (variable_error u hb t) (abs_nonneg _)) ih

private theorem coord_error (u : V) (hb : ∀ t, |u t - (center t : ℝ)| ≤ (radius : ℝ))
    (l : LForm) (hm : massInt l ≤ 4) :
    |100000000000000 * val u l - (evalInt centerInt l : ℝ)| ≤ 40 := by
  have hm' : (massInt l : ℝ) ≤ 4 := by exact_mod_cast hm
  linarith only [row_error u hb l, hm']

private theorem projection_error (u : V) (hb : ∀ t, |u t - (center t : ℝ)| ≤ (radius : ℝ))
    (a b : ℤ) (k : Fin 168) (hx : massInt (xrow k) ≤ 4) (hy : massInt (yrow k) ≤ 4) :
    |100000000000000 * ((a : ℝ) * X u k + (b : ℝ) * Y u k) -
        ↑(a * evalInt centerInt (xrow k) + b * evalInt centerInt (yrow k))| ≤
      ↑(40 * (|a| + |b|) : ℤ) := by
  simp only [X, Y, Int.cast_add, Int.cast_mul, Int.cast_abs, Int.cast_ofNat]
  rw [show (100000000000000 : ℝ) * (a * val u (xrow k) + b * val u (yrow k)) -
          (a * (evalInt centerInt (xrow k) : ℝ) + b * (evalInt centerInt (yrow k) : ℝ)) =
        a * (100000000000000 * val u (xrow k) - (evalInt centerInt (xrow k) : ℝ)) +
        b * (100000000000000 * val u (yrow k) - (evalInt centerInt (yrow k) : ℝ)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add, mul_comm (40 : ℝ) |(a : ℝ)|, mul_comm (40 : ℝ) |(b : ℝ)|]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (coord_error u hb _ hx) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (coord_error u hb _ hy) (abs_nonneg _))

end SupportCert

open SupportCert in
/-- Every indexed vertex has a strict supporting linear functional throughout the box. -/
theorem exposed (u : V) (hb : ∀ t, |u t - (center t : ℝ)| ≤ (radius : ℝ)) (i : Fin 168) :
    ∃ a b : ℝ, ∀ j : Fin 168, j ≠ i →
      a * X u j + b * Y u j < a * X u i + b * Y u i := by
  obtain ⟨a, b, gap⟩ := center_gap i
  refine ⟨(a : ℝ), (b : ℝ), ?_⟩
  intro j hji
  have herr (k : Fin 168) :
      |100000000000000 * ((a : ℝ) * X u k + (b : ℝ) * Y u k) - (centerScore a b k : ℝ)| ≤
        (allowance a b : ℝ) :=
    projection_error u hb a b k (mass_bound k).1 (mass_bound k).2
  have hsep : (centerScore a b j : ℝ) + (allowance a b : ℝ) <
      (centerScore a b i : ℝ) - (allowance a b : ℝ) := by exact_mod_cast gap j hji
  linarith only [(abs_le.mp (herr j)).2, hsep, (abs_le.mp (herr i)).1]

end E97Cert
