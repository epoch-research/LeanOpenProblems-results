import Submission.Proof.ClassSmooth126Kernel
import Submission.Proof.KlooBox57Completion

/-! # Finite, signed-frequency expansion of a physical CRT cell

Positive character of the *actual physical residue*. The rest of the summand
is numerical, with one factor `1/s` and `k` independently normalized boxes.
-/
namespace Erdos970.Research.ClassSmooth126
open Finset Sheet57.Curtain
noncomputable section
variable {s : ℕ} [NeZero s]

private theorem char_mul_int (x h : ℤ) : ZMod.stdAddChar ((x : ZMod s) * (h : ZMod s)) =
    wave ((x:ℝ) * h / s) := by
  rw [← Int.cast_mul, char_int, Int.cast_mul]

private theorem char_shift (h : ZMod s) {b k : ℕ} (v : Digits b k) :
    ZMod.stdAddChar ((shift v : ZMod s)*h) = wave ((h.valMinAbs : ℝ)*(s:ℝ)⁻¹) ^ shift v := by
  rw [← wave_nat_mul]
  have he := char_mul_int (s := s) (shift v) h.valMinAbs
  simpa only [Int.cast_natCast, ZMod.coe_valMinAbs, div_eq_mul_inv, mul_assoc] using he

private theorem char_index (h : ZMod s) (i : ℕ) :
    ZMod.stdAddChar (-((i : ZMod s)*h)) = wave (-((h.valMinAbs : ℝ)*(s:ℝ)⁻¹)) ^ i := by
  rw [← wave_nat_mul]
  have he := char_mul_int (s := s) (-(i:ℤ)) h.valMinAbs
  simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, ZMod.coe_valMinAbs, div_eq_mul_inv, mul_assoc, mul_neg] using he

private theorem sum_shift (b k : ℕ) (t : ℝ) :
    (∑ v : Digits b k, wave t ^ shift v) = geom (b+1) t ^ k := by
  rw [geom, ← Fin.sum_univ_eq_sum_range, Fintype.sum_pow]
  exact sum_congr rfl fun v _ => (prod_pow_eq_pow_sum univ (fun j => (v j).val) _).symm

/-- The exact negative-sign normalized DFT coefficient of the periodized lattice weight. -/
theorem coeff_cell (N b k : ℕ) (h : ZMod s) :
    coeff (fun r => (cell N b k r : ℂ)) h = numerical N b k h.valMinAbs (s:ℝ)⁻¹ := by
  classical
  let t := (h.valMinAbs : ℝ)*(s:ℝ)⁻¹
  let A := width N b k
  let C := (Fintype.card (Digits b k) : ℂ)
  have eval (r : ZMod s) : (cell N b k r : ℂ) =
      (∑ v : Digits b k, ∑ i ∈ range A, if (i : ZMod s) - shift v = r then (1:ℂ) else 0) / C := by
    rw [cell_boxes]; push_cast; simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one, A, C]
  have phase (i : ℕ) (v : Digits b k) : ZMod.stdAddChar (-(((i:ZMod s)-(shift v : ZMod s))*h)) =
      wave t ^ shift v * wave (-t) ^ i := by
    rw [show -(((i:ZMod s)-(shift v : ZMod s))*h) = (shift v : ZMod s)*h + -((i:ZMod s)*h) by ring,
      AddChar.map_add_eq_mul, char_index, char_shift]
  have sumphase : (∑ r : ZMod s, ZMod.stdAddChar (-(r*h)) * (cell N b k r : ℂ)) =
      geom (b+1) t ^ k * geom A (-t) / C := calc
    _ = (∑ v : Digits b k, ∑ i ∈ range A, ZMod.stdAddChar (-(((i:ZMod s)-(shift v : ZMod s))*h))) / C := by
      simp only [eval, ← mul_div_assoc, mul_sum, mul_ite, mul_one, mul_zero, ← sum_div]
      congr 1; rw [sum_comm]; apply sum_congr rfl; intro v _; rw [sum_comm]
      simp only [sum_ite_eq, mem_univ, if_true]
    _ = _ := by simp only [phase, ← mul_sum, ← sum_mul, sum_shift, geom]
  rw [coeff_apply, sumphase, numerical, box]; dsimp only [A,t,C]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Complex.ofReal_inv, Complex.ofReal_natCast, div_pow]; ring

/-- Signed representative mode `h.valMinAbs`: never enumerate both aliases at the midpoint. -/
theorem cell_expansion (N b k : ℕ) (r : ZMod s) : (cell N b k r : ℂ) =
    ∑ h : ZMod s, ZMod.stdAddChar (h*r) * numerical N b k h.valMinAbs (s:ℝ)⁻¹ := by
  rw [coeff_inversion (fun r => (cell N b k r : ℂ)) r]; simp_rw [coeff_cell]

theorem cell_main (N b k : ℕ) (r : ZMod s) : (cell N b k r : ℂ) =
    (width N b k : ℂ)/s + ∑ h ∈ univ.erase (0 : ZMod s),
      ZMod.stdAddChar (h*r) * numerical N b k h.valMinAbs (s:ℝ)⁻¹ := by
  rw [cell_expansion, ← sum_erase_add univ _ (mem_univ (0 : ZMod s))]
  simp [div_eq_inv_mul, add_comm]

end
end Erdos970.Research.ClassSmooth126
