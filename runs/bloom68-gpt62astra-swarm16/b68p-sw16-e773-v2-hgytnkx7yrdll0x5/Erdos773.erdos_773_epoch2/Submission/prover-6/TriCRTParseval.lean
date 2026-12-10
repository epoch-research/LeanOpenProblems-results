import Submission.TriCRTGrid

/-! Exact single-slot grid Parseval. Residue-dependent scalar phases cancel only
after taking the product with the complex conjugate. -/
namespace Erdos773.TriCRT
open Finset Complex
open scoped BigOperators ComplexConjugate
noncomputable section

lemma cast_sq_l2 {s : ℕ} [NeZero s] (A : ZMod s → ℂ) :
    (((l2 A)^2 : ℝ):ℂ) = (∑ r, A r * conj (A r)) / s := by
  rw [sq_l2, Fintype.expect_eq_sum_div_card, ZMod.card]
  simp only [Complex.mul_conj, Complex.sq_norm, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

private lemma sum_collect_conj {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → Y) (F : X → ℂ) : ∑ r, collect p F r * conj (collect p F r) =
      ∑ x, ∑ y, if p y = p x then F x * conj (F y) else 0 := by
  rw [sum_collect]; simp [collect, map_sum, mul_sum, apply_ite conj, mul_ite]

private lemma twist_pair (e : ℤˣ) (s : ℕ) (θ : ℝ) (x y : ℤ) (f : ℤ → ℂ) :
    (f x * turn (-(e:ℤ)*θ*x/s)) * conj (f y * turn (-(e:ℤ)*θ*y/s)) =
    (f x * conj (f y)) * turn (-θ*(↑((e:ℤ)*(x-y)) : ℝ)/s) := by
  rw [map_mul, conj_turn, show (-θ*(↑((e:ℤ)*(x-y)) : ℝ)/s) =
    -(e:ℤ)*θ*x/s + -(-(e:ℤ)*θ*y/s) by push_cast; ring, turn_add]; ring

theorem table_energy (S : Finset ℤ) (N s : ℕ) [NeZero s] (e : ℤˣ) (f : ℤ → ℂ) (θ : ℝ) :
    (((l2 (table S N s e f θ))^2 : ℝ):ℂ) = (s:ℂ)/N^2 * ∑ x : S, ∑ y : S,
      if (↑(y:ℤ):ZMod s) = ↑(x:ℤ) then (f x * conj (f y)) * turn (-θ*(↑((e:ℤ)*((x:ℤ)-y)) : ℝ)/s) else 0 := by
  rw [cast_sq_l2]; unfold table
  simp only [map_mul, map_div₀, map_natCast]
  simp_rw [mul_mul_mul_comm ((s:ℂ)/N) _ ((s:ℂ)/N), ← mul_sum, sum_collect_conj, twist_pair]
  rw [← div_mul_eq_mul_div]; congr 1
  by_cases hN : N=0
  · simp [hN]
  · field_simp [NeZero.ne s, hN]

/-- Single-slot formula (5). Here `∑ x ∈ S, ‖g x‖² / N` (with division outside the sum)
is precisely the unnormalized-by-cardinality convention of the integer word. -/
theorem grid_parseval (S : Finset ℤ) (N s B : ℕ) [NeZero s] [NeZero B]
    (e : ℤˣ) (g : ℤ → ℂ) (hB : ∀ x y : S, ((x:ℤ)-y).natAbs < s*B) :
    ∑ t : ZMod B, (l2 (table S N s e g (grid t)))^2 =
      (B:ℝ)*(s:ℝ)/N^2 * ∑ x ∈ S, ‖g x‖^2 := by
  have det (x y : S) :
      (∑ t : ZMod B, if (↑(y:ℤ):ZMod s) = ↑(x:ℤ) then
        (g x * conj (g y)) * turn (-grid t*(↑((e:ℤ)*((x:ℤ)-y)) : ℝ)/s) else 0) =
      if x=y then (B:ℂ) * g y * conj (g y) else 0 := by
    by_cases hxy : (↑(y:ℤ):ZMod s) = ↑(x:ℤ)
    · have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hxy
      have hh : ((e:ℤ)*((x:ℤ)-y)).natAbs < s*B := by simpa [Int.natAbs_mul] using hB x y
      simp only [hxy,if_true, ← mul_sum, detect _ (dvd_mul_of_dvd_right hd _) hh,
        Units.mul_right_eq_zero, sub_eq_zero, Subtype.coe_inj]
      by_cases he : x=y <;> simp [he]; ring
    · have he : x ≠ y := by rintro rfl; exact hxy rfl
      simp only [hxy,he,if_false,sum_const_zero]
  apply Complex.ofReal_inj.mp
  push_cast
  simp_rw [← Complex.ofReal_pow, table_energy, ← mul_sum]
  simp_rw [sum_comm (s := (univ : Finset (ZMod B))) (t := (univ : Finset S)), det]
  simp only [Fintype.sum_ite_eq, mul_assoc, ← mul_sum, Complex.mul_conj, Complex.sq_norm]
  rw [sum_coe_sort S (fun x => ((Complex.normSq (g x) : ℝ) : ℂ))]
  ring

end
end Erdos773.TriCRT
