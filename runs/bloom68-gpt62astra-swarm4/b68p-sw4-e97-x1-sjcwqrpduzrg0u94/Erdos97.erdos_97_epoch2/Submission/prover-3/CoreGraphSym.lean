import Submission.CoreOrbit

/-!
# Symmetries used to lift the unit-distance bars

`rot` uses half-sectors, while `rotZ` uses whole sectors indexed by `ZMod N`.
These facts are local to the graph namespace to avoid imposing declarations on other
orbit developments. Adapted from the shared `CoreSym` proofs.
-/

namespace E97Core.GraphSym
noncomputable section
open scoped ComplexConjugate

@[simp] theorem rot_zero : rot 0 = 1 := by simp [rot]

theorem rot_add (k l : ℤ) : rot (k + l) = rot k * rot l := by
  simp only [rot, Int.cast_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem rot_unit (k : ℤ) : ‖rot k‖ = 1 := by
  rw [rot, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem rot_N : rot (N : ℤ) = -1 := by
  have h : ((N : ℤ) : ℝ) * angle = Real.pi := by unfold angle; norm_num [N]; ring
  rw [rot, ← Complex.ofReal_mul, h, Complex.exp_pi_mul_I]

theorem conj_rot (k : ℤ) : conj (rot k) = rot (-k) := by
  simp [rot, ← Complex.exp_conj]

theorem rot_neg_N : rot (-(N : ℤ)) = -1 := by rw [← conj_rot, rot_N]; simp

theorem rotPeriod : Function.Periodic rot (2 * (N : ℤ)) := by
  intro k
  rw [rot_add, two_mul, rot_add, rot_N]
  ring

/-- Congruent full-sector exponents give the same rotation, even for negative lifts. -/
theorem rot_two_congr {k l : ℤ} (h : (k : ZMod N) = (l : ZMod N)) :
    rot (2*k) = rot (2*l) := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k l N).mp h
  calc
    rot (2*k) = rot (2*k + m * (2 * (N : ℤ))) := (rotPeriod.int_mul m _).symm
    _ = rot (2*l) := by congr 1; linear_combination -2 * hm

def rotZ (r : ZMod N) : ℂ := rot (2 * (r.val : ℤ))

theorem rotZ_intCast (k : ℤ) : rotZ (k : ZMod N) = rot (2*k) := by
  apply rot_two_congr
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem rotZ_add (r s : ZMod N) : rotZ (r + s) = rotZ r * rotZ s := by
  calc
    rotZ (r + s) = rotZ (((r.val : ℤ) + (s.val : ℤ) : ℤ) : ZMod N) := by
      simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    _ = _ := by rw [rotZ_intCast, mul_add, rot_add]; rfl

@[simp] theorem rotZ_zero : rotZ 0 = 1 := by simp [rotZ]

theorem rotZ_unit (r : ZMod N) : ‖rotZ r‖ = 1 := rot_unit _

theorem dist_rot (k : ℤ) (x y : ℂ) : dist (rot k * x) (rot k * y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, rot_unit, one_mul]

theorem dist_rotZ (r : ZMod N) (x y : ℂ) : dist (rotZ r * x) (rotZ r * y) = dist x y :=
  dist_rot _ _ _

theorem point_add (z : Row → ℝ) (b : Row) (r s : ZMod N) :
    point z (b, r + s) = rotZ r * point z (b, s) := by
  change rotZ (r + s) * _ = rotZ r * (rotZ s * _)
  rw [rotZ_add, mul_assoc]

theorem point_intCast (z : Row → ℝ) (b : Row) (k : ℤ) :
    point z (b, (k : ZMod N)) = rot (2*k) * atom z b := by
  change rotZ _ * _ = _
  rw [rotZ_intCast]

@[simp] theorem symm_one (p : ℂ) : symm 1 p = p := by apply Complex.ext <;> simp [symm]

theorem symm_neg_one (p : ℂ) : symm (-1) p = conj p := by apply Complex.ext <;> simp [symm]

theorem symm_comp (a s : ℤ) (p : ℂ) : symm a (symm s p) = symm (a*s) p := by
  apply Complex.ext <;> simp [symm, mul_assoc]

theorem symm_rot_mul {a : ℤ} (ha : a = 1 ∨ a = -1) (k : ℤ) (p : ℂ) :
    symm a (rot k * p) = rot (a*k) * symm a p := by
  rcases ha with rfl | rfl <;> simp [symm_neg_one, conj_rot]

theorem dist_symm {a : ℤ} (ha : a = 1 ∨ a = -1) (x y : ℂ) :
    dist (symm a x) (symm a y) = dist x y := by
  rcases ha with rfl | rfl <;> simp [symm_neg_one, Complex.dist_conj_conj]

end
end E97Core.GraphSym
