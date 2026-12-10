import Submission.RootMinor
import Submission.ScaleInt
import Submission.Primitive
import Submission.Perturb
import Submission.DyadicApprox
import Submission.CofNormal
import Submission.KernelExact

/-! # Transferring a cube-avoiding lattice to separated integer digits

Restricting to the sum-zero input hyperplane gives a rectangular matrix whose
oriented maximal minors all equal the full determinant divided by the column
sum. We approximate large buffered dyadic dilates by primitive integral matrices.
Their cofactor normals have no short integer relation, and their coefficients
are asymptotic to the common minor under the natural normalization.
-/

open Filter Matrix
open scoped BigOperators Topology

namespace Erdos1Construction

theorem transfer {d : ℕ} (B : Matrix (Fin (d+1)) (Fin (d+1)) ℚ) (s : ℚ)
    (hs : 0 < s) (hc : ColSum B s) (hb : Safe B) (hD : 0 < B.det) :
    ∃ (m : ℕ) (a : Fin (d+1) → ℤ), 0 < m ∧ (∀ i, 0 < a i) ∧
      (∀ i, (a i : ℚ) < 2 * (B.det / s) * ((2:ℚ)^m)^d) ∧ DigitSep m a := by
  classical
  let T := rootDiff B
  have hT : Function.Injective T.mulVec := rootDiff_injective hD.ne'
  have hminor (i) : rectCof T i = B.det / s := by
    apply (eq_div_iff hs.ne').2
    exact signed_det_rootDiff hc i
  obtain ⟨D, hpos, A, hA⟩ := exists_scale_int_matrix T
  have hpos' : 0 < (D:ℚ) := by exact_mod_cast hpos
  obtain ⟨E, hprim⟩ := exists_primitive_perturbation A (injective_int_mulVec_of_scale hT hpos'.ne' hA)
  let E' : Matrix (Fin (d+1)) (Fin d) ℚ := E.map (Int.castRingHom ℚ)
  obtain ⟨K, hK⟩ := exists_perturb_buffer T E' hT (rootDiff_safe hb)
  obtain ⟨t, hbuf, hconv⟩ := exists_dyadic_pencil hpos' K A E T hA
  let M : ℕ → Matrix (Fin (d+1)) (Fin d) ℤ := fun m => t m • A + E
  have he := eventually_rectCof_bounds M T (B.det/s) (div_pos hD hs) hminor hconv
  obtain ⟨m, hm0, hm⟩ := (Filter.eventually_gt_atTop (0:ℕ) |>.and he).exists
  refine ⟨m, rectCof (M m), hm0, fun i => (hm i).1, fun i => (hm i).2, ?_⟩
  intro z hz hrel
  obtain ⟨R, hR⟩ := hprim (t m)
  have hdet : Matrix.det (fun i => Fin.snoc (M m i) (z i)) = 0 :=
    (det_snoc_eq_sum_rectCof _ _).trans hrel
  obtain ⟨v, hv⟩ := in_image_of_det_snoc_zero (M m) R hR z hdet
  have heq (i j) : (((M m) i j : ℤ) : ℚ) =
      (((t m : ℚ) * D) • T + E') i j := by
    simp [M, E', Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, hA, mul_assoc]
  have hz' (i) : |((((t m : ℚ) * D) • T + E').mulVec (fun j => (v j : ℚ))) i| < (2:ℚ)^m := by
    have h : |((M m).mulVec v) i| < (2:ℤ)^m := hv ▸ hz i
    have hcast : (((M m).mulVec v i : ℤ) : ℚ) = _ := show _ =
        ((((t m : ℚ) * D) • T + E').mulVec (fun j => (v j : ℚ))) i by
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, heq]
    rw [← hcast]
    exact_mod_cast h
  have hzero := hK (show 0 < (2:ℚ)^m by positivity) (hbuf m) v hz'
  simpa [hzero] using hv.symm

end Erdos1Construction
