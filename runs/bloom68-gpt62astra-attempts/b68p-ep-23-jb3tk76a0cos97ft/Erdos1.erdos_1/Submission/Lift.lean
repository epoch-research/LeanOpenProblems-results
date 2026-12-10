import Submission.Triangular
import Submission.PerturbMin
import Submission.NormalSize
import Submission.NormalKernel

namespace HeightConstruction

/-- Lift a lattice with homogeneous minimum at least two to a single integer normal.
The fixed shift `K` compensates for the perturbation that makes its kernel primitive. -/
theorem lift_basis {m : ℕ} (B : IMat m) (hd : B.det ≠ 0) (hb : HomMin B) :
    HasLift m B.det.natAbs := by
  obtain ⟨C, ht, hd', himg⟩ := triangularization B hd
  have hC : C.det ≠ 0 := by
    intro h
    rw [h, Int.natAbs_zero, eq_comm, Int.natAbs_eq_zero] at hd'
    exact hd hd'
  have hc : HomMin C := by
    intro z hz hz'
    obtain ⟨u, hu⟩ := himg z
    rw [hu] at hz hz'
    have hzero := hb u hz hz'
    exact Matrix.eq_zero_of_mulVec_eq_zero hC (by simpa [hzero] using hu)
  obtain ⟨K, hK⟩ := pert_min C hC hc
  obtain ⟨l, hl⟩ := normal_size C hC K
  let T : ℤ := (2^l+K : ℕ)
  refine ⟨l+1, Nat.succ_pos _, normal C T, ?_, ?_⟩
  · simpa only [T, Nat.add_sub_cancel, hd'] using hl
  · intro x hx he
    obtain ⟨z, hz⟩ := normal_kernel C ht T x he
    subst x
    have hz' := hK (2^l) z (fun i => by
      simpa only [T, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm (2 : ℤ)] using hx i)
    simp [hz']

end HeightConstruction
