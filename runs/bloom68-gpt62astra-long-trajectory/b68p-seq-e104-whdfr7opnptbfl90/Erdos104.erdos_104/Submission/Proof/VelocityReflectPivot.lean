import Submission.Proof.VelocityReflectBase
import Submission.Proof.DiameterBudget

/-! # Solving for the center jet from a transverse pivot and endpoint -/
namespace Audit104.VelocityReflect
noncomputable section
open Finset
open scoped ComplexConjugate Classical

/-- On unit spokes this excludes precisely equal or opposite normals. -/
def Trans (s p z : ℂ) : Prop := (p-s)^2 ≠ (z-s)^2

theorem Trans.distinct {s p z : ℂ} (ht : Trans s p z) : p ≠ z := fun e ↦ ht (e ▸ rfl)

def solveVel (p w z v s : ℂ) : ℂ :=
  ((conj v - conj w)*(p-s)^2*(z-s)^2 + v*(p-s)^2 - w*(z-s)^2) / ((p-s)^2-(z-s)^2)

theorem solveVel_eq {p w z v s a : ℂ} (hp : Bar s a p w) (hz : Bar s a z v) (ht : Trans s p z) :
    a = solveVel p w z v s := by
  obtain ⟨hp₀,_,hep⟩ := hp.reflect
  obtain ⟨hz₀,_,hez⟩ := hz.reflect
  have he : conj w + (w-a)/(p-s)^2 = conj v + (v-a)/(z-s)^2 := by rw [hep,hez]; ring
  field_simp [hp₀,hz₀] at he
  apply (eq_div_iff (sub_ne_zero.mpr ht)).mpr
  linear_combination he

/-- When two *different* marked pins fail transversality, their midpoint is a
charged diameter site from `DiameterBudget`, irrespective of their velocities. -/
theorem diameter_of_not_trans {P : Finset ℂ} {p z s : ℂ} (hp : p ∈ P) (hz : z ∈ P)
    (hne : p ≠ z) (hu : ‖p-s‖ = 1) (ht : ¬ Trans s p z) : s ∈ PairRoots.diameterSites P := by
  have he : (p-s)^2 = (z-s)^2 := not_ne_iff.mp ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · exact (hne (sub_left_inj.mp he)).elim
  have hd : ‖p-z‖ = 2 := by
    rw [show p-z = 2*(p-s) by linear_combination -he, norm_mul, Complex.norm_two, hu, mul_one]
  refine mem_image.mpr ⟨s(p,z), mem_filter.mpr ⟨PairRoots.mk_mem_edges.mpr ⟨hp,hz,hne⟩,hd⟩, ?_⟩
  change (p+z)/2 = s; linear_combination he/2

end
end Audit104.VelocityReflect
