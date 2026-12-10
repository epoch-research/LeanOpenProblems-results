import Submission.HeightPullback15
import Submission.PencilPinReadout

/-! Finite-height capture. -/

namespace Erdos104.Pencil.CommonLine

open Gaussian FFHeight HeightMix HeightPullback15
open scoped Erdos104.Gaussian

variable {k U : Type*} [Field k] [Field U] [LinearOrder U] [IsStrictOrderedRing U] [Algebra k U]
  {F : IntermediateField k U} (p : CommonLine F)

def scalarIn : F →+* p.K := (algebraMap p.L p.K).comp p.realIn

noncomputable def hB : F → ℕ := scalarHeight p.C p.scalarIn

theorem hB_control_of_closed [IsAlgClosed p.C] : HeightControl p.hB :=
  scalarHeight_control p.functionField p.scalarIn

theorem hB_control [IsAlgClosed (G U)] : HeightControl p.hB := by
  let : IsAlgClosed p.C := p.closedConstants
  exact p.hB_control_of_closed

abbrev splitUnit : p.C := QuadraticAlgebra.omega

theorem splitUnit_sq : p.splitUnit ^ 2 = -1 := by
  rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp

omit [LinearOrder U] [IsStrictOrderedRing U] in
theorem map_splitUnit : algebraMap p.C p.K p.splitUnit = (QuadraticAlgebra.omega : p.K) := by
  change complexify (algebraMap p.B p.L) _ = _
  ext <;> simp [splitUnit, complexify]

omit [LinearOrder U] [IsStrictOrderedRing U] in

theorem site_formula (v : F × F) :
    (p.site v).1 = p.scalarIn v.1 + algebraMap p.C p.K p.splitUnit * p.scalarIn v.2 ∧
    (p.site v).2 = p.scalarIn v.1 - algebraMap p.C p.K p.splitUnit * p.scalarIn v.2 := by
  rw [p.map_splitUnit]
  constructor <;> ext <;> simp [site, splitSite, scalarIn]

theorem cart_le_split_sum (v : F × F) : siteHeight p.hB v ≤
    height p.C (p.site v).1 + height p.C (p.site v).2 := by
  have hd : p.splitUnit ≠ 0 := by
    intro h
    simpa [h] using p.splitUnit_sq
  exact cart_le_sum p.functionField hd (by norm_num : (2 : p.K) ≠ 0)
    (p.site_formula v).1 (p.site_formula v).2

theorem split_le_cart_sum (v : F × F) :
    height p.C (p.site v).1 ≤ p.hB v.1 + p.hB v.2 ∧
    height p.C (p.site v).2 ≤ p.hB v.1 + p.hB v.2 := by
  rw [(p.site_formula v).1, (p.site_formula v).2]
  exact split_le_sum p.functionField p.splitUnit (p.scalarIn v.1) (p.scalarIn v.2)

theorem cart_of_split {v : F × F} {H : ℕ}
    (hv : height p.C (p.site v).1 ≤ H ∧ height p.C (p.site v).2 ≤ H) :
    siteHeight p.hB v ≤ changeBound H := by
  simpa only [two_mul] using (p.cart_le_split_sum v).trans (Nat.add_le_add hv.1 hv.2)

theorem split_of_cart {v : F × F} {H : ℕ} (hv : siteHeight p.hB v ≤ H) :
    height p.C (p.site v).1 ≤ changeBound H ∧ height p.C (p.site v).2 ≤ changeBound H := by
  obtain ⟨hx,hy⟩ := max_le_iff.mp hv
  have hs : p.hB v.1 + p.hB v.2 ≤ 2 * H := by simpa only [two_mul] using Nat.add_le_add hx hy
  exact ⟨(p.split_le_cart_sum v).1.trans hs, (p.split_le_cart_sum v).2.trans hs⟩

end Erdos104.Pencil.CommonLine
