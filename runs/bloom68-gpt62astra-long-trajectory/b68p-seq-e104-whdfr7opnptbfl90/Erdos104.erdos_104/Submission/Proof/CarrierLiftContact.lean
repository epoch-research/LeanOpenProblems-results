import Submission.Proof.CarrierLiftTangent
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.LaurentSeries

/-! # The other two intersections and the simple discriminant jet -/
namespace Audit104.CarrierLift
noncomputable section
open Polynomial
open scoped PowerSeries LaurentSeries
variable {K : Type*} [Field K]

theorem Ordinary.other_roots [IsAlgClosed K] {P : K[X]} {r : K} (h : Ordinary P r)
    (hh : P.natDegree = 4) : ∃ u v : K, u ≠ r ∧ v ≠ r ∧ u ≠ v ∧ P.eval u = 0 ∧
      P.eval v = 0 ∧ P.derivative.eval u ≠ 0 ∧ P.derivative.eval v ≠ 0 := by
  obtain ⟨a,e₁⟩ := dvd_iff_isRoot.mpr h.root
  have ar : a.eval r = 0 := by simpa [e₁,derivative_mul] using h.tangent
  obtain ⟨b,e₂⟩ := dvd_iff_isRoot.mpr ar
  have br : b.eval r ≠ 0 := by
    intro hr; apply h.ordinary; simp [e₁,e₂,derivative_mul,hr]
  have bn : b ≠ 0 := fun e ↦ br (by simp [e])
  have bd : b.natDegree = 2 := by
    rw [e₁,e₂,natDegree_mul (X_sub_C_ne_zero _) (mul_ne_zero (X_sub_C_ne_zero _) bn),
      natDegree_mul (X_sub_C_ne_zero _) bn,natDegree_X_sub_C] at hh; omega
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root b (fun e ↦ by rw [natDegree_eq_of_degree_eq_some e] at bd; contradiction)
  obtain ⟨c,e₃⟩ := dvd_iff_isRoot.mpr hu
  have cn : c ≠ 0 := fun e ↦ bn (by simp [e₃,e])
  have cd : c.natDegree = 1 := by rw [e₃,natDegree_mul (X_sub_C_ne_zero _) cn,natDegree_X_sub_C] at bd; omega
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_root c (fun e ↦ by rw [natDegree_eq_of_degree_eq_some e] at cd; contradiction)
  have vr : b.eval v = 0 := by simp [e₃,show c.eval v = 0 from hv]
  have un : u ≠ r := fun e ↦ br (e ▸ hu)
  have vn : v ≠ r := fun e ↦ br (e ▸ vr)
  have pu : P.eval u = 0 := by simp [e₁,e₂,show b.eval u = 0 from hu]
  have pv : P.eval v = 0 := by simp [e₁,e₂,vr]
  have us : P.derivative.eval u ≠ 0 := fun e ↦ un (h.unique _ pu e)
  refine ⟨u,v,un,vn,?_,pu,pv,us,fun e ↦ vn (h.unique _ pv e)⟩
  rintro rfl; apply us; simp [e₁,e₂,e₃,derivative_mul,show c.eval u = 0 from hv]

abbrev res : K⟦X⟧ →+* K := PowerSeries.constantCoeff
abbrev jet (s : K⟦X⟧) := PowerSeries.coeff 1 s

/-- Simple roots lift without a ramified parameter change. -/
theorem hensel_root {P : K⟦X⟧[X]} (hm : P.Monic) {u : K}
    (h₀ : (P.map res).eval u = 0) (h₁ : (P.map res).derivative.eval u ≠ 0) :
    ∃ U : K⟦X⟧, P.eval U = 0 ∧ res U = u := by
  let I := Ideal.span {PowerSeries.X (R := K)}
  have mem (s : K⟦X⟧) : s ∈ I ↔ res s = 0 := Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff
  let c := PowerSeries.C u
  have h (Q : K⟦X⟧[X]) : (Q.map res).eval u = res (Q.eval c) := by
    simpa [c,res] using eval_map_apply (f := res) (p := Q) c
  obtain ⟨U,hU,hu⟩ := HenselianRing.is_henselian (I := I) P hm c ((mem _).mpr ((h P).symm.trans h₀))
    ((PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by
      rwa [derivative_map,h] at h₁))).map (Ideal.Quotient.mk I))
  exact ⟨U,hU,by simpa [res,c,sub_eq_zero] using (mem _).mp hu⟩

/-- A directly checkable order-one test in the Laurent *field*, so denominators
in a candidate square root need not be regular. -/
theorem simple_order {g : K⟦X⟧} (h₀ : res g = 0) (h₁ : jet g ≠ 0) :
    (g : K⸨X⸩).order = 1 := by
  have h : (g : K⸨X⸩).coeff 1 ≠ 0 := (LaurentSeries.coeff_coe_powerSeries g 1).trans_ne h₁
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h)
    ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero h)).mpr fun i hi ↦ ?_)
  rcases i with i | i
  · change (i : ℤ) < 1 at hi
    have : i = 0 := by omega
    subst i; exact (LaurentSeries.coeff_coe_powerSeries g 0).trans ((PowerSeries.coeff_zero_eq_constantCoeff_apply g).trans h₀)
  · simp [PowerSeries.coeff_coe]

theorem simple_nonsquare {g : K⟦X⟧} (h₀ : res g = 0) (h₁ : jet g ≠ 0) : ¬ IsSquare (g : K⸨X⸩) := by
  rintro ⟨w,hw⟩
  have ho := simple_order h₀ h₁
  have hn : w ≠ 0 := fun e ↦ by simp [hw,e] at ho
  rw [hw,HahnSeries.order_mul hn hn] at ho; omega

/-- Evaluation at the collision, not a discriminant of all four roots.
The two removed linear factors are units there. The quadratic is written in
ordinary coordinates, not already centered at its double root. -/
theorem discriminant_simple [CharZero K] (A B C U V : K⟦X⟧) (r : K)
    (ha : res A ≠ 0) 
    (double : 2*res A*r+res B = 0) (root : res A*r^2+res B*r+res C = 0)
    (transverse : let R := PowerSeries.C r
      jet ((R-U)*(R-V)*(A*R^2+B*R+C)) ≠ 0) :
    res (B^2-4*A*C) = 0 ∧ jet (B^2-4*A*C) ≠ 0 := by
  let R := PowerSeries.C r
  let S := A*R^2+B*R+C
  have hs : res S = 0 := by simpa [S,R,res] using root
  have js : jet S ≠ 0 := by
    intro e; apply transverse; change jet ((R-U)*(R-V)*S) = 0
    rw [jet,PowerSeries.coeff_one_mul]
    change _ * res S + jet S * _ = 0
    rw [e,hs]; ring
  have eq : B^2-4*A*C = (2*A*R+B)^2-4*A*S := by dsimp [S]; ring
  have he : res (2*A*R+B) = 0 := by simpa only [R,res,map_add,map_mul,map_ofNat,PowerSeries.constantCoeff_C] using double
  rw [eq]; constructor
  · simp only [map_sub,map_pow,map_mul,map_ofNat,he,hs]; ring
  · have h₄ : res (4*A) ≠ 0 := by simpa only [map_mul,map_ofNat] using mul_ne_zero (by norm_num : (4:K)≠0) ha
    simpa only [sq,jet,map_sub,PowerSeries.coeff_one_mul,PowerSeries.coeff_zero_eq_constantCoeff,
      ← show (res : K⟦X⟧ →+* K) = PowerSeries.constantCoeff from rfl,he,hs,zero_mul,mul_zero,zero_add,add_zero,
      zero_sub,neg_ne_zero] using mul_ne_zero js h₄
end
end Audit104.CarrierLift
