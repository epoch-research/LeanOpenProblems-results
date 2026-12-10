import Submission.Proof.ThreeCarriersChart
import Submission.Proof.CarrierLiftSigned

/-! # Algebraic readings of a physical lift
In particular both independent input clocks can be recovered algebraically
from the two Cartesian coordinates of the center. This last finite-projection
argument would be false on a discarded carrier circle. -/
namespace Audit104.ThreeCarriers
noncomputable section
open MesoPack RectangleIncidence IntermediateField
open scoped Classical
variable {k : Type} [Field k] [Algebra k ℝ]

structure Readings (k : Type) [Field k] [Algebra k ℝ] (u : Fin 3 → ℝ) (p : Fin 3 → ℂ) (h : ℂ) : Prop where
  corner : Corner k (u 0) (u 1) (u 2)
  pins : ∀ i, CarrierLift.ClockPin k (u i) (coord (p i))
  center : ∀ q, coord h q ∈ acl k {u 0,u 1}
  back : ∀ i, u i ∈ acl k {h.re,h.im}

private theorem slot_alg {S : ℝ → ℝ → ℝ → Prop} (P : Presentation k Slot S) {t : Slot → ℝ} (ht : P.Lift t)
    (a b j : Slot) (hf : {w | ∃ v, P.Lift v ∧ v a=t a ∧ v b=t b ∧ v j=w}.Finite) : t j ∈ acl k {t a,t b} := by
  obtain ⟨E,_,_,hm⟩ := finite_reading_degree P.tests P.Lift P.stable (P.tests.sup MvPolynomial.totalDegree)
    (fun _ hp ↦ Finset.le_sup hp) t ht a b j hf
  exact mem_acl.mpr <| IsAlgebraic.algHom E.val (IsAlgebraic.of_finite _ (⟨_,hm⟩ : E))

theorem readings (W : Walls) (m : Fin 3 → ℝ) (hm : ∀ i, (CarrierLift.directionPoly (W i) (W i).totalDegree).eval (m i) ≠ 0)
    (P : Presentation k Slot (Success W m)) (lift_eq : P.Lift = Physical W m)
    {u : Fin 3 → ℝ} {p : Fin 3 → ℂ} {h : ℂ} (g : Genuine W p h) (sc : ∀ i, scalar (m i) (p i)=u i) : Readings k u p h := by
  let t := pack u p h
  have ht : P.Lift t := lift_eq ▸ And.intro g sc
  have vcoord (v : Slot → ℝ) (s : Fin 2 → Slot) (q : Fin 2) : coord (point v s) q = v (s q) := by fin_cases q <;> rfl
  have suc : Success W m (u 0) (u 1) (u 2) := ⟨p,h,g,fun i ↦ (sc i).trans (by fin_cases i <;> rfl)⟩
  refine ⟨P.corner (finitePairs W m hm) suc,fun i ↦ ⟨fun q ↦ ?_,?_⟩,fun q ↦ ?_,fun i ↦ ?_⟩
  · have H := slot_alg P ht (readSlot i) (readSlot i) (pinSlot i q) ?_
    · change coord (p i) q ∈ acl k {u i,u i} at H
      simpa only [Set.pair_eq_singleton] using H
    apply ((finite_scalar _ _ (hm i) (u i)).image fun a ↦ coord a q).subset
    rintro w ⟨v,hv,e,_,rfl⟩; rw [lift_eq] at hv
    exact ⟨pin v i,⟨hv.1.onWall i,(hv.2 i).trans e⟩,vcoord ..⟩
  · have er : Set.range (coord (p i)) = {(p i).re,(p i).im} := Matrix.range_cons_cons_empty ..
    rw [er]; apply slot_alg P ht (pinSlot i 0) (pinSlot i 1) (readSlot i)
    apply (Set.finite_singleton (u i)).subset
    rintro w ⟨v,hv,ex,ey,rfl⟩; rw [lift_eq] at hv; change v (readSlot i) = u i
    rw [← hv.2 i,show pin v i=p i from Complex.ext ex ey,sc]
  · apply slot_alg P ht (readSlot 0) (readSlot 1) (hubSlot q)
    apply ((pair_centers W m hm (i := 0) (j := 1) (by decide) (u 0) (u 1)).image fun a ↦ coord a q).subset
    rintro w ⟨v,hv,ex,ey,rfl⟩; rw [lift_eq] at hv
    exact ⟨hub v,⟨pin v,hv.1,(hv.2 0).trans ex,(hv.2 1).trans ey⟩,vcoord ..⟩
  · apply slot_alg P ht (hubSlot 0) (hubSlot 1) (readSlot i)
    apply ((hits_finite (W i) h).image (scalar (m i))).subset
    rintro w ⟨v,hv,ex,ey,rfl⟩; rw [lift_eq] at hv; have eh : hub v=h := Complex.ext ex ey
    exact ⟨pin v i,⟨hv.1.onWall i,eh ▸ hv.1.unit i,eh ▸ hv.1.clean i⟩,hv.2 i⟩

end
end Audit104.ThreeCarriers
