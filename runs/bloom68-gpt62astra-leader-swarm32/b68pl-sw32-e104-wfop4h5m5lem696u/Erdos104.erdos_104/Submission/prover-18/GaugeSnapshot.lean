import Submission.GaugeDiagram

/-! A single proper ordinary specialization of an entire gauged input diagram. -/
namespace Erdos104.GaugeLayer.Diagram
open scoped ComplexConjugate
variable {F I E : Type*} [Field F] (D : Diagram F I E)

/-- A common ordinary ring evaluation; no map on all of `F`, nor a proper residue at
the tested function-field place, is required. -/
structure Snapshot where
  ring : Subring F
  ev : ring →+* ℂ
  p : I → ℂ
  q : E → ℂ
  p_inj : Function.Injective p
  q_inj : Function.Injective q
  z_at : ∀ i, ∃ t : ring, (t:F) = D.z i ∧ ev t = p i
  w_at : ∀ i, ∃ t : ring, (t:F) = D.w i ∧ ev t = conj (p i)
  Z_at : ∀ e, ∃ t : ring, (t:F) = D.Z e ∧ ev t = q e
  W_at : ∀ e, ∃ t : ring, (t:F) = D.W e ∧ ev t = conj (q e)

namespace Snapshot
variable {D} (s : D.Snapshot)
include s

theorem dist_eq_one (e : E) (a : Fin 3) : dist (s.p (D.site e a)) (s.q e) = 1 := by
  obtain ⟨z,hz,hz'⟩ := s.z_at (D.site e a)
  obtain ⟨w,hw,hw'⟩ := s.w_at (D.site e a)
  obtain ⟨Z,hZ,hZ'⟩ := s.Z_at e
  obtain ⟨W,hW,hW'⟩ := s.W_at e
  have h : (z-Z)*(w-W) = 1 := by
    apply Subtype.ext; change ((z:F)-(Z:F))*((w:F)-(W:F)) = 1
    simpa only [hz,hw,hZ,hW] using D.inc e a
  have h₁ := congrArg s.ev h
  simp only [map_mul,map_sub,map_one,hz',hw',hZ',hW'] at h₁
  rw [← map_sub (starRingEnd ℂ)] at h₁
  have h₂ := congrArg norm h₁
  rw [norm_one,norm_mul,Complex.norm_conj] at h₂
  rw [dist_eq_norm]; nlinarith [norm_nonneg (s.p (D.site e a)-s.q e)]

/-- The ordinary center projections lift to injective functions on the field. -/
theorem Z_inj : Function.Injective D.Z := by
  intro e f h
  obtain ⟨x,hx,hxe⟩ := s.Z_at e
  obtain ⟨y,hy,hyf⟩ := s.Z_at f
  exact s.q_inj (hxe.symm.trans ((congrArg s.ev (Subtype.ext (hx.trans (h.trans hy.symm)))).trans hyf))

theorem W_inj : Function.Injective D.W := by
  intro e f h
  obtain ⟨x,hx,hxe⟩ := s.W_at e
  obtain ⟨y,hy,hyf⟩ := s.W_at f
  exact s.q_inj ((starRingEnd ℂ).injective (hxe.symm.trans ((congrArg s.ev (Subtype.ext (hx.trans (h.trans hy.symm)))).trans hyf)))

end Snapshot
end Erdos104.GaugeLayer.Diagram
