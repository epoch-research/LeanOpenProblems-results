import Submission.Proof.CarrierLiftTransport

/-! # Finite, generically separable vertical projection tests

It suffices to test nonvanishing at constant fibers and separability on **one**
rational-function fiber. Ordinary generic intersections need not be guessed. -/
namespace Audit104.CarrierLift
noncomputable section
open IntermediateField RectangleIncidence Polynomial
variable {k E : Type*} [Field k] [Field E] [Algebra k E]

private theorem vertical_gen_eq (F : Bivar k) {u : E} (hu : Transcendental k u) :
    (vertical F (RatFunc.X : RatFunc k)).map (RatFunc.algEquivOfTranscendental u hu).toRingHom =
      vertical F (AdjoinSimple.gen k u) := by
  change ((vertical F _).map (RatFunc.algEquivOfTranscendental u hu).toAlgHom.toRingHom) = _
  rw [vertical_map]
  congr 1; exact Subtype.ext (RatFunc.algEquivOfTranscendental_X ..)

/-- The ordinate is algebraic over a transcendental abscissa of the curve. -/
theorem ordinate_pure (F : Bivar k) (hf : vertical F (RatFunc.X : RatFunc k) ≠ 0)
    {u v : E} (hu : Transcendental k u) (h : val₂ F u v = 0) : v ∈ acl k {u} := by
  refine mem_acl.mpr ⟨vertical F (AdjoinSimple.gen k u),?_,?_⟩
  · rw [← vertical_gen_eq F hu]; exact (Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr hf
  · rw [← eval_map_algebraMap]; change ((vertical F _).map k⟮u⟯.val.toRingHom).eval _ = _
    rw [vertical_map,vertical_eval]; exact h

theorem projection [IsAlgClosed k] (F : Bivar k) (hf : ∀ c : k, vertical F c ≠ 0)
    (hg : (vertical F (RatFunc.X : RatFunc k)).Separable) : Projection F E where
  finiteAt x y hx hy := by
    obtain ⟨c,rfl⟩ := mem_bot.mp (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k E) ▸ mem_algebraicClosure_iff.mpr hx)
    refine ⟨vertical F c,hf c,?_⟩
    rw [← eval_map_algebraMap]; change ((vertical F c).map (Algebra.ofId k E).toRingHom).eval y = 0
    rw [vertical_map,vertical_eval]; exact hy
  separableAt x y hx hy := by
    have hh : (vertical F (AdjoinSimple.gen k x)).Separable := vertical_gen_eq F hx ▸ hg.map
    have ev := hh.aeval_derivative_ne_zero (x := y) (by
      rw [← eval_map_algebraMap]; change ((vertical F _).map k⟮x⟯.val.toRingHom).eval y = 0
      rw [vertical_map,vertical_eval]; exact hy)
    rw [derivative_vertical,← eval_map_algebraMap] at ev
    change ((vertical (Fy F) _).map k⟮x⟯.val.toRingHom).eval y ≠ 0 at ev
    rw [vertical_map,vertical_eval] at ev; exact ev
end
end Audit104.CarrierLift
