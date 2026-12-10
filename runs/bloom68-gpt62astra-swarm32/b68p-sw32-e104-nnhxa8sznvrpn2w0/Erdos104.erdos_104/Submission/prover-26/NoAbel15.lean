import Submission.NoWeb104
import Submission.SectionShrink15
import Submission.NoAbelIO15
/-! An Abel law with unary algebraic weights cannot occur on a genuine proper
real circle section, even when the given ambient field has unrelated parameters. -/
open IntermediateField
namespace Erdos104.Section
variable {k E : Type*} [Field k] [Field E] [Algebra k E] [IsAlgClosed k] [CharZero k]

/-- Close both sides on precisely the same small surface field. -/
theorem SmallFrame.false [CharZero E] (A : SmallFrame k E) : False :=
  A.not_all_at (Ω:=AlgebraicClosure (RatFunc k))
    (NoWeb.all_at A.z A.w A.a A.pair A.algPair A.unit A.algW A.algA A.nonzero A.rel)

/-- The unconditional real-geometry field test. In particular an ambient
ultrapower need not be algebraic over a pair or normal over the center. -/
theorem no_abel_of_real {u v : E} (hu : Transcendental k u)
    (z w a : Fin 3 → E) (hpair : AlgebraicIndependent k ![z 0,z 1])
    (hz : ∀ i, Transcendental k (z i)) (hinj : Function.Injective z)
    (hunit : ∀ i, (z i-u)*(w i-v)=1) (hw : ∀ i, IsAlgebraic k⟮z i⟯ (w i))
    (c : k ≃+* k) (τ : E ≃+* E) (hC : τ.toRingHom.comp (algebraMap k E) = (algebraMap k E).comp c.toRingHom)
    (hzw : ∀ i, τ (z i) = w i) (hwz : ∀ i, τ (w i) = z i)
    (halg : ∀ i, IsAlgebraic k⟮z i⟯ (a i)) (ha : ∀ i, a i ≠ 0)
    (hrel : ∀ D : Derivation k E E, ∑ i, a i*D (z i) = 0) : False := by
  obtain ⟨A,_⟩ := exists_smallFrame hu z w a hpair hz hinj hunit hw c τ hC hzw hwz halg ha hrel
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  exact A.false

/-- The mathlib-only consumer interface, implemented by the field theorem. -/
instance noAbelLaw : NoAbelLaw k E := ⟨no_abel_of_real⟩
end Erdos104.Section
