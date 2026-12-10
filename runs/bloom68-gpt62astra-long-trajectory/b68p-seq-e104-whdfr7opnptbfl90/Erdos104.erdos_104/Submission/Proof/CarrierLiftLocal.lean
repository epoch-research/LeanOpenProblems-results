import Submission.Proof.CarrierLiftMatch
import Submission.Proof.CarrierLiftProjection

/-! # The tangent is a mixed place on generic ordered pairs

The two abscissae in the actual Laurent chart are independent: their ordinates
are unary algebraic and their line has parameters `m, n+T` of rank two. -/
namespace Audit104.CarrierLift
noncomputable section
open IntermediateField RectangleIncidence Polynomial
open scoped PowerSeries LaurentSeries
variable {k : Type*} [Field k]
universe v
variable {K E : Type v} [Field K] [Field E] [Algebra k K] [Algebra k E]

def constantsAt (i : K⸨X⸩ →ₐ[k] E) : K →ₐ[k] E := (seriesAt i).comp ⟨PowerSeries.C,fun _ ↦ by simp [PowerSeries.algebraMap_apply]⟩

set_option maxHeartbeats 1200000 in
theorem intercept_apart (i : K⸨X⸩ →ₐ[k] E) (m n : K) :
    Transcendental k⟮constantsAt i m⟯ (seriesAt i (PowerSeries.C n+PowerSeries.X)) := by
  let b := constantsAt i; let q := seriesAt i; let B := k⟮b m⟯
  have le : B ≤ b.fieldRange := adjoin_simple_le_iff.mpr ⟨m,rfl⟩
  let f := (AlgEquiv.ofInjectiveField b).symm.toAlgHom.comp (inclusion le)
  let : Algebra K E := b.toRingHom.toAlgebra
  intro alg
  have eq : (algebraMap K E).comp f.toRingHom = (RingHom.id E).comp (algebraMap B E) := RingHom.ext fun t ↦
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField b).apply_symm_apply (inclusion le t))
  have hn := alg.ringHom_of_comp_eq f.toRingHom (RingHom.id E) f.injective eq
  change IsAlgebraic K (q (PowerSeries.C n + PowerSeries.X)) at hn
  have hconst : IsAlgebraic K (q (PowerSeries.C n)) := isAlgebraic_algebraMap n
  let φ : K[X] →ₐ[K] E := ⟨q.toRingHom.comp Polynomial.coeToPowerSeries.ringHom,fun c ↦ by change q (C c : K⟦X⟧) = _; rw [Polynomial.coe_C]; rfl⟩
  have hi : Function.Injective φ := i.injective.comp (HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective K))
  apply Polynomial.transcendental_X K ((isAlgebraic_algHom_iff φ hi).mp ?_)
  have hh := hn.sub hconst
  change IsAlgebraic K (q ((Polynomial.X : K[X]) : K⟦X⟧))
  simpa only [map_add,add_sub_cancel_left,Polynomial.coe_X] using hh

theorem trans_read (i : K⸨X⸩ →ₐ[k] E) (s : K⟦X⟧) (hs : Transcendental k (res s)) : Transcendental k (seriesAt i s) := by
  let red : K⟦X⟧ →ₐ[k] K := ⟨res,fun _ ↦ by simp [res,PowerSeries.algebraMap_apply]⟩
  have hi : Function.Injective (seriesAt i) := i.injective.comp HahnSeries.ofPowerSeries_injective
  intro h; exact hs (((isAlgebraic_algHom_iff (seriesAt i) hi).mp h).algHom red)

/-- Root data for the point `(S.U,m S.U+n+T)` and likewise for `S.V`. -/
theorem MixedSection.on_family {F : Bivar k} {m n g : K} (hg : g ≠ 0) (S : MixedSection (family F m n g))
    (u : K⟦X⟧) (hu : u = S.U ∨ u = S.V) : val₂ F u (PowerSeries.C m*u+(PowerSeries.C n+PowerSeries.X)) = 0 := by
  have eq : (family F m n g).eval u = 0 := by rcases hu with rfl|rfl <;> simp [S.factorization]
  rw [family,eval_mul,eval_C,eval_cut] at eq
  exact (mul_eq_zero.mp eq).resolve_left (fun e ↦ hg (by simpa using congrArg PowerSeries.constantCoeff e))

/-- Independence and the two ordinate readings use the same embedding. -/
theorem MixedSection.independent [CharZero E] {F : Bivar k} {m n g : K} (i : K⸨X⸩ →ₐ[k] E)
    (S : MixedSection (family F m n g)) (hg : g ≠ 0) (hf : vertical F (RatFunc.X : RatFunc k) ≠ 0)
    (hm : Transcendental k m) (hu : Transcendental k (res S.U)) (hv : Transcendental k (res S.V)) :
    Transcendental (acl k {seriesAt i S.U}) (seriesAt i S.V) := by
  let q := seriesAt i; let M := constantsAt i m; let N := q (PowerSeries.C n+PowerSeries.X)
  have sol (u) (h : u = S.U ∨ u = S.V) : val₂ F (q u) (M*q u+N) = 0 := by
    have eq := congrArg q (S.on_family hg u h)
    change val₂ F (q u) (q (PowerSeries.C m)*q u+q (PowerSeries.C n+PowerSeries.X)) = 0
    simpa only [val₂_map,map_zero,map_add,map_mul] using eq
  have ne : q S.U ≠ q S.V := fun e ↦ S.distinct (congrArg res ((i.injective.comp HahnSeries.ofPowerSeries_injective) e))
  exact independent_on_line ne (ordinate_pure F hf (trans_read i S.U hu) (sol _ (.inl rfl)))
    (ordinate_pure F hf (trans_read i S.V hv) (sol _ (.inr rfl))) rfl rfl
    (fun alg ↦ hm ((isAlgebraic_algHom_iff (constantsAt i) (constantsAt i).injective).mp alg)) (intercept_apart i m n)
end
end Audit104.CarrierLift
