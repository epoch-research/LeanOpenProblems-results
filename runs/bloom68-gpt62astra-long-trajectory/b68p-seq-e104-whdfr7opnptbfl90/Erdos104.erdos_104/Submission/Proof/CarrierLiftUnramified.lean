import Submission.Proof.SliceLineParameters
import Submission.Proof.RectangleIncidenceClocks
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.LaurentSeries

/-! # Separate algebraic closures at a generic residue

All sheets above a regular series with transcendental residue embed in the
ordinary Laurent field. The ambient algebraic closure embedding need not have
been chosen compatibly on the two pure closures. -/
namespace Audit104.CarrierLift
noncomputable section
open IntermediateField RectangleIncidence PowerSeries
open scoped PowerSeries LaurentSeries
universe v
variable {k : Type*} {K : Type v} [Field k] [Field K] [Algebra k K]

abbrev Parameter (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K] (t : K) : Prop :=
  IsTranscendenceBasis k (fun _ : Unit ↦ t)

theorem change_parameter {t u : K} (ht : Parameter k t) (hu : Transcendental k u) : Parameter k u :=
  (algebraicIndependent_unique_type_iff.mpr hu).isTranscendenceBasis_of_lift_trdeg_le_of_finite ht.lift_cardinalMk_eq_trdeg.ge

/-- Lift the entire residue field using the *given*, possibly nonlinear,
parameter series. This is formal smoothness over the separating parameter ring. -/
theorem lift_unary [CharZero K] (u : K⟦X⟧) (hu : Parameter k (constantCoeff u)) :
    ∃ j : K →ₐ[k] K⟦X⟧, j (constantCoeff u) = u ∧ ∀ c, constantCoeff (j c) = c := by
  let R := MvPolynomial Unit k
  let ev := (MvPolynomial.aeval (R := k) (fun _ : Unit ↦ constantCoeff u)).toRingHom
  let es := (MvPolynomial.aeval (R := k) (fun _ : Unit ↦ u)).toRingHom
  let : Algebra R K := ev.toAlgebra
  let : Algebra R K⟦X⟧ := es.toAlgebra
  have := SliceLine.parameters_etale hu
  let I := Ideal.span {X (R := K)}
  let red := (Ideal.Quotient.mk I).comp (C : K →+* K⟦X⟧)
  have comm : red.comp ev = (Ideal.Quotient.mk I).comp es := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ev,es,red,PowerSeries.algebraMap_apply]
    · intro i; simp [ev,es,red]; rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,X_dvd_iff]; simp
  let g : K →ₐ[R] (K⟦X⟧ ⧸ I) := ⟨red,RingHom.congr_fun comm⟩
  obtain ⟨j,hj⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete g
  have e (P : R) : j (ev P) = es P := j.commutes P
  let f : K →ₐ[k] K⟦X⟧ := ⟨j.toRingHom,fun c ↦ by simp⟩
  refine ⟨f,by simpa [f,ev,es] using e (MvPolynomial.X ()),fun c ↦ ?_⟩
  have hh : j c-C c ∈ I := Ideal.Quotient.eq.mp (AlgHom.congr_fun hj c)
  rw [Ideal.mem_span_singleton,X_dvd_iff] at hh; simpa [f,sub_eq_zero] using hh

variable {E : Type v} [Field E] [Algebra k E]

/-- `j` is any inclusion of the ordinary Laurent field in the ambient field.
In particular it may be its inclusion in an algebraic closure. -/
theorem pure_lands [IsAlgClosed K] [CharZero K] (j : K⸨X⸩ →ₐ[k] E) (u : K⟦X⟧)
    (hu : Parameter k (constantCoeff u)) : acl k {j (u : K⸨X⸩)} ≤ j.fieldRange := by
  obtain ⟨f,hf,_⟩ := lift_unary u hu
  let asL : K⟦X⟧ →ₐ[k] K⸨X⸩ := ⟨HahnSeries.ofPowerSeries ℤ K,fun _ ↦ rfl⟩
  let F := j.comp (asL.comp f)
  let H := F.fieldRange
  have : IsAlgClosed H := IsAlgClosed.of_ringEquiv K H (AlgEquiv.ofInjectiveField F).toRingEquiv
  have huH : j (u : K⸨X⸩) ∈ H := ⟨constantCoeff u,show j (f _ : K⸨X⸩) = _ by rw [hf]⟩
  have le : k⟮j (u : K⸨X⸩)⟯ ≤ H := adjoin_simple_le_iff.mpr huH
  intro z hz
  have h : IsAlgebraic H z := IsAlgebraic.tower_top_of_subalgebra_le
    (show k⟮j (u : K⸨X⸩)⟯.toSubalgebra ≤ H.toSubalgebra from le) (mem_acl.mp hz)
  have eq := eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure H E)
  obtain ⟨b,hb⟩ := mem_bot.mp (eq ▸ mem_algebraicClosure_iff.mpr h)
  obtain ⟨c,hc⟩ := b.2
  exact ⟨(f c : K⸨X⸩),hc.trans hb⟩
end
end Audit104.CarrierLift
