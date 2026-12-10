import Submission.Proof.CarrierLiftSigned
import Submission.Proof.CarrierLiftAxes

/-! # The exceptional horizontal plane and extending constants

On `Z=0` a real nonzero point of the surface projects to the single circle
of squared radius four. It cannot carry three distinct collinear marks. -/
namespace Audit104.CarrierLift
noncomputable section
open Matrix IntermediateField RectangleIncidence
variable {r R : Type*} [Field r] [Field R] [Algebra r R]

theorem real_plane_guard [LinearOrder R] [IsStrictOrderedRing R] {P : Fin 3 → P3 R} {n : P3 R} {t l : R}
    (hn : n ≠ 0) (eq : ∀ i, P i ⬝ᵥ n = t) (hs : ∀ i, surface (P i 0) (P i 1) (P i 2) = 0)
    (nz : ∀ i, P i ≠ 0) (ne : P 1 ≠ P 0) (h0 : l ≠ 0) (h1 : l ≠ 1) (col : P 2 = P 0+l • (P 1-P 0)) : PlaneGuard n t := by
  by_cases h : n 0^2+n 1^2=0
  · have n0 : n 0=0 := by nlinarith [sq_nonneg (n 0),sq_nonneg (n 1)]
    have n1 : n 1=0 := by nlinarith [sq_nonneg (n 0),sq_nonneg (n 1)]
    have n2 : n 2≠0 := fun e ↦ hn (funext fun i ↦ by fin_cases i <;> assumption)
    refine .inr ⟨n0,n1,fun ht ↦ ?_⟩
    have z (i) : P i 2=0 := by simpa [dotProduct,Fin.sum_univ_three,n0,n1,ht,n2] using eq i
    let q i := (P i 0)^2+(P i 1)^2
    have four (i) : q i=4 := by
      have nn : q i ≠ 0 := by
        intro h; have ⟨h₀,h₁⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (P i 0)) (sq_nonneg (P i 1))).mp h
        apply nz i; funext j; fin_cases j
        · exact sq_eq_zero_iff.mp h₀
        · exact sq_eq_zero_iff.mp h₁
        · exact z i
      have he := hs i; rw [surface,z,sub_zero] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show q i*(q i-4)=0 by dsimp [q]; linear_combination he)).resolve_left nn)
    have form (i) : P 2 i = P 0 i+l*(P 1 i-P 0 i) := congrFun col i
    have h' := four 2; dsimp [q] at h'; rw [form 0,form 1] at h'
    have d : l*(l-1)*((P 1 0-P 0 0)^2+(P 1 1-P 0 1)^2)=0 := by
      have f := four 1; have g := four 0; dsimp [q] at f g; linear_combination h'-l*f-(1-l)*g
    have H := (mul_eq_zero.mp d).resolve_left (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    have ⟨h₀,h₁⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp H
    apply ne; funext j; fin_cases j
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h₀)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h₁)
    · exact (z 1).trans (z 0).symm
  · exact .inl h

variable {k L : Type*} [Field k] [Field L] [Algebra r k] [Algebra k L] [Algebra r L] [IsScalarTower r k L]

/-- Naturality for entire finite tuples and simultaneous enlargement of the
constants. The target closures are taken inside `L`. -/
theorem map_acl (j : R →ₐ[r] L) {s : Set R} {v : R} (hv : v ∈ acl r s) : j v ∈ acl k (j '' s) := by
  let A := adjoin r s; let B := adjoin k (j '' s)
  have le : A ≤ (B.restrictScalars r).comap j := adjoin_le_iff.mpr (fun c hc ↦ subset_adjoin k _ ⟨c,hc,rfl⟩)
  let f := (j.comp A.val).codRestrict (B.restrictScalars r).toSubalgebra (fun a ↦ le a.2)
  exact mem_acl.mpr ((mem_acl.mp hv).ringHom_of_comp_eq f.toRingHom j.toRingHom f.injective (RingHom.ext fun _ ↦ rfl))

theorem constant_coord [IsAlgClosed k] (j : R →ₐ[r] L) {v : R} (hv : IsAlgebraic r v) : ∃ a : k, algebraMap k L a = j v :=
  mem_bot.mp (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k L) ▸ mem_algebraicClosure_iff.mpr ((hv.algHom j).tower_top k))
end
end Audit104.CarrierLift
