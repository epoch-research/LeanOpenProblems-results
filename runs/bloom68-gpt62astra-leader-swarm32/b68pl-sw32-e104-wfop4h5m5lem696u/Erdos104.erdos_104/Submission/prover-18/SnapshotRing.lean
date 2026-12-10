import Submission.PinnedShot
import Submission.RegularSnapshot

/-! The specialization to ordinary real snapshots is a ring homomorphism on an actual
subring of the generic component field. It need not extend to the whole function field or
to the coefficient field of every form used after a pencil change. -/
namespace Erdos104.SnapshotRing
open CoalescentFrame SeedSnapModel GenericSnap Filter MvPolynomial
noncomputable section

variable {k : Type*} [Field k]
variable {σ T : Type*}

/-- For each ordinary specializing snapshot the regular domain contains literal lifts of
*all* rational formulas with usable denominator, not just the original coordinate polynomials. -/
theorem model (P : Ideal (MvPolynomial σ k)) [P.IsPrime] (x : σ → k) (ht : P ≤ RingHom.ker (eval x)) :
    ∃ A : Subring (Carrier P), ∃ f : A →+* k, ∀ a : Expr (MvPolynomial σ k), a.valid (eval x) →
      ∃ y : A, (y : Carrier P) = a.val (image P) ∧ f y = a.val (eval x) := by
  obtain ⟨A,f,H⟩ := RegularSnapshot.quotient P (eval x) ht
  exact ⟨A,f,fun a ha => H a.num a.den ha⟩

variable {I J : Type*} {inc : I → J → Prop} {i₀ i₁ : I} {j₁ : J}

/-- A literal frame domain for both generic chords and the ordinary proper snapshot. -/
structure Paired {K : Type*} [Field K] (v : I⊕J → Split K) (s : I⊕J → Split ℂ) where
  ring : Subring K
  ev : ring →+* ℂ
  z : I⊕J → ring
  w : I⊕J → ring
  genZ : ∀ l, (z l : K) = (v l).z
  genW : ∀ l, (w l : K) = (v l).w
  realZ : ∀ l, ev (z l) = (s l).z
  realW : ∀ l, ev (w l) = (s l).w

theorem paired (d : Chart σ I J) (x : σ → ℂ) (P : Ideal (SeedSnapModel.Poly σ)) [P.IsPrime]
    (hP : P ≤ RingHom.ker (eval x)) (hdom : valid d (eval x)) :
    Nonempty (Paired (value d (image P)) (value d (eval x))) := by
  classical
  obtain ⟨A,f,H⟩ := model P x hP
  choose Z hZ hZ' using fun l => H (d l).z (hdom l).1
  choose W hW hW' using fun l => H (d l).w (hdom l).2
  exact ⟨⟨A,f,Z,W,hZ,hW,hZ',hW'⟩⟩

theorem paired_at (A : RealFamily inc) (d : Chart σ I J) (x : ℕ → σ → ℂ) (P : Ideal (SeedSnapModel.Poly σ))
    [P.IsPrime] (u : Filter ℕ) (hu : ∀ᶠ t in u, P ≤ RingHom.ker (eval (x t)) ∧ matchesAt i₀ i₁ j₁ A d x t) :
    ∀ᶠ t in u, Nonempty (Paired (value d (image P)) (A.snap i₀ i₁ j₁ t)) := by
  filter_upwards [hu] with t ht
  rw [← ht.2.2]; exact paired d (x t) P ht.1 ht.2.1

end
end Erdos104.SnapshotRing
