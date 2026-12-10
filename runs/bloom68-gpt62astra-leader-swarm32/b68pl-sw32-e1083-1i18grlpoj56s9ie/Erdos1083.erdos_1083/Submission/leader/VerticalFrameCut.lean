import Submission.CoordinateDerivations
import Submission.PolynomialFrameDerivation

/-! Detect a frame-transverse cut by a vertical jet on a generic component.
The frame derivation on the coefficient field is extended to the function field with
prescribed velocities on a Noether projection; subtracting this extension from the
ambient vector field produces a genuinely vertical ordinary tangent test. -/

namespace Erdos1083.VerticalFrameCut

open MvPolynomial
open Erdos1083.FrameDerivation

noncomputable section

variable {k K L σ ι : Type*} [Field k] [Field K] [Field L] [Algebra k K]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L]

/-- Extend a frame derivation along a characteristic-zero function field tower, prescribing
any velocities on a relative transcendence basis (not necessarily coordinate projections). -/
theorem exists_extension [CharZero k] (d : Derivation k K K) {y : ι → L}
    (hy : IsTranscendenceBasis K y) (w : ι → L) :
    ∃ D : Derivation k L L, (∀ a : K, D (algebraMap K L a) = algebraMap K L (d a)) ∧
      (∀ i, D (y i) = w i) := by
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis k K
  let x : T → K := Subtype.val
  obtain ⟨D,hD,_⟩ := CoordinateDerivations.existsUnique_derivation (hT.sumElim_comp hy)
    (Sum.elim w (fun i : T ↦ algebraMap K L (d (x i))))
  refine ⟨D, ?_, fun i ↦ hD (.inl i)⟩
  have h : D.compAlgebraMap K = (Algebra.linearMap K L).compDer d := by
    apply CoordinateDerivations.ext hT
    exact fun i ↦ hD (.inr i)
  intro a
  exact congrArg (fun E : Derivation k K L ↦ E a) h


variable [Fintype σ]

/-- A directional derivative at a generic point, in an ordinary (coefficient-fixing) direction. -/
def jet (x u : σ → L) (p : MvPolynomial σ K) : L :=
  ∑ i, u i * aeval x (pderiv i p)

@[simp] theorem jet_zero_vec (x : σ → L) (p : MvPolynomial σ K) :
    jet x 0 p = 0 := by simp [jet]

@[simp] theorem jet_C (x u : σ → L) (a : K) : jet x u (C a) = 0 := by simp [jet]

@[simp] theorem jet_X (x u : σ → L) (i : σ) : jet (K := K) x u (X i) = u i := by
  classical
  simp [jet, pderiv_X, Pi.single_apply, apply_ite]

@[simp] theorem jet_add (x u : σ → L) (p q : MvPolynomial σ K) :
    jet x u (p + q) = jet x u p + jet x u q := by simp [jet, mul_add, Finset.sum_add_distrib]

theorem jet_mul (x u : σ → L) (p q : MvPolynomial σ K) :
    jet x u (p*q) = aeval x p * jet x u q + aeval x q * jet x u p := by
  simp only [jet, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ ↦ by ring)

omit [IsScalarTower k K L] in
/-- At a generic point, the difference between the ambient field and an extension of the
coefficient derivation is an ordinary linear jet, evaluated on the velocity discrepancy. -/
theorem eval_lift_sub_deriv (d : Derivation k K K) (D : Derivation k L L)
    (hd : ∀ a : K, D (algebraMap K L a) = algebraMap K L (d a))
    (v : σ → MvPolynomial σ K) (x : σ → L) (p : MvPolynomial σ K) :
    aeval x (lift d v p) - D (aeval x p) = jet x (fun i ↦ aeval x (v i) - D (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hd]
  | add p q hp hq => simp only [map_add, jet_add]; rw [← hp, ← hq]; ring
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, lift_X,
      jet_mul, jet_X, ← hp]
    ring

/-- Given a transverse ambient frame field and any polynomial normalization whose restrictions
form a transcendence basis, there is a nonzero field-valued velocity vertical to every base
parameter and computing *all* ambient derivatives of equations at the generic point. -/
theorem exists_vertical [CharZero k] (d : Derivation k K K) (v : σ → MvPolynomial σ K)
    (x : σ → L) (t : ι → MvPolynomial σ K) (ht : IsTranscendenceBasis K (fun j ↦ aeval x (t j)))
    (h : ∃ f : MvPolynomial σ K, aeval x f = 0 ∧ aeval x (lift d v f) ≠ 0) :
    ∃ u : σ → L, u ≠ 0 ∧ (∀ j, jet x u (t j) = 0) ∧
      (∀ f : MvPolynomial σ K, aeval x f = 0 → jet x u f = aeval x (lift d v f)) := by
  obtain ⟨D,hD,hDt⟩ := exists_extension d ht (fun j ↦ aeval x (lift d v (t j)))
  let u := fun i ↦ aeval x (v i) - D (x i)
  have hjet (f : MvPolynomial σ K) (hf : aeval x f = 0) : jet x u f = aeval x (lift d v f) := by
    simpa [u, hf] using (eval_lift_sub_deriv d D hD v x f).symm
  refine ⟨u, ?_, ?_, hjet⟩
  · intro hu
    obtain ⟨f,hf,hdf⟩ := h
    exact hdf ((hjet f hf).symm.trans (hu ▸ jet_zero_vec x f))
  · intro j
    rw [show jet x u (t j) = _ from (eval_lift_sub_deriv d D hD v x (t j)).symm]
    rw [hDt j, sub_self]

/-- The bounded vertical conormal-separation property in the jet/Hilbert argument supplies
an actual transverse cut, without needing a conormal theorem for `I/I²`. `Admissible` may
be any constraint on low weighted degree or support. -/
theorem exists_admissible_cut [CharZero k]
    (d : Derivation k K K) (v : σ → MvPolynomial σ K)
    (x : σ → L) (t : ι → MvPolynomial σ K) (ht : IsTranscendenceBasis K (fun j ↦ aeval x (t j)))
    (Admissible : MvPolynomial σ K → Prop)
    (jets : ∀ u : σ → L, u ≠ 0 → (∀ j, jet x u (t j) = 0) →
      ∃ g : MvPolynomial σ K, Admissible g ∧ aeval x g = 0 ∧ jet x u g ≠ 0)
    (h : ∃ f : MvPolynomial σ K, aeval x f = 0 ∧ aeval x (lift d v f) ≠ 0) :
    ∃ g : MvPolynomial σ K, Admissible g ∧ aeval x g = 0 ∧ aeval x (lift d v g) ≠ 0 := by
  obtain ⟨u,hu,htan,heval⟩ := exists_vertical d v x t ht h
  obtain ⟨g,hg,hx,hj⟩ := jets u hu htan
  exact ⟨g, hg, hx, (heval g hx) ▸ hj⟩

end

end Erdos1083.VerticalFrameCut
