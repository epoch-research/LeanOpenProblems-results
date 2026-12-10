import Submission.Lower.ConstructibleBridge

/-! Coordinate images of polynomial constructible families. -/

noncomputable section

namespace Erdos571LowerAudit

open MvPolynomial PrimeSpectrum

namespace PolynomialConstructible

variable {R K σ α β : Type*} [CommRing R] [CommRing K]

/-- Add one polynomial equation to every basic piece of a finite union. -/
def addEquation (S : PolynomialConstructible R σ) (p : MvPolynomial σ R) :
    PolynomialConstructible R σ :=
  S.image fun B => ⟨B.f, B.n + 1, Fin.cases p B.g⟩

@[simp] theorem holds_addEquation (S : PolynomialConstructible R σ) (p : MvPolynomial σ R)
    (φ : R →+* K) (x : σ → K) :
    (S.addEquation p).Holds φ x ↔ S.Holds φ x ∧ eval₂ φ x p = 0 := by
  classical
  simp only [Holds, addEquation, Finset.mem_image, exists_exists_and_eq_and]
  simp only [BasicPolynomialCondition.Holds, Fin.forall_fin_succ, Fin.cases_zero,
    Fin.cases_succ]
  aesop

/-- The graph of a coordinate, keeping the original parameter coordinates. -/
def coordinateGraph (S : PolynomialConstructible R (α ⊕ β)) (i : β) :
    PolynomialConstructible R ((α ⊕ Unit) ⊕ β) :=
  (S.rename (Sum.map Sum.inl id)).addEquation (X (Sum.inl (Sum.inr ())) - X (Sum.inr i))

@[simp] theorem holds_coordinateGraph (S : PolynomialConstructible R (α ⊕ β)) (i : β)
    (φ : R →+* K) (t : α → K) (x : K) (z : β → K) :
    (S.coordinateGraph i).Holds φ (Sum.elim (Sum.elim t (fun _ => x)) z) ↔
      S.Holds φ (Sum.elim t z) ∧ z i = x := by
  rw [coordinateGraph, holds_addEquation, holds_rename]
  have h : Sum.elim (Sum.elim t (fun _ : Unit => x)) z ∘ Sum.map Sum.inl id =
      Sum.elim t z := by
    funext a; cases a <;> rfl
  simp [h, sub_eq_zero, eq_comm]

/-- Specialize parameter coordinates into the coefficient ring of a new description. -/
def specialize (S : PolynomialConstructible R (α ⊕ β)) (φ : R →+* K) (t : α → K) :
    PolynomialConstructible K β :=
  PrimeSpectrum.ConstructibleSetData.map (specializeParameters φ t) S

@[simp] theorem holds_specialize {L : Type*} [CommRing L]
    (S : PolynomialConstructible R (α ⊕ β)) (φ : R →+* K) (t : α → K)
    (ψ : K →+* L) (z : β → L) :
    (S.specialize φ t).Holds ψ z ↔ S.Holds (ψ.comp φ) (Sum.elim (ψ ∘ t) z) := by
  simp [Holds, specialize, PrimeSpectrum.ConstructibleSetData.map,
    BasicPolynomialCondition.Holds, BasicConstructibleSetData.map]

variable [Finite α] [Finite β]

/-- The universal unary coordinate projection, still a fixed description over `R`. -/
def coordinateProjection (S : PolynomialConstructible R (α ⊕ β)) (i : β) :
    PolynomialConstructible R (α ⊕ Unit) :=
  (S.coordinateGraph i).projection

@[simp] theorem holds_coordinateProjection {F : Type*} [Field F] [IsAlgClosed F]
    (S : PolynomialConstructible R (α ⊕ β)) (i : β)
    (φ : R →+* F) (t : α → F) (x : F) :
    (S.coordinateProjection i).Holds φ (Sum.elim t (fun _ => x)) ↔
      ∃ z ∈ S.fiber φ t, z i = x := by
  simp [coordinateProjection, fiber]

/-- Coordinate image without parameter coordinates. -/
def coordinateImage [Finite σ] (S : PolynomialConstructible R σ) (i : σ) :
    PolynomialConstructible R Unit :=
  ((S.rename (Sum.inr : σ → Unit ⊕ σ)).addEquation
    (X (Sum.inl ()) - X (Sum.inr i))).projection

@[simp] theorem holds_coordinateImage {F : Type*} [Field F] [IsAlgClosed F] [Finite σ]
    (S : PolynomialConstructible R σ) (i : σ) (φ : R →+* F) (x : F) :
    (S.coordinateImage i).Holds φ (fun _ => x) ↔ ∃ z ∈ S.points φ, z i = x := by
  simp [coordinateImage, sub_eq_zero, eq_comm, Function.comp_def]

end PolynomialConstructible

end Erdos571LowerAudit
