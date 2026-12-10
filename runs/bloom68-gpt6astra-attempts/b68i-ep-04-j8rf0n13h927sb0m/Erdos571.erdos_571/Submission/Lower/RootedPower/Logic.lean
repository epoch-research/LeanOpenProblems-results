import Submission.Lower.ConstructibleGL

/-! Finite Boolean polynomial formulas, interpreted by one integer constructible description. -/
noncomputable section
namespace Erdos571Proof.RootedPowerLower
open Erdos571LowerAudit MvPolynomial

namespace Formula
variable {R K σ : Type*} [CommRing R]

/-- Only finite conjunctions and disjunctions are needed for embedding conditions. -/
inductive Expr (R σ : Type*) [CommRing R] where
  | zero (p : MvPolynomial σ R)
  | nonzero (p : MvPolynomial σ R)
  | and (p q : Expr R σ)
  | or (p q : Expr R σ)
  | top
  | bot

variable [Field K]
def Holds (φ : R →+* K) (x : σ → K) : Expr R σ → Prop
  | .zero p => eval₂ φ x p = 0
  | .nonzero p => eval₂ φ x p ≠ 0
  | .and p q => Holds φ x p ∧ Holds φ x q
  | .or p q => Holds φ x p ∨ Holds φ x q
  | .top => True
  | .bot => False

private def meetBasic (B C : BasicPolynomialCondition R σ) : BasicPolynomialCondition R σ :=
  ⟨B.f * C.f, B.n + C.n, Fin.addCases B.g C.g⟩

private theorem holds_meetBasic (B C : BasicPolynomialCondition R σ)
    (φ : R →+* K) (x : σ → K) :
    (meetBasic B C).Holds φ x ↔ B.Holds φ x ∧ C.Holds φ x := by
  simp only [BasicPolynomialCondition.Holds, meetBasic, Fin.forall_fin_add,
    Fin.addCases_left, Fin.addCases_right, eval₂_mul, ne_eq, mul_eq_zero, not_or]
  tauto

def description : Expr R σ → PolynomialConstructible R σ
  | .zero p => {⟨1, 1, fun _ => p⟩}
  | .nonzero p => {⟨p, 0, Fin.elim0⟩}
  | .and p q => ((description p).product (description q)).image (fun b => meetBasic b.1 b.2)
  | .or p q => description p ∪ description q
  | .top => {⟨1, 0, Fin.elim0⟩}
  | .bot => ∅

@[simp] theorem holds_description (p : Expr R σ) (φ : R →+* K) (x : σ → K) :
    (description p).Holds φ x ↔ Holds φ x p := by
  classical
  induction p with
  | zero p => simp [description, PolynomialConstructible.Holds,
      BasicPolynomialCondition.Holds, Holds]
  | nonzero p => simp [description, PolynomialConstructible.Holds,
      BasicPolynomialCondition.Holds, Holds]
  | top => simp [description, PolynomialConstructible.Holds,
      BasicPolynomialCondition.Holds, Holds]
  | bot => simp [description, PolynomialConstructible.Holds, Holds]
  | and p q hp hq =>
      rw [Holds, ← hp, ← hq]
      constructor
      · rintro ⟨B, hB, hholds⟩
        obtain ⟨⟨B₁,B₂⟩, hmem, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨hm₁,hm₂⟩ := Finset.mem_product.mp hmem
        obtain ⟨hh₁,hh₂⟩ := (holds_meetBasic B₁ B₂ φ x).mp hholds
        exact ⟨⟨B₁,hm₁,hh₁⟩,⟨B₂,hm₂,hh₂⟩⟩
      · rintro ⟨⟨B₁,hm₁,hh₁⟩,⟨B₂,hm₂,hh₂⟩⟩
        exact ⟨meetBasic B₁ B₂,
          Finset.mem_image.mpr ⟨(B₁,B₂), Finset.mem_product.mpr ⟨hm₁,hm₂⟩, rfl⟩,
          (holds_meetBasic B₁ B₂ φ x).mpr ⟨hh₁,hh₂⟩⟩
  | or p q hp hq =>
      simp only [description, PolynomialConstructible.Holds, Finset.mem_union,
        or_and_right, exists_or]
      exact or_congr hp hq

/-- Finite universal and existential quantifiers, expanded before choosing the field. -/
def all {ι : Type*} [Fintype ι] (f : ι → Expr R σ) : Expr R σ :=
  (Finset.univ.toList.map f).foldr Expr.and Expr.top

def any {ι : Type*} [Fintype ι] (f : ι → Expr R σ) : Expr R σ :=
  (Finset.univ.toList.map f).foldr Expr.or Expr.bot

private theorem holds_fold_and (l : List (Expr R σ)) (φ : R →+* K) (x : σ → K) :
    Holds φ x (l.foldr Expr.and Expr.top) ↔ ∀ p ∈ l, Holds φ x p := by
  induction l with
  | nil => simp [Holds]
  | cons p l ih => simp [Holds, ih]

private theorem holds_fold_or (l : List (Expr R σ)) (φ : R →+* K) (x : σ → K) :
    Holds φ x (l.foldr Expr.or Expr.bot) ↔ ∃ p ∈ l, Holds φ x p := by
  induction l with
  | nil => simp [Holds]
  | cons p l ih => simp [Holds, ih]

@[simp] theorem holds_all {ι : Type*} [Fintype ι] (f : ι → Expr R σ)
    (φ : R →+* K) (x : σ → K) : Holds φ x (all f) ↔ ∀ i, Holds φ x (f i) := by
  classical
  simp [all, holds_fold_and]

@[simp] theorem holds_any {ι : Type*} [Fintype ι] (f : ι → Expr R σ)
    (φ : R →+* K) (x : σ → K) : Holds φ x (any f) ↔ ∃ i, Holds φ x (f i) := by
  classical
  simp [any, holds_fold_or]

/-- Substitution of coordinate labels in a finite Boolean formula. -/
def rename {τ : Type*} (f : σ → τ) : Expr R σ → Expr R τ
  | .zero p => .zero (MvPolynomial.rename f p)
  | .nonzero p => .nonzero (MvPolynomial.rename f p)
  | .and p q => .and (rename f p) (rename f q)
  | .or p q => .or (rename f p) (rename f q)
  | .top => .top
  | .bot => .bot

@[simp] theorem holds_rename {τ : Type*} (f : σ → τ) (p : Expr R σ)
    (φ : R →+* K) (x : τ → K) :
    Holds φ x (rename f p) ↔ Holds φ (x ∘ f) p := by
  induction p <;> simp_all [rename, Holds, MvPolynomial.eval₂_rename]

end Formula
end Erdos571Proof.RootedPowerLower
