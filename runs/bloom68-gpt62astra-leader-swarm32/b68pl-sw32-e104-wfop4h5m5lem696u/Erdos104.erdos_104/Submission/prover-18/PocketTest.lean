import Submission.SnapshotRing
import Submission.MarkedPocket

/-! A uniform test on an actual pinned generic chart indexed only by its stable roster.
The box predicate in this interface is over a literal finite monomial range. -/
noncomputable section
namespace Erdos104.PocketTest
open CoalescentFrame SeedSnapModel SnapshotRing GenericSnap Finset

abbrev Bank {σ E : Type*} [Field E] [Algebra ℂ E] [Fintype σ] [DecidableEq σ]
    (x : σ → E) (L : ℕ) : Prop :=
  ∃ J : Finset σ, IsTranscendenceBasis ℂ (fun i : J => x i) ∧
    ∃ d : {i // i∉J} → ℕ, (∑ i, d i) ≤ L ∧
      Submodule.span (IntermediateField.adjoin ℂ (Set.range (fun i : J => x i)))
        (Set.range (fun e : ∀ i, Fin (d i+1) => ∏ i : {j // j∉J}, x i ^ (e i).val)) = ⊤

/-- This quantitative predicate mentions no realizing filters, chart polynomials,
differentiation, field genus, DC decomposition, or height bounds on the model. -/
def Reject (d Q K : ℕ) : Prop := ∀ {R V : Type} [DecidableEq R] [DecidableEq V] [Fintype V]
    {idx : R→Fin 3→V} {H : Finset R} {U0 : Finset V} {n : ℕ}
    (A : MarkedPocket.Selection (MarkedPocket.slots idx) H U0 n d) {σ : Type} [Fintype σ] [DecidableEq σ]
    (q : Ideal (MvPolynomial σ ℂ)) [q.IsPrime] {inc : A.U→A.O→Prop} (F : RealFamily inc)
    (i₀ i₁ : A.U) (j₁ : A.O) (t : ℕ) (v : A.U⊕A.O → Split (Carrier q)),
    (∀e j, inc (A.localSlot e j) e) → (∃ k, A.localSlot j₁ k = i₁) →
    Paired v (F.snap i₀ i₁ j₁ t) → Pinned i₀ i₁ j₁ inc v →
    (∀e f : A.O, e≠f → ∀a:ℂ, chord (v (.inr e)) (v (.inr f)) ≠ algebraMap ℂ _ a) →
    (∀j:σ,∃i:A.U, point q j=(v (.inl i)).z ∨ point q j=(v (.inl i)).w) →
    Bank (point q) (Fintype.card σ * Q) → K*(Fintype.card σ + 1)^2 ≤ A.U.card → False

def Law : Prop := ∀ d Q : ℕ, 0 < d → ∃ K : ℕ, Reject d Q K

end Erdos104.PocketTest
