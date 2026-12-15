import Submission.MomentBase

/-! The two steps in bounding the multiplicity of a pair of keys:
first the independent translations of the designs, then the independent hashes. -/
namespace Erdos66.Book
open Finset Real Filter

def MediumStep : Prop := ∀ {B : Book} {q : Params} {a b : ℕ}, B.Window q a b → a < b →
    ∀ (τ : Table) (n r : ℤ) (l t : ℕ),
    B.StepOK b (B.candidates τ a b n r l) t (mediumCost q t)

def Separated (B : Book) (u : Table) (b i k : ℕ) (T : Finset ℤ) : Prop :=
  ∀ s ⊆ T, (∀ x ∈ s, ∀ y ∈ s, u (B.urn b i x) % B.hashes b = u (B.urn b i y) % B.hashes b) →
    (s.image (fun x : ℤ ↦ (x : ZMod (B.D i)))).card ≤ k

def HashTail : Prop := ∀ q : Params, ∃ k : ℕ, ∀ (b : ℕ) (B : Book), B.Valid q b →
  ∀ i ∈ B.active b, ∀ T : Finset ℤ, (T.card : ℝ) ≤ exp (q.γ*b/4) →
    ∀ ν : Law Table, ν.Indep (B.urns b) B.colors →
      ν.prob (fun u ↦ ¬B.Separated u b i k T) ≤ exp (-(12*b:ℝ))

def TrimLaws : Prop := ∀ q : Params, ∃ k : ℕ, ∀ᶠ b : ℕ in atTop,
  ∀ (B : Book), B.Valid q b →
    (∀ μ : Law Table, μ.Indep (B.nodes b) B.shifts →
      μ.prob (fun τ ↦ ¬B.Scarce τ q b) ≤ 1/(b:ℝ)^3) ∧
    (∀ (τ : Table), B.Scarce τ q b → ∀ ν : Law Table, ν.Indep (B.urns b) B.colors →
      ν.prob (fun u ↦ ¬B.Thin τ u q b ((k+2)^q.L)) ≤ 1/(b:ℝ)^3)

end Erdos66.Book
