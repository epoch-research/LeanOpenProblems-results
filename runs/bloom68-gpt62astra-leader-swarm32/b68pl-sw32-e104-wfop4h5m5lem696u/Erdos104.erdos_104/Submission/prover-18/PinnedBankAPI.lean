import Submission.SnapshotRing

/-! # A small interface for the sparse box of a pinned component

`Law` concerns precisely the pin/unit and auxiliary rows of `SeedSnapModel.system`.
The independent proof in `PinnedBank` uses the full sparse-equation library.
-/
namespace Erdos104.PinnedBank
open CoalescentFrame SeedSnapModel GenericSnap MvPolynomial
noncomputable section
universe u v w r

/-- Spanning box; its presentation by a plain finite product also agrees with the
monomials in the receiving curve pencil. -/
def Box {K σ : Type*} [Field K] [Algebra ℂ K] [Fintype σ] [DecidableEq σ]
    (x : σ → K) (L : ℕ) : Prop :=
  ∃ B : Finset σ, IsTranscendenceBasis ℂ (fun j : B ↦ x j) ∧
    ∃ W : {j // j ∉ B} → ℕ, (∑ j, W j) ≤ L ∧
      Submodule.span (IntermediateField.adjoin ℂ (Set.range fun j : B ↦ x j))
        (Set.range (fun a : (j : {j // j ∉ B}) → Fin (W j + 1) ↦
          ∏ j : {j // j ∉ B}, x (j : σ) ^ (a j).val)) = ⊤

/-- A width and rank test at one actual specializing tuple, with no assumptions
of smoothness on the selected component or its fibers. -/
def Law : Prop :=
  ∀ {I : Type u} {J : Type v} {σ : Type w} {R : Type r} [Fintype I] [Fintype J]
    [Fintype σ] [DecidableEq σ] [Fintype R] {inc : I → J → Prop}
    (i₀ i₁ : I) (j₁ : J) (d : Chart σ I J) (aux : R → SeedSnapModel.Poly σ)
    (P : Ideal (SeedSnapModel.Poly σ)) [P.IsPrime],
    P ∈ (system i₀ i₁ j₁ inc d (Set.range aux)).minimalPrimes →
    ∀ (y : σ → ℂ), P ≤ RingHom.ker (eval y) → ∀ B M : ℕ,
    Fintype.card σ ≤ (Matrix.of fun e j ↦ eval y (pderiv j (aux e))).rank + B →
    (∀ e, SeedWidths.width (aux e) ≤ M) →
    (∀ e : Constraint inc, SeedWidths.width (row i₀ i₁ j₁ d e) ≤ M) →
    Box (point P) (Fintype.card σ * ((B+1)*M))

end
end Erdos104.PinnedBank
