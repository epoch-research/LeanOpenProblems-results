import Submission.Algebraic.BCIncidence

/-! # Uniform fiber bounds from rank and variable counts

Interface for the combinatorial application: finitely many coincidence
patterns, a polynomial evaluation matrix for each, and a marker in each copy.
Every full-row-rank solution is covered automatically, with a *common*
specialization for the whole pattern family and every possible edge level.
-/
namespace BC
open MvPolynomial Matrix Finset
open scoped Matrix
noncomputable section

/-- The entries and markers of a fixed coincidence pattern. -/
structure MarkedSystem (V E M : Type) (s : ℕ) where
  mat : Matrix E M (MvPolynomial V ℤ)
  marks : Fin s → MvPolynomial V ℤ

/-- The markers of a `s`-fold incidence satisfying the edge equations with a
common level vector and full interpolation rank. -/
def MarkedSystem.Realizes {V E M A K : Type} [Fintype M] [Field K] {s : ℕ}
    (S : MarkedSystem V E M s) (c : A × M → K) (z : Fin s → K) : Prop :=
  ∃ (v : V → K) (l : A → K), Function.Surjective (S.mat.map (aeval v)).mulVec ∧
    (∀ a e, ((S.mat.map (aeval v)) *ᵥ (fun m ↦ c (a,m))) e = l a) ∧
    ∀ i, aeval v (S.marks i) = z i

abbrev NonPivot {E M : Type} (u : E ↪ M) := {m : M // m ∉ Set.range u}

def pivotSplit {E M : Type} (u : E ↪ M) : E ⊕ NonPivot u ≃ M := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective u u.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range u))

@[simp] theorem pivotSplit_inl {E M : Type} (u : E ↪ M) (e : E) : pivotSplit u (.inl e) = u e := rfl

theorem card_nonPivot {E M : Type} [Fintype E] [Fintype M] (u : E ↪ M) [Fintype (NonPivot u)] :
    Fintype.card (NonPivot u) = Fintype.card M - Fintype.card E := by
  classical
  have h := Fintype.card_congr (pivotSplit u)
  rw [Fintype.card_sum] at h
  omega

/-- **Uniform incidence-grid theorem**. Only the displayed numerical inequality
on each pattern and realizability of the grid need to be shown by an application.
`c` and `D` do not depend on the prime or on the grid. -/
theorem uniform_system_grid {J A M : Type} [Fintype J] [Fintype A] [Fintype M]
    {V E : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (E j)] {s : ℕ}
    (S : ∀ j, MarkedSystem (V j) (E j) M s)
    (hd : ∀ j, Fintype.card (V j) + Fintype.card A * (Fintype.card M - Fintype.card (E j)) +
      Fintype.card A + 1 < Fintype.card A * Fintype.card M + s) :
    ∃ c : A × M → ℤ, ∃ D N : ℕ, ∀ p > N, [Fact p.Prime] → ∀ B : Finset (ZMod p),
      (∀ z : Fin s → ZMod p, (∀ i, z i ∈ B) → ∃ j, (S j).Realizes (fun i ↦ (c i : ZMod p)) z) →
        B.card ≤ D := by
  classical
  let J' := Σ j, E j ↪ M
  let I (u : J') := ChartInput (V u.1) A (NonPivot u.2)
  let f (u : J') : (A × M) ⊕ Fin s → MvPolynomial (I u) ℤ :=
    chart (pivotSplit u.2) (S u.1).mat (S u.1).marks
  have hdim (u : J') : Fintype.card (I u) < Fintype.card (A × M) + s := by
    simp only [I, ChartInput, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, card_nonPivot]
    simpa [Nat.add_assoc] using hd u.1
  obtain ⟨c,D,N,h⟩ := uniform_chart_grid f hdim
  refine ⟨c,D,N,?_⟩
  intro p hp _ B cover
  apply h p hp B
  intro z hz
  obtain ⟨j,v,l,hsur,hlev,hmarks⟩ := cover z hz
  obtain ⟨u,hu⟩ := exists_pivot _ hsur
  use ⟨j,u⟩
  obtain ⟨x,hx⟩ := chart_covers (pivotSplit u) (S j).mat (S j).marks v
    (fun i ↦ (c i : ZMod p)) l hlev hu
  refine ⟨x,?_⟩
  rw [show (fun i ↦ aeval v ((S j).marks i)) = z from funext hmarks] at hx
  exact hx

end
end BC
