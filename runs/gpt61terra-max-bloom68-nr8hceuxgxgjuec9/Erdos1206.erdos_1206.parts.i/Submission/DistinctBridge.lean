import Submission.Coloring

/-!
# Four-distinct squarefree coloring bridge

A proper coloring for four-distinct collisions implies the existing full
cube-Sidon coloring bridge, conditional on `NoThreeCubesInAP`. The latter is
Legendre's classical theorem; it is kept as an explicit hypothesis here, not
asserted or assumed as an axiom. No coloring is constructed.
-/

open Filter Finset
open Erdos1206.Coloring

namespace Erdos1206.DistinctBridge

/-- No nonconstant arithmetic progression of three natural-number cubes.
This is the precise classical input left as an explicit hypothesis. -/
def NoThreeCubesInAP : Prop :=
  ∀ a b c : ℕ, a ^ 3 + b ^ 3 = c ^ 3 + c ^ 3 → a = c ∧ b = c

/-- The exact four-distinct no-monochromatic-collision condition. -/
def GlobalNoMonoDistinctCubeCollisions {r : ℕ} (χ : ℕ → Fin r) : Prop :=
  ∀ a b c d : ℕ,
    Squarefree a → Squarefree b → Squarefree c → Squarefree d →
    χ a = χ b → χ a = χ c → χ a = χ d →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → False

/-- Under the classical no-three-cubes hypothesis, all nontrivial
    monochromatic collisions have four distinct roots. -/
theorem globalNoMono_of_distinct {r : ℕ} (hAP : NoThreeCubesInAP)
    (χ : ℕ → Fin r) (hχ : GlobalNoMonoDistinctCubeCollisions χ) :
    GlobalNoMonoCubeCollisions χ := by
  intro a b c d ha hb hc hd habc hacc hadc heq
  by_cases hac : a = c
  · have hp : b ^ 3 = d ^ 3 := by
      rw [← hac] at heq
      omega
    exact Or.inl ⟨hac, Nat.pow_left_injective (by decide : 3 ≠ 0) hp⟩
  by_cases had : a = d
  · have hp : b ^ 3 = c ^ 3 := by
      rw [← had] at heq
      omega
    exact Or.inr ⟨had, Nat.pow_left_injective (by decide : 3 ≠ 0) hp⟩
  by_cases hbc : b = c
  · have hp : a ^ 3 = d ^ 3 := by
      rw [← hbc] at heq
      omega
    exact Or.inr ⟨Nat.pow_left_injective (by decide : 3 ≠ 0) hp, hbc⟩
  by_cases hbd : b = d
  · have hp : a ^ 3 = c ^ 3 := by
      rw [← hbd] at heq
      omega
    exact Or.inl ⟨Nat.pow_left_injective (by decide : 3 ≠ 0) hp, hbd⟩
  by_cases hab : a = b
  · subst b
    obtain ⟨hca, hda⟩ := hAP c d a heq.symm
    exact Or.inl ⟨hca.symm, hda.symm⟩
  by_cases hcd : c = d
  · subst d
    obtain ⟨hac', hbc'⟩ := hAP a b c heq
    exact Or.inl ⟨hac', hbc'⟩
  exact False.elim (hχ a b c d ha hb hc hd habc hacc hadc hab hac had hbc hbd hcd heq)

/-- The four-distinct coloring supplies the explicit `1/(4r)` bound at every
    scale, still conditional on the stated no-three-cubes hypothesis. -/
theorem distinct_coloring_explicit_density {r : ℕ} (hr : 0 < r)
    (hAP : NoThreeCubesInAP) (χ : ℕ → Fin r)
    (hχ : GlobalNoMonoDistinctCubeCollisions χ) :
    ∀ N : ℕ, ∃ S : Finset ℕ,
      S ⊆ (Erdos1206.SquarefreeReduction.squarefreeInterval N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧
      (1 / (4 * (r : ℝ))) * (N : ℝ) ≤ (S.card : ℝ) := by
  exact global_coloring_explicit_density hr χ (globalNoMono_of_distinct hAP χ hχ)

/-- A four-distinct squarefree coloring and the explicit classical input
    imply the original eventual positive-density assertion. -/
theorem erdos1206_of_distinct_coloring {r : ℕ} (hr : 0 < r)
    (hAP : NoThreeCubesInAP) (χ : ℕ → Fin r)
    (hχ : GlobalNoMonoDistinctCubeCollisions χ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∃ S : Finset ℕ,
      S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ) := by
  exact erdos1206_of_global_coloring hr χ (globalNoMono_of_distinct hAP χ hχ)

#print axioms globalNoMono_of_distinct
#print axioms distinct_coloring_explicit_density
#print axioms erdos1206_of_distinct_coloring

end Erdos1206.DistinctBridge
