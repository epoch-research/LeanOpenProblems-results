import Submission.R970.F185.Columns
import Submission.R970.F185.Geometry
import Submission.R970.F185.Harmonic

/-! # Box-level consumer on natural parents -/
namespace Erdos970.F185.Box
open Finset
open scoped BigOperators

variable {P G : Type*} (b : Box P G) {K : Rates} {U X : ℝ} {N : ℕ → ℝ}

abbrev rows (b : Box P G) (N : ℕ → ℝ) (p : P) (g : G) : ℝ := N (b.parent p g)

abbrev Cert (b : Box P G) (K : Rates) (U : ℝ) (N : ℕ → ℝ) := Columns K U b.ps b.gs (b.rows N)

def Capped (b : Box P G) (K : Rates) (U : ℝ) (N : ℕ → ℝ) : Prop :=
  ∀ p ∈ b.ps, ∀ g ∈ b.gs, N (b.parent p g) ≤ K.C * U

/-- A multiplicity sum over distinct naturals, not over a list of occurrences. -/
theorem mean_parents (hinj : b.LeafInjective) (D : b.Cert K U N) (hU : 0 ≤ U) :
    K.gain * U * b.parents.card ≤ ∑ d ∈ b.parents, N d := by
  rw [b.sum_parents hinj, b.card_parents hinj, Nat.cast_mul, ← mul_assoc]
  exact D.mean hU

/-- Generic threshold predicate and reciprocal mass in one box. -/
theorem local_mass (hinj : b.LeafInjective) (D : b.Cert K U N) (cap : b.Capped K U N)
    (hU : 0 < U) (win : b.Dyadic X) :
    K.share * mass b.parents ≤ mass (marked b.parents N (K.level * U)) := by
  apply marked_mass K.level_pos.le K.C_pos hU win.pos win.range
  · rw [show 2 * K.level = K.gain by unfold Rates.level; ring]
    exact b.mean_parents hinj D hU.le
  · intro d hd
    obtain ⟨p,hp,g,hg,rfl⟩ := b.mem_parents.mp hd
    exact cap p hp g hg

/-- Direct harmonic mark multiplicity; deliberately no `Capped` on actual counts. -/
theorem local_weighted (hinj : b.LeafInjective) (D : b.Cert K U N) (hU : 0 ≤ U)
    (win : b.Dyadic X) :
    ((K.gain * U) / 2) * mass b.parents ≤ ∑ d ∈ b.parents, N d / d := by
  apply weighted_mass_of_mean (mul_nonneg K.gain_pos.le hU) win.pos win.range
    (b.mean_parents hinj D hU)
  intro d hd
  obtain ⟨p,hp,g,hg,rfl⟩ := b.mem_parents.mp hd
  exact D.nonneg p hp g hg
end Erdos970.F185.Box
