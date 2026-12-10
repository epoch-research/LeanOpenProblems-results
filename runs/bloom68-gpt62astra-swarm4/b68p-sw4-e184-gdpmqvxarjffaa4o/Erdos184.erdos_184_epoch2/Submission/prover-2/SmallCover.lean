import Submission.SCStep
import Submission.SCIter
import Submission.SCPrune

/-! # Linear cost for a graph with a polynomially small vertex cover -/

namespace EG

variable {V : Type*} [DecidableEq V]

/-- The power drop can be iterated a fixed number of times to leave any positive
excess over exponent one on the number of cover vertices. -/
theorem cover_budget_of_reduction (hr : ∃ (C : ℕ) (a : ℝ), 0 < a ∧ a < 1 ∧ SC.Reduces V C a)
    (δ : ℝ) (hδ : 0 < δ) : SC.Budget V δ := by
  obtain ⟨C,a,ha,ha',h⟩ := hr
  exact SC.iterate_budget ha ha' (fun _ he ↦ SC.budget_step h SC.peels ha ha' he) δ hδ

theorem smallCover_of_reduction (hr : ∃ (C : ℕ) (a : ℝ), 0 < a ∧ a < 1 ∧ SC.Reduces V C a)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ (E : Finset (Sym2 V)) (Y : Finset V) (n : ℕ), simple E → cover E Y →
      (verts E).card ≤ n → (Y.card : ℝ) ^ (1 + δ) ≤ n → cost E ≤ D*n :=
  SC.small_cover_nat (cover_budget_of_reduction hr δ hδ)

/-- Integer-only form, for use with cardinality estimates on a root bank or
on a set of high-degree vertices. -/
theorem smallCover_pow_of_reduction (hr : ∃ (C : ℕ) (a : ℝ), 0 < a ∧ a < 1 ∧ SC.Reduces V C a)
    (k : ℕ) (hk : 0 < k) : ∃ D : ℕ, ∀ (E : Finset (Sym2 V)) (Y : Finset V) (n : ℕ),
      simple E → cover E Y → (verts E).card ≤ n → Y.card^(k+1) ≤ n^k → cost E ≤ D*n := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  obtain ⟨D,hD⟩ := smallCover_of_reduction hr (1/(k:ℝ)) (by positivity)
  refine ⟨D, fun E Y n hs hc hn hpow ↦ hD E Y n hs hc hn ?_⟩
  have h : ((Y.card:ℝ) ^ (1 + 1/(k:ℝ))) ^ k ≤ (n:ℝ)^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hand : (1 + 1/(k:ℝ)) * k = ↑(k+1 : ℕ) := by push_cast; field_simp
    rw [hand, Real.rpow_natCast]
    exact_mod_cast hpow
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk.ne').mp h

end EG
