import Submission.Peel713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The usual little-oh estimate at the book-free graph's own order suffices
for the uniform `m≤n` hypothesis. Small fixed orders need no D9 estimate. -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical
noncomputable section

theorem twice_le_sq (m : ℕ) (L : SimpleGraph (Fin m)) : twice L ≤ (m : ℝ)^2 := by
  have h : 2*L.edgeFinset.card ≤ m*m := by
    rw [L.two_mul_card_edgeFinset]
    simpa only [Fintype.card_prod,Fintype.card_fin] using card_le_univ (univ.filter fun p : Fin m × Fin m => L.Adj p.1 p.2)
  unfold twice; rw [sq]; exact_mod_cast h

/-- Useful for feeding in an estimate stated only at large *remainder* orders. -/
theorem uniform_of_own_order (h : ∀ r : ℝ, 0 < r → ∃ M : ℕ, ∀ m ≥ M, ∀ L : SimpleGraph (Fin m),
    D9Free L → twice L^2/(5*(m : ℝ)) ≤ (covered L).card + r*(m : ℝ)^2) : UniformCoverage := by
  intro r hr; obtain ⟨M,hM⟩ := h r hr
  obtain ⟨k,hk⟩ := exists_nat_gt ((M : ℝ)^4/r+1)
  refine ⟨k,?_⟩; intro N hN m hm L hf
  have hmn : (m : ℝ) ≤ N := by exact_mod_cast hm
  by_cases hbig : M ≤ m
  · exact (hM m hbig L hf).trans (by gcongr)
  have hkn : (k : ℝ) ≤ N := by exact_mod_cast hN
  have hmM : (m : ℝ) ≤ M := by exact_mod_cast le_of_not_ge hbig
  have hn : 1 ≤ (N : ℝ) := by linarith [div_nonneg (pow_nonneg (Nat.cast_nonneg M) 4) hr.le]
  have herr : (M : ℝ)^4 ≤ r*(N : ℝ)^2 := by
    have hh : (M : ℝ)^4/r ≤ N := by linarith
    exact ((div_le_iff₀ hr).mp hh).trans (by rw [mul_comm (N : ℝ) r]; gcongr; nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr hn)])
  have hd : twice L^2/(5*(m : ℝ)) ≤ twice L^2 := by
    rcases m with _|m
    · simp; positivity
    · apply div_le_self (sq_nonneg _); push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have ht := pow_le_pow_left₀ (by unfold twice; positivity) (twice_le_sq m L) 2
  have hfour : ((m : ℝ)^2)^2 ≤ (M : ℝ)^4 := by rw [← pow_mul]; exact pow_le_pow_left₀ (by positivity) hmM _
  linarith only [hd,ht,hfour,herr,Nat.cast_nonneg (α := ℝ) (covered L).card]

end
end Erdos713.Peel
