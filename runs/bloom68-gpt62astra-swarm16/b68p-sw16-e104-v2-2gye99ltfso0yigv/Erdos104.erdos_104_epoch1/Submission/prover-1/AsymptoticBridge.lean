import FormalConjecturesUtil

/-! Reducing a little-o estimate for maxima to uniform integer bounds on point sets. -/

open Filter Asymptotics

namespace Erdos104

/-- An integer form of the little-o estimate, avoiding all limits and suprema on the right. -/
theorem config_littleO_iff {X : Type*} [Infinite X] (f : Finset X → ℕ)
    (hbd : ∀ n : ℕ, BddAbove {k : ℕ | ∃ s : Finset X, s.card = n ∧ f s = k}) :
    (fun n : ℕ => ((sSup {k : ℕ | ∃ s : Finset X, s.card = n ∧ f s = k} : ℕ) : ℝ))
        =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) ↔
    ∀ k : ℕ, ∃ N : ℕ, ∀ s : Finset X, N ≤ s.card → k * f s ≤ s.card ^ 2 := by
  have hn (n : ℕ) : Set.Nonempty {k : ℕ | ∃ s : Finset X, s.card = n ∧ f s = k} := by
    obtain ⟨s, h⟩ := Infinite.exists_subset_card_eq X n
    exact ⟨_, s, h, rfl⟩
  rw [isLittleO_iff_nat_mul_le]
  simp only [eventually_atTop, Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg _)]
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h k
    refine ⟨N, fun s hs => ?_⟩
    have hb : f s ≤ sSup {k : ℕ | ∃ t : Finset X, t.card = s.card ∧ f t = k} :=
      le_csSup (hbd s.card) ⟨s, rfl, rfl⟩
    have := hN _ hs
    apply (Nat.mul_le_mul_left k hb).trans
    exact_mod_cast this
  · intro h k
    obtain ⟨N,hN⟩ := h k
    refine ⟨N, fun n hnN => ?_⟩
    obtain ⟨s, hsn, hfs⟩ := Nat.sSup_mem (hn n) (hbd n)
    rw [← hfs, ← hsn]
    rw [← hsn] at hnN
    exact_mod_cast hN s hnN

end Erdos104
