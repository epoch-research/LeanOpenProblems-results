import Submission.VW.Ordinary

/-! Interpolate colorability between successive test lengths. -/

namespace VW

open Filter

/-- A progression of length `k` contains its length-`s` prefix with the same start and step. -/
theorem colorable_mono {s k N M : ℕ} (hk : s ≤ k) (hN : N ≤ M)
    (h : Colorable s M) : Colorable k N := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, ?_⟩
  intro v hv z
  have hv' : v ∈ params s M := by
    simp only [params, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hv ⊢
    obtain ⟨⟨ha, hd⟩, hdpos, hlast⟩ := hv
    refine ⟨⟨ha.trans_le hN, hd.trans_le hN⟩, hdpos, ?_⟩
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hk 1)) _).trans_lt
      (hlast.trans_le hN)
  obtain ⟨t, ht⟩ := hf v hv' z
  exact ⟨Fin.castLE hk t, ht⟩

private theorem len_succ_bound (m n : ℕ) (hn : 1 ≤ n) : len m (n + 1) ≤ 16 * len m n := calc
  len m (n + 1) ≤ 8 * m ^ 2 * (2 * n) ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  _ = 16 * len m n := by rw [len, mul_pow]; ring

/-- Eventual colorability on the test lengths, with a factor of `16` in the exponent,
provides a coloring for every sufficiently large length at each fixed exponential base. -/
theorem interpolate
    (h : ∀ A : ℕ, 2 ≤ A → ∃ m : ℕ, 0 < m ∧ ∀ᶠ n : ℕ in atTop,
      Colorable (len m n) (A ^ (16 * len m n))) :
    ∀ b : ℕ, ∀ᶠ k : ℕ in atTop, Colorable k (b ^ k) := by
  intro b
  obtain ⟨m, hm, hc⟩ := h (b + 2) (by omega)
  obtain ⟨n₀, hcolor⟩ := eventually_atTop.1 hc
  have le_len (i : ℕ) : i ≤ len m i :=
    (Nat.le_self_pow (by decide : 4 ≠ 0) i).trans
      (Nat.le_mul_of_pos_left _ (show 0 < 8 * m ^ 2 by positivity))
  filter_upwards [eventually_ge_atTop (len m (n₀ + 1))] with k hk
  -- Every feasible index is at most `k`, so this bounded search finds the last one.
  let n := Nat.findGreatest (fun i ↦ len m i ≤ k) k
  have hstart : n₀ + 1 ≤ k := (le_len _).trans hk
  have hn : n₀ + 1 ≤ n := Nat.le_findGreatest hstart hk
  have hlower : len m n ≤ k := Nat.findGreatest_spec (P := fun i ↦ len m i ≤ k) hstart hk
  have hupper : k < len m (n + 1) := by
    apply lt_of_not_ge
    intro hnext
    exact Nat.not_succ_le_self n (Nat.le_findGreatest ((le_len _).trans hnext) hnext)
  apply colorable_mono hlower _ (hcolor n (by omega))
  calc
    b ^ k ≤ (b + 2) ^ k := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (16 * len m n) :=
      Nat.pow_le_pow_right (by omega) (hupper.le.trans (len_succ_bound m n (by omega)))

end VW
