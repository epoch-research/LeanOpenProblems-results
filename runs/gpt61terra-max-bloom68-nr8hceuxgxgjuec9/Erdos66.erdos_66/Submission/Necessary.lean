import FormalConjecturesUtil

/-!
# Necessary conditions for Erdős Problem 66

These consequences use only the definition of `sumRep`.  They do not assume
that a set satisfying the conjectured asymptotic exists.
-/

namespace Erdos66

open Filter AdditiveCombinatorics
open scoped Topology

/-- Any limit of the normalized representation function is nonnegative. -/
theorem sumRep_limit_nonneg (A : Set ℕ) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    0 ≤ c := by
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))

/-- A nonzero limit in Erdős Problem 66 must be positive. -/
theorem sumRep_limit_pos (A : Set ℕ) (c : ℝ)
    (hc : c ≠ 0)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    0 < c := by
  exact lt_of_le_of_ne (sumRep_limit_nonneg A c h) (Ne.symm hc)

/-- A nonzero asymptotic limit forces every sufficiently large natural number
to have a representation as a sum of two elements of `A`. -/
theorem sumRep_eventually_pos (A : Set ℕ) (c : ℝ)
    (hc : c ≠ 0)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 0 < sumRep A n := by
  have hc' := sumRep_limit_pos A c hc h
  filter_upwards [h.eventually (Ioi_mem_nhds hc'), eventually_ge_atTop (2 : ℕ)] with n hq hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hr : 0 < (sumRep A n : ℝ) := (div_pos_iff_of_pos_right hlog).mp hq
  exact_mod_cast hr

open scoped Classical in
/-- The parity of the number of ordered representations is exactly the
indicator of the possible diagonal representation. -/
theorem sumRep_mod_two (A : Set ℕ) (m : ℕ) :
    sumRep A m % 2 = if m % 2 = 0 ∧ m / 2 ∈ A then 1 else 0 := by
  classical
  let s : Finset (ℕ × ℕ) := (Finset.HasAntidiagonal.antidiagonal m).filter
    (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)
  -- Swapping the two entries pairs up all off-diagonal representations.
  have h_off : (((s.filter (fun p ↦ p.1 ≠ p.2)).card : ℕ) : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    apply Finset.sum_involution (fun p _ ↦ (p.2, p.1))
    · intro p hp
      decide
    · intro p hp _ heq
      simp only [Finset.mem_filter] at hp
      have h : p.2 = p.1 := congrArg Prod.fst heq
      exact hp.2 h.symm
    · intro p hp
      simp only [s, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      rcases hp with ⟨⟨hpadd, ha, hb⟩, hne⟩
      exact ⟨⟨by omega, hb, ha⟩, Ne.symm hne⟩
    · intro p hp
      cases p
      rfl
  -- A diagonal representation exists precisely when the midpoint is in `A`.
  have h_diag : s.filter (fun p ↦ p.1 = p.2) =
      (if m % 2 = 0 ∧ m / 2 ∈ A then {(m / 2, m / 2)} else ∅) := by
    ext ⟨x, y⟩
    simp only [s, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    split_ifs with hn
    · simp only [Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hs, _, _⟩, hxy⟩
        constructor <;> omega
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨by omega, hn.2, hn.2⟩, rfl⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hs, hx, _⟩ hxy
      apply hn
      constructor
      · omega
      · have hx' : x = m / 2 := by omega
        exact hx' ▸ hx
  have hc := Finset.card_filter_add_card_filter_not (s := s) (fun p ↦ p.1 = p.2)
  have hc' : ((s.filter (fun p ↦ p.1 = p.2)).card : ZMod 2) +
      ((s.filter (fun p ↦ p.1 ≠ p.2)).card : ZMod 2) = (s.card : ZMod 2) := by
    simpa only [Nat.cast_add] using congrArg (fun x : ℕ => (x : ZMod 2)) hc
  rw [h_off, add_zero] at hc'
  have hcast : (sumRep A m : ZMod 2) = if m % 2 = 0 ∧ m / 2 ∈ A then 1 else 0 := by
    rw [sumRep_def]
    change (s.card : ZMod 2) = _
    rw [← hc', h_diag]
    split_ifs <;> simp
  have hval := congrArg ZMod.val hcast
  split_ifs at hval ⊢ <;> simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod] using hval

/-- An odd natural number has an even number of ordered representations. -/
theorem sumRep_odd_even (A : Set ℕ) (n : ℕ) : Even (sumRep A (2 * n + 1)) := by
  apply Nat.even_iff.mpr
  simpa using sumRep_mod_two A (2 * n + 1)

/-- The same parity statement, expressed as a natural-number remainder. -/
theorem sumRep_odd_mod_two (A : Set ℕ) (n : ℕ) : sumRep A (2 * n + 1) % 2 = 0 :=
  Nat.even_iff.mp (sumRep_odd_even A n)

open scoped Classical in
/-- At an even integer, the parity is the indicator of membership of its half. -/
theorem sumRep_even_mod_two (A : Set ℕ) (n : ℕ) :
    sumRep A (2 * n) % 2 = if n ∈ A then 1 else 0 := by
  simpa using sumRep_mod_two A (2 * n)

end Erdos66
