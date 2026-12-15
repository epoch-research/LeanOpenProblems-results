import FormalConjecturesUtil

/-!
# Two-Scale and Lacunary Dichotomy Lemmas for Erdős Problem 208
-/

open Finset

namespace Erdos208

/-- Telescoping sum of sub-block increments `f (a + (j + 1) * m) - f (a + j * m)` over `j ∈ range N`. -/
lemma sum_subblock_increments (f : ℕ → ℤ) (a m N : ℕ) :
    ∑ j ∈ range N, (f (a + (j + 1) * m) - f (a + j * m)) = f (a + N * m) - f a := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    ring

/-- Pigeonhole minimum over `range (2 * K + 1)` for sub-block increments. -/
lemma exists_min_subblock_increment (f : ℕ → ℤ) (a m K : ℕ) :
    ∃ j ∈ range (2 * K + 1),
      (2 * (K : ℤ) + 1) * (f (a + (j + 1) * m) - f (a + j * m)) ≤
        f (a + (2 * K + 1) * m) - f a := by
  have hne : (range (2 * K + 1)).Nonempty := nonempty_range_iff.2 (by omega)
  obtain ⟨j, hj, hmin⟩ := exists_min_image (range (2 * K + 1))
    (fun j => f (a + (j + 1) * m) - f (a + j * m)) hne
  refine ⟨j, hj, ?_⟩
  have hsum : ∑ i ∈ range (2 * K + 1), (f (a + (j + 1) * m) - f (a + j * m)) ≤
      ∑ i ∈ range (2 * K + 1), (f (a + (i + 1) * m) - f (a + i * m)) :=
    sum_le_sum fun i hi => hmin i hi
  rw [sum_const, card_range, nsmul_eq_mul, sum_subblock_increments] at hsum
  push_cast at hsum
  linarith

/-- **One-Step Two-Scale Extraction Theorem**:
For any sequence `f : ℕ → ℤ` and any `a, m, K : ℕ`, there exists `j ∈ range (2 * K + 1)` such that
either the left endpoint `f a` or the right endpoint `f (a + (2 * K + 1) * m)` is at distance at
least `K * (f (a + (j + 1) * m) - f (a + j * m))` from the sub-block `[a + j * m, a + (j + 1) * m]`. -/
theorem exists_two_scale_subblock (f : ℕ → ℤ) (a m K : ℕ) :
    ∃ j ∈ range (2 * K + 1),
      (2 * (K : ℤ) + 1) * (f (a + (j + 1) * m) - f (a + j * m)) ≤
        f (a + (2 * K + 1) * m) - f a ∧
      ((K : ℤ) * (f (a + (j + 1) * m) - f (a + j * m)) ≤ f (a + j * m) - f a ∨
       (K : ℤ) * (f (a + (j + 1) * m) - f (a + j * m)) ≤
         f (a + (2 * K + 1) * m) - f (a + (j + 1) * m)) := by
  obtain ⟨j, hj, hle⟩ := exists_min_subblock_increment f a m K
  refine ⟨j, hj, hle, ?_⟩
  have hsplit : (f (a + j * m) - f a) + (f (a + (j + 1) * m) - f (a + j * m)) +
      (f (a + (2 * K + 1) * m) - f (a + (j + 1) * m)) =
      f (a + (2 * K + 1) * m) - f a := by ring
  by_contra hcontra
  push Not at hcontra
  linarith

/-- For any `N > 0` values `d : ℕ → ℤ`, there is an index `j ∈ range N` with `N * d j ≤ ∑ i ∈ range N, d i`. -/
lemma exists_min_in_range (d : ℕ → ℤ) (N : ℕ) (hN : 0 < N) :
    ∃ j ∈ range N, (N : ℤ) * d j ≤ ∑ i ∈ range N, d i := by
  obtain ⟨j, hj, hmin⟩ := exists_min_image (range N) d (nonempty_range_iff.2 (by omega))
  refine ⟨j, hj, ?_⟩
  have hsum : ∑ i ∈ range N, d j ≤ ∑ i ∈ range N, d i :=
    sum_le_sum fun i hi => hmin i hi
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  exact hsum


/-- **Nested Two-Scale Chain Extraction Theorem**:
For any strictly monotone sequence `f : ℕ → ℤ`, any `K ≥ 1`, any depth `k : ℕ`, and any starting
index `a : ℕ`, inside the block `[a, a + (2 * K + 1) ^ k]` we can extract `k + 1` pairwise distinct
indices `e 0, e 1, ..., e k` and scales `D 0, ..., D (k - 1)` such that:
1. `f (e 0 + 1) - f (e 0) ≤ D t` for all `t < k`,
2. `|f (e s) - f (e 0)| ≤ D t` for all `s ≤ t < k`,
3. `K * D t ≤ |f (e (t + 1)) - f (e 0)|` for all `t < k`. -/
theorem exists_nested_two_scale_chain (f : ℕ → ℤ) (hf : StrictMono f) (K : ℕ) (hK : 1 ≤ K) :
    ∀ (k a : ℕ), ∃ (e : ℕ → ℕ) (D : ℕ → ℤ),
      (∀ s ≤ k, a ≤ e s ∧ e s ≤ a + (2 * K + 1) ^ k) ∧
      (∀ s₁ ≤ k, ∀ s₂ ≤ k, s₁ < s₂ → e s₁ ≠ e s₂) ∧
      (e 0 + 1 ≤ a + (2 * K + 1) ^ k) ∧
      (∀ t < k, f (e 0 + 1) - f (e 0) ≤ D t ∧
        (∀ s ≤ t, |f (e s) - f (e 0)| ≤ D t) ∧
        (K : ℤ) * D t ≤ |f (e (t + 1)) - f (e 0)|) := by
  intro k
  induction k with
  | zero =>
    intro a
    refine ⟨fun _ => a, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro s _; dsimp; omega
    · intro s₁ hs₁ s₂ hs₂ hlt; omega
    · simp
    · intro t ht; omega
  | succ m ih =>
    intro a
    let M := (2 * K + 1) ^ m
    have hpow : (2 * K + 1) ^ (m + 1) = (2 * K + 1) * M := by dsimp [M]; ring
    obtain ⟨j, hj, hmin, hfar⟩ := exists_two_scale_subblock f a M K
    rw [mem_range] at hj
    let a' := a + j * M
    have ha'_add : a + (j + 1) * M = a' + M := by dsimp [a']; ring
    rw [ha'_add] at hmin hfar
    let D_top := f (a' + M) - f a'
    obtain ⟨e', D', he'_bounds, he'_inj, he'0, hD'_spec⟩ := ih a'
    have ha'_le : a ≤ a' := Nat.le_add_right a _
    have ha'_end : a' + M ≤ a + (2 * K + 1) ^ (m + 1) := by
      rw [hpow, ← ha'_add]
      have : (j + 1) * M ≤ (2 * K + 1) * M := Nat.mul_le_mul_right M (by omega)
      omega
    have hM_pos : 1 ≤ M := Nat.one_le_pow m (2 * K + 1) (by omega)
    have hD_top_ge : f (e' 0 + 1) - f (e' 0) ≤ D_top := by
      have h1 : f a' ≤ f (e' 0) := hf.monotone (he'_bounds 0 (by omega)).1
      have h2 : f (e' 0 + 1) ≤ f (a' + M) := hf.monotone he'0
      dsimp [D_top]
      linarith
    have hD_top_pos : 1 ≤ D_top := by
      have : f (e' 0) < f (e' 0 + 1) := hf (by omega)
      linarith
    have h_in_sub : ∀ s ≤ m, |f (e' s) - f (e' 0)| ≤ D_top := by
      intro s hs
      have hs_b := he'_bounds s hs
      have h0_b := he'_bounds 0 (by omega)
      have hfs1 : f a' ≤ f (e' s) := hf.monotone hs_b.1
      have hfs2 : f (e' s) ≤ f (a' + M) := hf.monotone hs_b.2
      have hf01 : f a' ≤ f (e' 0) := hf.monotone h0_b.1
      have hf02 : f (e' 0) ≤ f (a' + M) := hf.monotone h0_b.2
      rw [abs_le]
      dsimp [D_top]
      constructor <;> linarith
    rcases hfar with hleft | hright
    · let e := fun s => if s ≤ m then e' s else a
      let D := fun t => if t < m then D' t else D_top
      have hleft' : (K : ℤ) * D_top ≤ f a' - f a := hleft
      have ha_lt_a' : a < a' := by
        by_contra hle
        have heq : a' = a := by omega
        rw [heq] at hleft'
        have : (1 : ℤ) ≤ (K : ℤ) * D_top := by nlinarith
        linarith
      refine ⟨e, D, ?_, ?_, ?_, ?_⟩
      · intro s hs
        dsimp [e]
        split_ifs with hsm
        · exact ⟨le_trans ha'_le (he'_bounds s hsm).1, le_trans (he'_bounds s hsm).2 ha'_end⟩
        · exact ⟨le_rfl, by omega⟩
      · intro s₁ hs₁ s₂ hs₂ hlt
        dsimp [e]
        split_ifs with h1 h2 h2
        · exact he'_inj s₁ h1 s₂ h2 hlt
        · have : a' ≤ e' s₁ := (he'_bounds s₁ h1).1
          omega
        · omega
        · omega
      · dsimp [e]
        exact le_trans he'0 ha'_end
      · intro t ht
        dsimp [e, D]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with htm | hteq
        · rw [if_pos htm, if_pos (by omega : t + 1 ≤ m)]
          obtain ⟨h1, h2, h3⟩ := hD'_spec t htm
          refine ⟨h1, fun s hs => ?_, h3⟩
          rw [if_pos (by omega : s ≤ m)]
          exact h2 s hs
        · rw [hteq, if_neg (by omega : ¬ m < m), if_neg (by omega : ¬ m + 1 ≤ m)]
          refine ⟨hD_top_ge, fun s hs => ?_, ?_⟩
          · rw [if_pos hs]
            exact h_in_sub s hs
          · have h0_b : f a' ≤ f (e' 0) := hf.monotone (he'_bounds 0 (by omega)).1
            have : f a ≤ f (e' 0) := le_trans (hf.monotone ha'_le) h0_b
            rw [abs_of_nonpos (by linarith)]
            linarith
    · let e := fun s => if s ≤ m then e' s else a + (2 * K + 1) ^ (m + 1)
      let D := fun t => if t < m then D' t else D_top
      have hright' : (K : ℤ) * D_top ≤ f (a + (2 * K + 1) ^ (m + 1)) - f (a' + M) := by
        rw [hpow]; exact hright
      have ha'_end_lt : a' + M < a + (2 * K + 1) ^ (m + 1) := by
        by_contra hle
        have heq : a' + M = a + (2 * K + 1) ^ (m + 1) := by omega
        rw [heq] at hright'
        have : (1 : ℤ) ≤ (K : ℤ) * D_top := by nlinarith
        linarith
      refine ⟨e, D, ?_, ?_, ?_, ?_⟩
      · intro s hs
        dsimp [e]
        split_ifs with hsm
        · exact ⟨le_trans ha'_le (he'_bounds s hsm).1, le_trans (he'_bounds s hsm).2 ha'_end⟩
        · exact ⟨by omega, le_rfl⟩
      · intro s₁ hs₁ s₂ hs₂ hlt
        dsimp [e]
        split_ifs with h1 h2 h2
        · exact he'_inj s₁ h1 s₂ h2 hlt
        · have : e' s₁ ≤ a' + M := (he'_bounds s₁ h1).2
          omega
        · omega
        · omega
      · dsimp [e]
        exact le_trans he'0 ha'_end
      · intro t ht
        dsimp [e, D]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with htm | hteq
        · rw [if_pos htm, if_pos (by omega : t + 1 ≤ m)]
          obtain ⟨h1, h2, h3⟩ := hD'_spec t htm
          refine ⟨h1, fun s hs => ?_, h3⟩
          rw [if_pos (by omega : s ≤ m)]
          exact h2 s hs
        · rw [hteq, if_neg (by omega : ¬ m < m), if_neg (by omega : ¬ m + 1 ≤ m)]
          refine ⟨hD_top_ge, fun s hs => ?_, ?_⟩
          · rw [if_pos hs]
            exact h_in_sub s hs
          · have h0_b : f (e' 0) ≤ f (a' + M) := hf.monotone (he'_bounds 0 (by omega)).2
            have : (1 : ℤ) ≤ (K : ℤ) * D_top := by nlinarith
            rw [abs_of_nonneg (by linarith)]
            linarith


/-- **Elementary Re-indexing Lemma for Filtered `Finset ℕ`**:
For any `M : ℕ` and any `S : Finset ℕ` with `M ≤ S.card`, there exists a strictly monotone
function `idx : ℕ → ℕ` (`StrictMono idx`) such that `∀ i < M, idx i ∈ S`.
Proved by elementary induction on `M` using `S.min'` and `S.erase`. -/
lemma exists_strictMono_mem_of_le_card :
    ∀ (M : ℕ) (S : Finset ℕ), M ≤ S.card →
      ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ i < M, idx i ∈ S := by
  intro M
  induction M with
  | zero =>
    intro S _
    exact ⟨fun i => i, fun a b h => h, fun i hi => by omega⟩
  | succ m ih =>
    intro S hcard
    have hne : S.Nonempty := card_pos.1 (by omega)
    let x₀ := S.min' hne
    have hx₀_mem : x₀ ∈ S := min'_mem S hne
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨fun i => x₀ + i, fun a b h => by dsimp; omega, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this
      simpa using hx₀_mem
    · let S' := S.erase x₀
      have hcard' : m ≤ S'.card := by
        rw [card_erase_of_mem hx₀_mem]
        omega
      obtain ⟨idx', hmono', hmem'⟩ := ih S' hcard'
      have hx₀_lt : x₀ < idx' 0 := by
        have h0 : idx' 0 ∈ S' := hmem' 0 hm_pos
        rw [mem_erase] at h0
        have hle : x₀ ≤ idx' 0 := min'_le S (idx' 0) h0.2
        omega
      let idx : ℕ → ℕ := fun i => match i with
        | 0 => x₀
        | j + 1 => idx' j
      refine ⟨idx, ?_, ?_⟩
      · intro a b hab
        cases a with
        | zero =>
          cases b with
          | zero => omega
          | succ b' =>
            dsimp [idx]
            have : idx' 0 ≤ idx' b' := hmono'.monotone (by omega)
            omega
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
            dsimp [idx]
            exact hmono' (by omega)
      · intro i hi
        cases i with
        | zero => exact hx₀_mem
        | succ j =>
          dsimp [idx]
          exact mem_of_mem_erase (hmem' j (by omega))

end Erdos208
