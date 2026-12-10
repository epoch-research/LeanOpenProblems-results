import Submission.ECommon

/-! ## Interpolating the length along powers of four -/

namespace E138
open Filter

private theorem avoiding_of_bounds {b k n N : ℕ} (hnk : n ≤ k) (hn : 0 < n)
    (hk : 1 < k) (hbound : b^k < N) (f : ℕ → Bool)
    (h : ∀ e : Edge N n, ∀ bit : Bool, ∃ i : Fin n, f (value e i) = bit) :
    ∃ col : ℕ → Fin 2, ∀ (a d : ℕ) (c : Fin 2), 1 ≤ a → 0 < d →
      ¬ (∀ i < k, a+i*d ≤ b^k ∧ col (a+i*d) = c) := by
  let col (x : ℕ) : Fin 2 := if f x then 1 else 0
  refine ⟨col, ?_⟩
  intro a d c _ hd hmono
  have haN : a < N := by
    have h0 := (hmono 0 (by omega)).1
    simp only [zero_mul, add_zero] at h0
    omega
  have hdN : d < N := by
    have h1 := (hmono 1 hk).1
    simp only [one_mul] at h1
    omega
  have hnd : a+(n-1)*d < N := ((hmono (n-1) (by omega)).1).trans_lt hbound
  let e : Edge N n := ⟨(⟨a, haN⟩, ⟨d, hdN⟩), hd, hnd⟩
  obtain ⟨i, hi⟩ := h e false
  obtain ⟨j, hj⟩ := h e true
  change f (a + i.val * d) = false at hi
  change f (a + j.val * d) = true at hj
  have h0 := (hmono i.val (i.isLt.trans_le hnk)).2
  have h1 := (hmono j.val (j.isLt.trans_le hnk)).2
  have hbad := h0.trans h1.symm
  simp [col, hi, hj] at hbad

private theorem interp_num (b : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ k > 0, 4^(Nat.log 4 k) ≤ k ∧
    b^k < (2^(C*2^(Nat.log 4 k)))^(2^(Nat.log 4 k)) := by
  refine ⟨4*(b+1), by positivity, ?_⟩
  intro k hk
  refine ⟨Nat.pow_log_le_self 4 hk.ne', ?_⟩
  let t := Nat.log 4 k
  have h₄ : 4^t = 2^t * 2^t := by rw [← mul_pow]; rfl
  have h : k < 4^t * 4 := by
    simpa only [t, pow_succ] using Nat.lt_pow_succ_log_self (b := 4) (by decide) k
  have hb : b < 2^(b+1) := (Nat.lt_succ_self b).trans Nat.lt_two_pow_self
  calc
    b^k < (2^(b+1))^k := Nat.pow_lt_pow_left hb hk.ne'
    _ = 2^((b+1)*k) := (pow_mul ..).symm
    _ ≤ 2^((4*(b+1)*2^t)*2^t) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [h₄] at h
      calc
        _ ≤ (b+1) * ((2^t * 2^t) * 4) := Nat.mul_le_mul_left _ h.le
        _ = _ := by ring
    _ = _ := pow_mul ..

private theorem interp_log_tendsto : Tendsto (Nat.log 4) atTop atTop := by
  exact Filter.tendsto_atTop_atTop.2 fun n =>
    ⟨4^n, fun _ hk => Nat.le_log_of_pow_le (by decide) hk⟩

/-- Avoidance on the dyadic parameter family implies eventual avoidance on
any exponentially long interval, for all sufficiently large requested lengths. -/
theorem interpolate
    (h : ∀ C : ℕ, 0 < C → ∀ᶠ t : ℕ in atTop, ∃ f : ℕ → Bool,
      ∀ e : Edge ((2^(C*2^t))^(2^t)) (4^t), ∀ bit : Bool,
        ∃ i : Fin (4^t), f (value e i) = bit) :
    ∀ b : ℕ, ∀ᶠ k : ℕ in atTop, ∃ col : ℕ → Fin 2,
      ∀ (a d : ℕ) (c : Fin 2), 1 ≤ a → 0 < d →
        ¬ (∀ i < k, a+i*d ≤ b^k ∧ col (a+i*d) = c) := by
  intro b
  obtain ⟨C, hC, hB⟩ := interp_num b
  filter_upwards [interp_log_tendsto.eventually (h C hC), eventually_ge_atTop 2] with k hk hk2
  obtain ⟨f,hf⟩ := hk
  obtain ⟨hnk,hbound⟩ := hB k (by omega)
  exact avoiding_of_bounds hnk (by positivity) (by omega) hbound f hf

end E138
