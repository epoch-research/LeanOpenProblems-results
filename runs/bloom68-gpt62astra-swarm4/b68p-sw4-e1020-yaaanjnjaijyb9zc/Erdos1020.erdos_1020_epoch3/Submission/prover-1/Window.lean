import Submission.Interpolate

/-! # The transition from the clique to the cover construction

`cross r k` is the first ground size at least `r*k-1` at which the cover is
at least as large as the clique. The discrete midpoint inequality for binomial
coefficients places it within the first half of the surplus window.
-/

namespace Erdos1020.Window
open Interpolate

/-- Midpoint convexity of `n ↦ n.choose d`, in a form allowing an odd interval length. -/
theorem choose_mid {a b c d : ℕ} (h : 2*c ≤ a+b) : 2*c.choose d ≤ a.choose d + b.choose d := by
  wlog hab : a ≤ b generalizing a b
  · have hh := this (a := b) (b := a) (by omega) (by omega)
    omega
  by_cases hca : c ≤ a
  · have h₁ := Nat.choose_le_choose d hca
    have h₂ := Nat.choose_le_choose d (hca.trans hab)
    omega
  have step (x t : ℕ) : 2*(x+t).choose d ≤ x.choose d + (x+t+t).choose d := by
    induction t generalizing x with
    | zero => simp [two_mul]
    | succ t ih =>
      have hh := ih (x+1)
      have e₁ : x+1+t = x+(t+1) := by omega
      have e₂ : x+(t+1)+(t+1) = x+1+t+t+1 := by omega
      rw [e₁, show x+(t+1)+t = x+1+t+t by omega] at hh
      rcases d with _|d
      · simp
      rw [e₂, Nat.choose_succ_succ (x+1+t+t) d]
      rw [Nat.choose_succ_succ x d] at hh
      have hinc := Nat.choose_le_choose d (show x ≤ x+1+t+t by omega)
      simp only [Nat.succ_eq_add_one] at *
      omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ c by omega)
  exact (step a t).trans (Nat.add_le_add_left (Nat.choose_le_choose _ (by omega)) _)

/-- Lower bound the sum of `s` successive binomial coefficients by their value
at an integer below the midpoint, times `s`. -/
theorem sum_slope {x s c d : ℕ} (hm : 2*c + 1 ≤ 2*x + s) :
    x.choose (d+1) + s*c.choose d ≤ (x+s).choose (d+1) := by
  induction s using Nat.strong_induction_on generalizing x with
  | h s ih =>
    rcases s with _ | _ | s
    · simp
    · rw [Nat.choose_succ_succ x d]
      have := Nat.choose_le_choose d (show c ≤ x by omega)
      simp only [Nat.succ_eq_add_one] at *; omega
    have hh := ih s (by omega) (x := x+1) (by omega)
    have hc := choose_mid (a := x) (b := x+1+s) (c := c) (d := d) (by omega)
    rw [Nat.choose_succ_succ x d] at hh
    rw [show x+(s+2) = (x+1+s)+1 by omega, Nat.choose_succ_succ (x+1+s) d,
      Nat.succ_mul, Nat.succ_mul]
    simp only [Nat.succ_eq_add_one] at *
    omega

theorem clique_le_B_of_half {n r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    (hn : r*k-1 + (k+1)/2 ≤ n) : (r*k-1).choose r ≤ B n (k-1) r := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_eq_add_one] at *
  have hmin := Nat.mul_le_mul_right k hr
  rw [Nat.one_mul] at hmin
  have hroom : k-1 ≤ n := by omega
  have hs := sum_slope (x := n-(k-1)) (s := k-1) (c := (d+1)*k-1) (d := d) (by omega)
  rw [Nat.sub_add_cancel hroom] at hs
  rw [choose_mul_pred (by omega : 1 ≤ d+1) (by omega : 1 ≤ k)]
  unfold B
  simp only [Nat.add_sub_cancel]
  omega

theorem B_mono {n m r s : ℕ} (h : n ≤ m) : B n s r ≤ B m s r := by
  induction h with
  | refl => rfl
  | @step m h ih =>
    apply ih.trans
    rcases r with _|d
    · simp [B]
    by_cases hs : s ≤ m
    · simp only [B, Nat.succ_sub hs, Nat.choose_succ_succ]
      have h₁ := Nat.choose_le_choose d (Nat.sub_le m s)
      have h₂ := Nat.choose_le_choose (d+1) (Nat.sub_le m s)
      simp only [Nat.succ_eq_add_one] at *
      omega
    · simp only [B, Nat.sub_eq_zero_of_le (by omega : m ≤ s),
        Nat.sub_eq_zero_of_le (by omega : m+1 ≤ s)]
      exact Nat.sub_le_sub_right (Nat.choose_le_choose _ (by omega)) _

open Classical in
/-- First size at or beyond the lower endpoint where the cover catches the clique. -/
noncomputable def cross (r k : ℕ) : ℕ :=
  if h : ∃ m, r*k-1 ≤ m ∧ (r*k-1).choose r ≤ B m (k-1) r then Nat.find h else r*k-1

private theorem nonempty {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    ∃ m, r*k-1 ≤ m ∧ (r*k-1).choose r ≤ B m (k-1) r :=
  ⟨r*k-1+(k+1)/2, by omega, clique_le_B_of_half hr hk le_rfl⟩

theorem cross_spec {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    r*k-1 ≤ cross r k ∧ (r*k-1).choose r ≤ B (cross r k) (k-1) r := by
  classical
  rw [cross, dif_pos (nonempty hr hk)]
  exact Nat.find_spec (nonempty hr hk)

theorem cross_le {r k n : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) (h₁ : r*k-1 ≤ n)
    (h₂ : (r*k-1).choose r ≤ B n (k-1) r) : cross r k ≤ n := by
  classical
  rw [cross, dif_pos (nonempty hr hk)]
  exact Nat.find_min' _ ⟨h₁,h₂⟩

theorem cross_le_half {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    cross r k ≤ r*k-1+(k+1)/2 := cross_le hr hk (by omega) (clique_le_B_of_half hr hk le_rfl)

end Erdos1020.Window
