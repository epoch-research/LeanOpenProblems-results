import Mathlib

/-! # Slowly advancing level schedules -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66
open Filter

/-- There is a diverging level calendar whose level varies by at most one in either
    direction over arbitrary prescribed short windows.  Costs may be nonmonotone. -/
theorem exists_slow_level_majorant (F W : ℕ → ℕ) :
    ∃ u : ℕ → ℕ, Monotone u ∧ Tendsto u atTop atTop ∧
      (∀ᶠ n in atTop, ∀ r ≤ u n + 2, F r ≤ n) ∧
      (∀ n r, r ≤ u n + 2 → u (n + W r) ≤ u n + 1) ∧
      (∀ n r, r ≤ u n + 2 → u n ≤ u (n - W r) + 1) ∧ ∀ n, u n ≤ n := by
  classical
  let M (k : ℕ) := (Finset.range (k + 4)).sup (fun j ↦ F j + W j)
  have hM (k j : ℕ) (h : j ≤ k + 3) : F j + W j ≤ M k :=
    Finset.le_sup (f := fun j ↦ F j + W j) (Finset.mem_range.mpr (by omega))
  let S : ℕ → ℕ := Nat.rec 0 (fun k s ↦ s + M k + 1)
  have h0 : S 0 = 0 := rfl
  have hS (k : ℕ) : S (k + 1) = S k + M k + 1 := rfl
  have hmono : StrictMono S := strictMono_nat_of_lt_succ (fun k ↦ by rw [hS]; omega)
  have hsid (k : ℕ) : k ≤ S k := hmono.le_apply
  let P (n k : ℕ) : Prop := S k ≤ n
  let d (n : ℕ) : DecidablePred (P n) := fun k ↦ Nat.decLe (S k) n
  let u (n : ℕ) : ℕ := @Nat.findGreatest (P n) (d n) n
  have hleft (n : ℕ) : S (u n) ≤ n :=
    @Nat.findGreatest_spec 0 (P n) (d n) n (Nat.zero_le n) (h0 ▸ Nat.zero_le n)
  have hgc (k n : ℕ) : k ≤ u n ↔ S k ≤ n :=
    ⟨fun h ↦ (hmono.monotone h).trans (hleft n), fun h ↦
      @Nat.le_findGreatest k (P n) (d n) n ((hsid k).trans h) h⟩
  have hright (n : ℕ) : n < S (u n + 1) := lt_of_not_ge (fun h ↦ by
    have := (hgc (u n + 1) n).2 h
    omega)
  refine ⟨u, ?_, tendsto_atTop_atTop.2 (fun k ↦ ⟨S k, fun n h ↦ (hgc k n).2 h⟩), ?_, ?_,
    ?_, fun n ↦ (hsid (u n)).trans (hleft n)⟩
  · exact fun i j hij ↦ (hgc (u i) j).2 ((hleft i).trans hij)
  · filter_upwards [eventually_ge_atTop (S 1)] with n hn
    intro r hr
    have hone := (hgc 1 n).2 hn
    cases hu : u n with
    | zero => omega
    | succ k =>
      have h := hleft n
      rw [hu, hS] at h
      have := hM k r (by omega)
      omega
  · intro n r hr
    apply Nat.le_of_lt_succ
    apply lt_of_not_ge
    intro h
    have h₁ := (hgc (u n + 1 + 1) (n + W r)).1 h
    have h₂ := hright n
    rw [hS (u n + 1)] at h₁
    have := hM (u n + 1) r (by omega)
    omega
  · intro n r hr
    cases hu : u n with
    | zero => omega
    | succ k =>
      have h := hleft n
      rw [hu, hS] at h
      have := hM k r (by omega)
      have := (hgc k (n - W r)).2 (by omega)
      omega

/-- A convenient diagonal-calendar form of `exists_slow_level_majorant`. -/
theorem exists_slow_level (F W : ℕ → ℕ) :
    ∃ u : ℕ → ℕ, Monotone u ∧ Tendsto u atTop atTop ∧
      (∀ᶠ n in atTop, F (u n + 2) ≤ n) ∧
      (∀ n, u (n + W (u n + 2)) ≤ u n + 1) ∧
      (∀ᶠ n in atTop, u n ≤ u (n - W (u n + 2)) + 1) ∧ ∀ n, u n ≤ n := by
  rcases exists_slow_level_majorant F W with ⟨u, hmono, ht, hF, hf, hb, hid⟩
  exact ⟨u, hmono, ht, hF.mono (fun n h ↦ h _ le_rfl), fun n ↦ hf n _ le_rfl,
    .of_forall (fun n ↦ hb n _ le_rfl), hid⟩

end Erdos66
