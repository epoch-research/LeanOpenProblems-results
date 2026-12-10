import Submission.FlagComplexMoments

/-! # One constant for every host order, including the exceptional small ones -/

namespace FlagComplex
open Finset Filter SimpleGraph
open scoped Classical

universe u
variable {V : Type u} [Fintype V]

/-- Crude bounds for *arbitrary* `L`, including on empty and edgeless hosts. -/
theorem trivial_moments (G : SimpleGraph V) (L : ℕ) :
    heavySum G L ≤ mass G * Fintype.card V ∧ lowSquares G L ≤ mass G * (Fintype.card V)^2 := by
  let n := Fintype.card V
  have hc (x z : V) : cd G x z ≤ (nb G x).card := card_le_card inter_subset_left
  have hs (k : ℕ) : (∑ x, ∑ _z : V, (nb G x).card * k) = mass G * n * k := by
    simp only [sum_const, card_univ, nsmul_eq_mul, mass, sum_mul]
    apply sum_congr rfl; intro x _; dsimp [n]; ring
  constructor
  · calc
      _ ≤ ∑ x, ∑ _z : V, (nb G x).card * 1 := by
        apply sum_le_sum; intro x _; apply sum_le_sum; intro z _
        rw [Nat.mul_one]; split
        · exact hc x z
        · exact Nat.zero_le _
      _ = _ := by simpa using hs 1
  · calc
      _ ≤ ∑ x, ∑ _z : V, (nb G x).card * n := by
        apply sum_le_sum; intro x _; apply sum_le_sum; intro z _
        split
        · calc
            _ ≤ ∑ _v ∈ co G x z, n := sum_le_sum fun v _ => card_le_univ _
            _ = cd G x z * n := by simp [cd]
            _ ≤ _ := Nat.mul_le_mul_right n (hc x z)
        · exact Nat.zero_le _
      _ = _ := by rw [hs]; dsimp [n]; ring

theorem Counts.mono_const {n : ℕ} {G : SimpleGraph V} {c d : ℝ} (h : Counts n G c) (hle : c ≤ d) :
    Counts n G d := ⟨h.1.trans (by gcongr),h.2.trans (by gcongr)⟩

/-- If the embedding implication holds at all sufficiently large orders, one constant
works at *all* orders for every `H`-free graph. This is a uniform choice before `W,G`,
not a sequence-dependent bound. Take `H := FlagGraph713.H k` in the flag application. -/
theorem exists_counts_all_orders_of_embedding {P : Type*} (H : SimpleGraph P)
    (he : ∀ᶠ n : ℕ in atTop, ∀ {W : Type u} [Fintype W], Fintype.card W = n →
      ∀ (G : SimpleGraph W) (C : FlagWalk.Complex G), C.diffuse (width n) → H ⊑ G) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {W : Type u} [Fintype W] (G : SimpleGraph W),
      H.Free G → Counts (Fintype.card W) G c := by
  have large : ∀ᶠ n : ℕ in atTop, ∀ {W : Type u} [Fintype W], Fintype.card W = n →
      ∀ (G : SimpleGraph W), H.Free G → Counts n G 32 := by
    filter_upwards [eventually_moments_of_embedding H,he] with n h h'
    intro W _ hn G hf; exact h G (h' hn G) hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp large
  let c : ℝ := max 32 ((N:ℝ)^2)
  have hc32 : 32 ≤ c := le_max_left ..
  refine ⟨c, (by linarith), ?_⟩
  intro W inst G hf
  let n := Fintype.card W
  by_cases hn : N ≤ n
  · exact (hN n hn rfl G hf).mono_const hc32
  · obtain ⟨h1,h2⟩ := trivial_moments G (cutoff n)
    have h1' : (heavySum G (cutoff n) : ℝ) ≤ (mass G : ℝ) * (n : ℝ) := by exact_mod_cast h1
    have h2' : (lowSquares G (cutoff n) : ℝ) ≤ (mass G : ℝ) * (n : ℝ)^2 := by exact_mod_cast h2
    by_cases hz : n = 0
    · change Counts n G c
      unfold Counts; rw [hz] at h1' h2' ⊢
      norm_num at h1' h2' ⊢; exact ⟨h1',h2'⟩
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hle : (n : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt (not_le.mp hn)
      have hnc : (n : ℝ)^2 ≤ c := ((by gcongr : (n:ℝ)^2 ≤ (N:ℝ)^2)).trans (le_max_right ..)
      have hn' : (n:ℝ) ≤ c := (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith).trans hnc
      constructor
      · calc
          _ ≤ _ := h1'
          _ ≤ (mass G : ℝ) * c := by gcongr
          _ ≤ c * (mass G : ℝ) * (n:ℝ)^(1/1000 : ℝ) := by
            rw [mul_comm (mass G : ℝ) c]; apply le_mul_of_one_le_right (by positivity)
            exact Real.one_le_rpow hn1 (by norm_num)
      · calc
          _ ≤ _ := h2'
          _ ≤ (mass G : ℝ) * c := by gcongr
          _ ≤ c * (mass G : ℝ) * (n:ℝ)^(1/4 : ℝ) := by
            rw [mul_comm (mass G : ℝ) c]; apply le_mul_of_one_le_right (by positivity)
            exact Real.one_le_rpow hn1 (by norm_num)

end FlagComplex
