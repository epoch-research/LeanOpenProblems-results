import Mathlib

/-! # A binary comparison mask costs at most its bit length in the cut norm

One can choose multipliers of the two variables independently. No smoothness,
endpoint rounding errors, complex characters or growth conditions are needed.
-/

namespace Erdos1057
open Finset

variable {ι κ : Type*} (A : Finset ι) (B : Finset κ)

def CutBound (g : ι → κ → ℝ) (E : ℝ) : Prop :=
  ∀ (a : ι → ℝ) (b : κ → ℝ), (∀ i ∈ A, |a i| ≤ 1) → (∀ j ∈ B, |b j| ≤ 1) →
    |∑ i ∈ A, ∑ j ∈ B, g i j * (a i * b j)| ≤ E

lemma CutBound.twist {g : ι → κ → ℝ} {E : ℝ} (h : CutBound A B g E)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i ∈ A, |a i| ≤ 1) (hb : ∀ j ∈ B, |b j| ≤ 1) :
    CutBound A B (fun i j => g i j * (a i * b j)) E := by
  intro c d hc hd
  have ht {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hx (abs_nonneg _) hy
  have H := h (fun i => a i*c i) (fun j => b j*d j)
    (fun i hi => ht (ha i hi) (hc i hi)) (fun j hj => ht (hb j hj) (hd j hj))
  convert H using 3
  exact sum_congr rfl fun j _ => by ring

private def bitSign (t n : ℕ) : ℝ := if n < t then 1 else -1

private def dropBit (t n : ℕ) : ℕ := if n < t then n else n - t

private lemma comparison_identity (t x y : ℕ) (z : ℝ) :
    (if x ≤ y then z else 0) =
      z * ((if x < t then 1 else 0) * (if y < t then 0 else 1)) +
      ((if dropBit t x ≤ dropBit t y then z else 0) +
       (if dropBit t x ≤ dropBit t y then z * (bitSign t x * bitSign t y) else 0)) / 2 := by
  unfold dropBit bitSign
  split_ifs <;> first | omega | ring

/-- Remove an order comparison between two k-bit labels. -/
theorem comparison_bound {E : ℝ} (k : ℕ) (u : ι → ℕ) (v : κ → ℕ)
    (hu : ∀ i ∈ A, u i < 2^k) (hv : ∀ j ∈ B, v j < 2^k)
    (g : ι → κ → ℝ) (h : CutBound A B g E) :
    |∑ i ∈ A, ∑ j ∈ B, if u i ≤ v j then g i j else 0| ≤ (k+1 : ℝ) * E := by
  induction k generalizing u v g with
  | zero =>
    have he : (∑ i ∈ A, ∑ j ∈ B, if u i ≤ v j then g i j else 0) =
        ∑ i ∈ A, ∑ j ∈ B, g i j := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => if_pos ?_
      have := hu i hi
      simp only [pow_zero] at this
      omega
    rw [he]
    simpa using h (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  | succ k ih =>
    let t := 2^k
    have hs (x : ℕ) : |bitSign t x| ≤ 1 := by unfold bitSign; split <;> simp
    have hd (x : ℕ) (hx : x < 2^(k+1)) : dropBit t x < 2^k := by
      rw [pow_succ] at hx
      unfold dropBit t
      split <;> omega
    have hi := ih (fun i => dropBit t (u i)) (fun j => dropBit t (v j))
      (fun i h => hd _ (hu i h)) (fun j h => hd _ (hv j h))
    have h₁ := h (fun i => if u i < t then 1 else 0) (fun j => if v j < t then 0 else 1)
      (by intros; split <;> simp) (by intros; split <;> simp)
    have h₂ := hi g h
    have h₃ := hi _ (h.twist A B (a := fun i => bitSign t (u i))
      (b := fun j => bitSign t (v j)) (fun i _ => hs _) (fun j _ => hs _))
    simp_rw [comparison_identity t (u _) (v _), sum_add_distrib, ← sum_div, sum_add_distrib]
    rw [Nat.cast_succ]
    exact (abs_add_le _ _).trans (by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      refine (add_le_add h₁ (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
        (add_le_add h₂ h₃)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
      exact le_of_eq (by ring))

end Erdos1057
