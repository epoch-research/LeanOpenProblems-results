import Submission.Proof.EdgePrime
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Sort

/-! # Uniform divisibility counts on an integer doubling interval -/
namespace Erdos970.Research.Supply126
open Finset
noncomputable section

def dyad (V : ℕ) : Finset ℕ := Ioc V (2*V)
def mult (A : Finset ℕ) (d : ℕ) : Finset ℕ := A.filter (d ∣ ·)
def recip (S : Finset ℕ) : ℝ := ∑ p ∈ S, (p:ℝ)⁻¹
def marks (S : Finset ℕ) (n : ℕ) : Finset ℕ := S.filter (· ∣ n)
def Free (S : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ S, ¬ p ∣ n

@[simp] theorem card_dyad (V : ℕ) : (dyad V).card = V := by simp [dyad]; omega

theorem card_mult_prefix (U d : ℕ) : (mult (Ioc 0 U) d).card = U/d := by
  convert Nat.card_multiples' U d using 2
  ext n
  simp only [mult, mem_filter, mem_Ioc, mem_range]
  omega

theorem card_mult_dyad (V d : ℕ) : (mult (dyad V) d).card + V/d = (2*V)/d := by
  rw [← card_mult_prefix, ← card_mult_prefix]
  have h : Disjoint (mult (dyad V) d) (mult (Ioc 0 V) d) := by
    refine disjoint_left.mpr fun n h₁ h₂ => ?_
    have := (mem_Ioc.mp (mem_filter.mp h₁).1).1
    have := (mem_Ioc.mp (mem_filter.mp h₂).1).2
    omega
  rw [← card_union_of_disjoint h]
  congr 1
  ext n
  simp only [mem_union, mult, dyad, mem_filter, mem_Ioc]
  omega

theorem mult_bounds (V d : ℕ) : (V:ℝ)*(d:ℝ)⁻¹ - 1 ≤ (mult (dyad V) d).card ∧
    ((mult (dyad V) d).card:ℝ) ≤ V*(d:ℝ)⁻¹ + 1 := by
  have h := congrArg ((↑) : ℕ → ℝ) (card_mult_dyad V d)
  rw [Nat.cast_add, ← Nat.floor_div_eq_div (K := ℝ), ← Nat.floor_div_eq_div (K := ℝ)] at h
  push_cast at h
  have lo (x : ℝ) (hx : 0 ≤ x) := Nat.floor_le hx
  have hi (x : ℝ) := Nat.lt_floor_add_one x
  rw [← div_eq_mul_inv]
  have he : (2:ℝ)*V/d = 2*((V:ℝ)/d) := by ring
  constructor <;> linarith only [h, he, lo ((2:ℝ)*V/d) (by positivity), lo ((V:ℝ)/d) (by positivity),
    hi ((2:ℝ)*V/d), hi ((V:ℝ)/d)]

/-- No per-prime rounding charge, even for primes as large as a power of N. -/
theorem mult_crude (V d : ℕ) : ((mult (dyad V) d).card:ℝ) ≤ 2*V*(d:ℝ)⁻¹ := by
  have h : (mult (dyad V) d).card ≤ (2*V)/d := (Nat.le_add_right ..).trans_eq (card_mult_dyad V d)
  exact (Nat.cast_le.mpr h).trans (by simpa only [Nat.cast_mul, Nat.cast_ofNat,div_eq_mul_inv] using
    (Nat.cast_div_le (m := 2*V) (n := d) (α := ℝ)))

theorem card_union_charge {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (S : Finset ι)
    (F : ι → Finset ℕ) (covers : ∀ n ∈ A, ∃ p ∈ S, n ∈ F p) :
    (A.card : ℝ) ≤ ∑ p ∈ S, ((F p).card:ℝ) := by
  exact_mod_cast (card_le_card (show A ⊆ S.biUnion F from fun n hn => mem_biUnion.mpr (covers n hn))).trans
    card_biUnion_le

end
end Erdos970.Research.Supply126
