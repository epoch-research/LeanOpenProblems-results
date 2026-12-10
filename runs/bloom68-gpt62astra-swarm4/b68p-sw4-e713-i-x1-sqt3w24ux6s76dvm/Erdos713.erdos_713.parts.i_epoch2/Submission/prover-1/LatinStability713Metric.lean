import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! # Finite averages and bi-invariant normalized Hamming distance -/

noncomputable section
namespace LatinStability713
open Finset Equiv
open scoped BigOperators Classical

variable {U V : Type*} [Fintype U] [Fintype V]

def avg (f : U → ℝ) : ℝ := 𝔼 x, f x

@[gcongr] theorem avg_mono {f g : U → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  Finset.expect_le_expect fun x _ ↦ h x

theorem avg_congr {f g : U → ℝ} (h : ∀ x, f x = g x) : avg f = avg g :=
  congrArg avg (funext h)

@[simp] theorem avg_const [Nonempty U] (a : ℝ) : avg (fun _ : U ↦ a) = a :=
  Fintype.expect_const _

@[simp] theorem avg_add (f g : U → ℝ) : avg (fun x ↦ f x + g x) = avg f + avg g :=
  Finset.expect_add_distrib _ _ _

@[simp] theorem avg_sub (f g : U → ℝ) : avg (fun x ↦ f x - g x) = avg f - avg g :=
  Finset.expect_sub_distrib _ _ _

@[simp] theorem avg_cmul (c : ℝ) (f : U → ℝ) : avg (fun x ↦ c * f x) = c * avg f :=
  (Finset.mul_expect _ _ _).symm

theorem avg_nonneg {f : U → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  Finset.expect_nonneg fun x _ ↦ h x

theorem avg_swap (f : U → V → ℝ) : avg (fun x ↦ avg (f x)) = avg (fun y ↦ avg fun x ↦ f x y) :=
  Finset.expect_comm _ _ _

theorem avg_equiv (e : U ≃ V) (f : V → ℝ) : avg (fun x ↦ f (e x)) = avg f :=
  Fintype.expect_equiv e _ _ fun _ ↦ rfl

theorem exists_le_avg [Nonempty U] (f : U → ℝ) : ∃ x, f x ≤ avg f := by
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_expect_le (s := univ) (f := f) univ_nonempty le_rfl
  exact ⟨x, hx⟩

def bit (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem bit_true : bit True = 1 := by simp [bit]
@[simp] theorem bit_false : bit False = 0 := by simp [bit]
theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by simp [bit]; split <;> norm_num
theorem bit_mono {p q : Prop} (hp : p → q) : bit p ≤ bit q := by simp only [bit]; split_ifs <;> grind

def prob (p : U → Prop) : ℝ := avg (fun x ↦ bit (p x))

theorem prob_nonneg (p : U → Prop) : 0 ≤ prob p := avg_nonneg (fun _ ↦ bit_nonneg _)

theorem prob_congr {p q : U → Prop} (h : ∀ x, p x ↔ q x) : prob p = prob q :=
  congrArg prob (funext fun x ↦ propext (h x))

theorem prob_mono {p q : U → Prop} (h : ∀ x, p x → q x) : prob p ≤ prob q :=
  avg_mono fun x ↦ bit_mono (h x)

theorem prob_or (p q : U → Prop) : prob (fun x ↦ p x ∨ q x) ≤ prob p + prob q := by
  unfold prob
  rw [← avg_add]
  apply avg_mono; intro x; simp only [bit]; split_ifs <;> grind

@[simp] theorem prob_not [Nonempty U] (p : U → Prop) : prob (fun x ↦ ¬p x) = 1 - prob p := by
  unfold prob
  rw [← avg_const (U := U) 1, ← avg_sub]
  apply avg_congr; intro x; simp only [bit]; split_ifs <;> grind

theorem prob_equiv (e : U ≃ V) (p : V → Prop) : prob (fun x ↦ p (e x)) = prob p :=
  avg_equiv e (fun x ↦ bit (p x))

theorem prob_eq_card (p : U → Prop) : prob p = ((univ.filter p).card : ℝ) / Fintype.card U := by
  simp [prob, avg, Fintype.expect_eq_sum_div_card, bit, Finset.sum_boole]

theorem exists_not_of_prob_lt_one [Nonempty U] {p : U → Prop} (h : prob p < 1) : ∃ x, ¬p x := by
  by_contra! hn
  simp [prob, hn] at h

/-- Markov's inequality, without division, for uniform finite sampling. -/
theorem markov (f : U → ℝ) (hn : ∀ x, 0 ≤ f x) (t : ℝ) :
    t * prob (fun x ↦ t < f x) ≤ avg f := by
  unfold prob; rw [← avg_cmul]
  apply avg_mono; intro x; by_cases h : t < f x <;> simp [bit, h] <;> grind

/-- Normalized Hamming distance on row permutations. -/
def hd (g h : Perm U) : ℝ := prob (fun x ↦ g x ≠ h x)

@[simp] theorem hd_self (g : Perm U) : hd g g = 0 := by simp [hd, prob, avg]
theorem hd_nonneg (g h : Perm U) : 0 ≤ hd g h := prob_nonneg _
theorem hd_comm (g h : Perm U) : hd g h = hd h g := prob_congr (fun _ ↦ ne_comm)

theorem hd_triangle (g h k : Perm U) : hd g k ≤ hd g h + hd h k :=
  (prob_mono (q := fun x ↦ g x ≠ h x ∨ h x ≠ k x) (by intro x; grind)).trans (prob_or _ _)

theorem hd_three (g h k l : Perm U) : hd g l ≤ hd g h + hd h k + hd k l := by
  linarith only [hd_triangle g h k, hd_triangle g k l]

@[simp] theorem hd_left (t g h : Perm U) : hd (t*g) (t*h) = hd g h :=
  prob_congr fun _ ↦ not_congr t.injective.eq_iff

@[simp] theorem hd_right (t g h : Perm U) : hd (g*t) (h*t) = hd g h :=
  prob_equiv t (fun x ↦ g x ≠ h x)

theorem hd_mul (f g h k : Perm U) : hd (f*g) (h*k) ≤ hd f h + hd g k := by
  simpa only [hd_left, hd_right] using hd_triangle (f*g) (h*g) (h*k)

theorem hd_inv_self (g : Perm U) : hd g⁻¹ g = hd (g*g) 1 := by
  rw [hd_comm g⁻¹, ← hd_right g g g⁻¹, inv_mul_cancel]

theorem hd_inv_left (g h k : Perm U) : hd (g⁻¹*h) k = hd h (g*k) := by
  rw [← hd_left g, mul_inv_cancel_left]

theorem hd_div_right (g h k : Perm U) : hd g (h*k⁻¹) = hd (g*k) h := by
  rw [← hd_right k, inv_mul_cancel_right]

/-- Square error of a permutation. -/
def sqErr (g : Perm U) := hd (g*g) 1

/-- Hamming error in the row product test at a pair of row indices. -/
def prodErr (L : U → Perm U) (a b : U) := hd (L a * L b) (L (L a b))

end LatinStability713

#print axioms LatinStability713.markov
#print axioms LatinStability713.hd_mul
