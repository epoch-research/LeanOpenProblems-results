import FormalConjecturesUtil

/-! # Uniform averages and normalized Hamming distance for Latin-square rigidity -/

namespace E713.Latin

open scoped BigOperators
open Equiv

noncomputable section

variable {X Y : Type*}

/-- Uniform real average (zero on the empty type). -/
def avg [Fintype X] (f : X → ℝ) : ℝ := 𝔼 x, f x

/-- The real, zero-one indicator of a proposition. -/
def bit (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by classical unfold bit; split <;> norm_num
theorem bit_not (p : Prop) : bit (¬p) = 1 - bit p := by classical by_cases h : p <;> simp [bit, h]
theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  classical by_cases hp : p <;> by_cases hq : q <;> simp_all [bit]
theorem not_of_bit_lt_one {p : Prop} (h : bit p < 1) : ¬p := fun hp ↦ by simp [bit, hp] at h

section Average
variable [Fintype X]

theorem avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : avg f = avg g := congrArg avg (funext h)
theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  Finset.expect_le_expect fun x _ ↦ h x
theorem avg_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f := Finset.expect_nonneg fun x _ ↦ h x
@[simp] theorem avg_const [Nonempty X] (r : ℝ) : avg (fun _ : X ↦ r) = r :=
  Finset.expect_const Finset.univ_nonempty r
@[simp] theorem avg_zero : avg (fun _ : X ↦ 0) = 0 := Finset.expect_const_zero _
@[simp] theorem avg_add (f g : X → ℝ) : avg (fun x ↦ f x + g x) = avg f + avg g :=
  Finset.expect_add_distrib _ _ _
@[simp] theorem avg_sub (f g : X → ℝ) : avg (fun x ↦ f x - g x) = avg f - avg g :=
  Finset.expect_sub_distrib _ _ _
@[simp] theorem avg_smul (c : ℝ) (f : X → ℝ) : avg (fun x ↦ c * f x) = c * avg f :=
  (Finset.mul_expect _ _ _).symm

theorem avg_swap [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x ↦ avg (f x)) = avg (fun y ↦ avg (fun x ↦ f x y)) := Finset.expect_comm _ _ _

theorem avg_perm (e : Perm X) (f : X → ℝ) : avg (fun i ↦ f (e i)) = avg f :=
  Finset.expect_equiv e (by simp) (by simp)

theorem exists_le_avg [Nonempty X] (f : X → ℝ) : ∃ i, f i ≤ avg f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_le_of_expect_le (f := f) Finset.univ_nonempty le_rfl
  exact ⟨x, hx⟩

theorem card_mul_avg_bit (P : X → Prop) :
    (Fintype.card X : ℝ) * avg (fun i ↦ bit (P i)) = Nat.card { i // P i } := by
  classical
  simp [avg, bit, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

theorem avg_bit_not [Nonempty X] (P : X → Prop) :
    avg (fun i ↦ bit (¬P i)) = 1 - avg (fun i ↦ bit (P i)) := by simp_rw [bit_not, avg_sub, avg_const]

/-- Uniform Markov inequality, without division. -/
theorem markov (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (c : ℝ) :
    c * avg (fun i ↦ bit (c < f i)) ≤ avg f := by
  rw [← avg_smul]; apply avg_mono; intro i
  by_cases h : c < f i <;> simp [bit, h, le_of_lt, hf]

end Average

variable [Fintype X]

/-- Normalized bi-invariant Hamming distance. -/
def hd (u v : Perm X) := avg (fun y ↦ bit (u y ≠ v y))

theorem hd_nonneg (u v : Perm X) : 0 ≤ hd u v := avg_nonneg fun _ ↦ bit_nonneg _
@[simp] theorem hd_self (u : Perm X) : hd u u = 0 := by simp [hd, bit]
theorem hd_symm (u v : Perm X) : hd u v = hd v u := by unfold hd; simp_rw [ne_comm (a := u _)]
theorem hd_tri (u v w : Perm X) : hd u w ≤ hd u v + hd v w := by
  rw [hd, hd, hd, ← avg_add]; apply avg_mono; intro i
  by_cases h : u i = v i <;> by_cases k : v i = w i <;> by_cases l : u i = w i <;> simp_all [bit]
@[simp] theorem hd_left (g u v : Perm X) : hd (g * u) (g * v) = hd u v := by
  simp only [hd, Perm.mul_apply, ne_eq, Equiv.apply_eq_iff_eq]
@[simp] theorem hd_right (u v g : Perm X) : hd (u * g) (v * g) = hd u v :=
  avg_perm g (fun i ↦ bit (u i ≠ v i))
theorem hd_mul (u v s t : Perm X) : hd (u * v) (s * t) ≤ hd u s + hd v t := by
  simpa using hd_tri (u * v) (s * v) (s * t)
theorem hd_four (a b c d : Perm X) : hd a d ≤ hd a b + hd b c + hd c d := by
  linarith [hd_tri a c d, hd_tri a b c]
theorem hd_sq (u : Perm X) : hd (u ^ 2) 1 = hd u u⁻¹ := by
  simpa only [pow_two, inv_mul_cancel] using (hd_right u u⁻¹ u)

end
end E713.Latin
