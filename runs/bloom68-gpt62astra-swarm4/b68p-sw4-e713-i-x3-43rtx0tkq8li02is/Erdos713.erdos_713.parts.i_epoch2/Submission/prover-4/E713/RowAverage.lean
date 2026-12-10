import Submission.E713.GroupMetric

/-! Uniform finite averages and the pointwise form of normalized Hamming distance. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin.RowRounding
noncomputable section

/-- The real-valued cardinality of a type. -/
abbrev sz (A : Type*) [Fintype A] : ℝ := Fintype.card A

theorem sz_pos (A : Type*) [Fintype A] [Nonempty A] : 0 < sz A := by
  exact_mod_cast Fintype.card_pos

variable {A D : Type*} [Fintype A] [Fintype D]

/-- Expectation over a uniform input; written with real denominators throughout. -/
def av (f : A → ℝ) : ℝ := (∑ a, f a) / sz A

theorem av_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

theorem av_congr {f g : A → ℝ} (h : ∀ a, f a = g a) : av f = av g := by rw [funext h]

@[simp] theorem av_const [Nonempty A] (c : ℝ) : av (fun _ : A => c) = c := by
  simp [av,sz, (sz_pos A).ne', mul_div_cancel_left₀]

theorem av_nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ av f :=
  div_nonneg (sum_nonneg (fun a _ => h a)) (Nat.cast_nonneg _)

theorem av_le_const [Nonempty A] {f : A → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : av f ≤ c :=
  (av_mono h).trans_eq (av_const c)

@[simp] theorem av_add (f g : A → ℝ) : av (fun a => f a + g a) = av f + av g := by
  simp only [av, sum_add_distrib, add_div]

@[simp] theorem av_sub (f g : A → ℝ) : av (fun a => f a - g a) = av f - av g := by
  simp only [av, sum_sub_distrib, sub_div]

@[simp] theorem av_smul (c : ℝ) (f : A → ℝ) : av (fun a => c * f a) = c * av f := by
  simp only [av, ← mul_sum, mul_div_assoc]

@[simp] theorem av_div (f : A → ℝ) (c : ℝ) : av (fun a => f a / c) = av f / c := by
  simp only [av, ← sum_div, div_right_comm]

theorem av_swap (f : A → D → ℝ) : av (fun a => av (f a)) = av (fun b => av (fun a => f a b)) := by
  simp only [av, ← sum_div]; rw [sum_comm, div_right_comm]

@[simp] theorem av_perm (e : Equiv.Perm A) (f : A → ℝ) : av (fun a => f (e a)) = av f := by
  exact congrArg (· / sz A) (Equiv.sum_comp e f)

theorem av_times [Nonempty A] (f : A → ℝ) : av f * sz A = ∑ a, f a := by
  exact div_mul_cancel₀ _ (sz_pos A).ne'

/-- A minimizing input, hence an input no worse than the mean. -/
theorem exists_minimizer [Nonempty A] (f : A → ℝ) : ∃ a, ∀ b, f a ≤ f b := by
  obtain ⟨a,_,h⟩ := exists_min_image univ f univ_nonempty
  exact ⟨a, fun b => h b (mem_univ _)⟩

theorem exists_le_av [Nonempty A] (f : A → ℝ) : ∃ a, f a ≤ av f := by
  obtain ⟨a, ha⟩ := exists_minimizer f
  exact ⟨a, (av_const (A := A) (f a)).symm.le.trans (av_mono ha)⟩

/-- The discrete distance, before averaging over an input position. -/
def disc {T : Type*} (a b : T) : ℝ := if a ≠ b then 1 else 0

theorem disc_nn {T : Type*} (a b : T) : 0 ≤ disc a b := by unfold disc; split <;> norm_num

theorem disc_le {T : Type*} (a b : T) : disc a b ≤ 1 := by unfold disc; split <;> norm_num

theorem disc_symm {T : Type*} (a b : T) : disc a b = disc b a := by simp [disc, ne_comm]

theorem disc_tri {T : Type*} (a b c : T) : disc a c ≤ disc a b + disc b c := by
  by_cases h : a = b
  · subst b; simp [disc]
  · have := disc_le a c
    simpa only [disc, if_pos h] using this.trans (le_add_of_nonneg_right (disc_nn b c))

@[simp] theorem disc_perm {T : Type*} (e : Equiv.Perm T) (a b : T) :
    disc (e a) (e b) = disc a b := by simp [disc]

theorem dh_av (a b : Equiv.Perm A) : dh a b = av (fun x => disc (a x) (b x)) := by
  simp only [dh, av, disc, sum_boole, sz]

theorem dh_nn (a b : Equiv.Perm A) : 0 ≤ dh a b := by unfold dh; positivity

theorem dh_le (a b : Equiv.Perm A) : dh a b ≤ 1 := by
  unfold dh
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_univ _

end
end E713.Latin.RowRounding
