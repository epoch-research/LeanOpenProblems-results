import FormalConjecturesUtil
import Submission.Proof.TailF0Aux5

/-!
# Finite conditional panel estimates

A panel reveals independent uniform labels.  For a sum of nonnegative
responses bounded by `b`, the exponential variance price is `b * μ`, where
`μ` is the sum of the response means.  Unlike the oscillation-only estimate
this price remains useful for sparse multiple-hit panels.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1500000
noncomputable section
open Finset
open scoped BigOperators Classical
namespace Erdos970.Panel21

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def avg (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α

def Pr (E : α → Prop) : ℝ := avg fun x => if E x then 1 else 0

lemma avg_nonneg {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

lemma avg_le {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

@[simp] lemma avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  simp [avg, nsmul_eq_mul, Fintype.card_ne_zero]

@[simp] lemma avg_mul (f : α → ℝ) (c : ℝ) : avg (fun x => c * f x) = c * avg f := by
  rw [avg, ← mul_sum, mul_div_assoc]; rfl

omit [Fintype β] in
@[simp] lemma avg_sum {t : Finset β} (f : β → α → ℝ) :
    avg (fun x => ∑ i∈t, f i x) = ∑ i∈t, avg (f i) := by
  unfold avg; rw [sum_comm, sum_div]

@[simp] lemma avg_add (f g : α → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, sum_add_distrib, add_div]

lemma avg_prod (f : α × β → ℝ) : avg f = avg fun x => avg fun y => f (x,y) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div univ]
  rw [div_div, mul_comm]

lemma Pr_nonneg (E : α → Prop) : 0 ≤ Pr E := avg_nonneg fun _ => by split <;> norm_num

lemma Pr_le_one [Nonempty α] (E : α → Prop) : Pr E ≤ 1 := by
  unfold Pr; grw [avg_le (g := fun _ => 1) (by intro x; split <;> norm_num), avg_const]

lemma Pr_mono {E E' : α → Prop} (h : ∀ x, E x → E' x) : Pr E ≤ Pr E' := by
  apply avg_le; intro x; by_cases H : E x <;> by_cases H' : E' x <;> simp_all

lemma Pr_or (E E' : α → Prop) :
    Pr (fun x => E x ∨ E' x) ≤ Pr E + Pr E' := by
  unfold Pr; rw [← avg_add]; refine avg_le fun x => ?_
  by_cases h : E x <;> by_cases h' : E' x <;> simp [h,h']

lemma Pr_exists {ι : Type*} [Fintype ι] (E : ι → α → Prop) :
    Pr (fun x => ∃ i, E i x) ≤ ∑ i, Pr (E i) := by
  unfold Pr; rw [← avg_sum]; refine avg_le fun x => ?_
  split_ifs with h
  · obtain ⟨i,hi⟩ := h
    simpa [hi] using single_le_sum (s := univ) (f := fun i => if E i x then (1:ℝ) else 0)
      (fun j _ => by split <;> positivity) (mem_univ i)
  · exact sum_nonneg fun _ _ => by split <;> positivity

lemma Pr_slice [Nonempty α] [Nonempty β] (Good : α → Prop) {E : α × β → Prop}
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, Good x → Pr (fun y => E (x,y)) ≤ ε) :
    Pr E ≤ Pr (fun x => ¬ Good x) + ε := by
  unfold Pr at h ⊢; rw [avg_prod, ← avg_const (α := α) ε, ← avg_add]
  apply avg_le; intro x
  by_cases hx : Good x
  · simpa [hx] using h x hx
  · simpa [hx, Pr] using (Pr_le_one (fun y => E (x,y))).trans (by linarith : (1:ℝ)≤1+ε)

section
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {K : ι → Type*} [∀ i, Fintype (K i)]

lemma avg_pi (f : ∀ i, K i → ℝ) : avg (fun z : (∀ i, K i) => ∏ i, f i (z i)) = ∏ i, avg (f i) := by
  simp only [avg, Fintype.card_pi, Nat.cast_prod, ← Fintype.prod_sum f, prod_div_distrib]

variable [∀ i, Nonempty (K i)]

/-- The positive-summand Bernstein estimate. No distribution assumptions on
each term besides its own finite uniform label. -/
lemma mgf (X : ∀ i, K i → ℝ) (b t : ℝ) (hX : ∀ i a, 0 ≤ X i a ∧ X i a ≤ b)
    (ht : |t| * b ≤ 1) :
    avg (fun z : (∀ i, K i) => Real.exp (t * ∑ i, X i (z i))) ≤
      Real.exp ((t+t^2*b) * ∑ i, avg (X i)) := by
  calc
    _ = avg (fun z : (∀ i, K i) => ∏ i, Real.exp (t * X i (z i))) := by simp [mul_sum, Real.exp_sum]
    _ = ∏ i, avg (fun a => Real.exp (t * X i a)) := avg_pi (fun i a => Real.exp (t*X i a))
    _ ≤ ∏ i, Real.exp ((t+t^2*b) * avg (X i)) := by
      refine prod_le_prod (fun i _ => avg_nonneg fun a => (Real.exp_pos _).le) fun i _ => ?_
      have hpoint (a : K i) : Real.exp (t*X i a) ≤ 1 + (t+t^2*b)*X i a := by
        have ht' : |t*X i a| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (hX i a).1]; exact (mul_le_mul_of_nonneg_left (hX i a).2 (abs_nonneg _)).trans ht
        have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht')).2
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hX i a).2 (hX i a).1) (sq_nonneg t)
        nlinarith
      grw [avg_le hpoint, avg_add, avg_const, avg_mul, add_comm, Real.add_one_le_exp]
    _ = _ := by rw [mul_sum, Real.exp_sum]

/-- A one-sided tail estimate allowing either sign of `t`. -/
lemma signed_tail (X : ∀ i, K i → ℝ) {b t u : ℝ} (hX : ∀ i a, 0 ≤ X i a ∧ X i a ≤ b)
    (ht : |t| * b ≤ 1) :
    Pr (fun z : (∀ i, K i) => u ≤ t * ((∑ i, X i (z i)) - ∑ i, avg (X i))) ≤
        Real.exp ((t^2*b)*(∑ i, avg (X i)) - u) := by
  let μ := ∑ i, avg (X i)
  calc
    _ ≤ avg (fun z : (∀ i, K i) => Real.exp (-(u+t*μ)) * Real.exp (t * ∑ i, X i (z i))) := by
      refine avg_le fun z => ?_; dsimp only
      split_ifs with h
      · rw [← Real.exp_add, Real.one_le_exp_iff]; dsimp [μ]; linarith
      · positivity
    _ ≤ Real.exp (-(u+t*μ)) * Real.exp ((t+t^2*b)*μ) := by
      rw [avg_mul]; gcongr; exact mgf X b t hX ht
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [μ]; ring

lemma tail (X : ∀ i, K i → ℝ) {b t u : ℝ} (hX : ∀ i a, 0 ≤ X i a ∧ X i a ≤ b)
    (ht0 : 0 < t) (ht : t * b ≤ 1) :
    Pr (fun z : (∀ i, K i) => u ≤ |(∑ i, X i (z i)) - ∑ i, avg (X i)|) ≤
        2*Real.exp ((t^2*b)*(∑ i, avg (X i)) - t*u) := by
  have hp := signed_tail X (u := t*u) hX (t := t) (by simpa [abs_of_pos ht0] using ht)
  have hm := signed_tail X (u := t*u) hX (t := -t) (by simpa [abs_of_pos ht0] using ht)
  refine (Pr_mono (fun z hz => ?_)).trans ((Pr_or _ _).trans (le_trans (add_le_add hp hm) ?_))
  · rcases le_abs.mp hz with h | h
    · left; exact mul_le_mul_of_nonneg_left h ht0.le
    · right; nlinarith [mul_le_mul_of_nonneg_left h ht0.le]
  · simp [two_mul]

end
end Erdos970.Panel21
