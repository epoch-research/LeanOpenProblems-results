import FormalConjecturesUtil
import Submission.Proof.StartF0Aux5

/-!
# Exact random-color decoupling of injective tuple statistics

For a finite slot set `I`, color each element of a finite set `P` by an independent
uniform element of `I`. A product of single-color sums then has mean exactly
`|I|^(-|I|)` times the sum over ordered injective choices. Slot weights may be
different, so repeated or overlapping prime bins are allowed. The centered moments
can thus be bounded by those for fixed colorings, using each coloring's own center.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Color16
open Finset

section Expansion
variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] [Nonempty I]

/-- Number of color extensions of a prescribed injective selection of slots. -/
private theorem extensions (f : I → P) (hf : Function.Injective f) :
    (Finset.univ.filter (fun χ : P → I ↦ ∀ i, χ (f i) = i)).card *
        (Fintype.card I)^(Fintype.card I) = (Fintype.card I)^(Fintype.card P) := by
  classical
  let T := Finset.univ.image f
  let V (p : P) : Finset I := if p ∈ T then {Function.invFun f p} else univ
  have heq : univ.filter (fun χ : P → I ↦ ∀ i, χ (f i) = i) = Fintype.piFinset V := by
    ext χ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h p
      by_cases hp : p ∈ T
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        simp [V, hp, Function.leftInverse_invFun hf i, h i]
      · simp [V, hp]
    · intro h i
      have hp : f i ∈ T := mem_image_of_mem f (mem_univ _)
      simpa [V, hp, Function.leftInverse_invFun hf i] using h (f i)
  rw [heq, Fintype.card_piFinset]
  have hcard : ∀p, (V p).card = if p ∈ T then 1 else Fintype.card I := by
    intro p
    by_cases hp : p ∈ T <;> simp [V, hp]
  simp_rw [hcard]
  rw [prod_ite]
  simp only [prod_const_one, prod_const, one_mul]
  have hcomp : (univ.filter (fun p ↦ p ∉ T)).card + Fintype.card I = Fintype.card P := by
    have h0 := card_filter_add_card_filter_not (s := (univ : Finset P)) (fun p ↦ p ∈ T)
    have hc : T.card = Fintype.card I := (card_image_of_injective _ hf).trans card_univ
    rw [filter_mem_eq_inter, univ_inter, card_univ, hc] at h0
    omega
  rw [← pow_add, hcomp]

/-- Slot-product when slot `i` can only use an element of color `i`. -/
noncomputable def rainbow (v : I → P → ℝ) (χ : P → I) : ℝ := by
  classical exact ∏ i, ∑ p, if χ p = i then v i p else 0

/-- Ordered distinct-element counterpart of an ordinary factorial moment. -/
noncomputable def ordered (v : I → P → ℝ) : ℝ := by
  classical exact ∑ f : I → P, if Function.Injective f then ∏ i, v i (f i) else 0

/-- Exact unnormalized color average. `v` need not be unsigned or constant in slots. -/
theorem rainbow_sum (v : I → P → ℝ) :
    (Fintype.card I:ℝ)^(Fintype.card I) * ∑ χ : P → I, rainbow v χ =
      (Fintype.card I:ℝ)^(Fintype.card P) * ordered v := by
  classical
  unfold ordered rainbow
  simp_rw [Fintype.prod_sum, prod_ite_zero, mem_univ, forall_true_left]
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_congr rfl
  intro f _
  by_cases hf : Function.Injective f
  · rw [if_pos hf, sum_ite]
    simp only [sum_const, nsmul_eq_mul, mul_zero, add_zero]
    rw [← mul_assoc, mul_comm ((Fintype.card I:ℝ)^Fintype.card I)]
    norm_cast
    rw [extensions f hf]
  · have hnone (χ : P → I) : ¬ ∀ i, χ (f i) = i := fun hj ↦ hf (Function.LeftInverse.injective hj)
    simp [hf, hnone]

end Expansion

section Mean

/-- Uniform finite mean. The usual convention gives zero on an empty type. -/
noncomputable def ave {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
   (∑ x, f x) / Fintype.card α

private theorem swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    ave (fun x ↦ ave (f x)) = ave (fun y ↦ ave (fun x ↦ f x y)) := by
  unfold ave
  simp only [← sum_div]
  rw [sum_comm, div_div, div_div, mul_comm]

private theorem ave_add_sum {α ι : Type*} [Fintype α] (J : Finset ι) (f : ι → α → ℝ) :
    ave (fun x ↦ ∑ i ∈ J, f i x) = ∑ i ∈ J, ave (f i) := by
  unfold ave
  rw [sum_comm, ← sum_div]

private theorem ave_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    ave (fun x ↦ f x-g x) = ave f - ave g := by simp [ave, sum_sub_distrib, sub_div]

/-- Conditional color averaging is a contraction on every positive integral moment. -/
theorem ave_jensen {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (n : ℕ) :
    |ave f|^(n+1) ≤ ave (fun x ↦ |f x|^(n+1)) := by
  have hc : 0 < (Fintype.card α:ℝ) := by exact_mod_cast (Fintype.card_pos (α := α))
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs f univ) (n+1)
  have h1 := pow_sum_le_card_mul_sum_pow (s := (univ : Finset α)) (fun i _ ↦ abs_nonneg (f i)) n
  unfold ave
  rw [abs_div, abs_of_pos hc, div_pow, pow_succ (Fintype.card α:ℝ), div_le_div_iff₀ (by positivity) hc]
  simpa [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right (h0.trans h1) hc.le

/-- Fubini and the finite Jensen inequality allow an arbitrary statistic and arbitrary
color-specific centering, without requiring identically sized color classes. -/
theorem moment_exchange {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (f : α → β → ℝ) (n : ℕ) (M : ℝ)
    (hb : ∀ b, ave (fun x ↦ |f x b|^(n+1)) ≤ M) :
    ave (fun x ↦ |ave (f x)|^(n+1)) ≤ M := by
  have hc : 0 < (Fintype.card α:ℝ) := by exact_mod_cast (Fintype.card_pos (α := α))
  have hβ : 0 < (Fintype.card β:ℝ) := by exact_mod_cast (Fintype.card_pos (α := β))
  have h := div_le_div_of_nonneg_right (sum_le_sum (s := (univ:Finset α))
    (fun x _ ↦ ave_jensen (f x) n)) hc.le
  change _ ≤ ave (fun x ↦ ave (fun b ↦ |f x b|^(n+1))) at h
  refine h.trans ?_
  rw [swap]
  apply (div_le_iff₀ hβ).mpr
  simpa [mul_comm] using sum_le_sum (s := (univ : Finset β)) (fun b _ ↦ hb b)

end Mean

section Transfer
variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] [Nonempty I]

/-- The ordered statistic is precisely `|I|^|I|` times the uniform rainbow mean. -/
theorem ordered_via_rainbow (v : I → P → ℝ) :
    ordered v = (Fintype.card I:ℝ)^(Fintype.card I) * ave (rainbow v) := by
  have hc : 0 < (Fintype.card I:ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
  unfold ave
  rw [Fintype.card_fun, Nat.cast_pow, ← mul_div_assoc, eq_div_iff (by positivity)]
  rw [mul_comm, rainbow_sum]

/-- For a family of observations (`x`) and finite sets of slots/rows (`J`), bound
centered factorial-tuple moments by estimates for distinct color classes. Each
colored center is its own slot-product, not a color-independent mean. Weights
`v` and centers `w` can vary both with the observations and the particular row. -/
theorem centered_transfer {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] (J : Finset ι)
    (v w : Ω → ι → I → P → ℝ) (n : ℕ) (M : ℝ) (hb : ∀ χ : P → I,
      ave (fun x ↦ |(∑ i ∈ J, rainbow (v x i) χ) - (∑ i ∈ J, rainbow (w x i) χ)|^(n+1)) ≤ M) :
    ave (fun x ↦ |(∑ i ∈ J, ordered (v x i)) - (∑ i ∈ J, ordered (w x i))|^(n+1)) ≤
      ((Fintype.card I:ℝ)^(Fintype.card I))^(n+1)*M := by
  classical
  let C := (Fintype.card I:ℝ)^(Fintype.card I)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let f (x : Ω) (χ : P → I) := (∑ i ∈ J, rainbow (v x i) χ) - (∑ i ∈ J, rainbow (w x i) χ)
  have he (x : Ω) : (∑ i ∈ J, ordered (v x i)) - (∑ i ∈ J, ordered (w x i)) = C*ave (f x) := by
    dsimp [C, f]
    rw [ave_sub, ave_add_sum, ave_add_sum, mul_sub, mul_sum, mul_sum]
    simp_rw [← ordered_via_rainbow]
  simp_rw [he, abs_mul, abs_of_nonneg hC, mul_pow]
  unfold ave
  rw [← mul_sum, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (moment_exchange f n M hb) (pow_nonneg hC _)

end Transfer

end Erdos970.Color16
