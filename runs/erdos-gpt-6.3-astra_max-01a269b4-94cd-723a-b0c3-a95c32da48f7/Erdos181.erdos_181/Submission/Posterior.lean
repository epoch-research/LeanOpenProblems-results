import Submission.Exchange

/-!
# Redrawing one coordinate after partial observations

After generating an observation using a channel, we can redraw the hidden input
from its conditional law without changing the joint distribution. The second
part gives a bound for the probability that such a redraw is too concentrated.
-/

namespace Erdos181.Law
open Finset
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] (μ : Law A) (q : A → Law B)

def density (x : B) : ℝ := μ.E fun a ↦ (q a).mass x

lemma density_nonneg (x : B) : 0 ≤ density μ q x := E_nonneg fun _ ↦ nonneg _ _

/-- Choose a fresh value with the conditional law given the observation `x`. -/
def post (x : B) : Law A :=
  if hx : 0 < density μ q x then
    { mass := fun a ↦ μ.mass a * (q a).mass x / density μ q x
      nonneg := fun a ↦ div_nonneg (mul_nonneg (μ.nonneg a) ((q a).nonneg x)) hx.le
      total := by
        rw [← Finset.sum_div]
        exact div_self hx.ne' }
  else μ

lemma post_mul (x : B) (a : A) :
    density μ q x * (post μ q x).mass a = μ.mass a * (q a).mass x := by
  by_cases h : 0 < density μ q x
  · simp [post, h, mul_div_cancel₀ _ h.ne']
  · have hz := le_antisymm (le_of_not_gt h) (density_nonneg μ q x)
    have h₁ : μ.mass a * (q a).mass x ≤ density μ q x :=
      single_le_sum (f := fun i ↦ μ.mass i * (q i).mass x)
        (fun i _ ↦ mul_nonneg (μ.nonneg i) ((q i).nonneg x)) (mem_univ _)
    rw [hz, zero_mul]
    exact le_antisymm (mul_nonneg (μ.nonneg _) (nonneg _ _)) (h₁.trans hz.le)

lemma resample (f : A → B → ℝ) :
    μ.E (fun a ↦ (q a).E (fun x ↦ (post μ q x).E fun b ↦ f b x)) =
      μ.E (fun a ↦ (q a).E (f a)) := by
  calc
    _ = ∑ x, density μ q x * (post μ q x).E (fun b ↦ f b x) := by
      simp only [density, E, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [sum_comm]
      simp only [mul_assoc]
      exact sum_congr rfl (fun _ _ ↦ sum_comm)
    _ = ∑ x, ∑ b, μ.mass b * (q b).mass x * f b x := by
      simp only [E, Finset.mul_sum, ← mul_assoc, post_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [E, Finset.mul_sum, mul_assoc]

lemma resample_const (f : A → ℝ) :
    μ.E (fun a ↦ (q a).E (fun x ↦ (post μ q x).E f)) = μ.E f := by
  simpa only [E_const] using resample μ q (fun a _ ↦ f a)

/-- The chance of a heavy posterior atom or a failed adjacency check is small
if the output distributions have small likelihood ratios relative to a single
reference distribution, except on a set of small prior mass. -/
lemma post_bound (ref : Law B) (ok : A → Prop) (rel : A → B → Prop)
    (M L h : ℝ) (hm : 0 ≤ M) (hl : 0 ≤ L) (hh : 0 < h)
    (hμ : ∀ a, μ.mass a ≤ M)
    (hq : ∀ a, ok a → ∀ x, (q a).mass x ≤ L * ref.mass x)
    (hr : ∀ a, ok a → ∀ x, 0 < (q a).mass x → rel a x) :
    μ.E (fun a ↦ (q a).E (fun x ↦ (post μ q x).P fun b ↦
      ¬ rel b x ∨ h < (post μ q x).mass b)) ≤
      μ.P (fun a ↦ ¬ok a) + M * L / h := by
  let f (a : A) (x : B) := ind (¬rel a x ∨ h < (post μ q x).mass a)
  rw [show μ.E (fun a ↦ (q a).E (fun x ↦ (post μ q x).P fun b ↦
      ¬rel b x ∨ h < (post μ q x).mass b)) = _ from resample μ q f]
  have h₁ (a : A) : μ.mass a * (q a).E (f a) ≤
      μ.mass a * ind (¬ok a) + M * L / h * ref.E (fun x ↦ (post μ q x).mass a) := by
    by_cases ha : ok a
    · simp only [ha, not_true_eq_false, ind_false, mul_zero, zero_add]
      unfold E
      rw [Finset.mul_sum, Finset.mul_sum]
      apply sum_le_sum
      intro x _
      rcases ((q a).nonneg x).eq_or_lt with hx | hx
      · rw [← hx, zero_mul, mul_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (nonneg _ _) (nonneg _ _))
      have he := hr a ha x hx
      by_cases hb : h < (post μ q x).mass a
      · have hu : μ.mass a * (q a).mass x ≤ M * (L * ref.mass x) :=
          mul_le_mul (hμ a) (hq a ha x) hx.le hm
        simp only [f, hb, or_true, ind_true, mul_one]
        calc
          _ ≤ M * (L * ref.mass x) := hu
          _ = M * L / h * (ref.mass x * h) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb.le (nonneg _ _))
            (by positivity)
      · simp only [f, hb, he, not_true_eq_false, or_self, ind_false, mul_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (nonneg _ _) (nonneg _ _))
    · rw [ind_of_true ha, mul_one]
      have h₂ : (q a).E (f a) ≤ 1 := E_bound fun _ ↦ ind_le_one _
      exact le_add_of_le_of_nonneg (mul_le_of_le_one_right (μ.nonneg _) h₂)
        (mul_nonneg (by positivity) (E_nonneg fun _ ↦ nonneg _ _))
  calc
    _ ≤ ∑ a, (μ.mass a * ind (¬ok a) + M * L / h * ref.E (fun x ↦ (post μ q x).mass a)) :=
      sum_le_sum fun a _ ↦ h₁ a
    _ = _ := by
      rw [sum_add_distrib, ← Finset.mul_sum,
        ← E_sum ref univ (fun a x ↦ (post μ q x).mass a)]
      simp only [total, mul_one, P, E]

end
end Erdos181.Law
