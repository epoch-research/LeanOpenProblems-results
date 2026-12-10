import Submission.EG.SpacingGrid

/-! # Discarding slot collisions by a finite averaging argument -/
namespace EG184.Spacing
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {K : ℕ}

def collisions (x : V → Slot K) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else flag (x i = x j)
lemma collisions_nn (x : V → Slot K) : 0 ≤ collisions x := by
  apply sum_nonneg; intro i _; apply sum_nonneg; intro j _; split <;> first | rfl | exact flag_nn _
lemma one_le_collisions {x : V → Slot K} (h : ¬ Function.Injective x) : 1 ≤ collisions x := by
  obtain ⟨i,j,hx,hij⟩ := Function.not_injective_iff.mp h
  let f (a b : V) : ℝ := if a = b then 0 else flag (x a = x b)
  have hf a b : 0 ≤ f a b := by dsimp [f]; split <;> first | rfl | exact flag_nn _
  have hh := (single_le_sum (s := univ) (f := f i) (fun a _ => hf i a) (mem_univ j)).trans
    (single_le_sum (s := univ) (f := fun a => ∑ b, f a b) (fun a _ => sum_nonneg fun b _ => hf a b) (mem_univ i))
  simpa only [f,hij,if_false,flag,hx,if_true,collisions] using hh

private lemma avg_same {i j : V} (h : i ≠ j) :
    avg (fun x : V → Slot K => flag (x i = x j)) = 1/(2:ℝ)^K := by
  have ha (a : Slot K) : avg (fun z : Slot K => flag (z = a)) = 1/(2:ℝ)^K := by
    rw [avg, Fintype.expect_eq_sum_div_card, sum_flag]
    have h : (univ.filter fun z : Slot K => z = a) = {a} := by ext; simp
    simp [h,Slot]
  rw [avg_update i]; simp only [Function.update_self, Function.update_of_ne h.symm]
  rw [avg_comm]; simp only [ha,avg_const]

lemma avg_collisions : avg (@collisions V _ K) ≤ (Fintype.card V : ℝ)^2 / (2:ℝ)^K := by
  unfold collisions; rw [avg_sum]; simp_rw [avg_sum]
  calc
    _ ≤ ∑ _ : V, ∑ _ : V, 1/(2:ℝ)^K := by
      apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
      by_cases h : i = j
      · simp only [if_pos h, avg_const]; positivity
      · simp only [if_neg h, avg_same h, le_refl]
    _ = _ := by simp; ring

/-- Add a penalty of four times the target mean for each collision. Some sample
is below twice the target mean, and hence is collision free. -/
lemma select_injective (hK : 4*(Fintype.card V)^2 ≤ 2^K)
    (F : (V → Slot K) → ℝ) (hf : ∀ x, 0 ≤ F x) {B : ℝ} (hB : 0 < B)
    (hmean : avg F ≤ B) : ∃ x, Function.Injective x ∧ F x ≤ 2*B := by
  have hcol : avg (@collisions V _ K) ≤ 1/4 := by
    apply avg_collisions.trans; apply (div_le_iff₀ (by positivity)).mpr
    have : 4*(Fintype.card V : ℝ)^2 ≤ (2:ℝ)^K := by exact_mod_cast hK
    linarith
  have hh : avg (fun x => F x + (4*B)*collisions x) ≤ 2*B := by
    rw [avg_add,avg_scale]; nlinarith [mul_le_mul_of_nonneg_left hcol (by positivity : 0 ≤ 4*B)]
  obtain ⟨x,_,hx⟩ := exists_le_of_expect_le univ_nonempty hh
  refine ⟨x, ?_, ?_⟩
  · by_contra h; have := one_le_collisions h
    nlinarith [hf x, mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4*B)]
  · linarith [mul_nonneg (by positivity : 0 ≤ 4*B) (collisions_nn x)]

end
end EG184.Spacing
