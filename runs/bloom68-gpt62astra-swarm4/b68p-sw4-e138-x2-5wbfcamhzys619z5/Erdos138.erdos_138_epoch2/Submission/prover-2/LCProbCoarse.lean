import FormalConjecturesUtil
import Submission.LCProbCore

/-! # A balanced table for a dictionary of injective words

For a fixed target bit and a uniform fair bit the multiplicative cost is
`(4/5)^3` on a match and `5/4` on a mismatch. Its mean is `881/1000`.
If at most a quarter of the slots match, the product cost is at least one.
-/

namespace LogCut

open Finset

private def balanceFactor (target actual : Bool) : ℚ :=
  if actual = target then (4/5)^3 else 5/4

private theorem balanceFactor_nonneg (c b : Bool) : 0 ≤ balanceFactor c b := by
  unfold balanceFactor; split <;> norm_num

private theorem balanceFactor_mean (c : Bool) :
    (1/2:ℚ) * balanceFactor c true + (1-1/2) * balanceFactor c false = 881/1000 := by
  cases c <;> norm_num [balanceFactor]

private theorem balance_of_cost_lt_one {L : ℕ} (v : Fin L → Bool) (c : Bool)
    (hc : (∏ j, balanceFactor c (v j)) < 1) :
    L ≤ 4 * (univ.filter (fun j => v j = c)).card := by
  let s := univ.filter (fun j => v j = c)
  let t := univ.filter (fun j => ¬v j = c)
  have hst : s.card + t.card = L := by
    simpa only [s,t,card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin L))) (fun j => v j = c))
  have heq : (∏ j, balanceFactor c (v j)) = ((4/5:ℚ)^3)^s.card * (5/4)^t.card := by
    simp only [balanceFactor, prod_ite, prod_const, s, t]
  by_contra hn
  change ¬ L ≤ 4 * s.card at hn
  have hnt : 3*s.card ≤ t.card := by omega
  apply hc.not_ge
  rw [heq]
  calc
    (1:ℚ) = ((4/5:ℚ)^3)^s.card * (5/4)^(3*s.card) := by
      rw [pow_mul, ← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hnt) (by positivity)

/-- A balanced coarse coloring, with the exact rational base of the cost estimate. -/
theorem exists_coarse_balance_sharp {L : ℕ} {α : Type*} [DecidableEq α]
    (F : Finset (Fin L → α)) (h : (F.card:ℚ) * 2 * (881/1000:ℚ)^L < 1) :
    ∃ f : α → Bool, ∀ w ∈ F, Function.Injective w → ∀ c : Bool,
      L ≤ 4 * (univ.filter (fun j => f (w j) = c)).card := by
  classical
  let J := F.filter Function.Injective
  let I := J ×ˢ (univ : Finset Bool)
  let K (i : (Fin L → α) × Bool) := univ.image i.1
  let g (i : (Fin L → α) × Bool) (_ : α) (c : Bool) := balanceFactor i.2 c
  have hK (i) (hi : i ∈ I) : (K i).card = L := by
    have hw : Function.Injective i.1 := (mem_filter.mp (mem_product.mp hi).1).2
    simp [K, card_image_of_injective _ hw]
  have hE : (∑ i ∈ I, ∏ a ∈ K i, ((1/2:ℚ)*g i a true + (1-1/2)*g i a false)) < 1 := by
    calc
      _ = ∑ _i ∈ I, (881/1000:ℚ)^L := by
        apply sum_congr rfl
        intro i hi
        simp only [g, balanceFactor_mean, prod_const, hK i hi]
      _ = (J.card:ℚ) * 2 * (881/1000:ℚ)^L := by simp [I]
      _ ≤ (F.card:ℚ) * 2 * (881/1000:ℚ)^L := by
        have hJF : J.card ≤ F.card := card_filter_le ..
        gcongr
      _ < 1 := h
  obtain ⟨f, hf⟩ := exists_bool_prod_lt_one I K g (p := 1/2)
    (by norm_num) (by norm_num) (fun i _ _ _ c => balanceFactor_nonneg i.2 c) hE
  refine ⟨f, fun w hw hinj c => balance_of_cost_lt_one (fun j => f (w j)) c ?_⟩
  have hi : (w,c) ∈ I := mem_product.mpr ⟨mem_filter.mpr ⟨hw,hinj⟩, mem_univ _⟩
  simpa only [K, g, prod_image hinj.injOn] using hf (w,c) hi

/-- In particular a dictionary of size `F.card` with `2 * F.card * .99^L < 1`
has one table for which both colors occupy at least a quarter of every injective word. -/
theorem exists_coarse_balance {L : ℕ} {α : Type*} [DecidableEq α]
    (F : Finset (Fin L → α)) (h : (F.card:ℚ) * 2 * (99/100:ℚ)^L < 1) :
    ∃ f : α → Bool, ∀ w ∈ F, Function.Injective w → ∀ c : Bool,
      L ≤ 4 * (univ.filter (fun j => f (w j) = c)).card := by
  apply exists_coarse_balance_sharp F
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (881/1000:ℚ) ≤ 99/100) L) (by positivity)) h

end LogCut
