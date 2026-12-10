import Submission.Interfaces
import Submission.TableLower
import Submission.TableUpper

/-! # Simultaneous finite table selection -/

namespace VDW

open Finset TableProof
open scoped BigOperators Classical

private lemma mean_sum_loss {Ω I : Type} [Fintype Ω] (s : Finset I) (P : I → Ω → Prop)
    {l : ℝ} (hl : ∀ i ∈ s, (𝔼 a, loss (P i a)) ≤ l) :
    (𝔼 a, ∑ i ∈ s, loss (P i a)) ≤ (s.card : ℝ) * l := calc
  _ = ∑ i ∈ s, 𝔼 a, loss (P i a) := expect_sum_comm univ s _
  _ ≤ ∑ _i ∈ s, l := sum_le_sum hl
  _ = _ := by simp

/-- If the sum of the failure probabilities is less than one, some assignment passes all tests. -/
private lemma simultaneous {Ω I J : Type} [Fintype Ω] [Nonempty Ω] (s : Finset I) (t : Finset J)
    (P : I → Ω → Prop) (Q : J → Ω → Prop) {l h : ℝ}
    (hl : ∀ i ∈ s, (𝔼 a, loss (P i a)) ≤ l) (hh : ∀ j ∈ t, (𝔼 a, loss (Q j a)) ≤ h)
    (hb : (s.card : ℝ) * l + (t.card : ℝ) * h < 1) :
    ∃ a, (∀ i ∈ s, P i a) ∧ (∀ j ∈ t, Q j a) := by
  let f (a : Ω) := ∑ i ∈ s, loss (P i a)
  let g (a : Ω) := ∑ j ∈ t, loss (Q j a)
  have hmean : (𝔼 a, (f a + g a)) < 1 := by
    rw [expect_add_distrib]
    exact (add_le_add (mean_sum_loss s P hl) (mean_sum_loss t Q hh)).trans_lt hb
  obtain ⟨a, -, ha⟩ := exists_lt_of_expect_lt univ_nonempty hmean
  have hf : 0 ≤ f a := sum_nonneg fun i _ ↦ loss_nonneg (P i a)
  have hg : 0 ≤ g a := sum_nonneg fun j _ ↦ loss_nonneg (Q j a)
  refine ⟨a, ?_, ?_⟩
  · intro i hi
    apply (loss_lt_one_iff _).mp
    have h₁ : loss (P i a) ≤ f a := single_le_sum (fun i _ ↦ loss_nonneg (P i a)) hi
    linarith
  · intro j hj
    apply (loss_lt_one_iff _).mp
    have h₁ : loss (Q j a) ≤ g a := single_le_sum (fun j _ ↦ loss_nonneg (Q j a)) hj
    linarith

/-- A uniform `Fin p`-valued assignment passes all lower and upper row tests with
positive probability under `ProbSmall`. Use its zero entries as the true table bits. -/
theorem table_choice : TableGoal := by
  intro k mass u p budget nlo nhi hu hp hprob α _ lo hi off hlo hhi hwlo hwhi
  let _ : NeZero p := ⟨by omega⟩
  let bit (a : α → Fin p) (x : α) := flip (a x)
  let lows := lo ×ˢ (univ : Finset Bool)
  let P (v : (α → ℕ) × Bool) (a : α → Fin p) :=
    total v.1 ≤ 4 * p * hits v.1 (fun x ↦ Bool.xor (off x) (bit a x)) v.2
  let Q (w : α → ℕ) (a : α → Fin p) := hits w (bit a) true ≤ budget
  let l := Real.exp (-(mass : ℝ) / (4 * p * u))
  let h := (2 : ℝ)^k * Real.exp (-(budget : ℝ) * Real.log p / 2)
  have el : ∀ v ∈ lows, (𝔼 a, loss (P v a)) ≤ l := by
    intro v hv
    have hrow := hwlo v.1 (mem_product.mp hv).1
    exact lower_loss hp hu v.1 hrow.1 hrow.2 off v.2
  have eh : ∀ w ∈ hi, (𝔼 a, loss (Q w a)) ≤ h := by
    intro w hw
    exact upper_loss hp budget w (hwhi w hw).1 (hwhi w hw).2
  have hb : (lows.card : ℝ) * l + (hi.card : ℝ) * h < 1 := calc
    _ = 2 * (lo.card : ℝ) * l + (hi.card : ℝ) * h := by
      simp only [lows, card_product, card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ ≤ 2 * (nlo : ℝ) * l + (nhi : ℝ) * h := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hlo)
          (by norm_num)) (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) (by dsimp [h]; positivity))
    _ < 1 := by simpa [ProbSmall, l, h, mul_assoc] using hprob
  obtain ⟨a, hla, hha⟩ := simultaneous lows hi P Q el eh hb
  exact ⟨bit a, fun w hw c ↦ hla (w, c) (mem_product.mpr ⟨hw, mem_univ c⟩), hha⟩

end VDW
