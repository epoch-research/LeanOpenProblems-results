import Submission.Flow
import Submission.MarkExpand

/-! Recover the physical stripes from the integer graph test. -/
namespace E821.Band
open Finset Real
open scoped Classical ComplexConjugate BigOperators
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

lemma mask_off (s : b.Labels ι) (n : ℕ) (hs : Function.Injective s)
    (hd : ¬ b.prod univ s ∣ n) : b.mask s n = 0 := by
  rw [mask, if_neg]
  intro hit
  apply hd
  rw [← b.prod_active s hs, b.cardP_dvd]
  intro p hp
  rw [b.marks_mem, ← ZMod.natCast_eq_zero_iff]
  simpa only [Pi.natCast_apply] using hit p hp

private lemma stripe_at (l m B h D W : ℕ) (hDW : D ≤ W)
    (hD : ∀ (s : b.Labels ι) (T I : Finset ι) (w : ℕ),
      w ∈ b.shifts B I s → b.move h T I s w < D)
    (τ : ℝ) (F G : ℕ → ℂ) (t : ℕ) (ht : t ∈ dy W) :
    (∑ s : b.Labels ι, conj (b.row W τ F s t) *
      b.shop (b.arc l m B h (-τ)) D false (b.col (4*W) G) s t) =
      (W : ℂ) * b.stripe ι l m B h τ F G t := by
  simp only [stripe, shop, mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun z _ => ?_
  -- Pass the displacement sum through the two slot averages.
  simp only [entry, face, jump, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast,
    ← Nat.cast_add, arc, block, expect_mul, mul_expect, ← expect_sum_comm, sum_mul, mul_sum]
  refine expect_congr rfl fun T _ => expect_congr rfl fun U _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  by_cases hc : b.cool l (T ∪ I) s z ∧ b.same (T ∪ I) s z
  · simp only [if_pos hc, mul_sum, sum_mul, mul_ite, mul_zero, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun w hw => ?_
    -- Each smoothing variable contributes at its unique displacement.
    have hd := hD s T I w hw
    rw [sum_ite_eq, if_pos (mem_range.mpr hd)]
    set d := b.move h T I s w
    have htd : t+d ∈ Icc 1 (4*W) := by
      simp only [dy, mem_Ico, mem_Icc] at ht ⊢
      omega
    have hs := hc.1.1.1
    have hz := hc.1.2.1.1
    simp only [row, col, Int.toNat_natCast, ht, htd, valid, hs, hz, true_and, ink]
    by_cases hs' : b.prod univ s ∣ t
    · by_cases hz' : b.prod univ z ∣ t+d
      · rw [if_pos hs', if_pos hz', starRingEnd_self_apply, div_eq_mul_inv]
        ac_rfl
      · rw [b.mask_off z _ hz hz']
        simp
    · rw [b.mask_off s _ hs hs']
      simp
  · simp [hc]

/-- Only the natural positions in the dyadic row window contribute to the test. -/
theorem stripe_test (l m B h D W : ℕ) (hW : 1 ≤ W) (hDW : D ≤ W)
    (hD : ∀ (s : b.Labels ι) (T I : Finset ι) (w : ℕ),
      w ∈ b.shifts B I s → b.move h T I s w < D)
    (τ : ℝ) (F G : ℕ → ℂ) :
    b.test (ι := ι) (b.arc l m B h (-τ)) D (4*W) (b.row W τ F) (b.col (4*W) G) =
      (W : ℂ) * ∑ t ∈ dy W, b.stripe ι l m B h τ F G t := by
  rw [test, sum_comm, mul_sum]
  symm
  refine sum_of_injOn (fun t : ℕ => (t : ℤ)) Int.ofNat_injective.injOn ?_ ?_ ?_
  · intro t ht
    simp only [SetLike.mem_coe, dy, mem_Ico, mem_Icc] at ht ⊢
    omega
  · intro t _ hout
    have ht : t.toNat ∉ dy W := by
      intro h
      apply hout
      refine ⟨t.toNat, h, ?_⟩
      have : 1 ≤ t.toNat := hW.trans (mem_Ico.mp h).1
      exact Int.toNat_of_nonneg (by omega)
    simp [row, ht]
  · intro t ht
    exact (b.stripe_at l m B h D W hDW hD τ F G t ht).symm

end E821.Band
