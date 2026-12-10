import Submission.Core

/-!
A sum over two opposite residue classes is bounded by the self-collision sum.
Truncating the prime-power levels gives a convenient bound on the cost of
omitting the diagonal.
-/
namespace Erdos126

open Finset
open scoped BigOperators

section
variable {ι L : Type*} [DecidableEq L]

private theorem collision_sum (B : Finset ι) (R : Finset L) (f g : ι → L)
    (hf : ∀ a ∈ B, f a ∈ R) :
    (∑ a ∈ B, ∑ b ∈ B, if f a = g b then (1 : ℝ) else 0) =
      ∑ z ∈ R, (∑ a ∈ B, if f a = z then (1 : ℝ) else 0) *
        (∑ b ∈ B, if g b = z then (1 : ℝ) else 0) := by
  classical
  symm
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, hf a ha, if_true]
  by_cases h : f a = g b <;> simp_all [eq_comm]

private theorem collision_le (B : Finset ι) (f g : ι → L)
    (hfg : ∀ a b, g a = g b ↔ f a = f b) :
    (∑ a ∈ B, ∑ b ∈ B, if f a = g b then (1 : ℝ) else 0) ≤
      ∑ a ∈ B, ∑ b ∈ B, if f a = f b then (1 : ℝ) else 0 := by
  classical
  let R := B.image f ∪ B.image g
  have hf : ∀ a ∈ B, f a ∈ R := fun a ha => mem_union_left _ (mem_image_of_mem f ha)
  have hg : ∀ a ∈ B, g a ∈ R := fun a ha => mem_union_right _ (mem_image_of_mem g ha)
  have hgg := collision_sum B R g g hg
  simp_rw [hfg] at hgg
  have hle : 2 * (∑ z ∈ R, (∑ a ∈ B, if f a = z then (1 : ℝ) else 0) *
        (∑ b ∈ B, if g b = z then (1 : ℝ) else 0)) ≤
      (∑ z ∈ R, (∑ a ∈ B, if f a = z then (1 : ℝ) else 0) *
        (∑ b ∈ B, if f b = z then (1 : ℝ) else 0)) +
      (∑ z ∈ R, (∑ a ∈ B, if g a = z then (1 : ℝ) else 0) *
        (∑ b ∈ B, if g b = z then (1 : ℝ) else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z hz => ?_
    nlinarith [sq_nonneg ((∑ a ∈ B, if f a = z then (1 : ℝ) else 0) -
      (∑ a ∈ B, if g a = z then (1 : ℝ) else 0))]
  rw [← collision_sum B R f g hf, ← collision_sum B R f f hf, ← hgg] at hle
  linarith

end

open Classical in
private theorem level_le (p j : ℕ) (B : Finset ℕ) :
    (∑ a ∈ B, ∑ b ∈ B, if hitPlus p j a b then (1 : ℝ) else 0) ≤
      ∑ a ∈ B, ∑ b ∈ B, if hitMinus p j a b then (1 : ℝ) else 0 := by
  classical
  let f (a : ℕ) := (a.factorization p, unitRes p j a)
  let g (a : ℕ) := (a.factorization p, -unitRes p j a)
  have hfg (a b : ℕ) : g a = g b ↔ f a = f b := by simp [f, g]
  convert collision_le B f g hfg using 1 <;>
    apply Finset.sum_congr rfl <;> intro a ha <;>
    apply Finset.sum_congr rfl <;> intro b hb <;>
    simp [f, g, hitPlus, hitMinus] <;> split_ifs with h <;> simp [h]

private theorem total_le (p T : ℕ) (B : Finset ℕ) (hp : p.Prime) :
    (∑ a ∈ B, ∑ b ∈ B, wPlus p T a b) ≤
      ∑ a ∈ B, ∑ b ∈ B, wMinus p T a b := by
  classical
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  simp only [wPlus, wMinus, ← Finset.sum_boole, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hlog
  calc
    (∑ a ∈ B, ∑ b ∈ B, ∑ j ∈ levels p T, if hitPlus p j a b then (1 : ℝ) else 0) =
      ∑ j ∈ levels p T, ∑ a ∈ B, ∑ b ∈ B, if hitPlus p j a b then (1 : ℝ) else 0 := by
        simp_rw [Finset.sum_comm (s := B) (t := levels p T)]
    _ ≤ ∑ j ∈ levels p T, ∑ a ∈ B, ∑ b ∈ B, if hitMinus p j a b then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun j _ => level_le p j B
    _ = _ := by simp_rw [Finset.sum_comm (s := levels p T) (t := B)]

/-- Each truncated collision weight is at most the log of the truncation height. -/
theorem wMinus_le_log {p T : ℕ} (a b : ℕ) (hp : p.Prime) (hT : 0 < T) :
    wMinus p T a b ≤ Real.log (T : ℝ) := by
  classical
  have hlevels : (levels p T).card ≤ Nat.log p T := by
    simp only [levels, Nat.card_Icc, startLvl]; split <;> omega
  have hlog := Nat.pow_log_le_self p hT.ne'
  have hlog' : ((p : ℝ) ^ Nat.log p T) ≤ (T : ℝ) := by exact_mod_cast hlog
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hL : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  calc
    wMinus p T a b ≤ ((Nat.log p T : ℕ) : ℝ) * Real.log p := by
      unfold wMinus
      have h : ((levels p T).filter (fun j => hitMinus p j a b)).card ≤ Nat.log p T :=
        (Finset.card_filter_le _ _).trans hlevels
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hL
    _ = Real.log ((p : ℝ) ^ Nat.log p T) := (Real.log_pow _ _).symm
    _ ≤ Real.log (T : ℝ) := Real.log_le_log (pow_pos hp' _) hlog'

/-- The two prefix masses on opposite sides have cross product no larger than
  the mean of their squares. The diagonal deleted in the off-diagonal sum
  costs at most one copy of `log T` per element. -/
theorem psd_bound (p T : ℕ) (B : Finset ℕ) (hp : p.Prime) (hT : 0<T) :
    (∑ z ∈ B.offDiag, (wPlus p T z.1 z.2 - wMinus p T z.1 z.2)) ≤
      (B.card : ℝ) * Real.log (T : ℝ) := by
  classical
  let F (z : ℕ × ℕ) : ℝ := wPlus p T z.1 z.2 - wMinus p T z.1 z.2
  have htotal : (∑ z ∈ B ×ˢ B, F z) ≤ 0 := by
    rw [Finset.sum_product]
    simpa only [F, Finset.sum_sub_distrib, sub_nonpos] using total_le p T B hp
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag B),
    Finset.sum_diag] at htotal
  have hdiag : ∑ a ∈ B, -Real.log (T:ℝ) ≤ ∑ a ∈ B, F (a,a) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hwn := wMinus_le_log a a hp hT
    have hwp : 0 ≤ wPlus p T a a := by
      unfold wPlus
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_le))
    dsimp [F]; linarith
  simp only [Finset.sum_const, nsmul_eq_mul, mul_neg] at hdiag
  change ∑ z ∈ B.offDiag, F z ≤ _
  linarith

end Erdos126
