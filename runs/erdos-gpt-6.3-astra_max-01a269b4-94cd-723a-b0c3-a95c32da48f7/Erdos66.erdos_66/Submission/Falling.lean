import Submission.MomentBase

/-! Falling factorial moments from bounds on one-point extensions. -/
namespace Erdos66
open Finset
noncomputable section

variable {X Ω : Type}

open scoped Classical in
/-- Successful `j`-sets are exactly the `j`-subsets of the successful points. -/
private lemma falling_choose (s : Finset X) (P : X → Prop) (j : ℕ) :
    (∑ T ∈ s.powersetCard j, if ∀ x ∈ T, P x then (1 : ℝ) else 0) =
      ((s.filter P).card.choose j : ℝ) := by
  have h : (s.powersetCard j).filter (fun T ↦ ∀ x ∈ T, P x) =
      (s.filter P).powersetCard j := by
    ext T
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hT, hj⟩, hP⟩
      exact ⟨fun x hx ↦ mem_filter.mpr ⟨hT hx, hP x hx⟩, hj⟩
    · rintro ⟨hT, hj⟩
      exact ⟨⟨hT.trans (filter_subset _ _), hj⟩, fun x hx ↦ (mem_filter.mp (hT hx)).2⟩
  rw [sum_boole, h, card_powersetCard]

open scoped Classical in
/-- Each successful `j`-set has exactly `n - j` successful extensions, with `n` the
number of successful points. -/
private lemma falling_extensions (s : Finset X) (P : X → Prop) (j : ℕ) :
    (∑ T ∈ s.powersetCard j, ∑ x ∈ s \ T, if (∀ y ∈ T, P y) ∧ P x then (1 : ℝ) else 0) =
      (↑((s.filter P).card - j) : ℝ) * ((s.filter P).card.choose j : ℝ) := by
  rw [← falling_choose, mul_sum]
  refine sum_congr rfl fun T hT ↦ ?_
  obtain ⟨hTs, hj⟩ := mem_powersetCard.mp hT
  by_cases h : ∀ y ∈ T, P y
  · have hsub : T ⊆ s.filter P := fun y hy ↦ mem_filter.mpr ⟨hTs hy, h y hy⟩
    have hf : (s \ T).filter P = s.filter P \ T := by
      ext x
      simp only [mem_filter, mem_sdiff]
      tauto
    simp only [and_iff_right h, if_pos h, mul_one, sum_boole, hf, card_sdiff_of_subset hsub, hj]
  · simp [h]

variable {μ : Law Ω} {s : Finset X} {E : X → Ω → Prop} {t : ℕ} {A : ℝ}

open scoped Classical in
/-- Multiplying the extension count by `j!` orders the first `j` points. -/
private lemma falling_step (hs : StepBound μ s E t A) {j : ℕ} (hj : j < t) :
    μ.avg (fun ω ↦ ((s.filter fun x ↦ E x ω).card.descFactorial (j+1) : ℝ)) ≤
      A * μ.avg (fun ω ↦ ((s.filter fun x ↦ E x ω).card.descFactorial j : ℝ)) := by
  simp_rw [Nat.descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_comm j.factorial, ← Nat.mul_assoc, Nat.cast_mul, ← falling_extensions, ← falling_choose]
  rw [μ.avg_mul, μ.avg_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have havg (P : Ω → Prop) [DecidablePred P] :
      μ.avg (fun ω ↦ if P ω then 1 else 0) = μ.prob P := by
    refine congrArg μ.avg (funext fun ω ↦ ?_)
    split_ifs <;> rfl
  simp only [Law.avg_sum, mul_sum, havg]
  refine sum_le_sum fun T hT ↦ ?_
  obtain ⟨hTs, hcard⟩ := mem_powersetCard.mp hT
  exact hs T hTs (hcard.trans_lt hj)

open scoped Classical in
private lemma falling_moment (hA : 0 ≤ A) (hs : StepBound μ s E t A) (j : ℕ) (hj : j ≤ t) :
    μ.avg (fun ω ↦ ((s.filter fun x ↦ E x ω).card.descFactorial j : ℝ)) ≤ A^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']
    exact (falling_step hs hj).trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) hA)

private lemma falling_lower {H : ℝ} {n : ℕ} (hH : 0 < H) (ht : 2*t ≤ H) (hn : H ≤ n) :
    (H/2)^t ≤ (n.descFactorial t : ℝ) := by
  have htn : t ≤ n + 1 := by
    exact_mod_cast (show (t : ℝ) ≤ (n : ℝ) + 1 by linarith)
  calc
    _ ≤ (↑(n + 1 - t) : ℝ)^t := by
      refine pow_le_pow_left₀ (by positivity) ?_ t
      rw [Nat.cast_sub htn, Nat.cast_add, Nat.cast_one]
      linarith
    _ ≤ _ := by exact_mod_cast Nat.pow_sub_le_descFactorial n t

theorem falling : Falling := by
  intro X Ω μ s E t A H hA hH ht hs
  rw [mul_comm 2 A, ← div_div_eq_mul_div, div_pow, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (falling_moment hA hs t le_rfl)
  rw [Law.prob, ← μ.avg_mul]
  refine μ.avg_mono fun ω ↦ ?_
  split
  · rename_i hω
    rw [one_mul]
    exact falling_lower hH ht hω
  · rw [zero_mul]
    exact Nat.cast_nonneg _

end
end Erdos66
