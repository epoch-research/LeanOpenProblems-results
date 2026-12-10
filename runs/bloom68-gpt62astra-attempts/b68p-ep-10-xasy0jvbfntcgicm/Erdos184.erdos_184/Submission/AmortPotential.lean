import Submission.Core

/-! # The bounded degree potential

The increment at degree `d` is exactly `weight d`. A reciprocal-logarithm
bound telescopes, so all the increments for a single vertex cost at most 4.
-/

open Finset SimpleGraph
open scoped Classical

namespace EGSolve

lemma weight_nonneg (d : ℕ) : 0 ≤ weight d := by
  unfold weight
  positivity

lemma weight_antitone : Antitone weight := by
  intro a b hab
  have ha : 0 < Real.log ((a : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) a])
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hlog := Real.log_le_log (by positivity : 0 < (a : ℝ) + 2) (add_le_add_left hab' 2)
  unfold weight
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

namespace Amort

/-- Finite version of the summable weight bound, via `log t ≤ t - 1`. -/
private lemma reciprocal_log_step {x : ℝ} (hx : 1 < x) :
    1 / (x * Real.log (x + 1) ^ 2) ≤ 2 / Real.log x - 2 / Real.log (x + 1) := by
  have hx₀ : 0 < x := by linarith
  have hy₀ : 0 < x + 1 := by positivity
  have ha := Real.log_pos hx
  have hb := Real.log_pos (show 1 < x + 1 by linarith)
  have hab := Real.log_le_log hx₀ (show x ≤ x + 1 by linarith)
  have h := Real.log_le_sub_one_of_pos (div_pos hx₀ hy₀)
  rw [Real.log_div hx₀.ne' hy₀.ne'] at h
  have h₁ : 1 ≤ (x + 1) * (Real.log (x + 1) - Real.log x) := by
    have := (le_div_iff₀ hy₀).mp (show Real.log x - Real.log (x + 1) + 1 ≤ x / (x + 1) by linarith)
    nlinarith only [this]
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (show x + 1 ≤ 2*x by linarith) (sub_nonneg.mpr hab))
  have h₃ := hab.trans (le_mul_of_one_le_left hb.le h₂)
  rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h₃ hb.le]

private lemma weight_step (d : ℕ) : weight (d+1) ≤
    2 / Real.log ((d : ℝ) + 2) - 2 / Real.log (((d+1 : ℕ) : ℝ) + 2) := by
  convert! reciprocal_log_step (x := (d : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) d]) using 1 <;>
    simp only [weight, Nat.cast_add_one] <;> ring_nf

/-- Credit for one vertex: sum over the positive degrees up to and including `d`. -/
noncomputable def credit (d : ℕ) : ℝ := ∑ k ∈ range d, weight (k+1)

lemma credit_nonneg (d : ℕ) : 0 ≤ credit d := sum_nonneg fun _ _ => weight_nonneg _

lemma credit_succ (d : ℕ) : credit (d+1) = credit d + weight (d+1) := sum_range_succ ..

lemma credit_mono : Monotone credit := monotone_nat_of_le_succ fun d => by
  rw [credit_succ]; linarith [weight_nonneg (d+1)]

lemma credit_jump {a b : ℕ} (hab : a < b) : credit a + weight b ≤ credit b := by
  cases b with
  | zero => omega
  | succ b => exact (add_le_add_left (credit_mono (Nat.le_of_lt_succ hab)) _).trans_eq (credit_succ b).symm

private lemma credit_telescope (d : ℕ) : credit d + 2 / Real.log ((d : ℝ) + 2) ≤ 2 / Real.log 2 := by
  induction d with
  | zero => simp [credit]
  | succ d ih => rw [credit_succ]; linarith [weight_step d]

lemma credit_le_four (d : ℕ) : credit d ≤ 4 := by
  have hlog : 1/2 ≤ Real.log 2 := calc
    1/2 = 1 - (2 : ℝ)⁻¹ := by norm_num
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have h : 2 / Real.log 2 ≤ 4 := (div_le_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)
  have hd : 0 < Real.log ((d : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) d])
  linarith [credit_telescope d, show 0 ≤ 2 / Real.log ((d : ℝ) + 2) by positivity]

end Amort

lemma weight_summable : Summable weight :=
  (summable_nat_add_iff 1).mp (summable_of_sum_range_le (fun n => weight_nonneg (n+1)) Amort.credit_le_four)

namespace Amort

variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

noncomputable def potential (G : SimpleGraph V) : ℝ := ∑ v, credit (G.degree v)

lemma potential_nonneg (G : SimpleGraph V) : 0 ≤ potential G := sum_nonneg fun _ _ => credit_nonneg _

lemma potential_le_four (G : SimpleGraph V) : potential G ≤ 4 * (Fintype.card V : ℝ) := by
  calc potential G ≤ ∑ _v : V, (4 : ℝ) := sum_le_sum fun _ _ => credit_le_four _
       _ = _ := by simp [mul_comm]

/-- Restricting the unpaid graph cannot increase its potential, even with
arbitrary vertices thrown away. -/
lemma potential_induce_le (hle : H ≤ G) (R : Finset V) :
    potential (V := ↥R) (H.induce (R : Set V)) ≤ potential G := by
  let F : (H.induce (R : Set V)).Copy G := ⟨⟨Subtype.val, fun h => hle h⟩, Subtype.val_injective⟩
  calc _ ≤ ∑ v : R, credit (G.degree (v : V)) := sum_le_sum fun v _ => credit_mono (F.degree_le v)
       _ = ∑ v ∈ R, credit (G.degree v) := sum_coe_sort R (fun v => credit (G.degree v))
       _ ≤ _ := sum_le_univ_sum_of_nonneg fun v => credit_nonneg _

/-- Dropping at least one neighbor at every marked vertex frees its last increment. -/
lemma potential_saving (hle : H ≤ G) (S : Finset V)
    (hdrop : ∀ x ∈ S, H.degree x < G.degree x) :
    potential H + ∑ x ∈ S, weight (G.degree x) ≤ potential G := by
  let diff := fun x => credit (G.degree x) - credit (H.degree x)
  have h₁ : ∑ x ∈ S, weight (G.degree x) ≤ ∑ x ∈ S, diff x := by
    apply sum_le_sum
    intro x hx
    dsimp [diff]; linarith [credit_jump (hdrop x hx)]
  have h₂ : ∑ x ∈ S, diff x ≤ ∑ x, diff x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => sub_nonneg.mpr (credit_mono (degree_le_of_le hle)))
  calc _ ≤ potential H + ∑ x, diff x := by linarith
       _ = _ := by simp [potential, diff, sum_sub_distrib]

omit [Fintype V] in
private lemma degree_ncard (Q : SimpleGraph V) (x : V) [Fintype (Q.neighborSet x)] :
    Q.degree x = (Q.neighborSet x).ncard := by
  rw [Set.ncard_eq_toFinset_card']; rfl

/-- The cycle has two neighbors at every support vertex. Removing it therefore
frees at least the entire weight in the definition of `Heavy`. -/
lemma cycle_saving {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    (hweight : 1 ≤ ∑ x ∈ p.support.toFinset, weight (G.degree x)) :
    potential (G \ p.toSubgraph.spanningCoe) + 1 ≤ potential G := by
  let C := p.toSubgraph.spanningCoe
  refine (add_le_add_right hweight _).trans (potential_saving (H := G \ C) sdiff_le _ ?_)
  intro x hx
  have htwo : (C.neighborSet x).ncard = 2 := hp.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hx)
  have hsum := Set.ncard_sdiff_add_ncard_of_subset
    (show C.neighborSet x ⊆ G.neighborSet x from fun _ h => p.toSubgraph.spanningCoe_le h)
  rw [degree_ncard, degree_ncard, neighborSet_sdiff]
  omega

end Amort
end EGSolve
