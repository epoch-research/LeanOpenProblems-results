import Submission.Interfaces

/-! Summable degree weights. The budget at a vertex of degree `d` includes
all the weights up to `d`, so losing a neighbor releases at least `term d`. -/
namespace EG184.Weight
open Finset

noncomputable def exponent : ℝ := 1 + 1/80

noncomputable def term (d : ℕ) : ℝ := 6 / (d : ℝ) ^ exponent

lemma term_nonneg (d : ℕ) : 0 ≤ term d := by unfold term; positivity

lemma term_summable : Summable term := by
  have hs := Real.summable_one_div_nat_rpow.mpr (by norm_num [exponent] : 1 < exponent)
  change Summable (fun d : ℕ => 6 / (d : ℝ) ^ exponent)
  simpa [term,div_eq_mul_inv] using hs.mul_left (6 : ℝ)

/-- The zero-indexed term is zero; the sum thus runs effectively from 1 to `d`. -/
noncomputable def accumulated (d : ℕ) : ℝ := ∑ j ∈ range (d+1), term j

lemma accumulated_nonneg (d : ℕ) : 0 ≤ accumulated d := sum_nonneg fun j _ => term_nonneg j

lemma accumulated_mono : Monotone accumulated := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hab))
    (fun i _ _ => term_nonneg i)

lemma accumulated_drop {a d : ℕ} (h : a < d) : accumulated a + term d ≤ accumulated d := by
  cases d with
  | zero => omega
  | succ d =>
    have ht : accumulated (d+1) = accumulated d + term (d+1) := sum_range_succ _ _
    rw [ht]
    exact add_le_add_left (accumulated_mono (Nat.le_of_lt_succ h)) _

lemma accumulated_le (d : ℕ) : accumulated d ≤ ∑' n, term n :=
  term_summable.sum_le_tsum _ (fun n _ => term_nonneg n)

noncomputable def potential (E : Edges) (V : Finset ℕ) : ℝ := ∑ v ∈ V, accumulated (deg E v)

noncomputable def charge (E : Edges) (S : Finset ℕ) : ℝ := ∑ v ∈ S, term (deg E v)

lemma charge_mono (E : Edges) {S T : Finset ℕ} (h : S ⊆ T) : charge E S ≤ charge E T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => term_nonneg _)

lemma potential_mono {E F : Edges} {V W : Finset ℕ} (hd : ∀ v, deg F v ≤ deg E v)
    (hs : W ⊆ V) : potential F W ≤ potential E V :=
  (sum_le_sum (s := W) (fun v _ => accumulated_mono (hd v))).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => accumulated_nonneg _))

lemma potential_le (E : Edges) (V : Finset ℕ) {B : ℕ} (hb : (∑' n, term n) ≤ B) :
    potential E V ≤ (B : ℝ) * V.card := by
  calc
    _ ≤ ∑ _v ∈ V, (B : ℝ) := sum_le_sum fun v _ => (accumulated_le (deg E v)).trans hb
    _ = _ := by simp [mul_comm]

/-- Strict degree loss everywhere on `S` pays its entire charge, all at once. -/
lemma potential_drop {E F : Edges} {S V : Finset ℕ} (hS : S ⊆ V)
    (hd : ∀ v, deg F v ≤ deg E v) (hlt : ∀ v ∈ S, deg F v < deg E v) :
    potential F V + charge E S ≤ potential E V := by
  have h : charge E S ≤ ∑ v ∈ V, (accumulated (deg E v) - accumulated (deg F v)) := calc
    _ ≤ ∑ v ∈ S, (accumulated (deg E v) - accumulated (deg F v)) :=
      sum_le_sum fun v hv => by linarith [accumulated_drop (hlt v hv)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun v _ _ => sub_nonneg.mpr (accumulated_mono (hd v)))
  rw [sum_sub_distrib] at h
  unfold potential
  linarith

end EG184.Weight
