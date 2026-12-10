import Submission.Core

/-! The summable degree charges for the global reduction. -/

noncomputable section
open scoped Classical
open Filter

namespace EG.Global

abbrev alpha : ℝ := 99999 / 100000
abbrev p : ℝ := 1000001 / 1000000

def weight (j : ℕ) : ℝ := 1 / (j : ℝ) ^ p

lemma weight_nonneg (j : ℕ) : 0 ≤ weight j := by unfold weight; positivity

lemma weight_summable : Summable weight :=
  Real.summable_one_div_nat_rpow.mpr (by norm_num [p])

/-- The last summand at degree `d` is `weight d`, so even the loss of just
one neighbor releases that much. -/
def partialWeight (d : ℕ) : ℝ := ∑ j ∈ Finset.range (d+1), weight j

lemma partialWeight_mono : Monotone partialWeight := fun _ _ h ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    (fun j _ _ ↦ weight_nonneg j)

lemma partialWeight_le (d : ℕ) : partialWeight d ≤ ∑' j, weight j :=
  weight_summable.sum_le_tsum _ (fun j _ ↦ weight_nonneg j)

/-- A vertex has a fixed retirement credit in addition to its degree charges,
but only while it has an incident edge. -/
def mass (D d : ℕ) : ℝ := (if d = 0 then 0 else (D : ℝ)) + partialWeight d

lemma mass_nonneg (D d : ℕ) : 0 ≤ mass D d := by
  apply add_nonneg _ (Finset.sum_nonneg (fun j _ ↦ weight_nonneg j))
  split <;> positivity

lemma mass_le (D d : ℕ) : mass D d ≤ D + ∑' j, weight j := by
  apply add_le_add _ (partialWeight_le d)
  split <;> simp

private lemma credit_mono (D : ℕ) : Monotone (fun d : ℕ ↦ if d = 0 then 0 else (D : ℝ)) := by
  intro a b hab
  dsimp only
  split_ifs <;> first | positivity | rfl | omega

lemma mass_mono (D : ℕ) : Monotone (mass D) :=
  fun _ _ h ↦ add_le_add (credit_mono D h) (partialWeight_mono h)

lemma mass_add_weight_le {d' d : ℕ} (D : ℕ) (h : d' < d) :
    mass D d' + weight d ≤ mass D d := by
  cases d with
  | zero => omega
  | succ n =>
    have he : partialWeight (n+1) = partialWeight n + weight (n+1) := Finset.sum_range_succ ..
    unfold mass
    rw [he, add_assoc]
    exact add_le_add (credit_mono D h.le) (add_le_add (partialWeight_mono (show d' ≤ n by omega)) le_rfl)

lemma mass_retire {d : ℕ} (D : ℕ) (hd : 0 < d) : mass D 0 + D ≤ mass D d := by
  simp [mass, hd.ne']
  linarith [partialWeight_mono (Nat.zero_le d)]

/-- Since `alpha*p < 1`, beyond a fixed cutoff even half of `t` vertices
below the local high-degree threshold would have total weight at least one. -/
def LargeEnough (t : ℕ) : Prop := 2 * ((3 * (t : ℝ)) ^ alpha) ^ p ≤ t

lemma exists_cutoff : ∃ T : ℕ, ∀ t ≥ T, LargeEnough t := by
  have he : 0 < 1 - alpha*p := by norm_num [alpha,p]
  have htend : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (1-alpha*p)) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp htend 6
  refine ⟨T+1, fun t ht ↦ ?_⟩
  have hpos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have h3 : (0 : ℝ) < 3*t := by positivity
  have hlarge : (6 : ℝ) ≤ (3*(t : ℝ))^(1-alpha*p) := (hT t (by omega)).trans
    (Real.rpow_le_rpow hpos.le (by linarith) he.le)
  have h := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg h3.le (alpha*p))
  rw [← Real.rpow_add h3, sub_add_cancel, Real.rpow_one] at h
  unfold LargeEnough
  rw [← Real.rpow_mul h3.le]
  linarith

lemma many_high {V : Type*} (B : Finset V) (d : V → ℕ) (hB : B.Nonempty)
    (hpos : ∀ v ∈ B, 0 < d v) (hlarge : LargeEnough B.card)
    (hlight : ∑ v ∈ B, weight (d v) < 1) :
    B.card ≤ 2 * (B.filter fun v ↦ (3 * (B.card : ℝ)) ^ alpha ≤ d v).card := by
  classical
  let A := B.filter fun v ↦ (3 * (B.card : ℝ)) ^ alpha ≤ d v
  have hsub : A ⊆ B := Finset.filter_subset ..
  by_contra! h
  change 2 * A.card < B.card at h
  have hcount : B.card ≤ 2 * (B \ A).card := by rw [Finset.card_sdiff_of_subset hsub]; omega
  have ht : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hterm (v) (hv : v ∈ B \ A) : 2 / (B.card : ℝ) ≤ weight (d v) := by
    obtain ⟨hvB, hvA⟩ := Finset.mem_sdiff.mp hv
    have hlow : (d v : ℝ) ≤ (3*(B.card : ℝ))^alpha := le_of_not_ge fun hh ↦
      hvA (Finset.mem_filter.mpr ⟨hvB, hh⟩)
    have hd : (0 : ℝ) < d v := Nat.cast_pos.mpr (hpos v hvB)
    apply (div_le_div_iff₀ ht (Real.rpow_pos_of_pos hd p)).mpr
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hlow (by norm_num [p]))
      (by norm_num : (0 : ℝ) ≤ 2)).trans hlarge
  have hone : 1 ≤ ∑ v ∈ B \ A, (2 / (B.card : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ ht, one_mul, mul_comm]
    exact_mod_cast hcount
  exact hlight.not_ge (hone.trans ((Finset.sum_le_sum hterm).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun v _ _ ↦ weight_nonneg (d v)))))

end EG.Global
