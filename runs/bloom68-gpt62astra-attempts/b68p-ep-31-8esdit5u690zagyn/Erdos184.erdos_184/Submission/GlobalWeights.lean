import Submission.Defs

/-!
# The degree credits for the weighted Pósa argument

The credit at degree `d` includes the current weight: lowering `d` strictly
releases at least that weight. All credits are bounded by the same shifted
p-series, independently of the order of the graph.
-/

open SimpleGraph Finset

namespace EG184.Global

noncomputable section

/-- Weight charged for visiting a vertex of current degree `d`. -/
def weight (ε : ℝ) (d : ℕ) : ℝ := (((d : ℝ) + 1) ^ (1 + ε))⁻¹

lemma weight_nonneg (ε : ℝ) (d : ℕ) : 0 ≤ weight ε d := by
  unfold weight
  positivity

/-- Inclusive prefix of the sequence of degree weights. -/
def credit (ε : ℝ) (d : ℕ) : ℝ := ∑ i ∈ range (d + 1), weight ε i

lemma credit_nonneg (ε : ℝ) (d : ℕ) : 0 ≤ credit ε d :=
  sum_nonneg fun i _ => weight_nonneg ε i

lemma credit_mono (ε : ℝ) : Monotone (credit ε) := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) (fun i _ _ => weight_nonneg ε i)

lemma credit_step (ε : ℝ) {k d : ℕ} (h : k < d) : credit ε k + weight ε d ≤ credit ε d := by
  unfold credit
  rw [sum_range_succ _ d]
  exact add_le_add_left (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => weight_nonneg ε i)) _

lemma weight_summable {ε : ℝ} (hε : 0 < ε) : Summable (weight ε) := by
  have h := (Real.summable_nat_rpow_inv (p := 1 + ε)).mpr (by linarith)
  change Summable (fun n : ℕ => (((n : ℝ) + 1) ^ (1 + ε))⁻¹)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

lemma credit_bound {ε : ℝ} (hε : 0 < ε) (d : ℕ) : credit ε d ≤ ∑' i, weight ε i :=
  (weight_summable hε).sum_le_tsum _ (fun i _ => weight_nonneg ε i)

open Classical in
/-- The part of the inductive budget used to pay for cycles. -/
def potential {V : Type*} [Fintype V] (ε : ℝ) (G : SimpleGraph V) : ℝ :=
  ∑ v, credit ε (G.degree v)

lemma potential_bound {V : Type*} [Fintype V] {ε : ℝ} (hε : 0 < ε) (G : SimpleGraph V) :
    potential ε G ≤ (∑' i, weight ε i) * Fintype.card V := by
  calc
    potential ε G ≤ ∑ _v : V, ∑' i, weight ε i := sum_le_sum fun _ _ => credit_bound hε _
    _ = _ := by simp [mul_comm]

/-- With total weight below one, at least half the vertices have weight at
most `2 / R.card`. We record this after clearing the positive denominator. -/
lemma light_half {V : Type*} (R : Finset V) (d : V → ℕ) (ε : ℝ)
    (hR : R.Nonempty) (hw : ∑ v ∈ R, weight ε (d v) < 1) :
    ∃ S ⊆ R, R.card ≤ 2 * S.card ∧
      ∀ v ∈ S, (R.card : ℝ) ≤ 2 * (((d v : ℝ) + 1) ^ (1 + ε)) := by
  classical
  let S := R.filter fun v => (R.card : ℝ) * weight ε (d v) ≤ 2
  have hSR : S ⊆ R := filter_subset _ _
  have hpos : 0 < (R.card : ℝ) := by exact_mod_cast hR.card_pos
  have hsmall : ((R \ S).card : ℝ) * 2 < R.card := calc
    ((R \ S).card : ℝ) * 2 = ∑ _v ∈ R \ S, (2 : ℝ) := by simp
    _ ≤ ∑ v ∈ R \ S, (R.card : ℝ) * weight ε (d v) := by
      refine sum_le_sum fun v hv => ?_
      have ⟨hr, hs⟩ := mem_sdiff.mp hv
      exact le_of_not_ge fun h => hs (mem_filter.mpr ⟨hr, h⟩)
    _ ≤ ∑ v ∈ R, (R.card : ℝ) * weight ε (d v) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun v _ _ => mul_nonneg hpos.le (weight_nonneg ε _))
    _ = (R.card : ℝ) * ∑ v ∈ R, weight ε (d v) := (mul_sum ..).symm
    _ < R.card := by simpa using mul_lt_mul_of_pos_left hw hpos
  refine ⟨S, hSR, ?_, ?_⟩
  · have h : (R \ S).card * 2 < R.card := by exact_mod_cast hsmall
    have := card_sdiff_add_card_eq_card hSR
    omega
  · intro v hv
    have h := (mem_filter.mp hv).2
    change (R.card : ℝ) * (((d v : ℝ) + 1) ^ (1 + ε))⁻¹ ≤ 2 at h
    rw [← div_eq_mul_inv] at h
    exact (div_le_iff₀ (by positivity)).mp h

/-- For a sufficiently large neighborhood of order `n`, the degree bound
from `light_half` beats `n ^ (1 - a)`. The exponent gap is positive even
after raising to `1 + a/2`. -/
lemma exists_cutoff {a : ℝ} (ha : 0 < a) (ha' : a < 1/2) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, (n : ℝ) ≤ 6 * (((d : ℝ) + 1) ^ (1 + a/2)) →
      (n : ℝ) ^ (1 - a) ≤ d := by
  let p := 1 + a / 2
  let q := (1 - a) * p
  have hp : 0 < p := by dsimp [p]; linarith
  have hgap : 0 < 1 - q := by dsimp [q, p]; nlinarith [sq_nonneg a]
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - q)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp ht (6 * (2 : ℝ) ^ p)
  refine ⟨max N 1, fun n hn d hd => ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right N 1) hn)
  have hn0 := zero_lt_one.trans_le hn'
  have hpow := Real.one_le_rpow hn' (show 0 ≤ 1 - a by linarith)
  by_contra! hlow
  have hbase : (d : ℝ) + 1 < 2 * (n : ℝ) ^ (1 - a) := by linarith
  have himpossible : (n : ℝ) < n := calc
    (n : ℝ) ≤ 6 * (((d : ℝ) + 1) ^ p) := hd
    _ < 6 * ((2 * (n : ℝ) ^ (1 - a)) ^ p) := by
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) hbase hp) (by norm_num)
    _ = (6 * (2 : ℝ) ^ p) * (n : ℝ) ^ q := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le, mul_assoc]
    _ ≤ (n : ℝ) ^ (1 - q) * (n : ℝ) ^ q := by
      exact mul_le_mul_of_nonneg_right (hN n ((le_max_left ..).trans hn)) (Real.rpow_nonneg hn0.le _)
    _ = n := by rw [← Real.rpow_add hn0, sub_add_cancel, Real.rpow_one]
  exact lt_irrefl _ himpossible

end

end EG184.Global
