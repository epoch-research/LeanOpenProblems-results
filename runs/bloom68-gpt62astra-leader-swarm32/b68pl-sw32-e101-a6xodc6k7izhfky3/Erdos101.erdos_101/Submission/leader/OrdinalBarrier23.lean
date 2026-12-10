import Submission.OrdinalCore23
import Submission.Barrier21

/-! Inward incidence-density barriers for a planar ordinal web. -/
namespace Erdos101.Seed.Ordinal.Web

open Filter Erdos101.FrequencyPrime23 Erdos101.PositiveRank

variable {L E H : Type*} (W : Web L E) (P : W.Params)

/-- Normalize incidences by the area scale of the *same* disk. Uniform sparsity
of mixed nodes is needed only along the geometric sequence, with no assumptions
on the cardinality of the family of masks. For the f334 heavy-family `Stable`
predicate the witness is `fun _ ht => (W.incidence_barrier P T hp M hmix).stable ht`. -/
theorem incidence_barrier (T : W.Tails P.ε)
    (hp : PairLinear (fun l e => l ∈ W.rows e)) (M : H → Set L)
    (hmix : ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ h,
      ((mixed W.rows (W.inside ((1 + P.η)^n)) (M h)).card : ℝ) ≤ δ * ((1 + P.η)^n)^2) :
    Barrier (fun h (n : ℕ) =>
      (incs W.rows (W.inside ((1 + P.η)^n)) (M h) : ℝ) / ((1 + P.η)^n)^2) (P.σ^2/2048) := by
  classical
  let r (n : ℕ) := (1 + P.η)^n
  let Q (n : ℕ) := W.inside (r n)
  let t (n : ℕ) := (P.σ / 2) * r n
  let loss (h : H) (n : ℕ) := (W.bad P (r n)).card + (mixed W.rows (Q (n+1)) (M h)).card
  let many (h : H) (n : ℕ) := ((nearby W.rows (Q n) (t n)).filter (· ∈ M h)).card
  have hq : 1 < 1 + P.η := lt_add_of_pos_right _ P.ηpos
  have hq₀ := zero_lt_one.trans hq
  have hm : Monotone r := pow_right_mono₀ hq.le
  have htop : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  have hnext (n : ℕ) : r (n+1) = (1 + P.η) * r n := pow_succ' _ _
  have hq₂ : (1 + P.η)^2 ≤ 2 := calc
    _ ≤ (5/4 : ℝ)^2 := pow_le_pow_left₀ hq₀.le (by linarith [P.ηle]) 2
    _ ≤ 2 := by norm_num
  have harea (n : ℕ) : r (n+1)^2 ≤ 2 * r n^2 := by
    rw [hnext, mul_pow]
    exact mul_le_mul_of_nonneg_right hq₂ (sq_nonneg _)
  refine stable_counts P.σ P.σpos r (fun n => pow_pos hq₀ n) hm harea
    (fun h n => incs W.rows (Q n) (M h)) loss many ?_ ?_ ?_ ?_
  · intro h n
    exact Finset.sum_le_sum_of_subset_of_nonneg (W.inside_mono (hm n.le_succ))
      (fun _ _ _ => Nat.zero_le _)
  · filter_upwards [htop.eventually (W.inward_frequent P)] with n hin h
    apply count_outer W.rows (Q n) (Q (n+1)) (W.bad P (r n)) (M h) (t n)
    · exact fun e _ => (W.card_rows e).le
    · exact fun _ _ => W.freq_pairs hp
    · simpa only [Q, t, hnext] using hin
  · refine Eventually.of_forall (fun n h => ?_)
    rw [show P.σ * r n / 2 = t n by dsimp [t]; ring]
    exact near_weight W.rows (Q n) (M h) (t n)
  · intro δ hδ
    change ∀ θ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ h,
      ((mixed W.rows (Q n) (M h)).card : ℝ) ≤ θ * r n^2 at hmix
    -- The mixed count needed for step n is in disk n+1, but the bad count
    -- and total loss budget are in units of the area at n.
    filter_upwards [htop.eventually (W.global_bad P T (δ := δ/2) (half_pos hδ)),
      (tendsto_add_atTop_nat 1).eventually (hmix (δ/4) (by positivity))] with n hb hx h
    dsimp only [loss]
    rw [Nat.cast_add]
    linarith only [hb, hx h, mul_le_mul_of_nonneg_left (harea n) (by positivity : 0 ≤ δ/4)]

end Erdos101.Seed.Ordinal.Web
