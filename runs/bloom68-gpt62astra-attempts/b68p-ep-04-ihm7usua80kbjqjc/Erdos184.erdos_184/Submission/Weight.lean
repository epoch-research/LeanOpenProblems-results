import Submission.Interface
import Submission.WeightPotential

/-! Extract a scale with many high-degree vertices from a large set of total weight below one. -/

namespace EG
open SimpleGraph Finset

set_option exponentiation.threshold 2000

/-- At and above this size the integer scale is at least `2^2000`. -/
def cutoff : ℕ := (2^2000)^1000

private theorem exists_scale_of_cutoff {s : ℕ} (hs : cutoff ≤ s) : ∃ k, Scale k s := by
  unfold cutoff at hs
  let P := fun n : ℕ => n^1000 ≤ s
  let k := Nat.findGreatest P s
  have hb : 2^2000 ≤ s := calc
    2^2000 ≤ (2^2000)^1000 := Nat.le_pow (by decide)
    _ ≤ s := hs
  have hbase : 2^2000 ≤ k := Nat.le_findGreatest (P := P) hb hs
  have hpow : k^1000 ≤ s := Nat.findGreatest_spec (P := P) hb hs
  have hnext : s < (k + 1)^1000 := by
    apply lt_of_not_ge
    intro h
    exact Nat.not_succ_le_self k (Nat.le_findGreatest (P := P)
      ((Nat.le_pow (by decide : 0 < 1000)).trans h) h)
  have hk : 0 < k := (pow_pos (by decide : 0 < (2 : ℕ)) 2000).trans_le hbase
  have htwo : 2^1000 ≤ k :=
    (Nat.pow_le_pow_right (by decide) (by decide : 1000 ≤ 2000)).trans hbase
  refine ⟨k, hbase, hpow, hnext.le.trans ?_⟩
  calc
    (k + 1)^1000 ≤ (2*k)^1000 := Nat.pow_le_pow_left (by
      simpa only [two_mul] using Nat.add_le_add_left hk k) _
    _ = 2^1000 * k^1000 := mul_pow ..
    _ ≤ k * k^1000 := Nat.mul_le_mul_right _ htwo
    _ = k^1001 := (pow_succ' k 1000).symm

/-- At a low vertex, `(d+1)^(1001/1000)` is at most `k^992`. -/
private theorem low_weight_bound {d k : ℕ} (hk : 1 ≤ k) (hd : d < k^990) :
    1 ≤ ((d + 1 : ℕ) : ℝ) ^ (-(1001 / 1000 : ℝ)) * (k : ℝ)^992 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
  rw [Real.rpow_neg hd'.le, one_le_inv_mul₀ (Real.rpow_pos_of_pos hd' _)]
  calc
    _ ≤ ((k : ℝ)^990) ^ (1001 / 1000 : ℝ) :=
      Real.rpow_le_rpow hd'.le (by exact_mod_cast Nat.succ_le_of_lt hd) (by norm_num)
    _ = (k : ℝ) ^ ((990 : ℝ) * (1001 / 1000)) := by
      rw [← Real.rpow_natCast (k : ℝ) 990, ← Real.rpow_mul (Nat.cast_nonneg k), Nat.cast_ofNat]
    _ ≤ (k : ℝ) ^ (992 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk' (by norm_num)
    _ = _ := Real.rpow_natCast _ 992

variable {V : Type*} [Fintype V]

/-- At a single admissible scale `k`, at least half of `S` have at least `k^990` neighbors in `W`. -/
theorem largeScale (G : SimpleGraph V) (S W : Finset V)
    (hN : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ W) (hs : cutoff ≤ S.card)
    (hw : (∑ v ∈ S, wt G v) < 1) :
    ∃ k : ℕ, Scale k S.card ∧ S.card ≤ 2 * (S.filter fun v => k^990 ≤ degIn G W v).card := by
  classical
  obtain ⟨k, hk⟩ := exists_scale_of_cutoff hs
  refine ⟨k, hk, ?_⟩
  have hk2 : 2 ≤ k := calc
    2 ≤ 2^2000 := Nat.le_pow (by decide)
    _ ≤ k := hk.1
  have hkpos : 0 < k := (by decide : 0 < 2).trans_le hk2
  have hdeg (v : V) (hv : v ∈ S) : G.degree v = degIn G W v := by
    apply congrArg Finset.card
    ext b
    simp only [mem_neighborFinset, mem_filter]
    exact ⟨fun hab => ⟨hN v hv b hab, hab⟩, And.right⟩
  let high := S.filter fun v => k^990 ≤ degIn G W v
  let low := S.filter fun v => ¬ k^990 ≤ degIn G W v
  have hpart : high.card + low.card = S.card := card_filter_add_card_filter_not _
  have hlow (v : V) (hv : v ∈ low) : 1 ≤ wt G v * (k : ℝ)^992 := by
    obtain ⟨hvS, hvd⟩ := mem_filter.1 hv
    apply low_weight_bound hkpos
    rw [hdeg v hvS]
    exact lt_of_not_ge hvd
  have hcount : (low.card : ℝ) < (k : ℝ)^992 := calc
    (low.card : ℝ) = ∑ _v ∈ low, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ low, wt G v * (k : ℝ)^992 := sum_le_sum hlow
    _ = (∑ v ∈ low, wt G v) * (k : ℝ)^992 := (sum_mul ..).symm
    _ ≤ (∑ v ∈ S, wt G v) * (k : ℝ)^992 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => (wt_pos G v).le)
    _ < (k : ℝ)^992 := by
      have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
      simpa only [one_mul] using mul_lt_mul_of_pos_right hw (pow_pos hkR 992)
  have hcountNat : low.card < k^992 := by exact_mod_cast hcount
  have hbudget : 2 * k^992 ≤ S.card := calc
    _ ≤ k * k^992 := Nat.mul_le_mul_right _ hk2
    _ = k^993 := (pow_succ' k 992).symm
    _ ≤ k^1000 := Nat.pow_le_pow_right hkpos (by decide)
    _ ≤ S.card := hk.2.1
  change S.card ≤ 2 * high.card
  omega

end EG
