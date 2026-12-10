import Submission.GlobalPotential184

/-! Uniform numerical thresholds for the integral scales. The low-degree
count in a patch of order `N` is at most `3 * (t^999)^(1 + 1/10000)`;
this is eventually at most `t^1000 / 12`. -/
namespace EG184.Global
open Filter Topology

private noncomputable abbrev exponent : ℝ := 1 + 1 / 10000
private noncomputable abbrev den (t : ℕ) : ℝ := ((t : ℝ) ^ (999 : ℕ)) ^ exponent

private theorem estimates : ∃ a : ℕ, ∀ t ≥ a, 0 < t ∧ (t+1)^1000 ≤ 2*t^1000 ∧
    36 * den t ≤ (t : ℝ) ^ (1000 : ℕ) := by
  have hratio : Tendsto (fun t : ℕ => ((t : ℝ) + 1) / t) atTop (𝓝 1) := by
    simpa [add_comm] using tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) 0 1 one_ne_zero
  have hpow : Tendsto (fun t : ℕ => (((t : ℝ) + 1) / t) ^ (1000 : ℕ)) atTop (𝓝 1) := by
    simpa using hratio.pow 1000
  let r : ℝ := 1000 - 999 * exponent
  have hr : 0 < r := by norm_num [r, exponent]
  have htend : Tendsto (fun t : ℕ => (t : ℝ) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1, hpow.eventually_le_const (show (1 : ℝ) < 2 by norm_num),
    tendsto_atTop.mp htend 36] with t ht h₁ h₂
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  refine ⟨ht, ?_, ?_⟩
  · rw [div_pow, div_le_iff₀ (pow_pos ht' _)] at h₁
    exact_mod_cast h₁
  · have hd : den t = (t : ℝ) ^ (999 * exponent) :=
      (Real.rpow_natCast_mul ht'.le 999 exponent).symm
    calc
      _ ≤ (t : ℝ) ^ r * den t := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = _ := by
        rw [hd, ← Real.rpow_add ht', show r + 999*exponent = 1000 by dsimp [r]; ring]
        exact Real.rpow_natCast _ 1000

private theorem high_count {V : Type*} (S : Finset V) (d : V → ℕ) {t N : ℕ}
    (htpos : 0 < t) (hden : 36 * den t ≤ (t : ℝ) ^ (1000 : ℕ)) (ht : t^1000 ≤ N)
    (hS : N ≤ 3*S.card) (hw : (∑ x ∈ S, weight (d x)) ≤ 3) :
    N ≤ 4 * (S.filter (fun x => t^999 ≤ d x)).card := by
  classical
  let H := S.filter fun x => t^999 ≤ d x
  let B := S \ H
  have hB : B ⊆ S := Finset.sdiff_subset
  have hH : H ⊆ S := Finset.filter_subset ..
  have hlow {x} (hx : x ∈ B) : d x < t^999 := by
    rcases Finset.mem_sdiff.mp hx with ⟨hx, h⟩
    exact lt_of_not_ge (fun hd => h (Finset.mem_filter.mpr ⟨hx, hd⟩))
  have hdenpos : 0 < den t := Real.rpow_pos_of_pos (pow_pos (Nat.cast_pos.mpr htpos) _) _
  have hwlow {x} (hx : x ∈ B) : 1 / den t ≤ weight (d x) := by
    unfold weight den
    apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num [exponent])
    exact_mod_cast (show d x + 1 ≤ t^999 from hlow hx)
  have hsum : (B.card : ℝ) / den t ≤ 3 := calc
    _ = ∑ _x ∈ B, 1 / den t := by simp [div_eq_mul_inv]
    _ ≤ ∑ x ∈ B, weight (d x) := Finset.sum_le_sum fun _ hx => hwlow hx
    _ ≤ ∑ x ∈ S, weight (d x) := Finset.sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => weight_nonneg _
    _ ≤ _ := hw
  have hbound : 12 * B.card ≤ t^1000 := by
    have h := (div_le_iff₀ hdenpos).mp hsum
    exact_mod_cast (show 12 * (B.card : ℝ) ≤ (t : ℝ)^(1000 : ℕ) by linarith)
  have hcard : B.card + H.card = S.card := Finset.card_sdiff_add_card_eq_card hH
  change N ≤ 4 * H.card
  omega

set_option exponentiation.threshold 1000 in
/-- The constant `L` is chosen before the vertex type, the patch, and its degree function. -/
theorem patch_scale (t₀ : ℕ) : ∃ L : ℕ, ∀ {V : Type*} (S : Finset V) (N : ℕ) (d : V → ℕ),
    L ≤ N → N ≤ 3 * S.card → (∑ x ∈ S, weight (d x)) ≤ 3 →
    ∃ t ≥ t₀, t^1000 ≤ N ∧ N ≤ 2*t^1000 ∧ N ≤ 4 * (S.filter (fun x => t^999 ≤ d x)).card := by
  classical
  obtain ⟨a, ha⟩ := estimates
  let m := max a t₀
  refine ⟨m^1000, fun {V} S N d hN hS hw => ?_⟩
  let t := Nat.findGreatest (fun i => i^1000 ≤ N) N
  have hmN : m ≤ N := le_trans (b := m^1000) (Nat.le_pow (by decide)) hN
  have hm : m ≤ t := Nat.le_findGreatest (P := fun i => i^1000 ≤ N) hmN hN
  have ht : t^1000 ≤ N := Nat.findGreatest_spec (m := m) (P := fun i => i^1000 ≤ N) hmN hN
  have hnext : N < (t+1)^1000 := by
    by_contra! h
    have htN : t + 1 ≤ N := le_trans (b := (t+1)^1000) (Nat.le_pow (by decide)) h
    have : t + 1 ≤ t := Nat.le_findGreatest (P := fun i => i^1000 ≤ N) htN h
    omega
  obtain ⟨htpos, hgap, hden⟩ := ha t ((le_max_left ..).trans hm)
  refine ⟨t, (le_max_right ..).trans hm, ht, hnext.le.trans hgap, ?_⟩
  exact high_count S d htpos hden ht hS hw

end EG184.Global
