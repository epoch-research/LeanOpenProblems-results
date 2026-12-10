import Submission.Proof.Grid15Micro
import Submission.Proof.Grid20
import Submission.Proof.Work7.Recall
import Submission.Proof.Work10.GridGeometry

/-! # Uniform dictionary of correlated quotient-row words

For each fixed exponent `k`, take the macroscopic scale exponent `B` large
enough to have `120k+4` grid axes. When the true extended Rosser remainder
has size `M/log²M` in a row of length `M` in the scale window, the dictionary
at `L,B,k` contains a word with raw harmonic agreement at least `L^(-3k)`
on the common prime interval. All three numerical estimates are unconditional.
-/

namespace Actual15
open Finset Filter Real Grid15 Grid15.Box Box8 Pass31

lemma onset_le_values {k : ℕ} (hk : 0 < k) {B : ℝ} (hB : boxOnset k ≤ B) : (k:ℝ)+1 ≤ B := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp := pow_pos (by norm_num : (0:ℝ) < 2) (needArity k)
  change (1.1*(2:ℝ)^(needArity k)+1)*(100*(k:ℝ)) ≤ B at hB
  nlinarith only [hB, hk', mul_nonneg (show 0 ≤ 1.1*(2:ℝ)^(needArity k) by positivity) (Nat.cast_nonneg (α:=ℝ) k)]

/-- The catalogue is quantified strictly BEFORE all micro rows, origins, and
selection masks. The latter are numeric functions of the encoded integer fields. -/
theorem eventually_catalogAt (k : ℕ) (hk : 0 < k) (B : ℝ) (hB : boxOnset k ≤ B) :
    ∀ᶠ L : ℝ in atTop, CatalogAt L B k := by
  have hB' := onset_le_values hk hB
  have hB0 : 0 ≤ B := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  let H := capArity B k
  apply catalogAt_of_bounds hk hB0 hB
  · filter_upwards [Grid20.eventually_catalog B H] with L h
    obtain ⟨cat,hc,htag⟩ := h (fun M w => packNames (names M w k L (microT k)))
      (fun _ _ => atTuple muLength)
    refine ⟨cat,hc,?_⟩
    intro M w _ hM hw g hr j hj hjs b rank hRank G hc hU x hp
    exact htag M w j rank g b G x hM hw hj hjs hRank hr hc (fun i p hi => ⟨hp i p hi, hU i p hi⟩)
  · filter_upwards [GridGeometry10.eventually_decoderGeometry k hk B hB'] with L h
    intro M hlo hhi g j hshape hj
    have hg := h (show 120*k+4 ≤ needArity k by rfl) hlo hhi hshape hj
    exact ⟨hg.cofactor_le,hg.sample_pos,hg.axis_size,hg.target_le,hg.height_le⟩
  · filter_upwards [Recall7.eventually_raw k H hk (GridGeometry10.logCost B H),
      eventually_ge_atTop (1:ℝ)] with L h hL M hM hhi g hshape x W _J hscore
    have hlo' : 0.40*microT k = 40*(k:ℝ) := by unfold microT; ring
    have hhi' : 0.60*microT k = 60*(k:ℝ) := by unfold microT; ring
    let J : ℝ := Nat.log 2 (2*M^(H+2))
    have hJ := GridGeometry10.log_full_height (H := H) hL hB0 (zero_lt_two.trans_le hM) hhi
    apply h g.last g.n J (hits g.target W x) (Nat.le_of_succ_le hshape.arity_hi)
      (hlo' ▸ hshape.last_lo) (hhi' ▸ hshape.last_hi) (Nat.cast_nonneg _) hJ (filter_subset ..)
    simpa only [alphabet, Nat.cast_pow, Nat.cast_ofNat, show g.target = Box8.primeDyad g.last from rfl, _J, J, H] using hscore

end Actual15
