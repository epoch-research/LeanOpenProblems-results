import Submission.Preliminaries
import Submission.RegularGrowthAnalysis
import Submission.RegularGrowthCounting

/-!
# A regular-growth special case of Erdős 41

For a full B3 set of natural numbers, if the positive-prefix count divided by
`N^(1/3)` converges to a real number `c`, then `c = 0`.

This is a weaker infrastructure theorem, **not** the full liminf theorem.
The proof counts signed triples from arbitrarily many disjoint geometric
shells.  Convergence, unlike a positive liminf alone, supplies uniform upper
and lower estimates on all the short windows needed by the argument.
-/

open Filter Set
open scoped BigOperators

namespace Erdos41Tools
namespace RegularGrowth

/-- Consecutive shells with perfect-cube endpoints. -/
noncomputable def shell (A : Set ℕ) (N k : ℕ) : Finset ℕ :=
  points A ((2 ^ k * N) ^ 3) ((2 * 2 ^ k * N) ^ 3)

lemma shell_separated {k l N : ℕ} (hkl : k < l) :
    (2 * 2 ^ k * N) ^ 3 ≤ (2 ^ l * N) ^ 3 := by
  have hpow : 2 * 2 ^ k ≤ 2 ^ l := by
    calc
      2 * 2 ^ k = 2 ^ (k + 1) := by simp [pow_succ, Nat.mul_comm]
      _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hkl
  exact pow_le_pow_left₀ (Nat.zero_le _) (Nat.mul_le_mul_right N hpow) 3

lemma shell_index_unique (A : Set ℕ) {N k l a : ℕ}
    (hk : a ∈ shell A N k) (hl : a ∈ shell A N l) : k = l := by
  have hk' := (mem_points A _ _ a).1 hk
  have hl' := (mem_points A _ _ a).1 hl
  rcases lt_trichotomy k l with h | h | h
  · have hs := shell_separated (N := N) h
    omega
  · exact h
  · have hs := shell_separated (N := N) h
    omega

lemma scale_cube_lower {j N : ℕ} (hj : 1 ≤ j) : N ^ 3 ≤ (j * N) ^ 3 := by
  calc
    N ^ 3 = (1 * N) ^ 3 := by simp
    _ ≤ (j * N) ^ 3 := by gcongr

/-- Every window associated with a shell pair is high enough for the
uniform estimates, and every negative summand in it exceeds both positives. -/
lemma window_geometry {j N a b : ℕ} (hj : 1 ≤ j) (hN : 1 ≤ N)
    (ha : (j * N) ^ 3 < a ∧ a ≤ (2 * j * N) ^ 3)
    (hb : (j * N) ^ 3 < b ∧ b ≤ (2 * j * N) ^ 3) :
    N ≤ a + b - N ^ 3 ∧ N ^ 3 ≤ a + b ∧ a + b ≤ (3 * j * N) ^ 3 ∧
      ∀ d, a + b - N ^ 3 < d → a < d ∧ b < d := by
  have hscale := scale_cube_lower (N := N) hj
  have hNcube : N ≤ N ^ 3 := le_self_pow₀ hN (by decide)
  have hupper : 2 * (2 * j * N) ^ 3 ≤ (3 * j * N) ^ 3 := by
    nlinarith [Nat.zero_le (j ^ 3 * N ^ 3)]
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro d hd
  omega

/-- A positive limiting coefficient would satisfy a bound independent of
how many geometric shells are counted. -/
lemma many_shells_bound (A : Set ℕ) (hA : NtupleCondition A 3) {c : ℝ}
    (hc : 0 < c) (hlim : Tendsto (ratio A) atTop (nhds c)) (K : ℕ) :
    (K : ℝ) * c ^ 3 ≤ 432 := by
  classical
  let J : ℕ := 2 ^ K
  have hJpos : 0 < J := by dsimp [J]; positivity
  have hJposR : (0 : ℝ) < J := by exact_mod_cast hJpos
  have hJone : (1 : ℝ) ≤ J := by exact_mod_cast hJpos
  let ε : ℝ := c / (324 * (J : ℝ) ^ 3)
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  have hεJ : 324 * ε * (J : ℝ) ^ 3 = c := by
    calc
      324 * ε * (J : ℝ) ^ 3 = ε * (324 * (J : ℝ) ^ 3) := by ring
      _ = c := div_mul_cancel₀ _ (by positivity)
  have hJcube : (1 : ℝ) ≤ (J : ℝ) ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hJone 3
  have hεsmall : 6 * ε ≤ c := by
    have h := mul_le_mul_of_nonneg_left hJcube (show 0 ≤ 324 * ε by positivity)
    nlinarith only [h, hεJ, hεpos]
  have hεscale : ∀ j : ℕ, j ≤ J → 324 * ε * (j : ℝ) ^ 3 ≤ c := by
    intro j hj
    have hpow : (j : ℝ) ^ 3 ≤ (J : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hj) 3
    calc
      324 * ε * (j : ℝ) ^ 3 ≤ 324 * ε * (J : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = c := hεJ
  obtain ⟨N, hN, hest⟩ := uniform_count_estimates A hlim hεpos
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
  let S : Fin K → Finset ℕ := fun i => shell A N i.val
  let W : ℕ → ℕ → Finset ℕ := fun a b => points A (a + b - N ^ 3) (a + b)
  have hscale : ∀ i : Fin K, 1 ≤ 2 ^ i.val := by
    intro i
    have : 0 < (2 : ℕ) ^ i.val := by positivity
    omega
  have hS : ∀ i a, a ∈ S i → a ∈ A := by
    intro i a ha
    exact ((mem_points A _ _ a).1 ha).1
  have hdisj : ∀ i k a, a ∈ S i → a ∈ S k → i = k := by
    intro i k a hi hk
    exact Fin.ext (shell_index_unique A hi hk)
  have hW : ∀ i a, a ∈ S i → ∀ b, b ∈ S i → ∀ d, d ∈ W a b →
      d ∈ A ∧ a < d ∧ b < d ∧ d ≤ a + b ∧ a + b - N ^ 3 < d := by
    intro i a ha b hb d hd
    have ha' := (mem_points A _ _ a).1 ha
    have hb' := (mem_points A _ _ b).1 hb
    have hd' := (mem_points A _ _ d).1 hd
    have hg := window_geometry (hscale i) hN ha'.2 hb'.2
    have hbig := hg.2.2.2 d hd'.2.1
    exact ⟨hd'.1, hbig.1, hbig.2, hd'.2.2, hd'.2.1⟩
  have htotal := signed_triple_count_bound_real A hA (N ^ 3) S W hS hdisj hW
  have hmass : ∀ i : Fin K,
      c ^ 3 * (N : ℝ) ^ 3 ≤
        216 * (∑ a : S i, ∑ b : S i, ((W a.val b.val).card : ℝ)) := by
    intro i
    let j : ℕ := 2 ^ i.val
    have hj : 1 ≤ j := hscale i
    have hjposR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hjJ : j ≤ J := pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt i.isLt)
    have hthreshold : N ≤ (j * N) ^ 3 :=
      (le_self_pow₀ hN (by decide : (3 : ℕ) ≠ 0)).trans (scale_cube_lower hj)
    have hShell : c * (j : ℝ) * N ≤ 2 * ((S i).card : ℝ) := by
      change c * (j : ℝ) * N ≤
        2 * ((points A ((j * N) ^ 3) ((2 * j * N) ^ 3)).card : ℝ)
      rw [points_card]
      exact shell_count_lower A hest hthreshold hεsmall
    have hWindow : ∀ a ∈ S i, ∀ b ∈ S i,
        c * N ≤ 54 * (j : ℝ) ^ 2 * ((W a b).card : ℝ) := by
      intro a ha b hb
      have ha' := (mem_points A _ _ a).1 ha
      have hb' := (mem_points A _ _ b).1 hb
      have hg := window_geometry hj hN ha'.2 hb'.2
      change c * N ≤
        54 * (j : ℝ) ^ 2 * ((points A (a + b - N ^ 3) (a + b)).card : ℝ)
      rw [points_card]
      exact window_count_lower A hc.le hεpos.le hNpos hest
        hg.1 hg.2.1 hg.2.2.1 (hεscale j hjJ)
    exact shell_mass_lower hc.le hjposR hNposR.le hShell
      (sum_window_lower (S i) W hWindow)
  have hlower : (K : ℝ) * (c ^ 3 * (N : ℝ) ^ 3) ≤
      216 * (∑ i, ∑ a : S i, ∑ b : S i, ((W a.val b.val).card : ℝ)) := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin K))) => hmass i)
    simpa [Finset.mul_sum] using h
  push_cast at htotal
  have hfinal : ((K : ℝ) * c ^ 3) * (N : ℝ) ^ 3 ≤ 432 * (N : ℝ) ^ 3 := by
    nlinarith only [hlower, htotal]
  exact (mul_le_mul_iff_left₀ (pow_pos hNposR 3)).mp hfinal

end RegularGrowth

/-- A full B3 set cannot have a positive limit for its normalized counting
function.  This requires actual convergence, not just a positive liminf. -/
theorem no_positive_ratio_limit (A : Set ℕ) (hA : NtupleCondition A 3)
    {c : ℝ} (hc : 0 < c) : ¬ Tendsto (ratio A) atTop (nhds c) := by
  intro hlim
  obtain ⟨K, hK⟩ := exists_nat_gt (432 / c ^ 3)
  have hlarge : 432 < (K : ℝ) * c ^ 3 :=
    (div_lt_iff₀ (pow_pos hc 3)).1 hK
  exact (not_lt_of_ge (RegularGrowth.many_shells_bound A hA hc hlim K)) hlarge

/-- **Regular-growth special case only.** If the normalized counting
function of a full B3 set converges, its limit is zero.  No infinitude
assumption is needed, and no assertion about the general liminf is made. -/
theorem regular_growth_limit_eq_zero (A : Set ℕ) (hA : NtupleCondition A 3)
    {c : ℝ} (hlim : Tendsto (ratio A) atTop (nhds c)) : c = 0 := by
  have hc : 0 ≤ c := ge_of_tendsto hlim (Filter.Eventually.of_forall (ratio_nonneg A))
  apply le_antisymm _ hc
  by_contra! hpos
  exact no_positive_ratio_limit A hA hpos hlim

/-- The same weaker theorem in the original positive-prefix `ncard` notation. -/
theorem regular_growth_ncard_limit_eq_zero (A : Set ℕ) (hA : NtupleCondition A 3)
    {c : ℝ}
    (hlim : Tendsto
      (fun N : ℕ => (A ∩ Icc 1 N).ncard / (N : ℝ) ^ (1 / 3 : ℝ))
      atTop (nhds c)) : c = 0 :=
  regular_growth_limit_eq_zero A hA hlim

end Erdos41Tools
