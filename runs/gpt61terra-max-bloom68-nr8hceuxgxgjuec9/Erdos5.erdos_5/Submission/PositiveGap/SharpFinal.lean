import Submission.PositiveGap.SharpMedium
import Submission.PositiveGap.Final

/-!
# A positive normalized-gap limit at most one

For each fixed `B > 1`, positive proportions of gaps in a nonzero band below
`B log X` yield a positive limit at most `B`.  Closedness of the finite
cluster set removes the strict endpoint, giving a limit in `(0,1]`.
-/

open Filter Real Finset Set
open scoped Topology BigOperators
set_option maxHeartbeats 12000000

namespace PositiveGap.SharpFinal

open PositiveGap.Sieve PositiveGap.Counting PositiveGap.Primes PositiveGap.Medium
open PositiveGap.SharpMedium GPY.Bridge GPY.MomentComponents PositiveGap.Final

noncomputable def deltaB (B : ℝ) : ℝ := etaB B / 16

lemma deltaB_pos (B : ℝ) (hB : 1 < B) : 0 < deltaB B := by
  unfold deltaB
  positivity [etaB_pos B hB]

noncomputable def GoodB (B : ℝ) (i : ℕ) : Prop :=
  deltaB B ≤ normalized i ∧ normalized i ≤ 2 * B ∧
    normalized i ≤ B * (Real.log (Nat.nth Nat.Prime i) / Real.log (i : ℝ))

/-- For a fixed upper threshold `B > 1`, such indices are cofinal. -/
theorem goodB_cofinal (B : ℝ) (hB : 1 < B) : ∀ N : ℕ, ∃ i ≥ N, GoodB B i := by
  intro N
  have hBpos : 0 < B := by linarith
  have heta : 0 < etaB B := etaB_pos B hB
  have hrho : 0 < rho B := rho_pos B hB
  have hratio := Erdos5BoundsLogNorm.log_prime_over_log_index.eventually
    (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 hratio
  let J := max N (max R 2)
  let pJ := Nat.nth Nat.Prime J
  have hwindow := (tendsto_window_ratio (etaB B) heta).eventually
    (Ioi_mem_nhds (show etaB B / 2 < etaB B by linarith))
  have hmedium := eventually_many_mediumB B hB
  have hex : ∃ X : ℕ, pJ ≤ X ∧ 2 ≤ X ∧
      etaB B / 2 < (window (etaB B) X : ℝ) / Real.log (X : ℝ) ∧
      (3 / 8 : ℝ) * rho B * (X : ℝ) / Real.log (X : ℝ) ≤
        ((mediumIndicesB B X (window (etaB B) X)).card : ℝ) := by
    have hevent : ∀ᶠ X : ℕ in atTop, pJ ≤ X ∧ 2 ≤ X ∧
        etaB B / 2 < (window (etaB B) X : ℝ) / Real.log (X : ℝ) ∧
        (3 / 8 : ℝ) * rho B * (X : ℝ) / Real.log (X : ℝ) ≤
          ((mediumIndicesB B X (window (etaB B) X)).card : ℝ) := by
      filter_upwards [eventually_ge_atTop pJ, eventually_ge_atTop 2, hwindow, hmedium]
        with X hJ hX hW hM
      exact ⟨hJ, hX, hW, hM⟩
    exact hevent.exists
  obtain ⟨X, hXJ, hX2, hW, hM⟩ := hex
  let L : ℝ := Real.log (X : ℝ)
  let H := window (etaB B) X
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hMpos : (0 : ℝ) < ((mediumIndicesB B X H).card : ℝ) := by
    have hsmall : (0 : ℝ) < (3 / 8 : ℝ) * rho B * (X : ℝ) / L := by positivity
    exact hsmall.trans_le hM
  have hMnat : 0 < (mediumIndicesB B X H).card := by exact_mod_cast hMpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hMnat
  have hi' := Finset.mem_filter.mp hi
  have hibounds := candidates_bounds hi'.1
  have hJi : J ≤ i := by
    have hprime : Nat.nth Nat.Prime J ≤ Nat.nth Nat.Prime i := by
      dsimp [pJ] at hXJ
      omega
    exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).1 hprime
  have hNi : N ≤ i := (le_max_left _ _).trans hJi
  have hRi : R ≤ i := (le_trans (le_max_left R 2) (le_max_right N _)).trans hJi
  have hi2 : 2 ≤ i := (le_trans (le_max_right R 2) (le_max_right N _)).trans hJi
  have hlogi : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < i by omega))
  have hp : (0 : ℝ) < Nat.nth Nat.Prime i := by exact_mod_cast (Nat.prime_nth_prime i).pos
  have hpi : i ≤ Nat.nth Nat.Prime i := by have := Nat.add_two_le_nth_prime i; omega
  have hpupper : Nat.nth Nat.Prime i ≤ 2 * X := by
    have hinc := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show i < i + 1 by omega)
    change Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) at hinc
    omega
  have hpX : (X : ℝ) ≤ Nat.nth Nat.Prime i := by exact_mod_cast (show X ≤ Nat.nth Nat.Prime i by omega)
  have hp2X : (Nat.nth Nat.Prime i : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hpupper
  have hlogX_p : L ≤ Real.log (Nat.nth Nat.Prime i) := Real.log_le_log hx hpX
  have hlogi_p : Real.log (i : ℝ) ≤ Real.log (Nat.nth Nat.Prime i) :=
    Real.log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hpi)
  have hlog2_le : Real.log (2 : ℝ) ≤ L :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
  have hlog_2X : Real.log (2 * (X : ℝ)) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hx)]
    linarith
  have hlogp2 : Real.log (Nat.nth Nat.Prime i) ≤ 2 * L := by
    exact (Real.log_le_log hp hp2X).trans hlog_2X
  have hlogi2 : Real.log (i : ℝ) ≤ 2 * L := hlogi_p.trans hlogp2
  have hratioi : Real.log (Nat.nth Nat.Prime i) < 2 * Real.log (i : ℝ) := by
    have hr := hR i hRi
    exact (div_lt_iff₀ hlogi).1 hr
  have hW' : (etaB B / 2) * L < (H : ℝ) := (lt_div_iff₀ hL).1 hW
  have hgapshort : (H : ℝ) < 2 * (primeGap i : ℝ) := by exact_mod_cast hi'.2.1
  have hgaplarge : (primeGap i : ℝ) ≤ B * L := hi'.2.2
  have hlower : deltaB B ≤ normalized i := by
    unfold normalized
    apply (le_div_iff₀ hlogi).2
    have hh := mul_le_mul_of_nonneg_left hlogi2 (show 0 ≤ deltaB B from (deltaB_pos B hB).le)
    unfold deltaB at hh ⊢
    nlinarith
  have hgap_logp : (primeGap i : ℝ) ≤ B * Real.log (Nat.nth Nat.Prime i) :=
    hgaplarge.trans (mul_le_mul_of_nonneg_left hlogX_p hBpos.le)
  have hupper : normalized i ≤ 2 * B := by
    unfold normalized
    apply (div_le_iff₀ hlogi).2
    have hh := mul_le_mul_of_nonneg_left hratioi.le hBpos.le
    nlinarith
  have hsharp : normalized i ≤ B * (Real.log (Nat.nth Nat.Prime i) / Real.log (i : ℝ)) := by
    unfold normalized
    have hh := div_le_div_of_nonneg_right hgap_logp hlogi.le
    simpa only [mul_div_assoc] using hh
  exact ⟨i, hNi, hlower, hupper, hsharp⟩

/-- For every `B > 1` there is a strictly positive finite limit at most `B`.
The lower bound is a concrete positive function of `B`. -/
theorem exists_positive_limit_le_B (B : ℝ) (hB : 1 < B) :
    ∃ C : ℝ, deltaB B ≤ C ∧ C ≤ B ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => (primeGap (n i) : ℝ) / Real.log (n i : ℝ)) atTop (𝓝 C) := by
  classical
  have hinf : (Set.ofPred (GoodB B)).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨i, hiN, hgood⟩ := goodB_cofinal B hB (N + 1)
    exact ⟨i, hgood, by omega⟩
  let e : ℕ → ℕ := Nat.nth (GoodB B)
  have he : StrictMono e := Nat.nth_strictMono hinf
  have hegood : ∀ i, GoodB B (e i) := Nat.nth_mem_of_infinite hinf
  have hcompact : ∀ i, normalized (e i) ∈ Set.Icc (deltaB B) (2 * B) := by
    intro i
    exact ⟨(hegood i).1, (hegood i).2.1⟩
  obtain ⟨C, hC, s, hs, hlim⟩ := isCompact_Icc.tendsto_subseq hcompact
  let n : ℕ → ℕ := e ∘ s
  have hn : StrictMono n := he.comp hs
  have hlim' : Tendsto (fun i => normalized (n i)) atTop (𝓝 C) := by
    simpa only [Function.comp_def, n] using hlim
  have hratio : Tendsto (fun i =>
      B * (Real.log (Nat.nth Nat.Prime (n i)) / Real.log (n i : ℝ))) atTop (𝓝 B) := by
    simpa using (Erdos5BoundsLogNorm.log_prime_over_log_index.comp hn.tendsto_atTop).const_mul B
  have hbound : ∀ i, normalized (n i) ≤
      B * (Real.log (Nat.nth Nat.Prime (n i)) / Real.log (n i : ℝ)) := by
    intro i
    exact (hegood (s i)).2.2
  have hCB : C ≤ B := le_of_tendsto_of_tendsto hlim' hratio (Filter.Eventually.of_forall hbound)
  refine ⟨C, hC.1, hCB, n, hn, ?_⟩
  simpa only [normalized] using hlim'

/-- The closed finite cluster set contains a strictly positive point in
`(0,1]`. -/
theorem exists_positive_limit_le_one :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => (primeGap (n i) : ℝ) / Real.log (n i : ℝ)) atTop (𝓝 C) := by
  classical
  by_contra hnone
  let b : ℕ → ℝ := fun j => 1 + 1 / ((j : ℝ) + 1)
  have hb (j : ℕ) : 1 < b j := by
    dsimp [b]
    have hp : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    linarith
  choose C hC using fun j => exists_positive_limit_le_B (b j) (hb j)
  have hcpos (j : ℕ) : 0 < C j := (deltaB_pos (b j) (hb j)).trans_le (hC j).1
  have hcone (j : ℕ) : 1 < C j := by
    by_contra hn
    have hle : C j ≤ 1 := le_of_not_gt hn
    obtain ⟨n, hn, hlim⟩ := (hC j).2.2
    exact hnone ⟨C j, hcpos j, hle, n, hn, hlim⟩
  have hbound (j : ℕ) : C j ≤ b j := (hC j).2.1
  have hj : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => by linarith) tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := hj.const_div_atTop 1
  have hb_lim : Tendsto b atTop (𝓝 1) := by
    simpa [b] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hinv
  have hC_lim : Tendsto C atTop (𝓝 1) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb_lim
      (fun j => (hcone j).le) hbound
  let S : Set ℝ := {c | MapClusterPt c atTop normalized}
  have hclosed : IsClosed S := isClosed_setOfPred_clusterPt
  have hmem (j : ℕ) : C j ∈ S := by
    obtain ⟨n, hn, hlim⟩ := (hC j).2.2
    have hlim' : Tendsto (normalized ∘ n) atTop (𝓝 (C j)) := by
      simpa only [normalized, Function.comp_def] using hlim
    exact hlim'.mapClusterPt.of_comp hn.tendsto_atTop
  have hone : (1 : ℝ) ∈ S := hclosed.mem_of_tendsto hC_lim (Filter.Eventually.of_forall hmem)
  have hcluster : MapClusterPt (1 : ℝ) atTop normalized := hone
  obtain ⟨n, hn, hlim⟩ := hcluster.tendsto_subseq
  apply hnone
  refine ⟨1, by norm_num, le_rfl, n, hn, ?_⟩
  simpa only [normalized, Function.comp_def] using hlim

/-- Exact specification normalization, with a strictly positive limit at
most one. -/
theorem exists_positive_limit_spec_le_one :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C) := by
  obtain ⟨C, hC, hC1, n, hn, hlim⟩ := exists_positive_limit_le_one
  refine ⟨C, hC, hC1, n, hn, ?_⟩
  simpa only [Erdos5.normalizedGap] using hlim

#print axioms goodB_cofinal
#print axioms exists_positive_limit_le_B
#print axioms exists_positive_limit_le_one
#print axioms exists_positive_limit_spec_le_one
end PositiveGap.SharpFinal
