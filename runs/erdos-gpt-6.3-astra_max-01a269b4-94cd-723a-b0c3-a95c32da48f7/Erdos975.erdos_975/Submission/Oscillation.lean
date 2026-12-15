import Submission.Critical

/-! # Harmonic oscillation required by any counterexample -/
noncomputable section
open Filter Finset Real Polynomial
open scoped Topology ArithmeticFunction.sigma
namespace Erdos975

variable {f : ℤ[X]}

def spectrum (f : ℤ[X]) (N j : ℕ) := if (j:ℝ) ≤ log N then harmMean f j N else 0

lemma uniform_tail (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hp : ∀ᶠ n in atTop, 1 ≤ f.eval n) {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, ∀ N j : ℕ, J ≤ j → |spectrum f N j| < ε := by
  classical
  by_contra! h
  choose s j hj hb using h
  have hl (n) : j n ≤ ⌊log (s n)⌋₊ := by
    specialize hb n
    unfold spectrum at hb
    split at hb
    · exact Nat.le_floor (by assumption)
    · rw [abs_zero] at hb; linarith
  let P (N i : ℕ) := ε ≤ |spectrum f N i|
  let B (N : ℕ) := Nat.findGreatest (P N) ⌊log N⌋₊
  let a (N : ℕ) := if N ∈ Set.range s then B N else ⌊log N⌋₊
  have ha (N : ℕ) : (a N : ℝ) ≤ log N := by
    apply (Nat.le_floor_iff (log_natCast_nonneg _)).mp
    unfold a B
    split
    · exact Nat.findGreatest_le _
    · exact le_rfl
  have ht : Tendsto a atTop atTop := by
    rw [tendsto_atTop]
    intro m
    filter_upwards [eventually_gt_atTop ((range m).sup s),
      (tendsto_nat_floor_atTop.comp log_N_atTop).eventually_ge_atTop m] with N hN hN'
    unfold a
    split
    · next h =>
        obtain ⟨n,rfl⟩ := h
        have hn : m ≤ n := le_of_not_gt fun h => not_lt.mpr (le_sup (f := s) (mem_range.mpr h)) hN
        exact hn.trans ((hj n).trans (Nat.le_findGreatest (P := P (s n)) (hl n) (hb n)))
    · exact hN'
  have hs : Tendsto s atTop atTop := by
    rw [tendsto_atTop]
    intro m
    filter_upwards [eventually_gt_atTop ((range m).sup a)] with n hn
    by_contra! hh
    have hle : a (s n) ≤ (range m).sup a := le_sup (mem_range.mpr hh)
    simp only [a,Set.mem_range_self,if_true] at hle
    exact not_lt.mpr (((hj n).trans (Nat.le_findGreatest (P := P (s n)) (hl n) (hb n))).trans hle) hn
  obtain ⟨n,hn⟩ := (hs.eventually (Metric.tendsto_nhds.mp
    (harmMean_moving hd hi hp (Eventually.of_forall ha) ht) ε he)).exists
  rw [Real.dist_eq,sub_zero] at hn
  have hb' : P (s n) (a (s n)) := by
    simp only [a,Set.mem_range_self,if_true]
    exact Nat.findGreatest_spec (hl n) (hb n)
  unfold P spectrum at hb'
  rw [if_pos (ha _)] at hb'
  exact not_lt.mpr hb' hn

private lemma bound_harm (f : ℤ[X]) (N j : ℕ) :
    |harmMean f j N| ≤ tauSum f N / scale N := by
  rw [harmMean,testSum,abs_div,abs_of_nonneg (scale_nonneg N)]
  apply div_le_div_of_nonneg_right _ (scale_nonneg _)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun n _ => ?_)
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [ArithmeticFunction.sigma_zero_apply]
  simpa using (sum_le_sum (s := (polyVal f n).divisors) fun d _ =>
    show |tone f.natDegree j (logScale N d)| ≤ 1 from abs_cos_le_one _)

/-- Failure of convergence forces a nonzero limiting difference of spectra,
with positive and negative coordinates arbitrarily far out in the tail. -/
theorem oscillation (hd : 3 ≤ f.natDegree) (hi : Irreducible f)
    (hp : ∀ᶠ n in atTop, 1 ≤ f.eval n)
    (hf : ¬ ∃ c > (0 : ℝ), Tendsto (fun x : ℝ => tauSum f ⌊x⌋₊ / (x * log x)) atTop (𝓝 c)) :
    ∃ (a b : ℕ → ℕ) (g : ℕ → ℝ), Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
      Tendsto g atTop (𝓝 0) ∧ (∀ J, (∃ j ≥ J, 0 < g j) ∧ ∃ j ≥ J, g j < 0) ∧
      TendstoUniformly (fun n j => spectrum f (a n) j - spectrum f (b n) j) g atTop := by
  have hd' : f.natDegree ≠ 0 := by omega
  obtain ⟨A,B,hA,hB⟩ := tauSum_order hd' hi hp
  let u N := tauSum f N / scale N
  have hu : ¬ CauchySeq u := by
    intro h
    obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete h
    exact hf ⟨c,hA.trans_le (ge_of_tendsto hc (hB.mono fun _ h => h.1)),
      (tendsto_floor_iff _ _).mpr hc⟩
  rw [Metric.cauchySeq_iff] at hu
  push Not at hu
  obtain ⟨ε,he,H⟩ := hu
  choose a ha b hb hab using H
  have h₁ : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
  have h₂ : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
  let D n j := harmMean f j (a n) - harmMean f j (b n)
  have hC := isCompact_univ_pi (ι := ℕ) (X := fun _ => ℝ)
    (s := fun _ => Set.Icc (-(B+B)) (B+B)) fun _ => isCompact_Icc
  have hm : ∀ᶠ n in atTop, D n ∈ Set.univ.pi (fun _ => Set.Icc (-(B+B)) (B+B)) := by
    filter_upwards [h₁.eventually hB,h₂.eventually hB] with n h h'
    rw [Set.mem_univ_pi]
    intro j
    exact abs_le.mp ((abs_sub _ _).trans (add_le_add ((bound_harm f _ j).trans h.2)
      ((bound_harm f _ j).trans h'.2)))
  obtain ⟨g,_,s,hs,hg⟩ := hC.tendsto_subseq' hm.frequently
  have ht := tendsto_pi_nhds.mp hg
  have ha' := h₁.comp hs.tendsto_atTop
  have hb' := h₂.comp hs.tendsto_atTop
  have hbad : ¬ Tendsto (fun n => u (a (s n)) - u (b (s n))) atTop (𝓝 0) := by
    intro h
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp h ε he).exists
    rw [Real.dist_eq,sub_zero,← Real.dist_eq] at hn
    exact not_lt.mpr (hab (s n)) hn
  let F n j := spectrum f (a (s n)) j - spectrum f (b (s n)) j
  have hF (j) : Tendsto (fun n => F n j) atTop (𝓝 (g j)) := by
    refine (ht j).congr' ?_
    filter_upwards [(log_N_atTop.comp ha').eventually_ge_atTop (j:ℝ),
      (log_N_atTop.comp hb').eventually_ge_atTop (j:ℝ)] with n h h'
    exact congrArg₂ (· - ·) (if_pos h).symm (if_pos h').symm
  have htail (δ : ℝ) (hδ : 0 < δ) : ∃ J, ∀ j ≥ J, |g j| ≤ δ ∧ ∀ n, |F n j| ≤ δ := by
    obtain ⟨J,hJ⟩ := uniform_tail hd' hi hp (half_pos hδ)
    refine ⟨J,fun j hj => ?_⟩
    have hn (n) : |F n j| ≤ δ := (abs_sub _ _).trans
      ((add_le_add (hJ _ _ hj).le (hJ _ _ hj).le).trans (by linarith))
    exact ⟨le_of_tendsto (hF j).abs (Eventually.of_forall hn),hn⟩
  refine ⟨a ∘ s,b ∘ s,g,ha',hb',?_,?_,?_⟩
  · refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    obtain ⟨J,hJ⟩ := htail _ (half_pos hδ)
    filter_upwards [eventually_ge_atTop J] with j hj
    rw [Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt (hJ j hj).1 (half_lt_self hδ)
  · intro J
    constructor
    · by_contra! h
      have h' : TailDominates f (b ∘ s) (a ∘ s) := by
        refine ⟨J,fun j hj δ hδ => ?_⟩
        filter_upwards [(ht j).eventually_lt_const (show g j < δ by linarith [h j hj])] with n hn
        simp only [Function.comp_apply,D] at hn ⊢
        linarith
      apply hbad
      simpa only [neg_sub,neg_zero,Function.comp_apply,u] using (equalize hd hi hp hb' ha' h').neg
    · by_contra! h
      apply hbad
      apply equalize hd hi hp ha' hb'
      refine ⟨J,fun j hj δ hδ => ?_⟩
      exact (ht j).eventually_const_le (by linarith [h j hj])
  · rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    obtain ⟨J,hJ⟩ := htail (δ/3) (by positivity)
    have hpre : ∀ᶠ n in atTop, ∀ j ∈ range J, dist (g j) (F n j) < δ := by
      rw [eventually_all_finset]
      intro j _
      simpa only [dist_comm] using Metric.tendsto_nhds.mp (hF j) δ hδ
    filter_upwards [hpre] with n hn
    intro j
    rcases lt_or_ge j J with hj|hj
    · exact hn j (mem_range.mpr hj)
    · change dist (g j) (F n j) < δ
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (abs_sub _ _) (by linarith [(hJ j hj).1,(hJ j hj).2 n])

end Erdos975
