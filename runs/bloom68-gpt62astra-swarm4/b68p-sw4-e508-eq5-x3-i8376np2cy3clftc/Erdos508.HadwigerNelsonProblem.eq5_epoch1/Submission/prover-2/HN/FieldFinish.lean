import Submission.HN.ArchProject
import Submission.HN.PlaneDensity
import Submission.HN.JointPack

/-! The limit of the common positive sampling arrays is a real simplex-valued field.
Transfer its edge orthogonality on algebraic sites to all unit directions and round. -/
open MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section
namespace HNFormal.O0
variable {k : ℕ} {ν : Measure (Coloring k)} [IsFiniteMeasure ν]

private abbrev emb := Complex.ofRealCLM.compLpL 2 ν
private abbrev realPart := Complex.reCLM.compLpL 2 ν

omit [IsFiniteMeasure ν] in
private lemma realPart_emb (v : Lp ℝ 2 ν) : realPart (emb v) = v := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (μ := ν) (emb v),
    Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := ν) v] with w hr he
  rw [hr, he]
  rfl

omit [IsFiniteMeasure ν] in
private lemma inner_emb (v w : Lp ℝ 2 ν) :
    inner ℂ (emb v) (emb w) = (inner ℝ v w : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := ν) v,
    Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := ν) w] with s hv hw
  rw [hv, hw]; simp [RCLike.inner_apply, mul_comm]

private lemma nonneg_avg (i : Fin k) (x : K) (n : ℕ) : 0 ≤ avgReal ν i x n := by
  apply Lp.coeFn_nonneg _ |>.mp
  let f (j : Fin n) := siteVector ℝ ν i (triSite x n j)
  filter_upwards [Lp.coeFn_smul ((n:ℝ)⁻¹) (∑ j : Fin n, f j),
    Lp.coeFn_fun_finsetSum Finset.univ f,
    ae_all_iff.mpr (fun j : Fin n => siteVector_nonneg ν i (triSite x n j))] with s h1 h2 h3
  change 0 ≤ ((n:ℝ)⁻¹ • ∑ j : Fin n, f j : Lp ℝ 2 ν) s
  rw [h1]; change 0 ≤ (n:ℝ)⁻¹ * ((∑ j : Fin n, f j : Lp ℝ 2 ν) s)
  rw [h2]; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => h3 j))

private lemma sum_avg (x : K) {n : ℕ} (hn : n ≠ 0) :
    ∑ i : Fin k, avgReal ν i x n = Lp.const 2 ν (1:ℝ) := by
  simp only [avgReal, triAvg, ← Finset.smul_sum]
  rw [Finset.sum_comm]; simp only [sum_siteVector, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn : (n:ℝ) ≠ 0), one_smul]

/-- A stationary proper law on the algebraic plane supplies an admissible planar pack. -/
theorem pack_nonempty [IsProbabilityMeasure ν] (h : InvariantProperLaw ν) (S : HNM.CircleLaw) :
    Nonempty (HNM.Pack S k) := by
  obtain ⟨C, hC, ha, he⟩ := exists_arch_field h
  let F (i : Fin k) (z : ℂ) := realPart (C i z)
  have hf (i : Fin k) : Continuous (F i) := realPart.continuous.comp (hC i)
  have hr (i : Fin k) (x : K) : Tendsto (avgReal ν i x) atTop (𝓝 (F i x)) := by
    have ht := realPart.continuous.continuousAt.tendsto.comp (ha i x)
    apply ht.congr
    intro n; change realPart (avgSite ν i x n) = avgReal ν i x n
    rw [← avgCast, realPart_emb]
  have hem (i : Fin k) (x : K) : emb (F i x) = C i x := by
    apply tendsto_nhds_unique ((emb.continuous.tendsto _).comp (hr i x))
    apply (ha i x).congr; exact fun n => (avgCast ν i x n).symm
  have non (i : Fin k) (z : ℂ) : ∀ᵐ w ∂ν, 0 ≤ F i z w := by
    apply (Lp.coeFn_nonneg _).mpr
    obtain ⟨a,ha'⟩ := exists_alg_seq z
    apply ge_of_tendsto' (((hf i).tendsto z).comp ha')
    intro n; exact ge_of_tendsto' (hr i (a n)) (nonneg_avg i (a n))
  have sum (z : ℂ) : ∑ i, F i z = Lp.const 2 ν (1:ℝ) := by
    obtain ⟨a,ha'⟩ := exists_alg_seq z
    apply tendsto_nhds_unique (tendsto_finsetSum _ (fun i _ => ((hf i).tendsto z).comp ha'))
    apply tendsto_const_nhds.congr
    intro n; symm
    apply tendsto_nhds_unique (tendsto_finsetSum _ (fun i _ => hr i (a n)))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact (sum_avg (ν := ν) (a n) hm.ne').symm
  refine ⟨O5.pack S F hf non sum (fun i => ?_)⟩
  apply zero_of_alg_unit (fun x y => inner ℝ (F i x) (F i y))
  · exact ((hf i).comp continuous_fst).inner ((hf i).comp continuous_snd)
  · intro x u hu
    apply Complex.ofReal_injective
    change ((inner ℝ (F i (x:ℂ)) (F i ((x+u:K):ℂ))) : ℂ) = 0
    rw [← inner_emb, hem, hem]; exact he i x u hu

end HNFormal.O0
