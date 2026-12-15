import Mathlib

/-!
# A jointly measurable version

Approximate a continuous family of `L²` classes using values at a countable
dense set of parameters. Choose the approximations with summable errors.
The pointwise limit represents the desired class at *each* parameter, not
merely at almost every parameter.
-/

open MeasureTheory TopologicalSpace Topology Set Filter
noncomputable section
namespace HN.Harm

variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure Ω}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma ae_rapid {v : Lp E 2 μ} {f : ℕ → Lp E 2 μ}
    (h : ∀ n : ℕ, dist (f n) v < (1/2:ℝ)^n) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (v ω)) := by
  have hs : Summable (fun n => ‖f n - v‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    intro n
    rw [← dist_eq_norm]
    exact (h n).le
  have ht := Lp.hasSum_coeFn_tsum (f := fun n => f n - v)
    (tsum_enorm_ne_top_iff_summable_norm.mpr hs)
  filter_upwards [ht,ae_all_iff.mpr fun n => Lp.coeFn_sub (f n) v] with ω hω hω'
  apply tendsto_sub_nhds_zero_iff.mp
  exact hω.summable.tendsto_atTop_zero.congr hω'

lemma joint_version {G : ℂ → Lp E 2 μ} (hG : Continuous G) :
    ∃ R : ℂ × Ω → E, Measurable R ∧ ∀ x, (fun ω => R (x,ω)) =ᵐ[μ] G x := by
  classical
  obtain ⟨s,hs⟩ := exists_dense_seq ℂ
  let p (n j : ℕ) (x : ℂ) := dist (G (s j)) (G x) < (1/2:ℝ)^n
  have hex (n : ℕ) (x : ℂ) : ∃ j, p n j x := by
    apply hs.exists_mem_open (s := {y | dist (G y) (G x) < (1/2:ℝ)^n})
    · exact isOpen_lt (hG.dist continuous_const) continuous_const
    · exact ⟨x,by simp only [mem_ofPred_eq,dist_self]; positivity⟩
  let a (n : ℕ) (x : ℂ) := G (s (Nat.find (hex n x)))
  let F (n : ℕ) (q : ℂ × Ω) := a n q.1 q.2
  have hF (n : ℕ) : StronglyMeasurable (F n) := by
    apply Measurable.stronglyMeasurable
    refine Measurable.find (f := fun j (q : ℂ × Ω) => G (s j) q.2)
      (p := fun j (q : ℂ × Ω) => p n j q.1) (fun j => ?_) (fun j => ?_) (fun q => hex n q.1)
    · exact (Lp.stronglyMeasurable _).measurable.comp measurable_snd
    · exact ((isOpen_lt (continuous_const.dist hG) continuous_const).measurableSet :
        MeasurableSet {x | p n j x}).preimage measurable_fst
  refine ⟨fun q => limUnder atTop (fun n => F n q),
    (StronglyMeasurable.limUnder hF).measurable, fun x => ?_⟩
  have h (n : ℕ) : dist (a n x) (G x) < (1/2:ℝ)^n := Nat.find_spec (hex n x)
  exact (ae_rapid h).mono fun _ hω => hω.limUnder_eq

end HN.Harm
