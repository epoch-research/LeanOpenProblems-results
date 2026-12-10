import Submission.AdicWindows1

/-! AdicIntensity1 -/
namespace Erdos101.AdicIntensity1
open Finset Filter MeasureTheory AdicWindows1 DirectionEnd1
open scoped Classical
noncomputable section
universe g j k w a e

structure Trace {G : Type g} {J : Type j} (Q : ℕ → Finset G) (obs : G → Option J) where
  K : Type k
  [field : Field K]
  [nf : NumberField K]
  σ : K →+* ℝ
  W : Type w
  [add : AddCommGroup W]
  [lin : Module K W]
  A : Type a
  E : Type e
  B : Source K W A E
  P : Finset (Source.Pr K)
  L : A → Source.Vec P
  R : A → Source.Vec P
  node : E → G
  S : ℕ → Finset E
  catalogue : ∀ l : ℕ, 0 < l → ∃ c : ℕ, ∀ᶠ r in atTop, ∃ C : Finset A, B.CapOn C ∧ C.card ≤ c*r ∧
      l*((S r).filter fun e => ¬ B.Hit C e).card ≤ r^2
  realizes : ∀ r j, ∃ z : Source.Color P, ∀ x ∈ Q r, obs x = some j →
    ∃ e ∈ S r, node e = x ∧ B.tag P L R e = z

theorem Trace.decay {G J : Type*} {Q : ℕ → Finset G} {obs : G → Option J} (T : Trace Q obs) (sp : Spatial)
    (l : ℕ) (hl : 0 < l) : ∀ᶠ r in atTop, ∀ j : J, l*((Q r).filter fun x => obs x = some j).card < r^2 := by
  letI := T.field; letI := T.nf; letI := T.add; letI := T.lin
  filter_upwards [T.B.fiber_decay sp T.σ T.P T.L T.R T.S T.catalogue l hl] with r h j
  obtain ⟨z,hz⟩ := T.realizes r j
  let C := (T.S r).filter fun e => T.B.tag T.P T.L T.R e = z
  have hs : ((Q r).filter fun x => obs x = some j) ⊆ C.image T.node := by
    intro x hx; obtain ⟨hm,hj⟩ := mem_filter.mp hx
    obtain ⟨e,he,heq,hz'⟩ := hz x hm hj
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hz'⟩,heq⟩
  exact (Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_image_le ..))).trans_lt (h z)

theorem null_of_decay {Ω G J : Type*} [MeasurableSpace Ω] [Countable J] (μ : Measure Ω) [IsFiniteMeasure μ]
    (base : G) (Q : ℕ → Finset G) (hQ : ∀ r, (Q r).Nonempty) (hsize : ∀ r, r^2 ≤ (Q r).card)
    (obs : Ω → G → Option J) (hm : ∀ x j, MeasurableSet {ω | obs ω x = some j})
    (hstat : ∀ x j, μ {ω | obs ω x = some j} = μ {ω | obs ω base = some j})
    (hdec : ∀ᵐ ω ∂μ, ∀ l : ℕ, 0 < l → ∀ᶠ r in atTop, ∀ j : J, l*((Q r).filter fun x => obs ω x = some j).card < r^2) :
    μ {ω | obs ω base ≠ none} = 0 := by
  have one (j : J) : μ {ω | obs ω base = some j} = 0 := by
    let verts (x : G) : Set Ω := {ω | obs ω x = some j}
    let f (x : G) : Ω → ℝ := (verts x).indicator 1
    let avg (r : ℕ) (ω : Ω) := (∑ x ∈ Q r, f x ω) / (Q r).card
    have ff (x : G) : Integrable (f x) μ := (integrable_const 1).indicator (hm x j)
    have ha (r : ℕ) : Integrable (avg r) μ :=
      ((integrable_finsetSum (s:=Q r) (fun x _ => ff x))).div_const _
    have hv (r : ℕ) (ω : Ω) : avg r ω = (((Q r).filter fun x => obs ω x = some j).card : ℝ) / (Q r).card := by
      dsimp only [avg]; congr 1; rw [←Finset.sum_boole]; simp only [f,verts,Set.indicator_apply,Set.mem_ofPred_eq,Pi.one_apply]
    have hnon (r : ℕ) (ω : Ω) : 0 ≤ avg r ω := by rw [hv]; positivity
    have hnr (r : ℕ) : 0 < ((Q r).card : ℝ) := by exact_mod_cast (card_pos.mpr (hQ r))
    have upper (r : ℕ) (ω : Ω) : avg r ω ≤ 1 := by
      rw [hv,div_le_one₀ (hnr _)]; exact_mod_cast card_filter_le ..
    have mean (r : ℕ) : ∫ ω, avg r ω ∂μ = μ.real (verts base) := by
      dsimp only [avg]; rw [integral_div,integral_finsetSum _ (fun x _ => ff x)]
      have hi (x : G) : ∫ ω, f x ω ∂μ = μ.real (verts base) := by
        rw [integral_indicator_one (hm x j)]; simp only [verts,measureReal_def,hstat x j]
      simp only [hi,sum_const,nsmul_eq_mul]; field_simp [(hnr r).ne']
    have hlo : ∀ᵐ ω ∂μ, Tendsto (fun r => avg r ω) atTop (nhds 0) := by
      filter_upwards [hdec] with ω hω
      apply Metric.tendsto_nhds.mpr; intro ε hε
      obtain ⟨l,hl⟩ := exists_nat_gt (1/ε)
      have hl' : 0 < (l:ℝ) := (one_div_pos.mpr hε).trans hl
      filter_upwards [hω l (by exact_mod_cast hl')] with r hr
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (hnon ..),hv]
      apply lt_of_le_of_lt _ ((one_div_lt hl' hε).mpr hl)
      apply (div_le_div_iff₀ (hnr r) hl').mpr
      rw [one_mul,mul_comm]; exact_mod_cast ((hr j).le.trans (hsize r))
    have h := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=avg) (f:=fun _ => (0:ℝ))
      (fun _ => (1:ℝ)) (fun r => (ha r).aestronglyMeasurable) (integrable_const 1)
      (fun r => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hnon ..)]; exact upper ..) hlo
    apply (measureReal_eq_zero_iff (μ:=μ) (s:=verts base)).mp
    exact tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℕ => μ.real (verts base)) atTop (nhds (μ.real (verts base))))
      (by simpa only [mean,integral_zero] using h : Tendsto (fun _ : ℕ => μ.real (verts base)) atTop (nhds 0))
  have he : {ω | obs ω base ≠ none} = ⋃ j : J, {ω | obs ω base = some j} := by
    ext ω; cases hx : obs ω base <;> simp [hx]
  rw [he]; exact measure_iUnion_null one

theorem zero_intensity (sp : Spatial) {Ω G J : Type*} [MeasurableSpace Ω] [Countable J]
    (μ : Measure Ω) [IsFiniteMeasure μ] (base : G) (Q : ℕ → Finset G)
    (hQ : ∀ r, (Q r).Nonempty) (hsize : ∀ r, r^2 ≤ (Q r).card)
    (obs : Ω → G → Option J) (hm : ∀ x j, MeasurableSet {ω | obs ω x = some j})
    (hstat : ∀ x j, μ {ω | obs ω x = some j} = μ {ω | obs ω base = some j})
    (htrace : ∀ᵐ ω ∂μ, Nonempty (Trace Q (obs ω))) : μ {ω | obs ω base ≠ none} = 0 := by
  apply null_of_decay μ base Q hQ hsize obs hm hstat
  filter_upwards [htrace] with ω h; exact h.some.decay sp

end
end Erdos101.AdicIntensity1
