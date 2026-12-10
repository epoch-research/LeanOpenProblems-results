import Submission.Sel.PosBoundaryChart
import Submission.Sel.PosBoundarySeed

/-! Desingularization of the origin site. Translate along `1 + phase (π+s)`:
the two true endpoints at that site then tend to the marks `0, π`, while all
six other endpoint pairs stay in regular charts. -/
namespace HNSel.PosBoundary
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal

noncomputable def partnerAngle (i : Fin 7) := (site i - phase (markAngle i)).arg

lemma nominal_sum (i : Fin 7) : phase (markAngle i) + phase (partnerAngle i) = site i := by
  rw [partnerAngle,markAngle,phase_arg_unit (site_residual i)]; abel

lemma regularize_origin (O : Set (MarkIx → ℝ)) (hO : IsOpen O)
    (h₀ : pairVec markAngle partnerAngle ∈ O) :
    ∃ b : ℂ, ∃ v ∈ O, ∀ i, phase (v (i,true)) + phase (v (i,false)) = b + site i ∧
      b + site i ≠ 0 ∧ ‖b + site i‖ < 2 := by
  have per (i : Fin 7) : ∃ f g : ℂ → ℝ, ContinuousAt f 0 ∧ ContinuousAt g 0 ∧
      f 0 = markAngle i ∧ g 0 = partnerAngle i ∧
      (i ≠ 3 → ∀ᶠ b in 𝓝 (0 : ℂ), phase (f b) + phase (g b) = b + site i ∧
          b + site i ≠ 0 ∧ ‖b + site i‖ < 2) := by
    by_cases hi : i = 3
    · exact ⟨fun _ => _, fun _ => _,continuousAt_const,continuousAt_const,rfl,rfl,fun h => (h hi).elim⟩
    · have hp := mt (site_zero_iff i).mp hi
      obtain ⟨f,g,_,_,hf,hg,hf₀,hg₀,hfg⟩ := chart_at (nominal_sum i) hp (site_lt_two i)
      have hb : Tendsto (fun b : ℂ => b+site i) (𝓝 0) (𝓝 (site i)) := by
        simpa using (continuous_id.add_const (site i)).tendsto 0
      refine ⟨fun b => f (b+site i), fun b => g (b+site i), ?_,?_,by simpa,by simpa,fun _ => ?_⟩
      · simpa [Function.comp_def,ContinuousAt] using hf.tendsto.comp hb
      · simpa [Function.comp_def,ContinuousAt] using hg.tendsto.comp hb
      filter_upwards [hb.eventually hfg,hb.eventually (eventually_ne_nhds hp),
        (continuous_norm.continuousAt.tendsto.comp hb).eventually (gt_mem_nhds (site_lt_two i))]
        with b hb₁ hb₂ hb₃ using ⟨hb₁.1,hb₂,hb₃⟩
  choose f g hf hg hf₀ hg₀ hfg using per
  let b (s : ℝ) := 1 + phase (s+Real.pi)
  have hb₀ : b 0 = 0 := by simp [b,phase,Complex.exp_pi_mul_I]
  have hb : Tendsto b (𝓝 0) (𝓝 0) := by
    rw [← hb₀]; exact (continuous_const.add (continuous_phase.comp (continuous_id.add_const _))).tendsto _
  let v (s : ℝ) := pairVec (fun i => if i = 3 then 0 else f i (b s))
    (fun i => if i = 3 then s+Real.pi else g i (b s))
  have hma : markAngle 3 = 0 := by norm_num [markAngle,mark]
  have hda : partnerAngle 3 = Real.pi := by norm_num [partnerAngle,hma,phase_zero,site,Complex.arg_neg_one]
  have hv : Tendsto v (𝓝 0) (𝓝 (pairVec markAngle partnerAngle)) := by
    rw [tendsto_pi_nhds]
    rintro ⟨i,k⟩
    by_cases hi : i = 3
    · subst i; cases k <;> simp [v,pairVec,hma,hda]
      simpa using (continuous_id.add_const Real.pi).tendsto 0
    · cases k
      · simpa [Function.comp_def,v,pairVec,hi,hg₀] using (hg i).tendsto.comp hb
      · simpa [Function.comp_def,v,pairVec,hi,hf₀] using (hf i).tendsto.comp hb
  have hoff : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin 7, i ≠ 3 →
      phase (v s (i,true)) + phase (v s (i,false)) = b s + site i ∧
      b s + site i ≠ 0 ∧ ‖b s + site i‖ < 2 := by
    apply eventually_all.mpr; intro i; by_cases hi : i = 3
    · exact .of_forall fun _ h => (h hi).elim
    · simpa [v,pairVec,hi] using hb.eventually (hfg i hi)
  have H : ∀ᶠ s in 𝓝[>] (0:ℝ), v s ∈ O ∧ (∀ i : Fin 7, i ≠ 3 →
      phase (v s (i,true)) + phase (v s (i,false)) = b s + site i ∧ b s + site i ≠ 0 ∧ ‖b s + site i‖ < 2) ∧
      ‖b s‖ < 2 ∧ s < Real.pi ∧ 0 < s := by
    have hsmall : ∀ᶠ s in 𝓝 (0:ℝ), ‖b s‖ < 2 :=
      (continuous_norm.continuousAt.tendsto.comp hb).eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 2))
    exact (((hv.eventually (hO.mem_nhds h₀)).and
      (hoff.and (hsmall.and (gt_mem_nhds Real.pi_pos)))).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin |>.mono (fun _ ⟨⟨ho,hj,hr,hpi⟩,hs⟩ => ⟨ho,hj,hr,hpi,hs⟩)
  obtain ⟨s,hsO,hj,hsmall,hpi,hs⟩ := H.exists
  refine ⟨b s,v s,hsO,fun i => ?_⟩
  by_cases hi : i = 3
  · subst i
    have hne : b s ≠ 0 := by
      intro hz
      have hi := congrArg Complex.im hz
      simp only [b,Complex.add_im,Complex.one_im,zero_add,phase,Complex.exp_ofReal_mul_I_im,
        Real.sin_add_pi,Complex.zero_im,neg_eq_zero] at hi
      exact (Real.sin_pos_of_pos_of_lt_pi hs hpi).ne' hi
    simpa [v,pairVec,site,phase_zero,b] using And.intro (rfl : b s = b s) (And.intro hne hsmall)
  · exact hj i hi

/-- A nonsingular positive-volume translating patch with measurable lifts at all
fourteen marks and a prescribed open condition on their offsets. -/
theorem saturated_patch (O : Set (MarkIx → ℝ)) (hO : IsOpen O)
    (h₀ : pairVec markAngle partnerAngle ∈ O) :
    ∃ (D : Set ℂ) (ψ : MarkIx → ℂ → ℝ), IsOpen D ∧ D.Nonempty ∧ volume D ≠ ∞ ∧
      (∀ k, Measurable (ψ k)) ∧ ∀ b ∈ D, (fun k => ψ k b) ∈ O ∧
      ∀ i, phase (ψ (i,true) b) + phase (ψ (i,false) b) = b + site i ∧
        phase (ψ (i,true) b) ≠ phase (ψ (i,false) b) := by
  obtain ⟨b₀,v,hv,H⟩ := regularize_origin O hO h₀
  choose f g hfm hgm hfc hgc hf hg hsum using
    (fun i => chart_at (H i).1 (H i).2.1 (H i).2.2)
  let ψ (k : MarkIx) (b : ℂ) := if k.2 then f k.1 (b + site k.1) else g k.1 (b + site k.1)
  have hm (k : MarkIx) : Measurable (ψ k) := by
    cases k with | mk i k => cases k <;> simp [ψ] <;> measurability
  have hψ : Tendsto (fun b k => ψ k b) (𝓝 b₀) (𝓝 v) := by
    rw [tendsto_pi_nhds]; rintro ⟨i,k⟩; cases k
    · simpa [Function.comp_def,ψ,hg] using (hgc i).tendsto.comp ((continuous_id.add_const (site i)).tendsto b₀)
    · simpa [Function.comp_def,ψ,hf] using (hfc i).tendsto.comp ((continuous_id.add_const (site i)).tendsto b₀)
  have hfull := (hψ.eventually (hO.mem_nhds hv)).and (eventually_all.mpr fun i =>
    ((continuous_id.add_const (site i)).tendsto b₀).eventually (hsum i))
  obtain ⟨r,hr,hrb⟩ := eventually_nhds_iff_ball.mp hfull
  exact ⟨ball b₀ r,ψ,isOpen_ball,⟨b₀,mem_ball_self hr⟩,measure_ball_lt_top.ne,hm,
    fun b hb => ⟨(hrb _ hb).1, fun i => (hrb _ hb).2 i⟩⟩

end HNSel.PosBoundary
