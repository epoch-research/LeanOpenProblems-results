import Submission.Sel.SharpTransfer

/-! Direct true-selector statement for the null double-essential-support branch. -/
namespace HNSel
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Sharp

lemma es_eq (A : Set ℝ) : esupp A = (volume.restrict A).support := by
  ext x; simp only [esupp,mem_ofPred_eq,Metric.nhds_basis_ball.mem_measureSupport,Measure.restrict_apply Metric.isOpen_ball.measurableSet,pos_iff_ne_zero]
lemma es_shift {A B : Set ℝ} (hm : MeasurableSet A) (h : (fun x => x+sixth) ⁻¹' A =ᵐ[volume] B) (x : ℝ) : x+sixth ∈ esupp A ↔ x ∈ esupp B := by
  unfold esupp; simp only [mem_ofPred_eq]; congr! 3 with r
  rw [← (measurePreserving_add_right volume sixth).measure_preimage (Metric.isOpen_ball.measurableSet.inter hm).nullMeasurableSet,preimage_inter,(isometry_add_right sixth).preimage_ball]
  exact measure_congr ((EventuallyEq.rfl : Metric.ball x r =ᵐ[volume] Metric.ball x r).inter h)

theorem pure_realization {A : Set ℝ} (hm : MeasurableSet A) (hf : flip A) (hn : volume (esupp A ∩ esupp Aᶜ)=0) :
    ∃ s : Pure, s.border=esupp A ∩ esupp Aᶜ ∧ (∀ᵐ t, t ∈ s.pos → t ∈ A) ∧ (∀ᵐ t, t ∈ s.neg → t ∉ A) := by
  let P := (esupp Aᶜ)ᶜ; let N := (esupp A)ᶜ
  have op (B : Set ℝ) : IsOpen (esupp B)ᶜ := by rw [es_eq]; exact Measure.isClosed_support.isOpen_compl
  have aeS (B : Set ℝ) (hB : MeasurableSet B) : ∀ᵐ t, t ∈ B → t ∈ esupp B := by rw [es_eq,← ae_restrict_iff' hB]; exact Measure.support_mem_ae
  have aen : ∀ᵐ t : ℝ, t ∉ esupp A ∩ esupp Aᶜ := by simpa [ae_iff] using hn
  have ae : P =ᵐ[volume] A ∧ N =ᵐ[volume] Aᶜ := by
    constructor <;> filter_upwards [aeS A hm,aeS Aᶜ hm.compl,aen] with t ht hs h <;>
      apply propext <;> change (_ ∉ _ ↔ _ ) <;> simp only [mem_compl_iff,mem_inter_iff] at * <;> tauto
  have cl {S B : Set ℝ} (ho : IsOpen S) (h : S =ᵐ[volume] B) : closure S = esupp B := by
    rw [es_eq,← Measure.restrict_congr_set h]; apply Subset.antisymm
    · apply closure_minimal _ Measure.isClosed_support
      simpa only [ho.interior_eq,Measure.support_eq_univ,inter_univ] using (Measure.interior_inter_support (μ := (volume:Measure ℝ)) (s := S))
    · exact fun t ht => (Measure.support_restrict_subset ht).1
  have hab : (fun t => t+sixth) ⁻¹' A =ᵐ[volume] Aᶜ := hf.mono fun t ht => propext ht
  have hba : (fun t => t+sixth) ⁻¹' Aᶜ =ᵐ[volume] A := hf.mono fun t ht => propext (show t+sixth ∉ A ↔ t ∈ A by simpa using not_congr ht)
  have hall : esupp A ∪ esupp Aᶜ = univ := by rw [es_eq,es_eq,← Measure.support_add,Measure.restrict_add_restrict_compl hm,Measure.support_eq_univ]
  let s : Pure := {pos := P, neg := N,pos_open := op _,neg_open := op _,disjoint_sets := disjoint_left.mpr (fun t hp hn => by
                     have ht : t ∈ esupp A ∪ esupp Aᶜ := hall ▸ mem_univ t; exact ht.elim hn hp),
                   flip_pos := fun x => not_congr (es_shift hm.compl hba x),flip_neg := fun x => not_congr (es_shift hm hab x),
                   pos_eq := by exact congrArg (fun S : Set ℝ => Sᶜ) (cl (op A) ae.2).symm,neg_eq := by exact congrArg (fun S : Set ℝ => Sᶜ) (cl (op Aᶜ) ae.1).symm}
  refine ⟨s,?_,ae.1.mono (fun t h => (iff_of_eq h).mp),ae.2.mono (fun t h => (iff_of_eq h).mp)⟩
  ext t; change ¬(t ∉ esupp Aᶜ ∨ t ∉ esupp A) ↔ _; simp [and_comm]

lemma irrational_kappa : Irrational (sharpKappa/(2*Real.pi)) := by
  by_contra h; obtain ⟨q,hq⟩ := exists_rat_of_not_irrational h
  have hk := (div_eq_iff (by positivity : (2*Real.pi)≠0)).mp hq
  have hc : Real.cos (2*sharpKappa)=5/6 := by simpa [eta] using congrArg Complex.re ph_2k
  have H := niven (θ := 2*sharpKappa) ⟨4*q,by push_cast; rw [hk]; ring⟩ ⟨(5/6:ℚ),by norm_cast; simpa using hc⟩
  rw [hc] at H; norm_num at H

end Sharp

theorem sharp_actual_rotations {A : Set ℝ} (hm : MeasurableSet A) (hf : flip A)
    (hnull : volume (esupp A ∩ esupp Aᶜ)=0) {x : ℝ} (hx : x ∈ esupp A ∩ esupp Aᶜ)
    (hi : ∃ r>0, ∀ y ∈ Metric.ball x r, y ∈ esupp A ∩ esupp Aᶜ → y=x)
    (h1 : x+sharpKappa ∉ esupp A ∩ esupp Aᶜ) (h2 : x+2*sharpKappa ∉ esupp A ∩ esupp Aᶜ) :
    ∃ F : Finset ℂ, (∀ c, ¬ProperThree (F:Set ℂ) c) ∧ ∃ᵐ θ : ℝ, ∀ z ∈ F, phase θ*z ∈ atomMask A Aᶜ ∩ angleDiff A := by
  obtain ⟨s,hs,hp,hn⟩ := Sharp.pure_realization hm hf hnull
  rw [← hs] at hx hi h1 h2; exact sharp_finite_rotations hx hi h1 h2 hf hp hn

end
end HNSel
