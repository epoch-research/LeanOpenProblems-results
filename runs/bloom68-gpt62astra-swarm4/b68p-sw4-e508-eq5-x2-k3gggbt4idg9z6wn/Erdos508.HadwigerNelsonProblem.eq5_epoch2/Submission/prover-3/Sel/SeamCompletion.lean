import Submission.Sel.SeamGap
import Submission.Sel.SeamMarks
import Submission.Sel.SeamMicro

/-! Exact completion of the four lattice sites at a mixed seam. -/
namespace HNSel.Seam
open Sharp Set Filter Metric ComplexConjugate
open scoped Topology
noncomputable section

def partnerBit (b : Bool) (i : Fin 3) := if i=0 then !b else b
lemma j_arc {s : Pure} {x : ℝ} {b : Bool} (hx : x ∈ arc s b) (i : Fin 3) :
    x+jAng i ∈ arc s (partnerBit b i) := by
  fin_cases i
  · exact (arc_pi s b x).mpr hx
  · exact (even_step s b x).mpr hx
  · exact (sub_even s b x).mpr hx

lemma moving_arc {s : Pure} {x : ℝ} {b : Bool} (hx : x ∈ arc s b) (σ : ℝ) :
    x+movingAngle σ ∈ arc s (!b) ∧ x-movingAngle σ ∈ arc s (!b) := by
  by_cases h : σ<0 <;> simp [movingAngle,h,← sub_eq_add_neg] <;>
    exact ⟨by first | exact (sub_step ..).mpr hx | exact (arc_step ..).mpr hx,
      by first | exact (sub_step ..).mpr hx | exact (arc_step ..).mpr hx⟩

/-- Four-site completion at a coarse pure-gap endpoint. First pin the H phase
with the held coordinate at the endpoint. Once H,P,Q are in the *interior* of
the mask, sample the held coordinate in the exterior open sign as close as
necessary. This order avoids any lower bound on gap widths. -/
theorem micro_complete {s : Pure} {b : Bool} {c e σ : ℝ} (hg : Gap s b c e)
    (hn : σ ≠ 0) (hs : |σ| < sixth) (ht : c+σ ∈ arc s b) {W : Set ℂ} (hW : W ∈ 𝓝 (phase c)) :
    ∃ q ∈ W, q ∈ interior s.mask ∧ ∀ i, q + phase (c+σ)*phase (jAng i) ∈ interior s.mask := by
  obtain ⟨f,g,hz,hd,hfg⟩ := micro_chart hn hs
  obtain ⟨_,vH,vP,vQ⟩ := micro_sign hn hs
  let a := movingAngle σ
  let q (u v : ℝ) := phase c * splitMiddle a u v
  let j (i : Fin 3) := phase (c+σ)*phase (jAng i)
  have qc (u : ℝ) : Continuous (q u) := by dsimp [q,splitMiddle]; fun_prop
  have qu : Tendsto (fun u => q u 0) (𝓝 0) (𝓝 (phase c)) := by
    have h : Continuous (fun u => q u 0) := by dsimp [q,splitMiddle]; fun_prop
    simpa [q,a,split_zero] using h.tendsto 0
  let D (u v : ℝ) := det (phase (c+u+a)) (phase (c+v-a))
  have dcont : Continuous (fun p : ℝ × ℝ => D p.1 p.2) := by unfold D det; fun_prop
  have d0 : D 0 0 ≠ 0 := by
    change det (phase (c+0+a)) (phase (c+0-a)) ≠ 0; rw [det_ph]; simp only [add_zero]
    have pi := Real.pi_pos
    by_cases h : σ<0
    · apply ne_of_gt; apply Real.sin_pos_of_pos_of_lt_pi <;> simp [a,movingAngle,h,sixth] <;> linarith
    · apply ne_of_lt; apply Real.sin_neg_of_neg_of_neg_pi_lt <;> simp [a,movingAngle,h,sixth] <;> linarith
  have du : ∀ᶠ u in 𝓝 (0:ℝ), D u 0 ≠ 0 := (dcont.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually_ne d0
  have T (i) : Tendsto (fun u => c+g i u) (𝓝 0) (𝓝 (c+σ+jAng i)) := by
    rw [add_assoc,← (hz i).2]; exact tendsto_const_nhds.add (hd i).2.tendsto
  have hj : ∀ᶠ u in 𝓝 (0:ℝ), ∀ i, c+g i u ∈ arc s (partnerBit b i) :=
    eventually_all.mpr fun i => (T i).eventually ((arc_open s _).mem_nhds (j_arc ht i))
  obtain ⟨u,⟨hH,hu,hP,hQ⟩,huW,hj,hfg,du⟩ := ((pin hg f _ (fun i => (hz i).1) (fun i => (hd i).1) vH vP vQ).and_eventually
    ((qu.eventually (eventually_mem_nhds_iff.mpr hW)).and (hj.and (hfg.and du)))).exists
  have hm (i) : c+f i u ∈ arc s (!(partnerBit b i)) := by
    fin_cases i
    · change c+f 0 u ∈ arc s (!!b); simpa using hH
    · exact hP
    · exact hQ
  have inJ (i) : q u 0+j i ∈ interior s.mask := by
    have hdet : det (phase (c+g i u)) (phase (c+f i u)) ≠ 0 := by
      rw [det_swap]; apply neg_ne_zero.mpr; rw [det_ph,add_sub_add_left_eq_sub]; rw [← det_ph]; exact (hfg i).2
    have H := inner_regular (hj i) (hm i) hdet
    rw [ph_add,ph_add,← mul_add,add_comm (phase (g i u)),(hfg i).1,mul_add,ph_add σ,← mul_assoc,← ph_add] at H
    exact H
  let B := {v | D u v ≠ 0 ∧ q u v ∈ W ∧ ∀ i, q u v+j i ∈ interior s.mask}
  have hb : B ∈ 𝓝 (0:ℝ) := by
    apply inter_mem ((dcont.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually_ne du)
    apply inter_mem ((qc u).continuousAt.eventually_mem huW)
    exact eventually_all.mpr fun i => ((qc u).add_const (j i)).continuousAt.eventually_mem (isOpen_interior.mem_nhds (inJ i))
  have freq : ∃ᶠ v in 𝓝 (0:ℝ), c+v ∈ arc s b := by
    rw [← frequently_map,show map (fun v : ℝ => c+v) (𝓝 0)=𝓝 c by simp]
    exact mem_closure_iff_frequently.mp (border_closure hg.mixed b)
  obtain ⟨v,hv,hdv,hq,hJ⟩ := (freq.and_eventually hb).exists
  refine ⟨q u v,hq,?_,hJ⟩
  have hm₁ : c+u+a ∈ arc s b := by simpa using (moving_arc hu σ).1
  have hm₂ : c+v-a ∈ arc s (!b) := (moving_arc hv σ).2
  have H := inner_regular hm₁ hm₂ hdv
  convert H using 1; unfold q splitMiddle; rw [sub_eq_add_neg,ph_add,ph_add,ph_add,ph_add,mul_add]; ring

/-- The near-optimal coarse pose need not have a pure rotation angle or an
endpoint center. Both are chosen here, keeping any prescribed open pose test. -/
theorem complete {s : Pure} {y t : ℝ} (hy : y ∈ s.border) (hs : |t-y| < sixth)
    {O : Set (ℂ × ℝ)} (hO : IsOpen O) (ho : (phase y,t) ∈ O) :
    ∃ q t', (q,t') ∈ O ∧ q ∈ interior s.mask ∧ ∀ i, q+phase t'*phase (jAng i) ∈ interior s.mask := by
  have hsmall : ∀ᶠ t' in 𝓝 t, |t'-y| < sixth :=
    ((show Continuous (fun t' : ℝ => t'-y) by fun_prop).abs.continuousAt).eventually_lt continuousAt_const hs
  have hw : ∀ᶠ t' in 𝓝 t, (phase y,t') ∈ O :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually_mem (hO.mem_nhds ho)
  have freq := (mem_closure_iff_frequently.mp ((good_dense s) t))
  obtain ⟨t',ht',hsmall,hw,hn⟩ := (freq.and_eventually (hsmall.and (hw.and (show ∀ᶠ t' in 𝓝 t, t' ∈ s.borderᶜ → t'≠y from .of_forall fun _ hg h => hg (h ▸ hy))))).exists
  have hne := hn ht'
  obtain ⟨b,hb⟩ := pure_of_good ht'
  have smallC : ∀ᶠ c in 𝓝 y, |t'-c|<sixth := by
    exact (continuous_const.sub continuous_id).abs.continuousAt.eventually_lt continuousAt_const hsmall
  have inC : ∀ᶠ c in 𝓝 y, (phase c,t') ∈ O :=
    (ph_cont.prodMk continuous_const).continuousAt.eventually_mem (hO.mem_nhds hw)
  obtain ⟨c,⟨hsc,hoc,hnc⟩,e,hg⟩ := gap_near hy b (smallC.and (inC.and (eventually_ne_nhds hne.symm)))
  let W := {q : ℂ | (q,t') ∈ O}
  have hWo : IsOpen W := hO.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨q,hq,hm,hj⟩ := micro_complete hg (sub_ne_zero.mpr hnc.symm) hsc (by simpa using hb) (hWo.mem_nhds hoc)
  exact ⟨q,t',hq,hm,by simpa using hj⟩

/-- Mixed-center three-test certificate: all seven vertices move by one isometry. -/
theorem seam_pose {s : Pure} {x : ℝ} {d₁ d₂ : Bool}
    (h₁ : x+sharpKappa ∈ arc s d₁) (h₂ : x+2*sharpKappa ∈ arc s d₂) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), p.1 ∈ s.border →
      (∀ i, p.1+markShift i p.2 ∈ arc s (testBit d₁ d₂ i)) →
      ∃ (q : ℂ) (t : ℝ), q ∈ interior s.mask ∧ (∀ i, q+phase t*phase (jAng i) ∈ interior s.mask) ∧
        ∀ i, q+phase t*arm i ∈ interior s.mask := by
  have hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), |p.2|<sixth :=
    continuous_snd.abs.continuousAt.eventually_lt continuousAt_const (by simp only [abs_zero]; unfold sixth; positivity)
  filter_upwards [remote_tests h₁ h₂,hs] with ⟨y,τ⟩ hr ht hy htest
  let O := {p : ℂ × ℝ | ∀ i, p.1+phase p.2*arm i ∈ interior s.mask}
  have hO : IsOpen O := by
    simp only [O,Set.ofPred_forall]; change IsOpen (⋂ i : Fin 3, {p : ℂ × ℝ | p.1+phase p.2*arm i ∈ interior s.mask})
    exact isOpen_iInter_of_finite fun i => isOpen_interior.preimage (by fun_prop)
  obtain ⟨q,t',ho,hq,hj⟩ := complete hy (t := y+τ) (by simpa using ht) hO (show (phase y,y+τ)∈O from fun i => hr i (htest i))
  exact ⟨q,t',hq,hj,ho⟩

theorem seam_obstruction {s : Pure} {x : ℝ} {d₁ d₂ : Bool}
    (h₁ : x+sharpKappa ∈ arc s d₁) (h₂ : x+2*sharpKappa ∈ arc s d₂) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), p.1 ∈ s.border →
      (∀ i, p.1+markShift i p.2 ∈ arc s (testBit d₁ d₂ i)) → ∀ c, ¬ProperThree s.mask c := by
  filter_upwards [seam_pose h₁ h₂] with p hp hy ht col
  obtain ⟨q,t,hq,hj,ha⟩ := hp hy ht
  exact spindle q t (interior_subset hq) (fun i => interior_subset (hj i)) (fun i => interior_subset (ha i)) col

end
end HNSel.Seam
