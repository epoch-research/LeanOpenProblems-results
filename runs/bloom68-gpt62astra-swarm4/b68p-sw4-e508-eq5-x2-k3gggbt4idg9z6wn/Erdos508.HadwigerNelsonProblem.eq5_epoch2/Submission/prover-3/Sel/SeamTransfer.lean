import Submission.Sel.SeamCompletion

/-! The opposite shifted signs give an obstruction directly. For equal shifted
signs the forbidden three open tests upgrade to a transfer **into the open
opposite sign**, uniformly over nearby mixed centers. -/
namespace HNSel.Seam
open Sharp Set Filter Metric
open scoped Topology
noncomputable section

abbrev p1 := markShift 0
abbrev p2 := markShift 1
abbrev p3 := markShift 2

/-- The raw local exclusion, in the three named macro coordinates. -/
theorem three_tests {s : Pure} {x : ℝ} {d₁ d₂ : Bool} {col : ℂ → Fin 3}
    (h₁ : x+sharpKappa ∈ arc s d₁) (h₂ : x+2*sharpKappa ∈ arc s d₂) (hc : ProperThree s.mask col) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), p.1 ∈ s.border →
      p.1+p1 p.2 ∈ arc s d₂ → p.1+p2 p.2 ∈ arc s (!d₂) → p.1+p3 p.2 ∉ arc s d₁ := by
  filter_upwards [seam_obstruction h₁ h₂] with p hp hy h l k
  exact hp hy (fun i => by fin_cases i <;> assumption) col hc

/-- With oppositely signed translates, one of the three-test seams succeeds. -/
theorem opposite {s : Pure} {x : ℝ} {b : Bool} (hx : x ∈ s.border)
    (h₁ : x+sharpKappa ∈ arc s (!b)) (h₂ : x+2*sharpKappa ∈ arc s b) (col : ℂ → Fin 3) :
    ¬ProperThree s.mask col := by
  intro hc
  obtain ⟨A,hA,V,hV,ht⟩ := eventually_prod_iff.mp (nhds_prod_eq (x := x) (y := (0:ℝ)) ▸ three_tests h₁ h₂ hc)
  obtain ⟨y,hy,e,hg⟩ := gap_near hx b hA
  obtain ⟨hh,hl,hk⟩ := velocity_sign
  obtain ⟨u,⟨h,_,l,k⟩,hv⟩ := ((pin hg markShift velocity mark_zero mark_deriv hh hl (hl.trans hk)).and_eventually hV).exists
  exact ht hy hv hg.mixed h l k

/-- A uniform open predicate remains valid on a product of open neighborhoods. -/
lemma open_rect {x : ℝ} {P : ℝ × ℝ → Prop} (h : ∀ᶠ p in 𝓝 (x,0), P p) :
    ∃ U V : Set ℝ, IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ ∀ y ∈ U, ∀ t ∈ V, P (y,t) := by
  rw [nhds_prod_eq] at h
  obtain ⟨A,hA,B,hB,hAB⟩ := eventually_prod_iff.mp h
  obtain ⟨u,hu,hu',hx⟩ := _root_.mem_nhds_iff.mp hA
  obtain ⟨v,hv,hv',hv0⟩ := _root_.mem_nhds_iff.mp hB
  exact ⟨u,v,hu',hx,hv',hv0,fun _ hy _ ht => hAB (hu hy) (hv ht)⟩

/-- Each of the three marks is an open coordinate throughout a neighborhood of zero. -/
lemma mark_open_germ (i : Fin 3) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y : ℝ,
    map (fun u => y+markShift i u) (𝓝 t) = 𝓝 (y+markShift i t) := by
  have smooth := mark_smooth i
  have cv : ContinuousAt (deriv (markShift i)) 0 := (smooth.derivWithin (m := 1) (by norm_num)).continuousAt
  have hn : deriv (markShift i) 0 ≠ 0 := by
    rw [(mark_deriv i).hasDerivAt.deriv]
    fin_cases i <;> first | exact velocity_sign.1.ne | exact velocity_sign.2.1.ne' | exact (velocity_sign.2.1.trans velocity_sign.2.2).ne' 
  filter_upwards [cv.eventually_ne hn,smooth.eventually (by decide)] with t dv ht y
  exact ((ht.hasStrictDerivAt (by norm_num)).const_add y).map_nhds_eq dv

/-- All three local transfer rules: if the other two marked tests hold, the
remaining marked angle lies in the **open opposite** of its prescribed sign. -/
theorem coordinate_rules {s : Pure} {x : ℝ} {d₁ d₂ : Bool} {col : ℂ → Fin 3}
    (h₁ : x+sharpKappa ∈ arc s d₁) (h₂ : x+2*sharpKappa ∈ arc s d₂) (hc : ProperThree s.mask col) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), p.1 ∈ s.border → ∀ i,
      (∀ j, j ≠ i → p.1+markShift j p.2 ∈ arc s (testBit d₁ d₂ j)) →
      p.1+markShift i p.2 ∈ arc s (!(testBit d₁ d₂ i)) := by
  obtain ⟨U,V,hU,hUx,hV,hV0,R⟩ := open_rect (seam_obstruction h₁ h₂)
  have hC : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, ContinuousAt (markShift j) t :=
    eventually_all.mpr fun j => ((mark_smooth j).eventually (by decide)).mono fun _ h => h.continuousAt
  have hU' := (continuous_fst.tendsto (x,(0:ℝ))).eventually (hU.mem_nhds hUx)
  have hO := (continuous_snd.tendsto (x,(0:ℝ))).eventually (Filter.Eventually.and (hV.mem_nhds hV0) (hC.and (eventually_all.mpr mark_open_germ)))
  filter_upwards [hU',hO] with ⟨y,t⟩ hy ⟨ht,cj,op⟩ hm i hp
  rw [arc_compl]; intro hcl
  have freq := mem_closure_iff_frequently.mp hcl
  rw [← op i y,frequently_map] at freq
  have hold : ∀ᶠ v in 𝓝 t, ∀ j, j≠i → y+markShift j v ∈ arc s (testBit d₁ d₂ j) := by
    apply eventually_all.mpr; intro j
    by_cases h : j=i
    · exact .of_forall fun _ he => (he h).elim
    · exact ((continuousAt_const.add (cj j)).eventually_mem ((arc_open s _).mem_nhds (hp j h))).mono fun _ hh _ => hh
  obtain ⟨v,hi,hv,all⟩ := (freq.and_eventually (Filter.Eventually.and (hV.mem_nhds ht) hold)).exists
  exact R y hy v hv hm (fun j => by by_cases he : j=i; exact he ▸ hi; exact all j he) col hc

/-- No assumption about porosity or representative values. The conclusion is
membership of the actual open sign, not just nonmembership of the other sign. -/
theorem pure_transfer {s : Pure} {x : ℝ} {d₁ d₂ : Bool} {col : ℂ → Fin 3}
    (h₁ : x+sharpKappa ∈ arc s d₁) (h₂ : x+2*sharpKappa ∈ arc s d₂) (hc : ProperThree s.mask col) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), p.1 ∈ s.border →
      p.1+p1 p.2 ∈ arc s d₂ → p.1+p2 p.2 ∈ arc s (!d₂) → p.1+p3 p.2 ∈ arc s (!d₁) := by
  filter_upwards [coordinate_rules h₁ h₂ hc] with p h hy h1 h2
  apply h hy 2
  intro j hj; fin_cases j <;> first | exact h1 | exact h2 | exact (hj rfl).elim

end
end HNSel.Seam
