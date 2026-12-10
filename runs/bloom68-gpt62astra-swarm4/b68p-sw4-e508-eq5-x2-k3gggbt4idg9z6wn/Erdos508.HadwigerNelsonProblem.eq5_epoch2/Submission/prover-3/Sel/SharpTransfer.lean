import Submission.Sel.Sharp

/-! Finite certificates and transfer from pure arcs to true measurable phase
representatives, even if the mask is not open at the origin. Only a common
rotation is used, so this transfer needs no estimate for planar inverse phases. -/
namespace HNSel
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

lemma finite_obstruction (U : Set ℂ) (hU : ∀ c, ¬ProperThree U c) :
    ∃ F : Finset ℂ, (F:Set ℂ) ⊆ U ∧ ∀ c, ¬ProperThree (F:Set ℂ) c := by
  classical
  by_contra! H
  let good (F : Finset ℂ) := {c : ℂ → Fin 3 | ProperThree ((F:Set ℂ) ∩ U) c}
  have hne (F : Finset ℂ) : (good F).Nonempty := by
    obtain ⟨c,h⟩ := H (F.filter (· ∈ U)) (fun z hz => (Finset.mem_filter.mp hz).2)
    exact ⟨c,fun _ hx _ hy he => h (Finset.mem_filter.mpr hx) (Finset.mem_filter.mpr hy) he⟩
  have hclosed (F : Finset ℂ) : IsClosed (good F) := by
    dsimp [good,ProperThree]; simp only [ofPred_forall]; repeat apply isClosed_iInter; intro
    rename_i x hx y hy he
    exact (isClosed_discrete (s := {p : Fin 3 × Fin 3 | p.1≠p.2})).preimage ((continuous_apply x).prodMk (continuous_apply y) : Continuous (fun c : ℂ → Fin 3 => (c x,c y)))
  have hdir : Directed (· ⊇ ·) good := fun A B => ⟨A∪B,fun _ hc _ hx _ hy h => hc ⟨Finset.mem_union_left _ hx.1,hx.2⟩ ⟨Finset.mem_union_left _ hy.1,hy.2⟩ h,
    fun _ hc _ hx _ hy h => hc ⟨Finset.mem_union_right _ hx.1,hx.2⟩ ⟨Finset.mem_union_right _ hy.1,hy.2⟩ h⟩
  obtain ⟨c,hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed good hdir hne (fun F => (hclosed F).isCompact) hclosed
  apply hU c; intro x hx y hy h
  have hxy := mem_iInter.mp hc ({x,y} : Finset ℂ)
  exact hxy ⟨by simp,hx⟩ ⟨by simp,hy⟩ h

/-- The actual difference mask, without requiring the antipodal relation pointwise. -/
def angleDiff (A : Set ℝ) : Set ℂ := {z | ∃ a ∈ A, ∃ b ∈ A, phase a-phase b=z}

lemma ae_pi_flip {A : Set ℝ} (hf : flip A) : ∀ᵐ t : ℝ, t+Real.pi ∈ A ↔ t ∉ A := by
  filter_upwards [hf,(measurePreserving_add_right volume sixth).quasiMeasurePreserving.ae hf,
    (measurePreserving_add_right volume (sixth+sixth)).quasiMeasurePreserving.ae hf] with t h h' h''
  change t+sixth+sixth ∈ A ↔ t+sixth ∉ A at h'
  change t+(sixth+sixth)+sixth ∈ A ↔ t+(sixth+sixth) ∉ A at h''
  rw [← add_assoc t, show t+sixth+sixth+sixth=t+Real.pi by dsimp [sixth]; ring,h',h] at h''; simpa using h''

theorem rotate_finite_to_actual {s : Pure} {A : Set ℝ} (hf : flip A)
    (hp : ∀ᵐ t, t ∈ s.pos → t ∈ A) (hn : ∀ᵐ t, t ∈ s.neg → t ∉ A)
    (F : Finset ℂ) (hF : (F:Set ℂ) ⊆ s.mask) :
    ∃ᵐ θ : ℝ, ∀ z ∈ F, phase θ*z ∈ atomMask A Aᶜ ∩ angleDiff A := by
  choose a ha d hd he using fun i : F => hF i.property
  let K := {θ : ℝ | ∀ i : F, θ+a i ∈ s.pos ∧ θ+d i ∈ s.neg}
  have hK : K ∈ 𝓝 0 := by
    apply eventually_all.mpr; intro i
    have tend (t : ℝ) : Tendsto (fun y : ℝ => y+t) (𝓝 0) (𝓝 t) := by simpa using (show Continuous (fun y : ℝ => y+t) by fun_prop).tendsto 0
    exact ((tend _).eventually (s.pos_open.mem_nhds (ha i))).and ((tend _).eventually (s.neg_open.mem_nhds (hd i)))
  have hreal : ∀ᵐ θ : ℝ, ∀ i : F, (θ+a i ∈ s.pos → θ+a i ∈ A) ∧ (θ+d i ∈ s.neg → θ+d i ∉ A) ∧ (θ+d i+Real.pi ∈ A ↔ θ+d i ∉ A) := by
    apply eventually_all.mpr; intro i
    exact ((measurePreserving_add_right volume _).quasiMeasurePreserving.ae hp).and ((measurePreserving_add_right volume _).quasiMeasurePreserving.ae (hn.and (ae_pi_flip hf)))
  have hfr : ∃ᵐ θ : ℝ, θ ∈ K := frequently_ae_iff.mpr (Measure.measure_pos_of_mem_nhds volume hK).ne'
  apply (hfr.and_eventually hreal).mono
  intro θ ⟨hθ,h⟩ z hz
  let i : F := ⟨z,hz⟩
  have H := h i; have H' := hθ i
  have h₀ := H.1 H'.1; have h₁ := H.2.1 H'.2
  have sum : phase (θ+a i)+phase (θ+d i)=phase θ*z := by rw [Sharp.ph_add,Sharp.ph_add,← mul_add,he]
  exact ⟨⟨_,h₀,_,h₁,sum⟩,⟨_,h₀,_,H.2.2.mpr h₁,by rw [Sharp.ph_add (θ+d i),Sharp.ph_pi]; simpa using sum⟩⟩

theorem sharp_finite_rotations {s : Pure} {x : ℝ} (hx : x ∈ s.border)
    (hi : ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ s.border → y=x)
    (h1 : x+sharpKappa ∉ s.border) (h2 : x+2*sharpKappa ∉ s.border)
    {A : Set ℝ} (hf : flip A) (hp : ∀ᵐ t, t ∈ s.pos → t ∈ A) (hn : ∀ᵐ t, t ∈ s.neg → t ∉ A) :
    ∃ F : Finset ℂ, (∀ c, ¬ProperThree (F:Set ℂ) c) ∧
      ∃ᵐ θ : ℝ, ∀ z ∈ F, phase θ*z ∈ atomMask A Aᶜ ∩ angleDiff A := by
  obtain ⟨F,hF,hc⟩ := finite_obstruction _ (no_three_sharp s x hx hi h1 h2)
  exact ⟨F,hc,rotate_finite_to_actual hf hp hn F hF⟩

end
end HNSel
