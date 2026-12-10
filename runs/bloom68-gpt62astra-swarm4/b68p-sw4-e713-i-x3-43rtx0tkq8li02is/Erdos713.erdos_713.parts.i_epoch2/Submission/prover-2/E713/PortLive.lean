import Submission.E713.PortLiveScale

/-! # Few macro-live pairs on trimmed hosts

The near-set constants need not be uniform in the threshold. First fix the
macro threshold and its degree bound, then the wedge-tail cutoff, and only
then the fine near threshold. No rate of wedge uniform integrability is used.
-/

open Filter SimpleGraph Finset
open scoped Classical BigOperators Topology
noncomputable section
namespace E713.Port

/-- On a trimmed sequence the number of macro-live ordered pairs is `o(n)`.
An eventual arc bound is the only host-exclusion input. All estimates may hold
merely eventually on the index filter. Isolated labels are allowed. -/
theorem live_tendsto_zero {I : Type*} {l : Filter I} {n : I → ℕ}
    (H : (i : I) → SimpleGraph (Fin (n i))) {L c C₀ R γ : ℝ}
    (hn : Tendsto n l atTop) (hL : 0 ≤ L) (hc : 0 < c) (hC : 0 ≤ C₀)
    (hher : ∀ᶠ i in l, HereditaryBound (H i) L)
    (hreg : ∀ᶠ i in l, SemiRegular (H i) (c*Real.sqrt (n i)) (C₀*Real.sqrt (n i)))
    (hArc : ∀ᶠ i in l, (arcCount (H i) : ℝ) ≤ R*(n i : ℝ)^(5/3:ℝ))
    (hnear : ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ᶠ i in l, ∀ v, (nearF (H i) v ⌈η*Real.sqrt (n i)⌉₊).card ≤ B)
    (hUI : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ᶠ i in l, (tailW (H i) T : ℝ) ≤ ε*(n i : ℝ)^2)
    (hγ : 0 < γ) :
    Tendsto (fun i => ((Live (H i) ⌈γ*Real.sqrt (n i)⌉₊ ⌈(Real.sqrt (n i))^(3/4:ℝ)⌉₊).card : ℝ)/(n i : ℝ))
      l (𝓝 0) := by
  classical
  let d (i : I) := Real.sqrt (n i)
  let α := γ^2*c/8
  have hα : 0 < α := by dsimp only [α]; positivity
  have hn' : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hd : Tendsto d l atTop := Real.tendsto_sqrt_atTop.comp hn'
  have hdq : Tendsto (fun i => d i^(1/4:ℝ)) l atTop := (tendsto_rpow_atTop (by norm_num)).comp hd
  have hd3 : Tendsto (fun i => d i^(3/4:ℝ)) l atTop := (tendsto_rpow_atTop (by norm_num)).comp hd
  have hn3 : Tendsto (fun i => (n i:ℝ)^(1/3:ℝ)) l atTop := (tendsto_rpow_atTop (by norm_num)).comp hn'
  obtain ⟨B,hB⟩ := hnear γ hγ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let τ := α*ε/(4*(C₀*B+1))
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτb : C₀*B*τ ≤ α*ε/4 := by
    have h : (C₀*B+1)*τ = α*ε/4 := by dsimp only [τ]; field_simp [show C₀*B+1 ≠ 0 by positivity]
    linarith
  obtain ⟨s,hs⟩ := hUI τ hτ
  let m : ℝ := LiveProof.M
  have hm : 0 < m := by norm_num [m,LiveProof.M,taboo]
  let θ := α*ε/(4*(s*m*B+1))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hθb : s*(m*B*θ) ≤ α*ε/4 := by
    have h : (s*m*B+1)*θ = α*ε/4 := by dsimp only [θ]; field_simp [show s*m*B+1 ≠ 0 by positivity]
    linarith
  obtain ⟨Q,hQ⟩ := hnear θ hθ
  let Z := L*(2*C₀)*Real.sqrt (2*C₀)*(4*m)
  have he : Tendsto (fun i => C₀*B*τ + s*(m*B*(θ+3/d i+Z/d i^(1/4:ℝ)) + R*B*C₀/(n i:ℝ)^(1/3:ℝ))) l
      (𝓝 (C₀*B*τ+s*(m*B*θ))) := by
    simpa only [add_zero] using (((((hd.const_div_atTop 3).const_add θ).add
      (hdq.const_div_atTop Z)).const_mul (m*B)).add (hn3.const_div_atTop (R*B*C₀))).const_mul
      (s:ℝ) |>.const_add (C₀*B*τ)
  have he' := he.eventually_lt_const ((add_le_add hτb hθb).trans_lt
    (show α*ε/4+α*ε/4 < α*ε by linarith only [mul_pos hα hε]))
  have hcut := (hd.const_mul_atTop hγ).eventually_ge_atTop (106*((Q:ℝ)+1))
  have hdeg := (hd.const_mul_atTop (mul_pos hγ hc)).eventually_ge_atTop (8*C₀)
  have hpin := hd3.eventually_gt_atTop (4*m)
  filter_upwards [hn.eventually_gt_atTop 0,hher,hreg,hArc,hB,hs,hQ,hcut,hdeg,hpin,he']
    with i hni hher' hreg' hArc' hB' htail hQ' hcut' hdeg' hpin' heval
  change 106*((Q:ℝ)+1) ≤ γ*d i at hcut'
  change 8*C₀ ≤ γ*c*d i at hdeg'
  have h := live_budget_sqrt_order (H i) s B Q (γ := γ) (θ := θ) (by simpa only [Fintype.card_fin] using hni)
    hγ hθ.le hc hC hL (by simpa only [Fintype.card_fin] using hreg') hher'
    (by simpa only [Fintype.card_fin] using hArc') (by simpa only [Fintype.card_fin] using hB')
    (by simpa only [Fintype.card_fin] using hQ') (by rw [Fintype.card_fin]; change _ ≤ γ*d i/2; linarith)
    (by rw [Fintype.card_fin]; change _ ≤ γ*c*d i/4; linarith) (by simpa only [Fintype.card_fin] using hpin')
  simp only [Fintype.card_fin] at h
  let r := ((Live (H i) ⌈γ*d i⌉₊ ⌈d i^(3/4:ℝ)⌉₊).card : ℝ)/(n i : ℝ)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  change α*r ≤ C₀*B*(tailW (H i) s/(n i : ℝ)^2) + s*(m*B*(θ+3/d i+Z/d i^(1/4:ℝ)) + R*B*C₀/(n i:ℝ)^(1/3:ℝ)) at h
  have hnpos : 0 < (n i : ℝ) := by exact_mod_cast hni
  have htail' := (div_le_iff₀ (sq_pos_of_pos hnpos)).mpr htail
  have hsmall : α*r < α*ε := lt_of_le_of_lt (h.trans (add_le_add
    (mul_le_mul_of_nonneg_left htail' (show 0 ≤ C₀*B by positivity)) le_rfl)) heval
  change dist r 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hr]
  exact lt_of_mul_lt_mul_left hsmall hα.le

/-- Numerator/denominator little-o form of `live_tendsto_zero`. -/
theorem live_isLittleO {I : Type*} {l : Filter I} {n : I → ℕ}
    (H : (i : I) → SimpleGraph (Fin (n i))) {L c C₀ R γ : ℝ}
    (hn : Tendsto n l atTop) (hL : 0 ≤ L) (hc : 0 < c) (hC : 0 ≤ C₀)
    (hher : ∀ᶠ i in l, HereditaryBound (H i) L)
    (hreg : ∀ᶠ i in l, SemiRegular (H i) (c*Real.sqrt (n i)) (C₀*Real.sqrt (n i)))
    (hArc : ∀ᶠ i in l, (arcCount (H i) : ℝ) ≤ R*(n i : ℝ)^(5/3:ℝ))
    (hnear : ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ᶠ i in l, ∀ v, (nearF (H i) v ⌈η*Real.sqrt (n i)⌉₊).card ≤ B)
    (hUI : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ᶠ i in l, (tailW (H i) T : ℝ) ≤ ε*(n i : ℝ)^2)
    (hγ : 0 < γ) :
    Asymptotics.IsLittleO l (fun i => ((Live (H i) ⌈γ*Real.sqrt (n i)⌉₊ ⌈(Real.sqrt (n i))^(3/4:ℝ)⌉₊).card : ℝ))
      (fun i => (n i : ℝ)) := by
  apply Asymptotics.isLittleO_of_tendsto' _ (live_tendsto_zero H hn hL hc hC hher hreg hArc hnear hUI hγ)
  filter_upwards [hn.eventually_gt_atTop 0] with i h
  exact fun he => (show (n i : ℝ) ≠ 0 by positivity) he |>.elim

end E713.Port
