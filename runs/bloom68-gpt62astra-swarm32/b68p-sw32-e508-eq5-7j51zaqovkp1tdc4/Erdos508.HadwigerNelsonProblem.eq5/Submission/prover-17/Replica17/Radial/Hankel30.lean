import Submission.Replica17.Radial.Covariant12

/-! # Explicit local square-root Hankel kernel gates -/

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Hankel30

/-- Continuous tent, positive exactly on (0,N), zero elsewhere. -/
noncomputable def gate (N t : ℝ) : ℝ := max (min t (N-t)) 0

@[continuity, fun_prop] lemma gate_cont (N : ℝ) : Continuous (gate N) :=
  (continuous_id.min (continuous_const.sub continuous_id)).max continuous_const

lemma gate_nonneg (N t : ℝ) : 0 ≤ gate N t := le_max_right ..

lemma gate_pos {N t : ℝ} : 0 < gate N t ↔ 0 < t ∧ t < N := by simp [gate]

lemma gate_bd {N : ℝ} (hN : 0 ≤ N) (t : ℝ) : gate N t ≤ N := by
  unfold gate; apply max_le _ hN
  by_cases h : t ≤ N
  · exact (min_le_left ..).trans h
  · exact (min_le_right ..).trans (by linarith)

lemma gate_eq_zero {N t : ℝ} (h : t ∉ Ioo 0 N) : gate N t = 0 :=
  le_antisymm (le_of_not_gt (fun hh => h (gate_pos.mp hh))) (gate_nonneg ..)

lemma gate_hs (N : ℝ) : HasCompactSupport (gate N) := HasCompactSupport.intro (K := Icc 0 N)
  isCompact_Icc fun _ h => gate_eq_zero (fun hi => h ⟨hi.1.le,hi.2.le⟩)

lemma gate_opp_hs (N : ℝ) : HasCompactSupport (fun t => gate N (-t)) :=
  HasCompactSupport.intro (K := Icc (-N) 0) isCompact_Icc fun _ h => gate_eq_zero (by
    rintro ⟨ha,hb⟩; exact h ⟨by linarith,by linarith⟩)

/-- Autoconvolution of the gate. -/
noncomputable def bump (N s : ℝ) := ∫ t : ℝ, gate N (t+s) * gate N (-t)

lemma bump_cont {N : ℝ} (hN : 0 ≤ N) : Continuous (bump N) := by
  unfold bump
  apply continuous_of_dominated (bound := fun t => N * gate N (-t))
  · intro s; fun_prop
  · intro s; refine .of_forall fun t => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gate_nonneg ..) (gate_nonneg ..))]
    exact mul_le_mul_of_nonneg_right (gate_bd hN _) (gate_nonneg ..)
  · have hc : Continuous (fun t => gate N (-t)) := (gate_cont N).comp continuous_neg
    exact (hc.integrable_of_hasCompactSupport (gate_opp_hs N)).const_mul _
  · exact .of_forall fun _ => by fun_prop

lemma bump_pos {N s : ℝ} (hs : 0 < s) (hN : s < 2*N) : 0 < bump N s := by
  unfold bump
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := -(s/2))
  · fun_prop
  · exact (gate_opp_hs N).mul_left
  · intro t; exact mul_nonneg (gate_nonneg ..) (gate_nonneg ..)
  · exact mul_ne_zero (ne_of_gt (gate_pos.mpr ⟨by linarith,by linarith⟩)) (ne_of_gt (gate_pos.mpr ⟨by linarith,by linarith⟩))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Two perpendicular real-axis sections generating the squared-radius coefficient. -/
noncomputable def left (N : ℝ) (V : ℂ → H) (x : ℝ) := gate N x • V (Real.sqrt x : ℂ)
noncomputable def right (N : ℝ) (V : ℂ → H) (x : ℝ) := gate N (-x) • V (Complex.I * (Real.sqrt (-x) : ℂ))

private lemma nV (V : ℂ→H) (F : ℝ→ℝ) (hv : ∀ x y : ℂ, inner ℝ (V x) (V y) = F ‖x-y‖) (z : ℂ) :
    ‖V z‖ = ‖V 0‖ := by
  have hz := hv z z
  have h0 := hv 0 0
  simp only [real_inner_self_eq_norm_sq,sub_self,norm_zero] at hz h0
  nlinarith [norm_nonneg (V z),norm_nonneg (V 0)]

lemma left_nice {N : ℝ} (hN : 0 ≤ N) (V : ℂ→H) (F : ℝ→ℝ) (hv : ∀ x y : ℂ, inner ℝ (V x) (V y) = F ‖x-y‖) :
    HasCompactSupport (left N V) ∧ ∃ C : ℝ, ∀ t, ‖left N V t‖ ≤ C := by
  refine ⟨(gate_hs N).smul_right,N*‖V 0‖,fun t => ?_⟩
  dsimp [left]; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (gate_nonneg ..),nV V F hv]
  exact mul_le_mul_of_nonneg_right (gate_bd hN _) (norm_nonneg _)

lemma right_nice {N : ℝ} (hN : 0 ≤ N) (V : ℂ→H) (F : ℝ→ℝ) (hv : ∀ x y : ℂ, inner ℝ (V x) (V y) = F ‖x-y‖) :
    HasCompactSupport (right N V) ∧ ∃ C : ℝ, ∀ t, ‖right N V t‖ ≤ C := by
  refine ⟨(gate_opp_hs N).smul_right,N*‖V 0‖,fun t => ?_⟩
  dsimp [right]; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (gate_nonneg ..),nV V F hv]
  exact mul_le_mul_of_nonneg_right (gate_bd hN _) (norm_nonneg _)

private lemma norm_rad {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖(Real.sqrt a : ℂ) - Complex.I * (Real.sqrt b : ℂ)‖ = Real.sqrt (a+b) := by
  have h := Complex.sq_norm ((Real.sqrt a : ℂ) - Complex.I * (Real.sqrt b : ℂ))
  rw [Complex.normSq_apply] at h
  simp [Complex.mul_re,Complex.mul_im] at h
  rw [show a+b = ‖(Real.sqrt a : ℂ) - Complex.I * (Real.sqrt b : ℂ)‖^2 by nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb],
    Real.sqrt_sq (norm_nonneg _)]

lemma inner_shift (N : ℝ) (V : ℂ→H) (F : ℝ→ℝ) (hv : ∀ x y : ℂ, inner ℝ (V x) (V y) = F ‖x-y‖) (s t : ℝ) :
    inner ℝ (left N V (t+s)) (right N V t) = (gate N (t+s) * gate N (-t)) * F (Real.sqrt s) := by
  unfold left right
  rw [real_inner_smul_left,real_inner_smul_right,hv]
  by_cases h : t+s ∈ Ioo 0 N
  · by_cases h' : -t ∈ Ioo 0 N
    · rw [norm_rad h.1.le h'.1.le,show t+s + -t = s by ring]; ring
    · simp [gate_eq_zero h']
  · simp [gate_eq_zero h]

private lemma gateproduct_local (N s : ℝ) (hN : 0 ≤ N) :
    AffineInt12.Local (fun t => gate N (t+s) * gate N (-t)) := by
  refine ⟨N,N*N,hN,by positivity,fun t => ?_,fun t ht => ?_⟩
  · rw [abs_of_nonneg (mul_nonneg (gate_nonneg ..) (gate_nonneg ..))]
    exact mul_le_mul (gate_bd hN _) (gate_bd hN _) (gate_nonneg ..) hN
  · change gate N (t+s) * gate N (-t) = 0
    rw [gate_eq_zero (N := N) (t := -t) (by
      rintro ⟨ha,hb⟩; rw [abs_of_neg (by linarith : t < 0)] at ht; linarith),mul_zero]

/-- The coefficient is the gate times `F(sqrt(s))`, globally in `s`. -/
lemma shift_mean (e : AffineInt12.CovExt) {N : ℝ} (hN : 0 ≤ N) (V : ℂ→H) (F : ℝ→ℝ)
    (hv : ∀ x y : ℂ, inner ℝ (V x) (V y) = F ‖x-y‖) (s : ℝ) :
    e.toFun (fun t => inner ℝ (left N V (t+s)) (right N V t)) = bump N s * F (Real.sqrt s) := by
  let g : ℝ → ℝ := fun t => gate N (t+s) * gate N (-t)
  have heq : (fun t => inner ℝ (left N V (t+s)) (right N V t)) = F (Real.sqrt s) • g := by
    funext t; simpa [g,mul_comm] using inner_shift N V F hv s t
  have hg : AffineInt12.Local g := gateproduct_local N s hN
  have hc : Continuous g := by dsimp only [g]; fun_prop
  have hcs : HasCompactSupport g := (gate_opp_hs N).mul_left
  rw [heq,e.smul _ hg,e.regular hg (hc.integrable_of_hasCompactSupport hcs),mul_comm]; rfl

/-- Divide a continuous compactly supported test by a continuous weight which is
nonzero on the test's topological support, keeping global continuity. -/
lemma test_div {g φ : ℝ → ℝ} (hg : Continuous g) (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (hn : ∀ t ∈ tsupport φ, g t ≠ 0) :
    Continuous (fun t => φ t / g t) ∧ HasCompactSupport (fun t => φ t / g t) ∧
      ∀ t, φ t / g t * g t = φ t := by
  refine ⟨continuous_iff_continuousAt.mpr fun t => ?_,hs.mono' (fun t ht => subset_tsupport φ (fun hh => ht (by simp [hh]))),fun t => ?_⟩
  · by_cases h : t ∈ tsupport φ
    · exact hφ.continuousAt.div hg.continuousAt (hn _ h)
    · have H0 := notMem_tsupport_iff_eventuallyEq.mp h
      apply (show ContinuousAt (fun _ : ℝ => (0:ℝ)) t from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [H0] with z hz
      simp [hz]
  · by_cases hz : φ t = 0
    · simp [hz]
    · exact div_mul_cancel₀ _ (hn _ (subset_tsupport _ hz))

end Hankel30
