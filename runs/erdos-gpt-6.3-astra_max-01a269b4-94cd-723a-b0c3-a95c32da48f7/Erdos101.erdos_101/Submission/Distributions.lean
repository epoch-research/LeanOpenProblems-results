import Submission.Differential

/-!
# The finite gauge detects every nonzero limiting motion

Commutation of test derivatives and the cubic identity force the third derivatives
to vanish. Translation and convolution arguments descend to lower orders, using a
finite list of gauge values to kill the constants of integration. Finally transverse
localization converts the vanishing line signals into vanishing crossing signals,
contradicting the energy identity.
-/

/- Vanishing coordinate derivatives imply invariance under translations inside the arena. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory

private lemma test_translate_segment {φ : P → ℝ} (hφ : Test φ) {y : P}
    (hy : Test (translateF y φ)) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    Test (translateF (u • y) φ) := by
  refine ⟨hφ.1.comp (contDiff_id.sub contDiff_const), ?_⟩
  rw [tsupport_translate]
  rintro _ ⟨x, hx, rfl⟩
  have hxy : x + y ∈ arena := hy.2 (by rw [tsupport_translate]; exact ⟨x, hx, rfl⟩)
  simpa only [add_sub_cancel_left] using arena_convex.add_smul_sub_mem (hφ.2 hx) hxy hu

/-- Decompose a directional derivative before integrating. -/
private lemma integral_part_components {X : Type} [MeasurableSpace X] {m : Measure X}
    {h : X → ℝ} {p : X → P} {g : P → ℝ}
    (hi : ∀ v : P, Integrable (fun x => h x * part v g (p x)) m) (v : P) :
    (∫ x, h x * part v g (p x) ∂m) =
      v.1 * (∫ x, h x * part eT g (p x) ∂m) + v.2 * (∫ x, h x * part eX g (p x) ∂m) := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi eT).const_mul _) ((hi eX).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hv : v = v.1 • eT + v.2 • eX := by ext <;> simp [eT, eX]
  conv_lhs => rw [hv]
  simp only [part, map_add, map_smul, smul_eq_mul]
  ring

/-- The derivative in the translation parameter is dominated by a constant times `‖h‖`,
since the directional derivative of the test function is itself a test function. -/
private lemma integral_translate_deriv {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {m : Measure X} (hi : ∀ {f : X → ℝ}, Continuous f → Integrable f m)
    {h : X → ℝ} (hh : Continuous h) {p : X → P} (hp : Continuous p)
    {g : P → ℝ} (hg : Test g) (y : P) (u : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ x, h x * g (p x - t • y) ∂m)
      (∫ x, h x * part (-y) g (p x - u • y) ∂m) u := by
  have hd := hg.part_ok (-y)
  obtain ⟨C, hC⟩ := hd.1.continuous.bounded_above_of_compact_support hd.compact
  have hint (t : ℝ) {f : P → ℝ} (hf : Test f) :
      Integrable (fun x => h x * f (p x - t • y)) m :=
    hi (hh.mul (hf.1.continuous.comp (hp.sub continuous_const)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => h x * g (p x - t • y))
    (F' := fun t x => h x * part (-y) g (p x - t • y))
    (bound := fun x => ‖h x‖ * C) (s := Set.univ) univ_mem
    (Eventually.of_forall fun t => (hint t hg).aestronglyMeasurable)
    (hint u hg) (hint u hd).aestronglyMeasurable ?_ (hi (hh.norm.mul continuous_const)) ?_).2
  · refine ae_of_all _ fun x t _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · refine ae_of_all _ fun x t _ => ?_
    have hline : HasDerivAt (fun r : ℝ => p x - r • y) (-y) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).const_sub (p x)
    have hg' := (hg.1.differentiable (by simp) (p x - t • y)).hasFDerivAt
    exact (hg'.comp_hasDerivAt t hline).const_mul (h x)

theorem constancy : Constancy := by
  intro L hL w hT hX φ hφ y hy
  obtain ⟨X, τ, mX, bX, tX, sX, m, hm, K, h, p, hK, hmK, hh, hp, hrep⟩ := hL
  have hi {f : X → ℝ} (hf : Continuous f) : Integrable f m := by
    rw [← Measure.restrict_eq_self_of_ae_mem hmK]
    exact hf.continuousOn.integrableOn_compact hK
  let F := fun u : ℝ => ∫ x, h x * multi w φ (p x - u • y) ∂m
  have hder (u : ℝ) (hu : u ∈ Set.Icc 0 1) : HasDerivAt F 0 u := by
    let ψ := translateF (u • y) φ
    have hψ : Test ψ := test_translate_segment hφ hy hu
    have hint (v : P) : Integrable (fun x => h x * part v (multi w ψ) (p x)) m :=
      hi (hh.mul (((hψ.multi_ok w).part_ok v).1.continuous.comp hp))
    have hz (v : P) (hv : L (multi w (part v ψ)) = 0) :
        (∫ x, h x * part v (multi w ψ) (p x) ∂m) = 0 := by
      rwa [multi_part hψ.1, hrep _ ((hψ.multi_ok w).part_ok v)] at hv
    have hzero := integral_part_components hint (-y)
    rw [hz eT (hT ψ hψ), hz eX (hX ψ hψ), mul_zero, mul_zero, add_zero] at hzero
    -- Commute the entire list of derivatives, including the direction `-y`, past translation.
    change (∫ x, h x * multi ((-y) :: w) (translateF (u • y) φ) (p x) ∂m) = 0 at hzero
    rw [multi_translate hφ.1] at hzero
    rw [← hzero]
    exact integral_translate_deriv hi hh hp (hφ.multi_ok w) y u
  obtain ⟨_, _, heq⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) zero_lt_one
    (fun u hu => (hder u hu).continuousAt.continuousWithinAt)
    (fun u hu => hder u (Set.Ioo_subset_Icc_self hu))
  have hend : F 1 = F 0 := by simpa only [sub_zero, div_one, sub_eq_zero] using heq.symm
  rw [hrep _ (hy.multi_ok w), hrep _ (hφ.multi_ok w), multi_translate hφ.1]
  simpa only [F, one_smul, zero_smul, sub_zero, translateF] using hend

end
end Four

/- Moving directional derivatives between the factors of a convolution. -/
namespace Four
noncomputable section
open MeasureTheory
open scoped ContDiff

private lemma convolve_part {f g : P → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) (x v : P) :
    (∫ t : P, f t * part v g (x - t)) = ∫ t : P, part v f t * g (x - t) := by
  let k : P → ℝ := fun t => g (x - t)
  have hk : ContDiff ℝ ∞ k := hg.comp (contDiff_const.sub contDiff_id)
  -- The sign from reflection cancels the sign from integration by parts.
  have hd (t : P) : fderiv ℝ k t v = -part v g (x - t) := by
    have hs : HasFDerivAt (fun s : P => x - s) (-(ContinuousLinearMap.id ℝ P)) t :=
      (hasFDerivAt_id t).const_sub x
    have h := (hg.differentiable (by simp) (x - t)).hasFDerivAt.comp t hs
    change fderiv ℝ (g ∘ fun s => x - s) t v = _
    rw [h.fderiv]
    simp [part]
  have heq : (∫ t, f t * fderiv ℝ k t v) = -∫ t, part v f t * k t := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v) ?_ ?_ ?_
      (fun t _ => hf.differentiable (by simp) t) (fun t _ => hk.differentiable (by simp) t)
    · exact ((contDiff_part hf v).continuous.mul hk.continuous).integrable_of_hasCompactSupport
        ((hc.fderiv_apply ℝ v).mul_right (f' := k))
    · exact (hf.continuous.mul (contDiff_part hk v).continuous).integrable_of_hasCompactSupport
        (hc.mul_right (f' := part v k))
    · exact (hf.continuous.mul hk.continuous).integrable_of_hasCompactSupport
        (hc.mul_right (f' := k))
  simpa only [hd, mul_neg, integral_neg, neg_inj] using heq

theorem convolveLemma : ConvolveLemma := by
  intro φ ψ hφ hψ _ hcψ w x
  induction w generalizing ψ with
  | nil =>
    simp only [multi]
    rw [← integral_sub_left_eq_self _ volume x]
    simp only [sub_sub_self, mul_comm]
  | cons v w ih =>
    have hc : HasCompactSupport (part v ψ) := hcψ.fderiv_apply ℝ v
    simp only [multi]
    rw [convolve_part hψ (contDiff_multi hφ w) hcψ, ih _ (contDiff_part hψ v) hc,
      multi_part hψ w v]

end
end Four

/- Average the translation identity against another test function. -/
namespace Four
noncomputable section
open MeasureTheory

theorem mollify (hc : ConvolveLemma) : Mollify := by
  intro L hL w htr φ ψ hφ hψ ha
  obtain ⟨X, τ, mX, bX, tX, sX, m, hm, K, h, p, hK, hmK, hh, hp, hrep⟩ := hL
  have hi : Integrable h m := by
    rw [← Measure.restrict_eq_self_of_ae_mem hmK]
    exact hh.continuousOn.integrableOn_compact hK
  have havg (f g : P → ℝ) (hf : Test f) (hg : Test g)
      (hfg : ∀ y ∈ tsupport f, ∀ z ∈ tsupport g, y + z ∈ arena) :
      (∫ z, g z) * L (multi w f) =
        ∫ x, h x * (∫ z, g z * multi w f (p x - z)) ∂m := by
    calc
      _ = ∫ z, ∫ x, g z * h x * multi w f (p x - z) ∂m := by
        rw [← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp_rw [mul_assoc, integral_const_mul]
        by_cases hz : g z = 0
        · simp [hz]
        have ht : Test (translateF z f) := by
          refine ⟨hf.1.comp (contDiff_id.sub contDiff_const), ?_⟩
          rw [tsupport_translate]
          rintro _ ⟨y, hy, rfl⟩
          exact hfg y hy z (subset_tsupport g hz)
        rw [← htr f hf z ht, hrep _ (ht.multi_ok w), multi_translate hf.1]
        rfl
      _ = ∫ x, (∫ z, g z * h x * multi w f (p x - z)) ∂m := by
        apply integral_integral_swap
        have hgi : Integrable g := hg.1.continuous.integrable_of_hasCompactSupport hg.compact
        have hd := hf.multi_ok w
        obtain ⟨C, hC⟩ := hd.1.continuous.bounded_above_of_compact_support hd.compact
        have hd' : Continuous (fun q : P × X => multi w f (p q.2 - q.1)) :=
          hd.1.continuous.comp ((hp.comp continuous_snd).sub continuous_fst)
        exact (hgi.mul_prod hi).mul_bdd hd'.aestronglyMeasurable (ae_of_all _ fun _ => hC _)
      _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [mul_comm _ (h x), mul_assoc, integral_const_mul]
  rw [havg φ ψ hφ hψ ha, havg ψ φ hψ hφ (fun z hz y hy => by
    rw [add_comm]; exact ha y hy z hz)]
  exact integral_congr_ae (ae_of_all _ fun x =>
    congrArg (h x * ·) (hc φ ψ hφ.1 hψ.1 hφ.compact hψ.compact w (p x)))

end
end Four

/- Approximate evaluation by rescaling a one-dimensional kernel. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff

/-- The substitution `u = n * v * (a - t)` leaves a fixed kernel in the integral. -/
private lemma smooth_change (θ f : ℝ → ℝ) {n : ℕ} (hn : 0 < n) (v a : ℝ) (hv : v ≠ 0) :
    (∫ t : ℝ, f t * smoothStep θ n (v * (a - t))) =
      (∫ u : ℝ, f (a - (n : ℝ)⁻¹ * u / v) * θ u) / |v| := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let F (u : ℝ) := f (a - (n : ℝ)⁻¹ * u / v) * θ u
  calc
    _ = ∫ t : ℝ, (n : ℝ) * F ((n * v) * (a - t)) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only [smoothStep, F]
      rw [mul_assoc (n : ℝ) v, inv_mul_cancel_left₀ hn'.ne', mul_div_cancel_left₀ _ hv,
        sub_sub_cancel, mul_left_comm]
    _ = ∫ x : ℝ, (n : ℝ) * F ((n * v) * x) :=
      integral_sub_left_eq_self (fun x : ℝ => (n : ℝ) * F ((n * v) * x)) volume a
    _ = (∫ u, F u) / |v| := by
      rw [integral_const_mul, Measure.integral_comp_mul_left F, smul_eq_mul, abs_inv, abs_mul,
        abs_of_pos hn']
      field_simp

lemma smooth_mass {θ : ℝ → ℝ} (hθ : (∫ t, θ t) = 1) {n : ℕ} (hn : 0 < n) (v a : ℝ)
    (hv : v ≠ 0) : (∫ t : ℝ, smoothStep θ n (v * (a - t))) = 1 / |v| := by
  simpa only [one_mul, hθ] using smooth_change θ (fun _ => 1) hn v a hv

theorem delta : Delta := by
  intro θ hθ hc hmass v a hv f hf
  let I (r : ℝ) := ∫ u : ℝ, f (a - r * u / v) * θ u
  have hI : Continuous I := by
    rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support
      (f := fun (r u : ℝ) => f (a - r * u / v) * θ u) hc.isCompact ?_ ?_
    · apply Continuous.continuousOn
      unfold Function.uncurry
      fun_prop
    · intro r u _ hu
      rw [image_eq_zero_of_notMem_tsupport hu, mul_zero]
  have h0 : I 0 = f a := by
    simp only [I, zero_mul, zero_div, sub_zero, integral_const_mul, hmass, mul_one]
  have ht := ((hI.tendsto 0).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).div_const |v|
  rw [h0] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (smooth_change θ f hn v a hv).symm

lemma smooth_bump_real : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    (∀ t, 0 ≤ θ t) ∧ (∫ t, θ t) = 1 := by
  obtain ⟨f, _, hc, hd, hr, hf⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (univ_mem : Set.univ ∈ 𝓝 (0 : ℝ))
  have hn : 0 ≤ f := fun x => (hr (Set.mem_range_self x)).1
  have h0 : f 0 ≠ 0 := by simp [hf]
  let c := ∫ x, f x
  have hi : 0 < c :=
    hd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hn h0
  refine ⟨fun x => f x / c, hd.div_const c, hc.comp_left (g := fun t : ℝ => t / c) (zero_div _),
    fun t => div_nonneg (hn t) hi.le, ?_⟩
  rw [integral_div]
  exact div_self hi.ne'

end
end Four

/- Descending the differential constraints on the line signal to all tests. -/
namespace Four
noncomputable section
open MeasureTheory

/-- Present the signal on the jet box times a uniform bounded time interval. -/
private lemma signal_presentation {g : ℝ} {ρ : Measure Jet} [IsFiniteMeasure ρ]
    (hb : JetBounds g ρ) {h : Hue → ℝ} (hh : Continuous h) : Presentation (signal ρ h) := by
  let I := Set.Icc (-4 : ℝ) 4
  let ν : Measure ℝ := volume.restrict I
  let K := Jet.box ×ˢ I
  let H := probeTag h ∘ Function.uncurry Jet.val
  have hc : IsCompact K := Jet.compact_box.prod isCompact_Icc
  have hm : ∀ᵐ q ∂ρ.prod ν, q ∈ K := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hc.measurableSet).mpr
    filter_upwards [hb.boxed] with j hj
    exact (ae_restrict_mem (μ := volume) (show MeasurableSet I from measurableSet_Icc)).mono
      fun t ht => ⟨hj, ht⟩
  have hH : Continuous H := (cont_probeTag hh).comp Jet.continuous_val
  refine ⟨Jet × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ρ.prod ν, inferInstance, K, H, Function.uncurry Jet.pos, hc, hm, hH, Jet.continuous_pos, ?_⟩
  intro φ hφ
  have hi : Integrable (fun q => H q * φ (Function.uncurry Jet.pos q)) (ρ.prod ν) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hm]
    exact (hH.mul (hφ.pulse.1.comp Jet.continuous_pos)).continuousOn.integrableOn_compact hc
  rw [integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun j => ?_)
  change (∫ t, φ (j.pos t) * probeTag h (j.val t)) =
    ∫ t in I, probeTag h (j.val t) * φ (j.pos t)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  intro t ht
  have ht' : 4 < |t| := lt_of_not_ge fun hle => ht (abs_le.mp hle)
  have hn : 3 ≤ ‖j.pos t‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact (show (3 : ℝ) ≤ |t| by linarith).trans (le_max_left _ _)
  rw [hφ.pulse.zero hn, mul_zero]

theorem descendLemma : DescendLemma := by
  intro g ρ _ hb h hh χ hχ hχne w hzero ht hx φ hφ
  have hL := signal_presentation hb hh
  have htr := constancy _ hL w ht hx
  have havg := mollify convolveLemma _ hL w htr
  -- Use a single normalized test small enough for both convolution identities.
  have hK : IsCompact (tsupport χ ∪ tsupport φ) :=
    hχ.compact.isCompact.union hφ.compact.isCompact
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open arena_open
    (Set.union_subset hχ.2 hφ.2)
  obtain ⟨ψ, hψ, -, -, hψ1, hsψ⟩ := identityTest δ hδ
  have hadd (y : P) (hy : y ∈ tsupport χ ∪ tsupport φ)
      (z : P) (hz : z ∈ tsupport ψ) : y + z ∈ arena := by
    apply hsub
    apply Metric.mem_cthickening_of_dist_le _ y δ _ hy
    rw [dist_eq_norm, add_sub_cancel_left]
    simpa only [dist_zero_right] using (Metric.mem_ball.mp (hsψ hz)).le
  have hψzero : signal ρ h (multi w ψ) = 0 := by
    have he := havg χ ψ hχ hψ (fun y hy => hadd y (.inl hy))
    rw [hzero, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hχne
  have he := havg φ ψ hφ hψ (fun y hy => hadd y (.inr hy))
  rwa [hψ1, one_mul, hψzero, mul_zero] at he

end
end Four

/- The second-order constraint and a vanishing gauge force all signals to vanish. -/
namespace Four
noncomputable section
open MeasureTheory

private def HessianForm {d : ℕ} (G : (P → ℝ) → Vec (Axis d)) (φ : P → ℝ) (K L : ℝ) : Prop :=
  G (part eX (part eX φ)) = K • eOne d ∧
  (2 : ℝ) • G (part eT (part eX φ)) = L • eOne d - K • eVel d ∧
  G (part eT (part eT φ)) = (-L) • eVel d

private structure ZeroHessian {d : ℕ} (G : (P → ℝ) → Vec (Axis d)) (φ : P → ℝ) : Prop where
  xx : G (part eX (part eX φ)) = 0
  tx : G (part eT (part eX φ)) = 0
  tt : G (part eT (part eT φ)) = 0

private lemma zero_hessian {d : ℕ} {G : (P → ℝ) → Vec (Axis d)} {φ : P → ℝ} {K L : ℝ}
    (h : HessianForm G φ K L) (hK : K = 0) (hL : L = 0) : ZeroHessian G φ := by
  obtain ⟨hxx, htx, htt⟩ := h
  simp [hK, hL] at hxx htx htt
  exact ⟨hxx, htx, htt⟩

private lemma zero_at_gauge {d : ℕ} {G : (P → ℝ) → Vec (Axis d)} {χ : P → ℝ}
    (h : ∃ K L, HessianForm G χ K L)
    (hx : G (part eX (part eX χ)) none = 0) (ht : G (part eT (part eT χ)) (some none) = 0) :
    ZeroHessian G χ := by
  obtain ⟨K, L, h⟩ := h
  rw [h.1] at hx
  rw [h.2.2] at ht
  exact zero_hessian h (by simpa [eOne] using hx) (by simpa [eVel] using ht)

/-- Comparing the two orders of the mixed third derivatives eliminates all four
coefficients in the Hessian forms of the two first derivatives. -/
private lemma zero_at_derivatives {d : ℕ} {G : (P → ℝ) → Vec (Axis d)}
    (h : ∀ φ, Test φ → ∃ K L, HessianForm G φ K L) (φ : P → ℝ) (hφ : Test φ) :
    ZeroHessian G (part eT φ) ∧ ZeroHessian G (part eX φ) := by
  obtain ⟨Kt, Lt, ht⟩ := h _ (hφ.part_ok eT)
  obtain ⟨Kx, Lx, hx⟩ := h _ (hφ.part_ok eX)
  have htxx := hx.2.1
  have httx := ht.2.1
  rw [commuteLemma _ (hφ.part_ok eX).1 eT eX, commuteLemma φ hφ.1 eT eX, ht.1] at htxx
  rw [commuteLemma φ hφ.1 eX eT, hx.2.2] at httx
  have a := congrFun htxx none
  have b := congrFun htxx (some none)
  have c := congrFun httx none
  have e := congrFun httx (some none)
  simp [eOne, eVel] at a b c e
  refine ⟨zero_hessian ht ?_ ?_, zero_hessian hx ?_ ?_⟩ <;> linarith only [a, b, c, e]

/-- Apply scalar descent to each continuous coordinate of the dual probe. -/
private lemma first_descend (hd : DescendLemma) {g : ℝ} {ρ : Measure Jet} [IsFiniteMeasure ρ]
    (hb : JetBounds g ρ) {d : ℕ} {D : Hue → Vec (Axis d)} (cd : Continuous D)
    {χ : P → ℝ} (hχ : Test χ) (hn : (∫ y, χ y) ≠ 0) (w : List P)
    (hz : first ρ D (multi w χ) = 0)
    (ht : ∀ φ, Test φ → first ρ D (multi w (part eT φ)) = 0)
    (hx : ∀ φ, Test φ → first ρ D (multi w (part eX φ)) = 0) :
    ∀ φ, Test φ → first ρ D (multi w φ) = 0 := by
  intro φ hφ
  funext i
  have hc : Continuous (fun s => D s i) := (continuous_apply i).comp cd
  exact hd hb hc χ hχ hn w (congrFun hz i)
    (fun ψ hψ => congrFun (ht ψ hψ) i) (fun ψ hψ => congrFun (hx ψ hψ) i) φ hφ

theorem silentLemma (hd : DescendLemma) : SilentLemma := by
  intro g r μ d ρ _ hg hp hm hb ha W χ hχ hn hz
  have hlin := sigLemma hb ha W
  have hpde := secLemma hb W.D hlin
  have form (φ : P → ℝ) (hφ : Test φ) : ∃ K L, HessianForm (first ρ W.D) φ K L :=
    cubicLemma hg hp hm _ _ _ (hpde φ hφ)
  simp only [gauge, Prod.mk_eq_zero] at hz
  obtain ⟨h0, ht, hx, hxx, htt⟩ := hz
  have h₂ := zero_at_gauge (form χ hχ) hxx htt
  have h₃ := zero_at_derivatives form
  -- Descend from order three to order two, using the gauge at χ.
  have drop := first_descend hd hb W.cd hχ hn
  have dxx := drop [eX, eX] h₂.xx (fun φ h => (h₃ φ h).1.xx) (fun φ h => (h₃ φ h).2.xx)
  have dtx := drop [eT, eX] h₂.tx (fun φ h => (h₃ φ h).1.tx) (fun φ h => (h₃ φ h).2.tx)
  have dtt := drop [eT, eT] h₂.tt (fun φ h => (h₃ φ h).1.tt) (fun φ h => (h₃ φ h).2.tt)
  have dxt (φ : P → ℝ) (hφ : Test φ) : first ρ W.D (part eX (part eT φ)) = 0 := by
    rw [commuteLemma φ hφ.1 eX eT]
    exact dtx φ hφ
  -- The remaining gauge values fix the first and zeroth orders.
  have dt := drop [eT] ht dtt dtx
  have dx := drop [eX] hx dxt dxx
  intro φ hφ h hc
  have hzero : first ρ W.D φ = 0 := drop [] h0 dt dx φ hφ
  rw [hlin φ hφ h hc, hzero]
  simp

end
end Four

/- Localizing a vanishing line signal transversely to a fixed jet kills its crossing test. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff

private def crossWeight (j : Jet) (J : Duo → ℝ) (s : Hue) := mask s j.s * J (s, j.s)

private lemma crossWeight_cont (j : Jet) {J : Duo → ℝ} (hJ : Continuous J) :
    Continuous (crossWeight j J) :=
  (cont_mask.mul hJ).comp (continuous_id.prodMk continuous_const)

private def crossTest (j : Jet) (φ : P → ℝ) (θ : ℝ → ℝ) (n : ℕ) (y : P) :=
  φ y * (wave j.u y.1 * smoothStep θ n (y.2 - (j.b + y.1 * j.s.v)))

private lemma crossTest_test (j : Jet) {φ : P → ℝ} (hφ : Test φ) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (n : ℕ) : Test (crossTest j φ θ n) := by
  unfold crossTest
  constructor
  · have h := hφ.1
    unfold wave smoothStep
    fun_prop
  · exact tsupport_mul_subset_left.trans hφ.2

private def crossAmp (j : Jet) (φ : P → ℝ) (J : Duo → ℝ) (i : Jet) (t : ℝ) :=
  φ (i.pos t) * wave j.u t * probeTag (crossWeight j J) (i.val t)

private lemma crossAmp_cont (j : Jet) {φ : P → ℝ} (hφ : Test φ) {J : Duo → ℝ}
    (hJ : Continuous J) : Continuous (Function.uncurry (crossAmp j φ J)) :=
  ((hφ.pulse.1.comp Jet.continuous_pos).mul
    (cont_wave.comp (continuous_const.prodMk continuous_snd))).mul
    ((cont_probeTag (crossWeight_cont j hJ)).comp Jet.continuous_val)

/-- On different slots the kernel argument is speed times time to the crossing.
On the same slot the mask makes both integrands zero. -/
private lemma cross_beam {g : ℝ} (hg : 0 < g) {i j : Jet}
    (hi : i.s.k ≠ j.s.k → speed g i.s j.s = j.s.v - i.s.v)
    (φ : P → ℝ) (J : Duo → ℝ) (θ : ℝ → ℝ) (n : ℕ) :
    beam (crossTest j φ θ n) (probeTag (crossWeight j J)) i =
      ∫ t, crossAmp j φ J i t * smoothStep θ n (speed g i.s j.s * ((meet g i.1 j.1).1 - t)) := by
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases hk : i.s.k = j.s.k
  · simp [crossAmp, probeTag, Jet.val, crossWeight, mask, hk]
  have he : speed g i.s j.s * ((meet g i.1 j.1).1 - t) =
      (i.pos t).2 - (j.b + (i.pos t).1 * j.s.v) := by
    change speed g i.s j.s * ((i.b - j.b) / speed g i.s j.s - t) =
      i.b + t * i.s.v - (j.b + t * j.s.v)
    rw [mul_sub, mul_div_cancel₀ _ (speed_ne hg _ _), hi hk]
    ring
  dsimp only [crossTest, crossAmp]
  rw [he, ← mul_assoc]
  exact mul_right_comm _ _ _

private lemma cross_beam_limit {g : ℝ} (hg : 0 < g) {i j : Jet}
    (hi : i.s.k ≠ j.s.k → speed g i.s j.s = j.s.v - i.s.v)
    {φ : P → ℝ} (hφ : Test φ) {J : Duo → ℝ} (hJ : Continuous J)
    {θ : ℝ → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ) (hm : (∫ t, θ t) = 1) :
    Tendsto (fun n => beam (crossTest j φ θ n) (probeTag (crossWeight j J)) i) atTop
      (𝓝 (beamPair g φ (dualProbe J) (i, j))) := by
  let a := (meet g i.1 j.1).1
  have ha : beamPair g φ (dualProbe J) (i, j) = crossAmp j φ J i a / |speed g i.s j.s| := by
    change mask i.s j.s / |speed g i.s j.s| *
      (φ (i.pos a) * (J (i.s, j.s) * (wave i.u a * wave j.u a))) =
      φ (i.pos a) * wave j.u a * (mask i.s j.s * J (i.s, j.s) * wave i.u a) / |speed g i.s j.s|
    ring
  have hf : Continuous (crossAmp j φ J i) :=
    (crossAmp_cont j hφ hJ).comp (continuous_const.prodMk continuous_id)
  rw [ha]
  simp_rw [cross_beam hg hi]
  exact delta θ hθ hc hm _ a (speed_ne hg i.s j.s) _ hf

/-- All relevant times lie in the first projection of the support of `φ`. -/
private lemma crossAmp_bounded (j : Jet) {φ : P → ℝ} (hφ : Test φ) {J : Duo → ℝ}
    (hJ : Continuous J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ Jet.box, ∀ t, ‖crossAmp j φ J i t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Jet.compact_box.prod (hφ.compact.isCompact.image continuous_fst))
    |>.exists_bound_of_continuousOn (crossAmp_cont j hφ hJ).continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun i hi t => ?_⟩
  by_cases hz : φ (i.pos t) = 0
  · simpa only [crossAmp, hz, zero_mul, norm_zero] using le_max_left 0 C
  exact (hC (i, t) ⟨hi, i.pos t, subset_tsupport φ hz, rfl⟩).trans (le_max_right _ _)

private lemma smoothStep_bound {θ : ℝ → ℝ} (hθ : ∀ x, 0 ≤ θ x) (hm : (∫ x, θ x) = 1)
    {n : ℕ} (hn : 0 < n) (v a : ℝ) (hv : v ≠ 0) {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ C) :
    ‖∫ t, f t * smoothStep θ n (v * (a - t))‖ ≤ C / |v| := by
  let K (t : ℝ) := smoothStep θ n (v * (a - t))
  have hnK : ∀ t, 0 ≤ K t := fun _ => mul_nonneg (Nat.cast_nonneg _) (hθ _)
  have hmass : (∫ t, K t) = 1 / |v| := smooth_mass hm hn v a hv
  have hK : Integrable K := by
    apply Integrable.of_integral_ne_zero
    rw [hmass]
    exact div_ne_zero one_ne_zero (abs_ne_zero.mpr hv)
  calc
    _ ≤ ∫ t, C * K t := by
      refine norm_integral_le_of_norm_le (hK.const_mul C) (ae_of_all _ fun t => ?_)
      change ‖f t * K t‖ ≤ C * K t
      rw [norm_mul, Real.norm_of_nonneg (hnK t)]
      exact mul_le_mul_of_nonneg_right (hf t) (hnK t)
    _ = C / |v| := by rw [integral_const_mul, hmass, ← mul_div_assoc, mul_one]

theorem crossKill : CrossKill := by
  intro g ρ _ hg hb hs φ hφ J hJ
  obtain ⟨θ, hθ, hc, hpos, hm⟩ := smooth_bump_real
  filter_upwards [hb.actual] with j hj
  obtain ⟨C, hC, hB⟩ := crossAmp_bounded j hφ hJ
  have ht := crossTest_test j hφ hθ
  have hw := crossWeight_cont j hJ
  have hlim : Tendsto (fun n => ∫ i, beam (crossTest j φ θ n) (probeTag (crossWeight j J)) i ∂ρ)
      atTop (𝓝 (∫ i, beamPair g φ (dualProbe J) (i, j) ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C / min g 1) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun n =>
        (beam_cont (ht n).pulse.1 (ht n).compact (cont_probeTag hw)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with n hn
      filter_upwards [hj, hb.boxed] with i hi hib
      rw [cross_beam hg hi]
      exact (smoothStep_bound hpos hm hn _ _ (speed_ne hg i.s j.s) (hB i hib)).trans
        (div_le_div_of_nonneg_left hC (lt_min hg zero_lt_one) (speed_gap hg i.s j.s))
    · filter_upwards [hj] with i hi
      exact cross_beam_limit hg hi hφ hJ hθ.continuous hc hm
  exact tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
    (Eventually.of_forall fun n => hs _ (ht n) _ hw)

end
end Four

/- The gauge rules out a nonzero limiting variation. -/
namespace Four
noncomputable section
open MeasureTheory

theorem gauge_ne {g r : ℝ} {μ : Scene.Law g} {d : ℕ} {ρ : Measure Jet} [IsFiniteMeasure ρ]
    (hg : 0 < g) (hp : Scene.Price g r) (hm : Scene.Maximal μ r d)
    (hb : JetBounds g ρ) (hh : Harmony g d (Scene.palette μ) ρ)
    (W : Duals d (Scene.palette μ)) (χ : P → ℝ) (ht : Test χ) (hi : (∫ y, χ y) ≠ 0) :
    gauge χ (first ρ W.D) ≠ 0 := fun he =>
  energyLemma crossKill hg hb hh ⟨W⟩ (silentLemma descendLemma hg hp hm hb hh W χ ht hi he)

end
end Four
