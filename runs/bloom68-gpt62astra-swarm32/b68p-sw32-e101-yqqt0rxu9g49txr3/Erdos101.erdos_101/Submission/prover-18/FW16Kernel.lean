import Submission.FW16PrepWeb
import Submission.FlexProfile

/-! # From a deterministic projected-velocity law to the full projective mode
-/

open Set Function MeasureTheory ProbabilityTheory Filter E101FourWebMollify E101FlexCoeffs E101FlexProfile
noncomputable section
namespace FW16

variable {A B G : Type*} [MeasurableSpace A] [MeasurableSpace B] [AddCommGroup G] [Module ℝ G]

theorem fourWebLaw_of_unary {ν : Measure A} {Λ : Measure (Fin 4 → A)} [SFinite Λ]
    {m : A → ℝ} {g : A → G} {U V : A×ℝ → ℝ} {M C : ℝ} (hM : 0 ≤ M)
    (hm : Measurable m) (hU : Measurable U) (hV : Measurable V)
    (hslope : ∀ᵐ a ∂ν, |m a| ≤ M)
    (hbound : ∀ᵐ w ∂ν.prod band, |U w| ≤ C ∧ |V w| ≤ C)
    (hslot : ∀ i, Λ.map (fun e => e i) ≪ ν)
    (hinj : ∀ᵐ e ∂Λ, Injective fun i => m (e i))
    (haf : ∀ᵐ e ∂Λ, ∃ x y : G, ∀ i, g (e i) = x + m (e i) • y)
    (hmean : ∀ᵐ z ∂volume.restrict (webDiamond M), ∃ L : G →ₗ[ℝ] ℝ,
      ∀ᵐ a ∂ν, leafValue m U V a z = L (g a)) : FourWebLaw Λ m (curry U) (curry V) := by
  apply fourWebLaw_of_site hM hm hU hV hslope hbound hslot hinj
  filter_upwards [hmean] with z hz
  obtain ⟨L,hL⟩ := hz
  have h (i : Fin 4) : ∀ᵐ e ∂Λ, leafValue m U V (e i) z = L (g (e i)) :=
    ae_of_ae_map (measurable_pi_apply i).aemeasurable (hL.filter_mono (hslot i).ae_le)
  filter_upwards [ae_all_iff.2 h,haf] with e he hf
  obtain ⟨x,y,hxy⟩ := hf
  refine ⟨-L y,L x,fun i => ?_⟩
  simp [he i,hxy i]

def readMean (κ : Kernel (A×ℝ) B) (u : B → ℝ) (w : A×ℝ) := ∫ v, u v ∂κ w

theorem measurable_readMean (κ : Kernel (A×ℝ) B) {u : B→ℝ} (hu : Measurable u) :
    Measurable (readMean κ u) := hu.stronglyMeasurable.integral_kernel.measurable

theorem abs_readMean_le (κ : Kernel (A×ℝ) B) [IsMarkovKernel κ] {u : B → ℝ}
    {C : ℝ} (hu : ∀ v, |u v| ≤ C) (w : A × ℝ) : |readMean κ u w| ≤ C := by
  simpa [readMean, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ:=κ w) (f:=u) (C:=C) (ae_of_all _ hu)

private theorem mean_of_projected (κ : Kernel (A×ℝ) B) [IsMarkovKernel κ]
    {u v : B→ℝ} (hu : Measurable u) (hv : Measurable v) {C : ℝ}
    (ub : ∀ k, |u k| ≤ C) (vb : ∀ k, |v k| ≤ C) (w : A×ℝ) {t r:ℝ}
    (h : ∀ᵐ k ∂κ w, t*u k + v k = r) : t*readMean κ u w + readMean κ v w = r := by
  have iu : Integrable u (κ w) := Integrable.of_bound hu.aestronglyMeasurable C (ae_of_all _ ub)
  have iv : Integrable v (κ w) := Integrable.of_bound hv.aestronglyMeasurable C (ae_of_all _ vb)
  calc t*readMean κ u w + readMean κ v w = ∫ k, t*u k + v k ∂κ w := by
        rw [integral_add (iu.const_mul _) iv,integral_const_mul,readMean,readMean]
    _ = ∫ _k, r ∂κ w := integral_congr_ae h
    _ = r := by simp

theorem velocity_eq_of_diamond {ν : Measure A} [SFinite ν] (κ : Kernel (A×ℝ) B) [IsSFiniteKernel κ]
    {M : ℝ} {m : A→ℝ} (hm : Measurable m) {u v : B→ℝ} (hu : Measurable u) (hv : Measurable v)
    {U V : A×ℝ→ℝ} (hU : Measurable U) (hV : Measurable V)
    (he : ∀ᵐ z ∂volume.restrict (webDiamond M), ∀ᵐ a ∂ν, ∀ᵐ k ∂κ (a,normal (m a) z),
      z.1*u k+v k = leafValue m U V a z) :
    ∀ᵐ a ∂ν, ∀ᵐ s ∂band, ∀ᵐ k ∂κ (a,s), (u k,v k) = (U (a,s),V (a,s)) := by
  have oD : IsOpen (webDiamond M) := isOpen_lt
    (by fun_prop : Continuous (fun z:E => |z.2| + M*|z.1|)) continuous_const
  let p (z:E) (a:A) := (a,normal (m a) z)
  let peq (z:E) (a:A) (k:B) := z.1*u k+v k = leafValue m U V a z
  have mp : Measurable (uncurry p) := measurable_snd.prodMk (measurable_fst.snd.sub ((hm.comp measurable_snd).mul measurable_fst.fst))
  have ms : MeasurableSet {w : (E×A)×B | peq w.1.1 w.1.2 w.2} := by
    apply measurableSet_eq_fun (((measurable_fst.fst.fst.mul (hu.comp measurable_snd)).add (hv.comp measurable_snd)))
    exact (measurable_fst.fst.fst.mul (hU.comp (mp.comp measurable_fst))).add (hV.comp (mp.comp measurable_fst))
  have ms' : MeasurableSet {w : E×A | ∀ᵐ k ∂κ (p w.1 w.2), peq w.1 w.2 k} :=
    measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ:=κ.comap _ mp) ms.compl) measurable_const
  filter_upwards [(Measure.ae_ae_comm ms').1 he] with a ha
  have hs : ∀ᵐ s : ℝ ∂volume, ∀ᵐ t : ℝ ∂volume, point (m a) s t ∈ webDiamond M →
      ∀ᵐ k ∂κ (a,s), t*u k+v k = t*U (a,s)+V (a,s) := by
    apply Measure.ae_ae_of_ae_prod (p:=fun w:E => point (m a) w.1 w.2 ∈ webDiamond M →
      ∀ᵐ k ∂κ (a,w.1), w.2*u k+v k = w.2*U (a,w.1)+V (a,w.1))
    have h := (measurePreserving_point (m a)).quasiMeasurePreserving.tendsto_ae.eventually
      ((ae_restrict_iff' oD.measurableSet).1 ha)
    filter_upwards [h] with z hz hzD
    have hh := hz hzD
    change ∀ᵐ k ∂κ (a,normal (m a) (point (m a) z.1 z.2)), z.2*u k+v k =
      z.2*U (a,normal (m a) (point (m a) z.1 z.2))+V (a,normal (m a) (point (m a) z.1 z.2)) at hh
    simpa only [normal_point] using hh
  apply (ae_restrict_iff' measurableSet_Ioo).2
  filter_upwards [hs] with s h hI
  let J : Set ℝ := point (m a) s ⁻¹' webDiamond M
  have oJ : IsOpen J := oD.preimage (by unfold point; fun_prop)
  have nz : J.Nonempty := ⟨0,by simpa [J,point,webDiamond] using (abs_lt.mpr hI : |s| < 1)⟩
  have : (ae (volume.restrict J)).NeBot := ae_restrict_neBot.mpr (oJ.measure_pos volume nz).ne'
  have ht := (ae_restrict_iff' oJ.measurableSet).2 h
  obtain ⟨t₀, h₀⟩ := ht.exists
  have hexc : ∀ᵐ t ∂volume.restrict J, t ≠ t₀ := ae_restrict_of_ae (ae_iff.2 <| by simp)
  obtain ⟨t₁,h₁,hne⟩ := (ht.and hexc).exists
  filter_upwards [h₀,h₁] with k h0 h1
  have eu : u k = U (a,s) := by
    apply (mul_left_cancel₀ (sub_ne_zero.mpr hne) : (t₁-t₀)*u k = (t₁-t₀)*U (a,s) → _)
    linarith only [h0,h1]
  exact Prod.ext eu (by simpa [eu] using h0)

theorem projected_to_joint_mode {ν : Measure A} [SFinite ν] {Λ : Measure (Fin 4 → A)} [SFinite Λ]
    (κ : Kernel (A×ℝ) B) [IsMarkovKernel κ]
    {M C : ℝ} (hM : 0 ≤ M) {m : A→ℝ} (hm : Measurable m) (hslope : ∀ᵐ a ∂ν, |m a|≤M)
    {g : A → G} (frame : IntrinsicFrame ν Λ m g)
    (haf : ∀ᵐ e ∂Λ, ∃ x y : G, ∀ i, g (e i) = x + m (e i) • y)
    (hslot : ∀ i, Λ.map (fun e => e i) ≪ ν)
    (hcover : ν ≪ Measure.sum (fun i : Fin 4 => Λ.map (fun e => e i)))
    (hinj : ∀ᵐ e ∂Λ, Injective fun i => m (e i))
    {u v : B→ℝ} (hu : Measurable u) (hv : Measurable v) (ub : ∀ k, |u k| ≤ C) (vb : ∀ k, |v k| ≤ C)
    (hw : ∀ᵐ z ∂volume.restrict (webDiamond M), ∃ L : G →ₗ[ℝ] ℝ, ∀ᵐ a ∂ν, ∀ᵐ k ∂κ (a,normal (m a) z),
      z.1*u k + v k = L (g a)) : ∃ θ : FlexResidual.Coeff G, ∀ᵐ a ∂ν, ∀ᵐ s ∂band, ∀ᵐ k ∂κ (a,s),
      (u k,v k) = FlexResidual.projectiveAt (m a) (g a) s θ := by
  let U := readMean κ u
  let V := readMean κ v
  have mU : Measurable U := measurable_readMean κ hu
  have mV : Measurable V := measurable_readMean κ hv
  have ub' (w : A×ℝ) : |U w| ≤ C := abs_readMean_le κ ub w
  have vb' (w : A×ℝ) : |V w| ≤ C := abs_readMean_le κ vb w
  have hup (z:E) (L:G→ₗ[ℝ] ℝ) (a:A) (h : ∀ᵐ k ∂κ (a,normal (m a) z), z.1*u k+v k = L (g a)) :
      leafValue m U V a z = L (g a) := mean_of_projected κ hu hv ub vb _ h
  have hbar : ∀ᵐ z ∂volume.restrict (webDiamond M), ∃ L : G →ₗ[ℝ] ℝ, ∀ᵐ a ∂ν, leafValue m U V a z = L (g a) := hw.mono fun z ⟨L,h⟩ => ⟨L,h.mono fun a ha => hup z L a ha⟩
  have hgraph := velocity_eq_of_diamond κ hm hu hv mU mV (hw.mono fun z ⟨L,h⟩ =>
    h.mono fun a ha => ha.mono fun k hk => hk.trans (hup z L a ha).symm)
  have web := fourWebLaw_of_unary hM hm mU mV hslope (ae_of_all _ <| fun i => ⟨ub' i,vb' i⟩)
    hslot hinj haf hbar
  obtain ⟨θ,hθ⟩ := E101FlexProfile.projective_profiles frame hcover hm ⟨M,hslope⟩ (U:=curry U) (V:=curry V) mU mV
    (ae_of_all _ fun a => ae_of_all _ fun s => ub' (a,s)) (ae_of_all _ fun a => ae_of_all _ fun s => vb' (a,s)) web
  refine ⟨θ,?_⟩
  filter_upwards [hgraph,hθ] with a ha ha'
  filter_upwards [ha,ha'] with s hs hs'
  exact hs.mono fun k hk => hk.trans hs'

end FW16
