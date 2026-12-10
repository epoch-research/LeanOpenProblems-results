import Submission.Scratch.PairCharge20
/-!
# Error budgets in expectation
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Erdos101.PairAperture
open SitePalm PairCross FrozenPair
variable {Ω A B U V : Type*} [MeasurableSpace Ω] {m : A → ℝ} {k : B → ℝ} {M : ℝ}
def mean (Q : Measure Ω) (D : Set Plane) (z : Ω → Plane → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ x, z ω x ∂cond volume D ∂Q
def Names.base (s : Names A U) : Names A Unit := { s with mark := fun _ ↦ () }
theorem localRead_base (s : Names A U) (t : Names B V) :
    localRead s t m k (fun _ ↦ (1:ℝ≥0∞)) = localRead s.base t.base m k (fun _ ↦ 1) := rfl
theorem skin_vanish {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (μ : Measure Plane) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ diamond M) : Tendsto (fun n ↦ μ (skin M (R n))) atTop (𝓝 0) := by
  let f (n : ℕ) := (skin M (R n)).indicator (fun _ : Plane ↦ (1:ℝ≥0∞))
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := f) (f := fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ measurable_const.indicator measurableSet_skin) (fun _ ↦ ae_of_all _ fun x ↦
      indicator_le_self _ _ _) (by simp) (hμ.mono fun x hx ↦ tendsto_const_nhds.congr'
      (by filter_upwards [safe_eventually hR hx] with n hn; exact (indicator_of_notMem (not_not.mpr hn) _).symm))
  simpa [f,lintegral_indicator measurableSet_skin] using h
theorem stationary_skin {R : ℝ} {P Q : Measure Ω} [SFinite P] (hQ : Q ≤ P)
    (μ : Measure Plane) [SFinite μ] {τ : Plane → Ω → Ω} (hτ : Measurable (Function.uncurry τ))
    (hpres : ∀ y, MeasurePreserving (τ y) P P) {N : Ω → ℝ≥0∞} (hN : Measurable N) (C : ℝ≥0) :
    (∫⁻ ω, ∫⁻ x, (skin M R).indicator (fun y ↦ (C : ℝ≥0∞) * N (τ (R • y) ω)) x ∂μ ∂Q) ≤
      ((C : ℝ≥0∞) * ∫⁻ ω, N ω ∂P) * μ (skin M R) := by
  calc _ ≤ ∫⁻ ω, ∫⁻ x, (skin M R).indicator (fun y ↦ (C : ℝ≥0∞) * N (τ (R • y) ω)) x ∂μ ∂P :=
         lintegral_mono' hQ le_rfl
       _ = ∫⁻ x, ∫⁻ ω, (skin M R).indicator (fun y ↦ (C : ℝ≥0∞) * N (τ (R • y) ω)) x ∂P ∂μ := by
         apply lintegral_lintegral_swap
         exact ((measurable_const.mul (hN.comp (hτ.comp ((measurable_snd.const_smul R).prodMk measurable_fst)))).indicator
           (measurableSet_skin.preimage measurable_snd)).aemeasurable
       _ = ∫⁻ x, (skin M R).indicator (fun _ ↦ (C : ℝ≥0∞) * ∫⁻ ω, N ω ∂P) x ∂μ := by
         apply lintegral_congr; intro x; by_cases hx : x ∈ skin M R
         · simp only [indicator_of_mem hx,lintegral_const_mul' _ _ ENNReal.coe_ne_top,(hpres _).lintegral_comp hN]
         · simp [indicator_of_notMem hx]
       _ = _ := by rw [lintegral_indicator measurableSet_skin]; simp
section Charge
variable {R : ℕ → ℝ} (s : ∀ n, Ω → Cut U m M (R n)) (t : ∀ n, Ω → Cut V k M (R n))
theorem tendsto_gated_charge {P : Measure Ω} [IsFiniteMeasure P] {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hr : ∀ n, 0 < R n) {L : ℝ} (hL : 0 ≤ L)
    (hcap : ∀ n, ∀ᵐ ω ∂P, ω ∈ E n → (s n ω).fullRate ≤ L ∧ (t n ω).fullRate ≤ L)
    (hs : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (E n).indicator (fun w ↦ (s n w).badRate) ω) atTop (𝓝 0))
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (E n).indicator (fun w ↦ (t n w).badRate) ω) atTop (𝓝 0))
    (hm : ∀ n, Measurable (fun ω ↦ charge (s n ω) (t n ω))) :
    Tendsto (fun n ↦ ∫⁻ ω in E n, ENNReal.ofReal (charge (s n ω) (t n ω)) ∂P) atTop (𝓝 0) := by
  classical
  let a := fun n ω ↦ (E n).indicator (fun w ↦ (s n w).badRate) ω
  let b := fun n ω ↦ (E n).indicator (fun w ↦ (t n w).badRate) ω
  let f := fun n ↦ (E n).indicator fun w ↦ ENNReal.ofReal (charge (s n w) (t n w))
  have hh (n) : ∀ᵐ ω ∂P, f n ω ≤ ENNReal.ofReal ((a n ω + b n ω)*L) ∧ a n ω + b n ω ≤ L+L := by
    filter_upwards [hcap n] with ω hw; by_cases he : ω ∈ E n
    · have hae := (hw he).1; have hbe := (hw he).2
      have hbad (f a : Finset ℕ) : 0 ≤ ((f \ a).card : ℝ)/(R n) ∧ ((f \ a).card : ℝ)/(R n) ≤ f.card / (R n) :=
        ⟨div_nonneg (Nat.cast_nonneg _) (hr n).le,div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) (hr n).le⟩
      have hbs := hbad (s n ω).full (s n ω).keep
      have hbt := hbad (t n ω).full (t n ω).keep
      simp only [a,b,f,indicator_of_mem he]; constructor
      · apply ENNReal.ofReal_le_ofReal; unfold charge; rw [add_mul];
        exact add_le_add (mul_le_mul_of_nonneg_left hbe hbs.1)
          ((mul_le_mul_of_nonneg_right hae hbt.1).trans_eq (mul_comm _ _))
      · exact add_le_add (hbs.2.trans hae) (hbt.2.trans hbe)
    · simp [f,a,b,indicator_of_notMem he,hL]
  have h := tendsto_lintegral_of_dominated_convergence (μ := P) (F := f) (f := fun _ ↦ 0)
    (fun _ ↦ ENNReal.ofReal ((L+L)*L)) (fun n ↦ ((hm n).ennreal_ofReal.indicator (hE n)))
    (fun n ↦ (hh n).mono fun ω hw ↦ hw.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw.2 hL)))
    (by simp [ENNReal.mul_ne_top]) (by
      filter_upwards [hs,ht,ae_all_iff.mpr hh] with ω h1 h2 hw
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ (.of_forall fun _ ↦ bot_le) (.of_forall fun n ↦ (hw n).1)
      simpa [a,b] using ENNReal.tendsto_ofReal ((h1.add h2).mul_const L))
  simpa [f,lintegral_indicator,hE] using h
theorem measurable_charge (n : ℕ) (h1 : Measurable fun ω ↦ (s n ω).full) (h2 : Measurable fun ω ↦ (s n ω).keep)
    (h3 : Measurable fun ω ↦ (t n ω).full) (h4 : Measurable fun ω ↦ (t n ω).keep) :
    Measurable fun ω ↦ charge (s n ω) (t n ω) := by
  have card (g : Ω → Finset ℕ) (hg : Measurable g) : Measurable (fun ω ↦ ((g ω).card : ℝ)) :=
    (measurable_of_countable (fun a : Finset ℕ ↦ (a.card : ℝ))).comp hg
  have diff (f g : Ω → Finset ℕ) (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω ↦ f ω \ g ω) :=
    (measurable_of_countable (fun z : Finset ℕ × Finset ℕ ↦ z.1 \ z.2)).comp (hf.prodMk hg)
  exact (((card _ (diff _ _ h1 h2)).div_const _).mul ((card _ h3).div_const _)).add
    (((card _ h1).div_const _).mul ((card _ (diff _ _ h3 h4)).div_const _))
theorem tendsto_compact_error (sep : ∀ a b, m a ≠ k b) (hR : Tendsto R atTop atTop)
    (Q : ℕ → Measure Ω) {D K : Set Plane} (hD : MeasurableSet D) (hpos : volume D ≠ 0)
    (hK : IsCompact K) (hi : K ⊆ diamond M) {C : ℝ} (hC : 0 ≤ C)
    (f : ℕ → Ω → Plane → Tag A B U V → ℝ) (hf : ∀ n ω x z, |f n ω x z| ≤ C)
    (hcut : ∀ n ω x, x ∉ K → ∀ z, f n ω x z = 0)
    (hbill : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (charge (s n ω) (t n ω)) ∂Q n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ mean (Q n) D (fun ω x ↦ ENNReal.ofReal
      |live (s n ω) (t n ω) x (f n ω x) - kept (s n ω) (t n ω) x (f n ω x)|)) atTop (𝓝 0) := by
  let d := ENNReal.ofReal C * (volume D)⁻¹
  have hd : d ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hpos)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (g := fun _ ↦ 0) (h := fun n ↦ d * ∫⁻ ω, ENNReal.ofReal (charge (s n ω) (t n ω)) ∂Q n)
    (by simpa using ENNReal.Tendsto.const_mul (a := d) hbill (.inr hd)) (.of_forall fun _ ↦ bot_le)
  filter_upwards [safe_on_compact hR hK hi,hR.eventually_gt_atTop 0] with n hn hr
  unfold mean; rw [← lintegral_const_mul' _ _ hd]; apply lintegral_mono; intro ω
  simpa only [d,mul_assoc] using signed_error_le (s n ω) (t n ω) sep hr hD hC (hf n ω)
    (fun x _ ↦ (em (x ∈ K)).imp (hn x) (hcut n ω x))
end Charge
end Erdos101.PairAperture
