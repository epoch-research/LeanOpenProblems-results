import Mathlib

/-!
# Relaxed color minimization with compact local correlation tests

The positive Gaussian multiplier transports bounded measurable partitions into one
weakly compact Hilbert ball; compact quadratic tests there suffice for overlaps.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators ENNReal
namespace HNMin
variable {σ : Measure ℂ}

abbrev PlaneL2 := Lp ℝ 2 (volume : Measure ℂ)

/-- Feasible, possibly fractional, measurable partitions of an open region. -/
def Feas (σ : Measure ℂ) {n : ℕ} (Ω : Set ℂ) (p : Fin n → ℂ → ℝ) : Prop :=
    (∀ i, Measurable (p i)) ∧ (∀ i, ∀ᵐ x ∂volume, 0 ≤ p i x) ∧
    (∀ᵐ x ∂volume, ∑ i, p i x = Ω.indicator (fun _ => (1:ℝ)) x) ∧
    (∀ i, ∀ᵐ x ∂volume, ∀ᵐ u ∂σ, p i x * p i (x-u) = 0)

/-- A family of compact quadratic tests detecting exact vanishing of the a.e. collision product. -/
structure TestFamily (σ : Measure ℂ) where
  A : ℕ → PlaneL2 →L[ℝ] PlaneL2
  compact : ∀ m, IsCompactOperator (A m)
  detect : ∀ b : PlaneL2, 0 ≤ b →
    ((∀ m, inner ℝ b (A m b) = 0) ↔ ∀ᵐ x ∂volume, ∀ᵐ u ∂σ, b x * b (x-u) = 0)

/-- Strictly positive weighting factor for the Hilbert coordinates. -/
def w (x : ℂ) : ℝ := Real.exp (-‖x‖ ^ 2)
/-- Strictly positive weight used in the objective. -/
def W (x : ℂ) := w x ^ 2
lemma w_pos (x : ℂ) : 0 < w x := Real.exp_pos _
lemma weight_pos (x : ℂ) : 0 < W x := sq_pos_of_pos (w_pos x)
lemma w_measurable : Measurable w := by unfold w; fun_prop
lemma weight_measurable : Measurable W := w_measurable.pow_const _
lemma weight_integrable : Integrable W := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (2:ℂ)) (by norm_num) 0 (0:ℂ)).norm
  convert! h using 1
  ext x
  simp [W, w, Complex.norm_exp, sq, ← Real.exp_add]
  ring_nf
lemma w_memLp : MemLp w 2 volume :=
  (memLp_two_iff_integrable_sq w_measurable.aestronglyMeasurable).2 weight_integrable

section WeakBall
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private abbrev wb (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (r : ℝ) :=
  {d : WeakDual ℝ H // d.toStrongDual ∈ Metric.closedBall 0 r}

private noncomputable instance (r : ℝ) : CompactSpace (wb H r) :=
  isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) r)

private def forget {r : ℝ} (d : wb H r) : H := (InnerProductSpace.toDual ℝ H).symm d.1.toStrongDual
private def weakForm (x : H) : WeakDual ℝ H := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H x)
private lemma weakForm_inj : Function.Injective (weakForm (H:=H)) :=
  StrongDual.toWeakDual.injective.comp (InnerProductSpace.toDual ℝ H).injective
private lemma continuous_weakForm : Continuous (weakForm (H:=H)) :=
  WeakDual.continuous_of_continuous_eval fun y => continuous_id.inner (continuous_const (y := y))
private lemma forget_norm {r : ℝ} (d : wb H r) : ‖forget d‖ ≤ r := by
  simpa [forget, Metric.mem_closedBall] using d.2
private lemma forget_apply {r : ℝ} (d : wb H r) (v : H) :
    inner ℝ (forget d) v = d.1 v := InnerProductSpace.toDual_symm_apply
private lemma continuous_forget_test {r : ℝ} (v : H) : Continuous (fun d : wb H r => inner ℝ (forget d) v) := by
  simp_rw [forget_apply]; exact (WeakDual.eval_continuous v).comp continuous_subtype_val
private def ofStrong {r : ℝ} (v : H) (hv : ‖v‖ ≤ r) : wb H r :=
  ⟨weakForm v, by simpa [weakForm, Metric.mem_closedBall] using hv⟩
@[simp] private lemma forget_ofStrong {r : ℝ} (v : H) (hv : ‖v‖ ≤ r) : forget (ofStrong v hv) = v := by
  simp [forget, ofStrong, weakForm]

private lemma compact_cont {r : ℝ} (A : H →L[ℝ] H) (hc : IsCompactOperator A) :
    Continuous (fun d : wb H r => A (forget d)) := by
  let S := closure (A '' Metric.closedBall (0:H) r)
  let : CompactSpace S := isCompact_iff_compactSpace.mp (hc.isCompact_closure_image_closedBall r)
  let f (d : wb H r) : S := ⟨A (forget d), subset_closure (mem_image_of_mem _
    (by simpa [Metric.mem_closedBall] using forget_norm d))⟩
  suffices hf : Continuous f from continuous_subtype_val.comp hf
  have he : IsClosedEmbedding (fun v : S => weakForm v.1) :=
    (continuous_weakForm.comp continuous_subtype_val).isClosedEmbedding (weakForm_inj.comp Subtype.val_injective)
  apply he.isEmbedding.continuous_iff.mpr
  apply WeakDual.continuous_of_continuous_eval
  intro y
  change Continuous (fun d : wb H r => inner ℝ (A (forget d)) y)
  simp_rw [← A.adjoint_inner_right]
  exact continuous_forget_test _

private lemma compact_form_cont {r : ℝ} (A : H →L[ℝ] H) (hc : IsCompactOperator A) :
    Continuous (fun d : wb H r => inner ℝ (forget d) (A (forget d))) := by
  apply continuous_iff_continuousAt.mpr
  intro d
  have hA := (compact_cont A hc).continuousAt (x:=d)
  have hz : Tendsto (fun e : wb H r => inner ℝ (forget e) (A (forget e) - A (forget d))) (𝓝 d) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun e => r * ‖A (forget e) - A (forget d)‖)
    · exact Eventually.of_forall fun e => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (forget_norm e) (norm_nonneg _))
    · simpa using (tendsto_const_nhds (x:=r)).mul ((hA.sub (tendsto_const_nhds (x := A (forget d)))).norm)
  change Tendsto _ _ _
  convert! hz.add (continuous_forget_test (A (forget d))).continuousAt using 1
  · ext e; simp [inner_sub_right]
  · simp
end WeakBall

lemma inner_nonneg_iff (v : PlaneL2) :
    0 ≤ v ↔ ∀ w : PlaneL2, 0 ≤ w → 0 ≤ inner ℝ v w := by
  constructor
  · intro h w hw
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [(Lp.coeFn_nonneg _).2 h, (Lp.coeFn_nonneg _).2 hw] with x hx hx'
    exact mul_nonneg hx' hx
  · intro h
    have hwn : 0 ≤ (Lp.negPart v) := (Lp.coeFn_nonneg _).1 <|
      (Lp.coeFn_negPart_eq_max v).mono fun _ h => h.symm ▸ le_max_right _ _
    have hn := h _ hwn
    have he : inner ℝ v (Lp.negPart v) = -inner ℝ (Lp.negPart v) (Lp.negPart v) := by
      rw [L2.inner_def, L2.inner_def, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_negPart_eq_max v] with x hx
      rw [hx]; simp only [Real.inner_apply]; rcases le_total 0 (v x) with hz | hz
      · simp [max_eq_right (neg_nonpos.mpr hz)]
      · simp [max_eq_left (neg_nonneg.mpr hz)]
    have hv : (Lp.negPart v) = 0 := inner_self_eq_zero.mp (le_antisymm (by linarith) real_inner_self_nonneg)
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [Lp.coeFn_negPart_eq_max v, (Lp.coeFn_zero ℝ 2 (volume:Measure ℂ))] with x hx hx'
    rw [hv, hx'] at hx; change (0:ℝ) = max (-v x) 0 at hx
    change 0 ≤ v x
    linarith [le_max_left (-v x) 0]

/-- Finite partition feasible in the Hilbert coordinates for the multiplier `w`. -/
private def HF {n : ℕ} (t : TestFamily σ) (v : PlaneL2) (b : Fin n → PlaneL2) : Prop :=
  (∀ i, 0 ≤ b i) ∧ (∑ i, b i = v) ∧ ∀ i m, inner ℝ (b i) (t.A m (b i)) = 0

private theorem min_hilbert {n : ℕ} (k : Fin n) (t : TestFamily σ) (v : PlaneL2) (w₀ : PlaneL2)
    (hex : ∃ b : Fin n → PlaneL2, HF t v b) : ∃ b, HF t v b ∧ ∀ c, HF t v c → inner ℝ (b k) w₀ ≤ inner ℝ (c k) w₀ := by
  let D := Fin n → wb PlaneL2 ‖v‖
  let S := {d : D | HF t v fun i => forget (d i)}
  have hmap (b : Fin n → PlaneL2) (hb : HF t v b) : ∃ d ∈ S, ∀ i, forget (d i) = b i := by
    have hbv (i) : b i ≤ v := hb.2.1 ▸ Finset.single_le_sum (f:=b) (fun j _ => hb.1 j) (Finset.mem_univ i)
    have hv : 0 ≤ v := (hb.1 k).trans (hbv k)
    let d (i : Fin n) := ofStrong (b i) (r:=‖v‖) (norm_le_norm_of_abs_le_abs (by
      simpa only [abs_of_nonneg (hb.1 i), abs_of_nonneg hv] using hbv i))
    have hd : (fun i => forget (d i)) = b := by ext1 i; simp [d]
    exact ⟨d, show HF t v _ from hd.symm ▸ hb, congrFun hd⟩
  have hcompact : IsCompact S := by
    apply IsClosed.isCompact
    have h₁ : IsClosed {d : D | ∀ i, 0 ≤ forget (d i)} := by
      simp only [inner_nonneg_iff (forget _), ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_forget_test y).comp (continuous_apply i))
    have h₂ : IsClosed {d : D | ∑ i, forget (d i) = v} := by
      have he : {d : D | ∑ i, forget (d i) = v} =
          ⋂ y : PlaneL2, {d : D | ∑ i, inner ℝ (forget (d i)) y = inner ℝ v y} := by
        ext d; simp only [mem_ofPred_eq, mem_iInter, ← sum_inner]
        exact ⟨fun h y => congrArg (fun z => inner ℝ z y) h, ext_inner_right ℝ⟩
      rw [he]
      exact isClosed_iInter fun y => isClosed_eq (continuous_finsetSum _ fun i _ =>
        (continuous_forget_test y).comp (continuous_apply i)) continuous_const
    have h₃ : IsClosed {d : D | ∀ i m, inner ℝ (forget (d i)) (t.A m (forget (d i))) = 0} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun m => isClosed_eq
        ((compact_form_cont (t.A m) (t.compact m)).comp (continuous_apply i)) continuous_const
    exact h₁.inter (h₂.inter h₃)
  obtain ⟨b₀,h₀⟩ := hex
  obtain ⟨d₀,hd₀,-⟩ := hmap b₀ h₀
  obtain ⟨d,hd,hmin⟩ := hcompact.exists_isMinOn ⟨d₀,hd₀⟩
    (((continuous_forget_test w₀).comp (continuous_apply k)).continuousOn)
  refine ⟨_,hd,fun c hc => ?_⟩
  obtain ⟨e,he,hec⟩ := hmap c hc
  have h : inner ℝ (forget (d k)) w₀ ≤ inner ℝ (forget (e k)) w₀ := hmin he
  rwa [hec] at h

private lemma ae_sub_eq {σ : Measure ℂ} [SFinite σ] {f g : ℂ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (he : f =ᵐ[volume] g) :
    ∀ᵐ x ∂volume, ∀ᵐ u ∂σ, f (x-u) = g (x-u) := by
  apply (Measure.ae_ae_comm (p:=fun (x u : ℂ) => f (x-u) = g (x-u))
    (measurableSet_eq_fun (hf.comp (measurable_fst.sub measurable_snd))
      (hg.comp (measurable_fst.sub measurable_snd)))).2
  apply ae_of_all
  intro u; exact (measurePreserving_sub_right volume u).quasiMeasurePreserving.tendsto_ae.eventually he

private lemma coe_sum {n : ℕ} (s : Finset (Fin n)) (b : Fin n → PlaneL2) :
    ∀ᵐ x ∂volume, (∑ i ∈ s, b i) x = ∑ i ∈ s, b i x := by
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℝ 2 (volume:Measure ℂ))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]; filter_upwards [Lp.coeFn_add (b i) _, ih] with x h h'
    simp only [Pi.add_apply] at h; rw [h, h']

private lemma weighted_sum (Ω : Set ℂ) {n : ℕ} (p : Fin n → ℂ → ℝ) (x : ℂ) :
    ∑ i, (w x * p i x) = Ω.indicator w x ↔ ∑ i, p i x = Ω.indicator (fun _ => (1:ℝ)) x := by
  rw [← Finset.mul_sum]
  by_cases h : x ∈ Ω <;> simp [h, (w_pos x).ne']

lemma Feas.le_one {n : ℕ} {Ω : Set ℂ} {p : Fin n → ℂ → ℝ} (hp : Feas σ Ω p) (i : Fin n) :
    ∀ᵐ x ∂volume, p i x ≤ 1 := by
  filter_upwards [hp.2.2.1, ae_all_iff.mpr hp.2.1] with x hs h₀
  have h := Finset.single_le_sum (f:=fun i => p i x) (fun j _ => h₀ j) (Finset.mem_univ i)
  rw [hs] at h
  by_cases hx : x ∈ Ω <;> simp [hx] at h <;> linarith

private lemma weighted_mem {n : ℕ} {Ω : Set ℂ} {p : Fin n → ℂ → ℝ} (hp : Feas σ Ω p) (i) :
    MemLp (fun x => w x * p i x) 2 volume := by
  apply w_memLp.mono' ((w_measurable.mul (hp.1 i)).aestronglyMeasurable)
  filter_upwards [hp.2.1 i, hp.le_one i] with x h₀ h₁
  change ‖w x * p i x‖ ≤ w x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (w_pos x).le h₀)]
  exact mul_le_of_le_one_right (w_pos x).le h₁

private def WVec : PlaneL2 := w_memLp.toLp w
private def Target (Ω : Set ℂ) (hΩ : MeasurableSet Ω) : PlaneL2 := (w_memLp.indicator hΩ).toLp _

private def pack {n : ℕ} {Ω : Set ℂ} {p : Fin n → ℂ → ℝ} (hp : Feas σ Ω p) (i : Fin n) : PlaneL2 :=
  (weighted_mem hp i).toLp _

private lemma pack_coe {n : ℕ} {Ω : Set ℂ} {p : Fin n → ℂ → ℝ} (hp : Feas σ Ω p) (i : Fin n) :
    ⇑(pack hp i) =ᵐ[volume] fun x => w x * p i x := MemLp.coeFn_toLp _

private lemma pack_feas [SFinite σ] {n : ℕ} (t : TestFamily σ) {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    {p : Fin n → ℂ → ℝ} (hp : Feas σ Ω p) : HF t (Target Ω hΩ) (pack hp) := by
  have hn (i) : 0 ≤ pack hp i := by
    apply (Lp.coeFn_nonneg _).1
    filter_upwards [pack_coe hp i, hp.2.1 i] with x h h'; exact h ▸ mul_nonneg (w_pos x).le h'
  refine ⟨hn, ?_, fun i => (t.detect _ (hn i)).mpr ?_⟩
  · apply Lp.ext
    filter_upwards [coe_sum Finset.univ (pack hp), ae_all_iff.mpr (pack_coe hp),
      (w_memLp.indicator hΩ).coeFn_toLp, hp.2.2.1] with x hs hl ht he
    rw [hs, Finset.sum_congr rfl (fun i _ => hl i), (weighted_sum Ω p x).mpr he]
    exact ht.symm
  · filter_upwards [pack_coe hp i, ae_sub_eq (σ := σ) (Lp.stronglyMeasurable (pack hp i)).measurable
        (w_measurable.mul (hp.1 i)) (pack_coe hp i), hp.2.2.2 i] with x hx hy hxy
    filter_upwards [hy, hxy] with u hu hh
    rw [hx, hu]; rcases mul_eq_zero.mp hh with h | h <;> simp [h]

private def unpack {n : ℕ} (b : Fin n → PlaneL2) (i : Fin n) (x : ℂ) : ℝ := b i x / w x

private lemma unpack_feas {n : ℕ} (t : TestFamily σ) {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    {b : Fin n → PlaneL2} (hb : HF t (Target Ω hΩ) b) : Feas σ Ω (unpack b) := by
  refine ⟨fun i => (Lp.stronglyMeasurable (b i)).measurable.div w_measurable, fun i => ?_, ?_, fun i => ?_⟩
  · filter_upwards [(Lp.coeFn_nonneg _).2 (hb.1 i)] with x hx using div_nonneg hx (w_pos x).le
  · filter_upwards [coe_sum Finset.univ b, (w_memLp.indicator hΩ).coeFn_toLp] with x hs ht
    apply (weighted_sum Ω _ x).mp
    have hh (i : Fin n) : w x * unpack b i x = b i x := by unfold unpack; field_simp [(w_pos x).ne']
    simp only [hh]
    rw [← hs, hb.2.1]; exact ht
  · filter_upwards [(t.detect (b i) (hb.1 i)).mp (hb.2.2 i)] with x hx
    filter_upwards [hx] with u hu
    simp only [unpack, div_mul_div_comm, hu, zero_div]

private lemma objective_pack {n : ℕ} {Ω : Set ℂ} {p : Fin n → ℂ → ℝ} (hp : Feas σ Ω p) (k : Fin n) :
    inner ℝ (pack hp k) WVec = ∫ x, W x * p k x := by
  rw [L2.inner_def]; apply integral_congr_ae
  filter_upwards [pack_coe hp k, w_memLp.coeFn_toLp] with x hx hw
  change WVec x = w x at hw
  simp only [Real.inner_apply, hx, hw, W]; ring

private lemma objective_unpack {n : ℕ} (b : Fin n → PlaneL2) (k : Fin n) :
    inner ℝ (b k) WVec = ∫ x, W x * unpack b k x := by
  rw [L2.inner_def]; apply integral_congr_ae
  filter_upwards [w_memLp.coeFn_toLp] with x hw
  change WVec x = w x at hw
  simp only [Real.inner_apply, hw, W, unpack]; field_simp [(w_pos x).ne']

/-- A fractional measurable collision-free coloring minimizing the mass of any specified color.
No boundedness of the domain is required. -/
theorem exists_min_relax {σ : Measure ℂ} [SFinite σ] (t : TestFamily σ)
    {n : ℕ} {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (hex : ∃ p : Fin n → ℂ → ℝ, Feas σ Ω p) (k : Fin n) :
    ∃ p, Feas σ Ω p ∧ ∀ q, Feas σ Ω q → (∫ x, W x * p k x) ≤ (∫ x, W x * q k x) := by
  obtain ⟨p₀,h₀⟩ := hex
  obtain ⟨b,hb,hmin⟩ := min_hilbert k t (Target Ω hΩ) WVec ⟨_, pack_feas t hΩ h₀⟩
  refine ⟨unpack b, unpack_feas t hΩ hb, ?_⟩
  intro q hq
  rw [← objective_unpack, ← objective_pack hq]
  exact hmin _ (pack_feas t hΩ hq)

#print axioms exists_min_relax
end HNMin
