import Submission.Projective

/-!
# No concentration in hyperplanes

A fixed hyperplane of the affine labels can contain zero, one or all four members of
a marked edge. With just one member inside, sending it to infinity gives a fixed
additive relation on the other three for each possible cross ratio. Countability and
`rareLemma` exclude this case. Nonsplitting and full rank give diffuseness. Compactness
of the unit sphere then yields uniform sparsity on the growing windows.
-/

/- The palette of a cloud gives zero mass to every proper linear hyperplane. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

namespace Scene
variable {g : ℝ} {d : ℕ} {μ : Law g}

/-- A live event with some, but not all, slots in the hyperplane, and
with a prescribed cross ratio. The slot `e` lies in the hyperplane. -/
private def mixedRatio (f : Vec (Axis d)) (a b c e : Slot) (t : ℝ) (i : Z) (x : Scene g) :=
  x.live i ∧ f ⬝ᵥ zed d (x.line i e).hue = 0 ∧
    (∃ m, f ⬝ᵥ zed d (x.line i m).hue ≠ 0) ∧ ratio4 (x.vel i) a b c e = t

private lemma measurable_ratio (a b c e : Slot) :
    Measurable (fun x : Scene g => ratio4 (x.vel 0) a b c e) := by
  have h (k : Slot) : Measurable (fun x : Scene g => x.vel 0 k) :=
    (cont_vel.comp (cont_line 0 k).fst).measurable
  exact (((h c).sub (h a)).mul ((h b).sub (h e))).div
    (((h c).sub (h b)).mul ((h a).sub (h e)))

private lemma measurable_mixedRatio (f : Vec (Axis d)) (a b c e : Slot) (t : ℝ) :
    MeasurableSet {x : Scene g | mixedRatio f a b c e t 0 x} := by
  have hz (k : Slot) : MeasurableSet {x : Scene g | f ⬝ᵥ zed d (x.line 0 k).hue = 0} :=
    measurableSet_eq_fun (continuous_const.dotProduct
      ((cont_zed d).comp (cont_line 0 k).fst)).measurable measurable_const
  have hn : MeasurableSet {x : Scene g | ∃ m, f ⬝ᵥ zed d (x.line 0 m).hue ≠ 0} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun m => (hz m).compl
  exact (clopen_live 0).isClosed.measurableSet.inter ((hz e).inter
    (hn.inter (measurableSet_eq_fun (measurable_ratio a b c e) measurable_const)))

/-- Fixing the ratio makes each of the three scales in the division relation
independent of the event, so that the rarity bound applies. -/
private lemma ae_not_mixedRatio (h : Cloud d μ) (f : Vec (Axis d))
    {a b c e : Slot} (hd : Dist4 a b c e) (t : ℝ) :
    ∀ᵐ x ∂(μ : Measure (Scene g)), ¬ mixedRatio f a b c e t 0 x := by
  rw [ae_iff]
  simp only [not_not]
  by_contra hpos
  have hf : Frequent μ {x | mixedRatio f a b c e t 0 x} :=
    ⟨measurable_mixedRatio f a b c e t, ENNReal.toReal_pos hpos (measure_ne_top _ _)⟩
  obtain ⟨δ, hδ, hflood⟩ := floodLemma h hf 0
  obtain ⟨N, hN⟩ := rareLemma δ hδ
  obtain ⟨n, hn, x, L, S, hx⟩ := hflood N
  have hs (i : ↥S) : mixedRatio f a b c e t i x := by
    have hi : mixedRatio f a b c e t (0 + i.val) x := hx.shifts i i.property
    rwa [zero_add] at hi
  have hline (k : Slot) (i : ↥S) : x.line i k ∈ L :=
    hx.patches i i.property (x.mem_patch.mpr
      ⟨i, by simp [mem_sqAt, mem_sq], (hs i).1, k, rfl⟩)
  let w (k : Slot) (i : ↥S) : ↥L := ⟨x.line i k, hline k i⟩
  have hinj : Set.InjOn (fun i => (w b i, w c i)) (↑(univ : Finset ↥S)) := by
    intro i _ j _ hij
    obtain ⟨hb, hc⟩ := Prod.mk.inj hij
    exact Subtype.ext (x.event_inj h.pos (hs i).1 (hs j).1 hd.2.2.2.1
      (congrArg Subtype.val hb) (congrArg Subtype.val hc))
  let y (l : ↥L) := f ⬝ᵥ zed d l.val.hue
  have hL : Fintype.card ↥L ≤ n := (Fintype.card_coe L).trans_le hx.bound
  have hrare := hN (pts d L) hx.pin.1 n hn hL univ (w b) (w c) (w a) hinj
    (fun l => t / y l) (fun l => (1-t) / y l) (fun l => 1 / y l) (by
      intro i _
      obtain ⟨hl, he, hm, ht⟩ := hs i
      rw [← ht]
      exact divideLemma h.pos hx.fits hl a b c e hd f he hm)
  rw [card_univ, Fintype.card_coe] at hrare
  exact hrare.not_ge hx.many

/-- The cross ratio at the origin is algebraic almost surely. Consequently
one can rule out mixed live events by excluding only countably many ratios. -/
private lemma ae_origin (h : Cloud d μ) (f : Vec (Axis d)) :
    ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ e, x.live 0 → f ⬝ᵥ zed d (x.line 0 e).hue = 0 →
      ∀ m, f ⬝ᵥ zed d (x.line 0 m).hue = 0 := by
  have slots : ∀ e : Slot, ∃ a b c, Dist4 a b c e := by unfold Dist4; decide
  refine ae_all_iff.mpr fun e => ?_
  obtain ⟨a, b, c, hd⟩ := slots e
  have hc : algReals.Countable := Algebraic.countable ℚ ℝ
  have halg : ∀ᵐ x ∂(μ : Measure (Scene g)), x.live 0 → ratio4 (x.vel 0) a b c e ∈ algReals := by
    refine inherit_patch h ?_ 0 ?_
    · exact MeasurableSet.imp (clopen_live 0).isClosed.measurableSet
        (hc.measurableSet.preimage (measurable_ratio a b c e))
    · intro x _ hfit hpin hl
      exact ratioLemma h.pos hfit hpin hl (fun k =>
        x.mem_patch.mpr ⟨0, by simp [mem_sq], hl, k, rfl⟩) a b c e hd
  have hno : ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ t ∈ algReals, ¬ mixedRatio f a b c e t 0 x :=
    (ae_ball_iff hc).mpr fun t _ => ae_not_mixedRatio h f hd t
  filter_upwards [halg, hno] with x hx hn hl he m
  by_contra hm
  exact hn _ (hx hl) ⟨hl, he, ⟨m, hm⟩, rfl⟩

/-- Invariance gives monochromaticity at all sites; the full family of
coordinates precludes having every wire in the hyperplane. -/
private lemma ae_wires (h : Cloud d μ) (f : Vec (Axis d)) (hf : f ≠ 0) :
    ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ l ∈ x.lines, f ⬝ᵥ zed d l.hue ≠ 0 := by
  let F (s : Hue) := f ⬝ᵥ zed d s
  have hF : Continuous F := continuous_const.dotProduct (cont_zed d)
  let color (s : Hue) : Bool := if F s = 0 then true else false
  have hc : Measurable color := Measurable.ite
    (measurableSet_eq_fun hF.measurable measurable_const) measurable_const measurable_const
  have he : ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ i, x.live i → ∀ k m,
      color (x.line i k).hue = color (x.line i m).hue := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [(h.ext.1 i).quasiMeasurePreserving.ae (ae_origin h f)] with x hx hl k m
    simp only [live_shift, line_shift, zero_add] at hx
    have hk : F (x.line i k).hue = 0 ↔ F (x.line i m).hue = 0 :=
      ⟨fun h₁ => hx k hl h₁ m, fun h₂ => hx m hl h₂ k⟩
    simp only [color, hk]
  obtain ⟨_, _, hp, hm, _⟩ := h
  obtain ⟨b, hb⟩ := hm.toChosen.mono hp color hc he
  cases b with
  | false => simpa [color, F] using hb
  | true =>
    exfalso
    apply hf
    apply hm.full f
    apply (palette_zero hm.ext.1 hm.spend hF).mpr
    simpa [color] using hb

/-- The tent tests majorize the indicator of the zero set. If almost every
scene avoids it, the corresponding readings eventually vanish on each such
scene, and are dominated by its fee. -/
private lemma palette_avoids (hi : Integrable fee (μ : Measure (Scene g)))
    {F : Hue → ℝ} (hF : Continuous F)
    (h : ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ l ∈ x.lines, F l.hue ≠ 0) :
    ∀ᵐ s ∂palette μ, F s ≠ 0 := by
  let u (n : ℕ) (s : Hue) := tent ((n : ℝ) * F s)
  have hu (n : ℕ) : Continuous (u n) := cont_tent.comp (continuous_const.mul hF)
  have hb (n : ℕ) (x : Scene g) : ‖read (u n) x‖ ≤ fee x := by
    unfold fee read
    split
    · rw [Real.norm_eq_abs]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun l _ => ?_)
      rw [abs_of_nonneg (mul_nonneg (tent_nn _) (tent_nn _))]
      exact mul_le_mul_of_nonneg_left (tent_le _) (tent_nn _)
    · simp
  have hzero : ∀ᵐ x ∂(μ : Measure (Scene g)),
      Tendsto (fun n => read (u n) x) atTop (𝓝 0) := by
    filter_upwards [h] with x hx
    apply tendsto_nhds_of_eventually_eq
    by_cases hfin : x.Fine
    · have hv : ∀ᶠ n in atTop, ∀ l ∈ x.win 1, u n l.hue = 0 := by
        refine (Finset.eventually_all _).mpr fun l hl => ?_
        have hp := abs_pos.mpr (hx l (hfin.mem.mp hl).1)
        have hlim : Tendsto (fun n : ℕ => (n : ℝ) * |F l.hue|) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const hp
        filter_upwards [hlim.eventually (eventually_ge_atTop 1)] with n hn
        exact tent_eq_zero (by rw [abs_mul, Nat.abs_cast]; exact hn)
      filter_upwards [hv] with n hn
      rw [read, if_pos hfin]
      exact sum_eq_zero fun l hl => by rw [hn l hl, mul_zero]
    · exact Eventually.of_forall fun n => if_neg hfin
  have hlim : Tendsto (fun n => ∫ s, u n s ∂palette μ) atTop (𝓝 0) := by
    simp_rw [fun n => palette_colors hi _ (hu n)]
    simpa using tendsto_integral_of_dominated_convergence (F := fun n => read (u n))
      (f := fun _ => 0) fee (fun n => (measurable_read (hu n)).aestronglyMeasurable)
      hi (fun n => Eventually.of_forall (hb n)) hzero
  have hA : MeasurableSet {s | F s = 0} := (isClosed_eq hF continuous_const).measurableSet
  rw [ae_iff, ← measureReal_eq_zero_iff]
  simp only [not_ne_iff]
  refine le_antisymm (ge_of_tendsto' hlim ?_) measureReal_nonneg
  intro n
  rw [← integral_indicator_one hA]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hA)
    ((hu n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
  intro s
  by_cases hs : s ∈ {s | F s = 0}
  · rw [Set.indicator_of_mem hs]
    change F s = 0 at hs
    simp [u, hs, tent]
  · rw [Set.indicator_of_notMem hs]
    exact tent_nn _

theorem diffuseLemma : DiffuseLemma := by
  intro g d μ h f hf
  exact palette_avoids (h.best.spend.integrable h.ext.1)
    (continuous_const.dotProduct (cont_zed d)) (ae_wires h f hf)

end Scene
end
end Four

/- Uniform hyperplane sparsity on a growing window of a typical scene. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

namespace Scene
variable {g : ℝ} {d : ℕ} {ν : Measure Hue}

private lemma eval_lift (a : Vec (Ext d)) (p : Deck) :
    a ⬝ᵥ lift d p = a none * p.2 + (fun i => a (some i)) ⬝ᵥ zed d p.1 := by
  rw [dotProduct, Fintype.sum_option]
  rfl

/-- If the intercept coefficient vanishes, diffuseness handles almost every hue.
Otherwise at most one intercept per hue lies on the hyperplane. -/
private lemma lift_ae_ne (hν : Diffuse d ν) (q : Hue → ℝ) (a : Vec (Ext d)) (ha : a ≠ 0) :
    ∀ᵐ p ∂chamber ν q, a ⬝ᵥ lift d p ≠ 0 := by
  unfold chamber
  apply ae_restrict_of_ae
  have hc : Continuous (fun p => a ⬝ᵥ lift d p) := continuous_const.dotProduct (cont_lift d)
  refine (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun hc continuous_const).measurableSet).mpr ?_
  by_cases h : a none = 0
  · have htail : (fun i => a (some i)) ≠ 0 := by
      intro he
      apply ha
      funext j
      cases j with
      | none => exact h
      | some i => exact congrFun he i
    filter_upwards [hν _ htail] with s hs
    exact Eventually.of_forall fun b => by simpa only [eval_lift, h, zero_mul, zero_add] using hs
  · refine Eventually.of_forall fun s => ?_
    let c := (fun i => a (some i)) ⬝ᵥ zed d s
    filter_upwards [volume.ae_ne (-c / a none)] with b hb
    intro he
    apply hb
    rw [eq_div_iff h, mul_comm]
    rw [eval_lift] at he
    exact eq_neg_of_add_eq_zero_left he

private def unitStrip : Set Deck := {p | |p.2| ≤ 1}

private lemma compact_unitStrip : IsCompact unitStrip := by
  have he : unitStrip = Set.univ ×ˢ Set.Icc (-1:ℝ) 1 := by
    ext p
    simp [unitStrip, abs_le]
  rw [he]
  exact isCompact_univ.prod isCompact_Icc

/-- Twice a sufficiently narrow tent has small integral but is strictly above
one on the hyperplane. -/
private lemma small_test [IsFiniteMeasure ν] (hν : Diffuse d ν) {a : Vec (Ext d)} (ha : a ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Deck → ℝ, Continuous f ∧ (∀ p, 0 ≤ f p) ∧
      (∫ p, f p ∂chamber ν (fun _ => 1)) < ε ∧ (∀ p, a ⬝ᵥ lift d p = 0 → 1 < f p) := by
  let η := chamber ν (fun _ => 1)
  let F (p : Deck) := a ⬝ᵥ lift d p
  have hF : Continuous F := continuous_const.dotProduct (cont_lift d)
  let u (m : ℕ) (p : Deck) := 2 * tent ((m:ℝ) * F p)
  have hu (m : ℕ) : Continuous (u m) :=
    continuous_const.mul (cont_tent.comp (continuous_const.mul hF))
  have hi : Integrable (fun _ : Deck => (2:ℝ)) η := by
    change IntegrableOn (fun _ => (2:ℝ)) unitStrip (ν.prod volume)
    exact continuous_const.continuousOn.integrableOn_compact compact_unitStrip
  have hb (m : ℕ) : ∀ᵐ p ∂η, ‖u m p‖ ≤ 2 := by
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ u m p from mul_nonneg (by norm_num) (tent_nn _))]
    exact mul_le_of_le_one_right (by norm_num) (tent_le _)
  have hz : ∀ᵐ p ∂η, Tendsto (fun m => u m p) atTop (𝓝 0) := by
    filter_upwards [lift_ae_ne hν (fun _ => 1) a ha] with p hp
    apply tendsto_nhds_of_eventually_eq
    have ht : Tendsto (fun m : ℕ => (m:ℝ) * |F p|) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr hp)
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with m hm
    have he : 1 ≤ |(m:ℝ) * F p| := by rwa [abs_mul, Nat.abs_cast]
    exact mul_eq_zero_of_right _ (tent_eq_zero he)
  have hlim : Tendsto (fun m => ∫ p, u m p ∂η) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (F := u) (f := fun _ => 0)
      (fun _ => 2) (fun m => (hu m).aestronglyMeasurable) hi hb hz
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hε).exists
  refine ⟨u m, hu m, fun p => mul_nonneg (by norm_num) (tent_nn _), hm, ?_⟩
  intro p hp
  norm_num [u, F, hp, tent]

/-- The same test majorizes the zero-set indicator for nearby coefficients
simultaneously at every point of the compact strip. -/
private lemma nearby {a : Vec (Ext d)} {f : Deck → ℝ} (hf : Continuous f)
    (h : ∀ p, a ⬝ᵥ lift d p = 0 → 1 < f p) :
    ∀ᶠ u in 𝓝 a, ∀ p ∈ unitStrip, u ⬝ᵥ lift d p = 0 → 1 ≤ f p := by
  apply compact_unitStrip.eventually_forall_of_forall_eventually
  intro p _
  by_cases hp : a ⬝ᵥ lift d p = 0
  · have ht : ∀ᶠ z : Vec (Ext d) × Deck in 𝓝 (a,p), 1 < f z.2 :=
      continuousAt_const.eventually_lt (hf.comp continuous_snd).continuousAt (h p hp)
    exact ht.mono fun _ hz _ => hz.le
  · have hc : Continuous (fun z : Vec (Ext d) × Deck => z.1 ⬝ᵥ lift d z.2) :=
      continuous_fst.dotProduct ((cont_lift d).comp continuous_snd)
    exact (hc.continuousAt.eventually_ne hp).mono fun _ hz he => (hz he).elim

/-- Sampling bounds the number of zeros for each neighborhood of coefficients.
Compactness of the sphere makes the eventual bound uniform. -/
private lemma scaled_count [IsFiniteMeasure ν] (hν : Diffuse d ν) {x : Scene g} (hx : x.Fine)
    (hs : Sampled (chamber ν (fun _ => 1)) (fun n => x.win n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Metric.sphere (0 : Vec (Ext d)) 1,
      ((univ.filter fun l : ↥(x.win n) => u ⬝ᵥ lift d (dataAt n l) = 0).card : ℝ) ≤ ε*n := by
  let P (n : ℕ) (u : Vec (Ext d)) :=
    ((univ.filter fun l : ↥(x.win n) => u ⬝ᵥ lift d (dataAt n l) = 0).card : ℝ) ≤ ε*n
  have hev : ∀ᶠ z : ℕ × Vec (Ext d) in atTop ×ˢ 𝓝ˢ (Metric.sphere 0 1), P z.1 z.2 := by
    simp only [(isCompact_sphere (0 : Vec (Ext d)) 1).prod_nhdsSet_eq_biSup, eventually_iSup]
    intro a ha
    obtain ⟨f,hf,hpos,hi,hmajor⟩ := small_test hν (Metric.ne_of_mem_sphere ha one_ne_zero) hε
    have hs' := ((hs f hf).eventually_lt_const hi).and (eventually_gt_atTop 0)
    filter_upwards [hs'.prod_mk (nearby hf hmajor)] with ⟨n,u⟩ h
    rcases h with ⟨⟨hm,hn⟩,hu⟩
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    unfold P
    refine le_trans ?_ ((div_lt_iff₀ hn').mp hm).le
    rw [← sum_boole, ← sum_attach (x.win n) (fun l => f (dataAt n l)), univ_eq_attach]
    refine sum_le_sum fun l _ => ?_
    split
    · rename_i hl
      refine hu _ ?_ hl
      change |(l : Wire).b / (n:ℝ)| ≤ 1
      rw [abs_div, abs_of_pos hn', div_le_iff₀ hn', one_mul]
      exact (hx.mem.mp l.property).2
    · exact hpos _
  exact hev.curry.mono fun _ h => h.self_of_nhdsSet

/-- Absorb the scale into the intercept coefficient, then normalize the vector. -/
private lemma scaled_normal {n : ℕ} (hn : 0 < n) {a : Vec (Ext d)} (ha : a ≠ 0) :
    ∃ u ∈ Metric.sphere (0 : Vec (Ext d)) 1, ∀ l : Wire,
      a ⬝ᵥ pointLift d l = 0 → u ⬝ᵥ lift d (dataAt n l) = 0 := by
  let v : Vec (Ext d) := fun j => Option.elim j (a none * n) (fun i => a (some i))
  have hn0 : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hv : v ≠ 0 := by
    intro he
    apply ha
    funext j
    cases j with
    | none =>
      have h0 : a none * n = 0 := congrFun he none
      exact (mul_eq_zero.mp h0).resolve_right hn0
    | some i => exact congrFun he (some i)
  refine ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv),
    fun l hl => ?_⟩
  have he : v ⬝ᵥ lift d (dataAt n l) = a ⬝ᵥ pointLift d l := by
    simp only [pointLift, eval_lift, v, Option.elim_none, Option.elim_some, dataAt, Wire.deck,
      mul_assoc, mul_div_cancel₀ _ hn0]
  rw [smul_dotProduct, he, hl, smul_zero]

/-- Every proper hyperplane meets a sublinear number of wires in the window,
uniformly in the choice of hyperplane. -/
theorem thinLemmaWin : ThinLemmaWin := by
  intro g d μ x h hν hx ε hε
  have hq : Aperture (fun _ => 1) := ⟨continuous_const, fun _ => ⟨le_rfl, by norm_num⟩⟩
  have hs := apertureLemma hx.1 (hx.law h.ext.1 h.best.spend) _ hq
  have he (n : ℕ) :
      (x.win (3*(n:ℝ))).filter (fun l => |l.b| ≤ (n:ℝ)*1) = x.win n := by
    ext l
    simp only [mem_filter, hx.1.mem, mul_one]
    constructor
    · exact fun hl => ⟨hl.1.1,hl.2⟩
    · rintro ⟨hl,hb⟩
      exact ⟨⟨hl,hb.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))⟩,hb⟩
  simp_rw [he] at hs
  filter_upwards [scaled_count hν hx.1 hs hε, eventually_gt_atTop 0] with n hc hn a ha
  obtain ⟨u,hu,hu'⟩ := scaled_normal hn ha
  refine le_trans ?_ (hc u hu)
  exact Nat.cast_le.mpr (card_le_card (monotone_filter_right _ fun l _ => hu' l))

end Scene
end
end Four

/- Uniform linear size bounds for the windows of typical scenes. -/
namespace Four.Scene
noncomputable section
open Filter Topology MeasureTheory Finset

variable {g : ℝ}

/-- The unit aperture with constant test function gives a limiting window
size per unit radius depending only on the law, not on the scene. -/
private lemma view_upper {d : ℕ} {μ : Law g} (h : Cloud d μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, Typical μ x → ∀ᶠ n : ℕ in atTop,
      ((x.viewAt n).card : ℝ) ≤ C * n := by
  let M := ∫ _p : Deck, (1 : ℝ) ∂chamber (palette μ) (fun _ => 1)
  refine ⟨max 1 ((M + 1) * 4), le_max_left _ _, ?_⟩
  intro x hx
  have hq : Aperture (fun _ => 1) := ⟨continuous_const, fun _ => ⟨le_rfl, by norm_num⟩⟩
  have hs := apertureLemma hx.1 (hx.law h.ext.1 h.best.spend) _ hq (fun _ => 1) continuous_const
  have he (n : ℕ) :
      (x.win (3 * (n : ℝ))).filter (fun l => |l.b| ≤ (n : ℝ) * 1) = x.win n := by
    ext l
    simp only [mem_filter, hx.1.mem, mul_one]
    constructor
    · exact fun hl => ⟨hl.1.1, hl.2⟩
    · rintro ⟨hl, hb⟩
      exact ⟨⟨hl, hb.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))⟩, hb⟩
  simp_rw [he] at hs
  have hlim : Tendsto (fun n : ℕ => ((x.win n).card : ℝ) / n) atTop (𝓝 M) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using hs
  have hfour : Tendsto (fun n : ℕ => 4*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 4)) tendsto_id
  filter_upwards [hfour.eventually (hlim.eventually_lt_const (lt_add_one M)),
    eventually_gt_atTop 0] with n hsize hn
  have hb := ((div_lt_iff₀ (show (0 : ℝ) < ↑(4*n : ℕ) by positivity)).mp hsize).le
  rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))

/-- Every live site contributes in every slot, and each wire can serve at
most one site per column. Cancel one side length from the event count. -/
private lemma plenty_of_avg {x : Scene g} (hx : x.Fine) {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : 0 < p) (havg : p / 2 < (act g).avg n event x) :
    Plenty (x.viewAt n) (p * n) := by
  classical
  simp only [Act.avg, event, live_shift, zero_add, sum_boole] at havg
  have hlow : p / 2 * (2 * (n : ℝ) + 1)^2 ≤ (((sq n).filter x.live).card : ℝ) := by
    have h := ((lt_div_iff₀ (Nat.cast_pos.mpr (sq_card_pos n))).mp havg).le
    rw [sq_card] at h
    push_cast at h
    exact h
  intro k
  let D := (x.viewAt n).filter fun l => l.k = k
  have hcount : ((sq n).filter x.live).card ≤ (2*n+1) * D.card := by
    refine (card_le_card ?_).trans (x.touches_card n D)
    intro i hi
    obtain ⟨his, hi⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨his, hi, k, mem_filter.mpr ⟨hx.mem.mpr ⟨x.line_mem hi k, ?_⟩, rfl⟩⟩
    refine (x.line_bound his k).trans ?_
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (n : ℝ) + 1 by positivity)
  calc
    _ ≤ (2 * (n : ℝ) + 1) * (p * n + p / 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    _ = p / 2 * (2 * (n : ℝ) + 1)^2 := by ring
    _ ≤ _ := hlow.trans (by exact_mod_cast hcount)

/-- The density and the aperture mass give common constants for almost every scene. -/
theorem shapeLemma : ShapeLemma := by
  intro g d μ h
  obtain ⟨C, hC, hu⟩ := view_upper h
  refine ⟨density μ, C, h.density, hC, ?_⟩
  have havg := (act g).avg_ae h.ext (f := event)
    (cont_event.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    cont_event.measurable
  filter_upwards [typical_ae h.ext h.best.spend, havg] with x hx ha
  filter_upwards [hu x hx, ha.eventually_const_lt (half_lt_self h.density),
    eventually_ge_atTop 1] with n hc he hn
  exact ⟨plenty_of_avg hx.1 hn h.density he, hc⟩

end
end Four.Scene

/- Borel tests on windows, using countably many tuples of observing ports. -/
namespace Four.Scene
noncomputable section
open MeasureTheory

variable {g : ℝ} {x : Scene g}

private abbrev portWire (x : Scene g) (p : Port) := x.line p.1 p.2

private def winPort (x : Scene g) (R : ℝ) (p : Port) : Prop :=
  x.live p.1 ∧ |(x.portWire p).b| ≤ R

private lemma mem_win_iff (hx : x.Fine) {R : ℝ} {l : Wire} :
    l ∈ x.win R ↔ ∃ p : Port, x.winPort R p ∧ x.portWire p = l := by
  rw [hx.mem]
  constructor
  · rintro ⟨⟨i, hi, k, rfl⟩, hb⟩
    exact ⟨(i, k), ⟨hi, hb⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hb⟩, rfl⟩
    exact ⟨x.line_mem hp p.2, hb⟩

private lemma measurableSet_winPort (R : ℝ) (p : Port) :
    MeasurableSet {x : Scene g | x.winPort R p} :=
  (clopen_live (g := g) p.1).isClosed.measurableSet.inter
    (isClosed_le (cont_line p.1 p.2).snd.fst.abs (continuous_const (y := R))).measurableSet

private lemma measurableSet_port_eq (p q : Port) :
    MeasurableSet {x : Scene g | x.portWire p = x.portWire q} :=
  (isClosed_eq (cont_line (g := g) p.1 p.2) (cont_line q.1 q.2)).measurableSet

-- Universal tests over the window need only be checked at the countably many ports.
private lemma measurableSet_forall_win (R : ℝ) (T : Scene g → Wire → Prop)
    (hT : ∀ p, MeasurableSet {x : Scene g | T x (x.portWire p)}) :
    MeasurableSet {x : Scene g | x.Fine ∧ ∀ l ∈ x.win R, T x l} := by
  have he : {x : Scene g | x.Fine ∧ ∀ l ∈ x.win R, T x l} =
      {x : Scene g | x.Fine ∧ ∀ p, x.winPort R p → T x (x.portWire p)} := by
    ext x
    refine and_congr_right fun hx => ?_
    constructor
    · intro h p hp
      exact h _ ((mem_win_iff hx).mpr ⟨p, hp, rfl⟩)
    · intro h l hl
      obtain ⟨p, hp, rfl⟩ := (mem_win_iff hx).mp hl
      exact h p hp
  rw [he, Set.ofPred_and, Set.ofPred_forall]
  exact measurableSet_fine.inter (MeasurableSet.iInter fun p =>
    (measurableSet_winPort R p).imp (hT p))

-- Enumerate wires without repetitions, even when several ports see the same wire.
private def Enumerates (x : Scene g) (R : ℝ) {n : ℕ} (p : Fin n → Port) : Prop :=
  (∀ i, x.winPort R (p i)) ∧
  (∀ i j, x.portWire (p i) = x.portWire (p j) → i = j) ∧
  x.Fine ∧ ∀ l ∈ x.win R, ∃ i, x.portWire (p i) = l

private lemma measurableSet_enumerates (R : ℝ) {n : ℕ} (p : Fin n → Port) :
    MeasurableSet {x : Scene g | x.Enumerates R p} := by
  unfold Enumerates
  rw [Set.ofPred_and, Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_winPort R (p i)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (measurableSet_port_eq (p i) (p j)).imp (MeasurableSet.const (i = j))
  · refine measurableSet_forall_win R (fun x l => ∃ i, x.portWire (p i) = l) fun q => ?_
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_port_eq (p i) q

private lemma measurableSet_recognized (R : ℝ) {P : Finset Wire → Prop} (hP : Recognized P) :
    MeasurableSet {x : Scene g | x.Fine ∧ P (x.win R)} := by
  choose Q hQ hPQ using fun n : ℕ => hP (Fin n)
  have he : {x : Scene g | x.Fine ∧ P (x.win R)} =
      {x : Scene g | ∃ n : ℕ, ∃ p : Fin n → Port,
        x.Enumerates R p ∧ Q n (fun i => x.portWire (p i))} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      let n := Fintype.card ↥(x.win R)
      let e : Fin n ≃ ↥(x.win R) := (Fintype.equivFin _).symm
      choose p hp hw using fun i : Fin n => (mem_win_iff hx).mp (e i).property
      refine ⟨n, p, ⟨hp, ?_, hx, ?_⟩, ?_⟩
      · intro i j hij
        exact e.injective (Subtype.ext ((hw i).symm.trans (hij.trans (hw j))))
      · intro l hl
        obtain ⟨i, hi⟩ := e.surjective ⟨l, hl⟩
        exact ⟨i, (hw i).trans (congrArg Subtype.val hi)⟩
      · rw [show (fun i => x.portWire (p i)) = (fun i => (e i).val) from funext hw]
        exact (hPQ n _ e).mpr h
    · rintro ⟨n, p, ⟨hp, hinj, hx, hcov⟩, hq⟩
      let w : Fin n → ↥(x.win R) := fun i =>
        ⟨x.portWire (p i), (mem_win_iff hx).mpr ⟨p i, hp i, rfl⟩⟩
      have hw : Function.Bijective w := by
        constructor
        · intro i j hij
          exact hinj i j (congrArg Subtype.val hij)
        · intro l
          obtain ⟨i, hi⟩ := hcov l.val l.property
          exact ⟨i, Subtype.ext hi⟩
      exact ⟨hx, (hPQ n _ (Equiv.ofBijective w hw)).mp hq⟩
  rw [he, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun n => ?_
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun p => ?_
  rw [Set.ofPred_and]
  have hw : Measurable (fun x : Scene g => fun i => x.portWire (p i)) :=
    measurable_pi_lambda _ fun i => (cont_line (p i).1 (p i).2).measurable
  exact (measurableSet_enumerates R p).inter ((hQ n).preimage hw)

private lemma measurableSet_port_mem_patch (s : Finset Z) (p : Port) :
    MeasurableSet {x : Scene g | x.portWire p ∈ x.patch s} := by
  simp only [mem_patch, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun i => (MeasurableSet.const (i ∈ s)).inter
    ((clopen_live i).isClosed.measurableSet.inter
      (MeasurableSet.iUnion fun k => measurableSet_port_eq (i, k) p))

/-- Recognized tests on fine windows and containment in fixed patches are Borel. -/
theorem winLemma : WinLemma := by
  intro g R P hP
  refine ⟨measurableSet_recognized R hP, fun m => ?_⟩
  change MeasurableSet {x : Scene g | x.Fine ∧ ∀ l ∈ x.win R, l ∈ x.patch (sq m)}
  exact measurableSet_forall_win R (fun x l => l ∈ x.patch (sq m))
    (measurableSet_port_mem_patch (sq m))

end
end Four.Scene

/- Measurable tests for shape, thinness, and all finite subfamilies. -/
namespace Four
noncomputable section
open MeasureTheory Finset

/-- Shape depends just on the finite array of slots. -/
theorem recognizedShape (c C : ℝ) (n : ℕ) : Recognized (fun L => Shape L c C n) := by
  intro ι _
  let A : Set (ι → Slot) := {s | (∀ k, c*n ≤ ((univ.filter fun i => s i = k).card : ℝ)) ∧
    (Fintype.card ι : ℝ) ≤ C*n}
  have hk : Measurable (fun (w : ι → Wire) i => (w i).k) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst.fst
  refine ⟨fun w => (fun i => (w i).k) ∈ A, (Set.to_countable A).measurableSet.preimage hk,
    fun L e => ?_⟩
  have hcard (k : Slot) : (univ.filter fun i => (e i).val.k = k).card =
      (L.filter fun l => l.k = k).card := by
    refine card_bij (fun i _ => (e i).val) ?_ ?_ ?_
    · exact fun i hi => mem_filter.mpr ⟨(e i).property, (mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ h => e.injective (Subtype.ext h)
    · intro l hl
      obtain ⟨hl, hk⟩ := mem_filter.mp hl
      exact ⟨e.symm ⟨l, hl⟩, by simp [hk], by simp⟩
  simp only [A, Set.mem_ofPred_eq, Shape, Plenty, hcard, Fintype.card_congr e, Fintype.card_coe]

/-- A common nonzero annihilator can be chosen on the compact unit sphere,
so projecting out that witness preserves closedness. -/
private lemma closed_hasAnnihilator {ι J : Type} [Fintype J] (s : Finset ι) :
    IsClosed {u : ι → Vec J | ∃ a : Vec J, a ≠ 0 ∧ ∀ i ∈ s, a ⬝ᵥ u i = 0} := by
  let S := Metric.sphere (0 : Vec J) 1
  let A := {p : (ι → Vec J) × ↥S | ∀ i ∈ s, p.2.val ⬝ᵥ p.1 i = 0}
  have he : {u : ι → Vec J | ∃ a : Vec J, a ≠ 0 ∧ ∀ i ∈ s, a ⬝ᵥ u i = 0} = Prod.fst '' A := by
    ext u
    constructor
    · rintro ⟨a, ha, h⟩
      have hn : ‖a‖⁻¹ • a ∈ S := mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) ha)
      refine ⟨(u, ⟨_, hn⟩), ?_, rfl⟩
      intro i hi
      exact (smul_dotProduct _ _ _).trans (by rw [h i hi, smul_zero])
    · rintro ⟨⟨u, a⟩, h, rfl⟩
      exact ⟨a.val, Metric.ne_of_mem_sphere a.property one_ne_zero, h⟩
  rw [he]
  apply isClosedMap_fst_of_compactSpace
  simp only [A, Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_subtype_val.comp continuous_snd).dotProduct
    ((continuous_apply i).comp continuous_fst)) continuous_const

private lemma measurableSet_thinOn (ι J : Type) [Fintype ι] [Fintype J] (r : ℝ) :
    MeasurableSet {u : ι → Vec J | ThinOn u r} := by
  have he : {u : ι → Vec J | ThinOn u r} = {u | ∀ s : Finset ι,
      (∃ a : Vec J, a ≠ 0 ∧ ∀ i ∈ s, a ⬝ᵥ u i = 0) → (s.card : ℝ) ≤ r} := by
    ext u
    constructor
    · rintro h s ⟨a, ha, hs⟩
      refine le_trans ?_ (h a ha)
      exact Nat.cast_le.mpr (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i, hs i hi⟩)
    · intro h a ha
      exact h _ ⟨a, ha, fun _ hi => (mem_filter.mp hi).2⟩
  rw [he, Set.ofPred_forall]
  exact MeasurableSet.iInter fun s =>
    (closed_hasAnnihilator (J := J) s).measurableSet.himp (MeasurableSet.const _)

/-- Thinness is a Borel test on an enumeration of the lifted points. -/
theorem recognizedThin (d : ℕ) (r : ℝ) : Recognized (fun L => ThinOn (pts d L) r) := by
  intro ι _
  have hc : Continuous (pointLift d) := (cont_lift d).comp (continuous_fst.prodMk continuous_snd.fst)
  have hm : Measurable (fun (w : ι → Wire) i => pointLift d (w i)) :=
    measurable_pi_lambda _ fun i => hc.measurable.comp (measurable_pi_apply i)
  refine ⟨fun w => ThinOn (fun i => pointLift d (w i)) r,
    (measurableSet_thinOn ι (Ext d) r).preimage hm, fun L e => ?_⟩
  have hcard (a : Vec (Ext d)) : (univ.filter fun i => a ⬝ᵥ pointLift d (e i).val = 0).card =
      (univ.filter fun l => a ⬝ᵥ pts d L l = 0).card := by
    exact card_equiv e (by simp [pts])
  simp only [ThinOn, hcard]

/-- Restrict each enumeration to all subsets of its index type. -/
theorem Recognized.subsets {P : Finset Wire → Prop} (h : Recognized P) :
    Recognized (fun L => ∀ M ⊆ L, P M) := by
  intro ι _
  choose Q hQ hP using fun S : Finset ι => h ↥S
  refine ⟨fun w => ∀ S : Finset ι, Q S (fun i => w i.val), ?_, fun L e => ?_⟩
  · rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun S => (hQ S).preimage ?_
    exact measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  · let f : ι ↪ Wire := e.toEmbedding.trans (Function.Embedding.subtype _)
    have hmap : univ.map f = L := by
      ext l
      constructor
      · intro hl
        obtain ⟨i, _, rfl⟩ := mem_map.mp hl
        exact (e i).property
      · intro hl
        exact mem_map.mpr ⟨e.symm ⟨l, hl⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩
    have hi (S : Finset ι) : Q S (fun i => (e i.val).val) ↔ P (S.map f) :=
      hP S _ (Finset.equivMap f S)
    constructor
    · intro h M hM
      rw [← hmap] at hM
      obtain ⟨S, _, rfl⟩ := subset_map_iff.mp hM
      exact (hi S).mp (h S)
    · intro h S
      apply (hi S).mpr
      apply h
      rw [← hmap]
      exact map_subset_map.mpr (subset_univ _)

end
end Four

/- Measurability of the template test for a countable alphabet. -/
namespace Four
noncomputable section
open MeasureTheory

theorem Written.mono {ι J : Type} {u : ι → Vec J} {A B : Set ℝ}
    (h : Written u A) (hAB : A ⊆ B) : Written u B := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun i => ?_⟩
  obtain ⟨c, hc, hv⟩ := hT i
  exact ⟨c, hc, fun j => hAB (hv j)⟩

theorem Written.fin {ι J : Type} [Fintype ι] [Fintype J] {u : ι → Vec J}
    {A : Set ℝ} (h : Written u A) : ∃ S : Finset ℝ, ↑S ⊆ A ∧ Written u (↑S : Set ℝ) := by
  obtain ⟨T, hT⟩ := h
  choose c hc hv using hT
  let v (p : ι × J) := c p.1 * T (u p.1) p.2
  have hs := Set.finite_range v
  refine ⟨hs.toFinset, ?_, T, fun i => ⟨c i, hc i, fun j => ?_⟩⟩
  · intro x hx
    obtain ⟨p, rfl⟩ := hs.mem_toFinset.mp hx
    exact hv p.1 p.2
  · exact hs.mem_toFinset.mpr ⟨(i, j), rfl⟩

/-- Reconstruct a point array from allowed entries, an invertible coordinate map,
and a nonzero scalar for each point. -/
private def coordOrbit {ι J : Type} {A : Set ℝ} (v : ι → J → A)
    (p : (Vec J →L[ℝ] Vec J)ˣ × (ι → ℝˣ)) (i : ι) : Vec J :=
  (p.2 i : ℝ) • (p.1 : Vec J →L[ℝ] Vec J) (fun j => v i j)

private lemma written_orbits (ι J : Type) [Fintype J] (A : Set ℝ) :
    {u : ι → Vec J | Written u A} = ⋃ v : ι → J → A, Set.range (coordOrbit v) := by
  ext u
  constructor
  · rintro ⟨T, hT⟩
    choose c hc hv using hT
    let v (i : ι) (j : J) : A := ⟨c i * T (u i) j, hv i j⟩
    refine Set.mem_iUnion.mpr ⟨v, ⟨T.symm.toContinuousLinearEquiv.toUnit,
      fun i => (Units.mk0 (c i) (hc i))⁻¹⟩, ?_⟩
    funext i
    change (c i)⁻¹ • T.symm (c i • T (u i)) = u i
    rw [map_smul, T.symm_apply_apply, inv_smul_smul₀ (hc i)]
  · intro h
    obtain ⟨v, ⟨S, c⟩, rfl⟩ := Set.mem_iUnion.mp h
    let T := (ContinuousLinearEquiv.ofUnit S).toLinearEquiv
    refine ⟨T.symm, fun i => ⟨(c i : ℝ)⁻¹, inv_ne_zero (c i).ne_zero, fun j => ?_⟩⟩
    let w : Vec J := fun k => v i k
    change ((c i : ℝ)⁻¹ • T.symm ((c i : ℝ) • T w)) j ∈ A
    rw [map_smul, T.symm_apply_apply, inv_smul_smul₀ (c i).ne_zero]
    exact (v i j).property

private lemma measurableSet_written (ι J : Type) [Fintype ι] [Fintype J]
    {A : Set ℝ} (h : A.Countable) : MeasurableSet {u : ι → Vec J | Written u A} := by
  have : Countable A := h.to_subtype
  rw [written_orbits]
  refine MeasurableSet.iUnion fun v => ?_
  -- A unit together with its inverse lies in a closed subset of a product.
  have : SigmaCompactSpace ℝˣ := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  have : SigmaCompactSpace (Vec J →L[ℝ] Vec J)ˣ :=
    Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  have hc : Continuous (coordOrbit v) := by unfold coordOrbit; fun_prop
  obtain ⟨K, hK, hcov⟩ := isSigmaCompact_range hc
  rw [← hcov]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- Writing the lifted points over a countable alphabet is a Borel test on any enumeration. -/
theorem recognizedWritten (d : ℕ) {A : Set ℝ} (h : A.Countable) :
    Recognized (fun L => Written (pts d L) A) := by
  intro ι _
  have hc : Continuous (pointLift d) := (cont_lift d).comp (continuous_fst.prodMk continuous_snd.fst)
  have hm : Measurable (fun (w : ι → Wire) i => pointLift d (w i)) :=
    measurable_pi_lambda _ fun i => hc.measurable.comp (measurable_pi_apply i)
  refine ⟨fun w => Written (fun i => pointLift d (w i)) A,
    (measurableSet_written ι (Ext d) h).preimage hm, fun L e => ?_⟩
  exact exists_congr fun T => e.forall_congr fun _ => Iff.rfl

end
end Four
