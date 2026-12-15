import Submission.Transfer

/-!
# Differential constraints on first moments

The first moments are linear in the lifted labels. Integrating twice along a wire
against a smooth compactly supported test gives a second-order differential identity.
On a marked edge its left hand side is a cubic in velocity, but has four distinct
roots. This forces strong constraints on the three second derivatives.
-/

/- Moment and differential constraints on the limiting distribution of jets. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset
open scoped ContDiff

namespace Scene
theorem harmony : HarmonyLemma :=
  harmonyLemma (scanLemma scanError) uiTransfer beamLimit beamPairLimit
end Scene

def eT : P := (1,0)
def eX : P := (0,1)

def part (v : P) (f : P → ℝ) : P → ℝ := fun p => fderiv ℝ f p v

def multi : List P → (P → ℝ) → P → ℝ
  | [], f => f
  | v :: w, f => part v (multi w f)

/-- Smooth test supported strictly inside the pencil window. -/
def Test (φ : P → ℝ) := ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ arena
lemma Test.pulse {φ : P → ℝ} (h : Test φ) : Pulse φ := ⟨h.1.continuous,h.2⟩
lemma Test.compact {φ : P → ℝ} (h : Test φ) : HasCompactSupport φ := h.pulse.compact

/-- A fixed set of test values distinguishing the trivial motions. -/
abbrev Gauge (d : ℕ) := Vec (Axis d) × Vec (Axis d) × Vec (Axis d) × P

def gauge {d : ℕ} (χ : P → ℝ) (G : (P → ℝ) → Vec (Axis d)) : Gauge d :=
  (G χ, G (part eT χ), G (part eX χ), G (part eX (part eX χ)) none,
    G (part eT (part eT χ)) (some none))

def probeTag (h : Hue → ℝ) (u : Deck) := h u.1 * u.2

def signal (ρ : Measure Jet) (h : Hue → ℝ) (φ : P → ℝ) := ∫ j, beam φ (probeTag h) j ∂ρ

def first {d : ℕ} (ρ : Measure Jet) (D : Hue → Vec (Axis d)) (φ : P → ℝ) : Vec (Axis d) :=
  fun i => signal ρ (fun s => D s i) φ

def LinearSignals (d : ℕ) (ν : Measure Hue) (ρ : Measure Jet) (D : Hue → Vec (Axis d)) :=
  ∀ φ, Test φ → ∀ h : Hue → ℝ, Continuous h → signal ρ h φ =
    ∫ s, h s * (first ρ D φ ⬝ᵥ zed d s) ∂ν

def PDE (d : ℕ) (ν : Measure Hue) (G : (P → ℝ) → Vec (Axis d)) :=
  ∀ φ, Test φ → ∀ᵐ s ∂ν,
    G (part eT (part eT φ)) ⬝ᵥ zed d s + 2*s.v * (G (part eT (part eX φ)) ⬝ᵥ zed d s) +
      s.v^2 * (G (part eX (part eX φ)) ⬝ᵥ zed d s) = 0

def eOne (d : ℕ) : Vec (Axis d) := Pi.single none 1
def eVel (d : ℕ) : Vec (Axis d) := Pi.single (some none) 1

lemma eOne_dot (d : ℕ) (s : Hue) : eOne d ⬝ᵥ zed d s = 1 := by
  simp [eOne, dotProduct, Pi.single_apply]
lemma eVel_dot (d : ℕ) (s : Hue) : eVel d ⬝ᵥ zed d s = s.v := by
  simp [eVel, dotProduct, Pi.single_apply]

def SigLemma := ∀ {g : ℝ} {d : ℕ} {ν : Measure Hue} [IsFiniteMeasure ν] {ρ : Measure Jet}
    [IsFiniteMeasure ρ], JetBounds g ρ → Harmony g d ν ρ → ∀ W : Duals d ν,
      LinearSignals d ν ρ W.D

def SecLemma := ∀ {g : ℝ} {d : ℕ} {ν : Measure Hue} [IsFiniteMeasure ν] {ρ : Measure Jet}
    [IsFiniteMeasure ρ], JetBounds g ρ → ∀ D : Hue → Vec (Axis d),
      LinearSignals d ν ρ D → PDE d ν (first ρ D)

def CubicLemma := ∀ {g r : ℝ} {μ : Scene.Law g} {d : ℕ}, 0 < g → Scene.Price g r →
  Scene.Maximal μ r d → ∀ a b c : Vec (Axis d),
    (∀ᵐ s ∂Scene.palette μ, a ⬝ᵥ zed d s + 2*s.v*(b ⬝ᵥ zed d s) + s.v^2*(c ⬝ᵥ zed d s) = 0) →
    ∃ K L : ℝ, c = K • eOne d ∧ (2:ℝ) • b = L • eOne d - K • eVel d ∧ a = (-L) • eVel d

def DescendLemma := ∀ {g : ℝ} {ρ : Measure Jet} [IsFiniteMeasure ρ], JetBounds g ρ →
  ∀ {h : Hue → ℝ}, Continuous h → ∀ (χ : P → ℝ), Test χ → (∫ y, χ y) ≠ 0 → ∀ w : List P,
    signal ρ h (multi w χ) = 0 →
    (∀ φ, Test φ → signal ρ h (multi w (part eT φ)) = 0) →
    (∀ φ, Test φ → signal ρ h (multi w (part eX φ)) = 0) →
    ∀ φ, Test φ → signal ρ h (multi w φ) = 0

def NoSignal (ρ : Measure Jet) := ∀ φ, Test φ → ∀ h : Hue → ℝ, Continuous h → signal ρ h φ = 0

def SilentLemma := ∀ {g r : ℝ} {μ : Scene.Law g} {d : ℕ} {ρ : Measure Jet} [IsFiniteMeasure ρ],
  0 < g → Scene.Price g r → Scene.Maximal μ r d → JetBounds g ρ → Harmony g d (Scene.palette μ) ρ →
  ∀ (W : Duals d (Scene.palette μ)) (χ : P → ℝ), Test χ → (∫ y, χ y) ≠ 0 →
    gauge χ (first ρ W.D) = 0 → NoSignal ρ

def EnergyLemma := ∀ {g : ℝ} {d : ℕ} {ν : Measure Hue} [IsFiniteMeasure ν] {ρ : Measure Jet}
    [IsFiniteMeasure ρ], 0 < g → JetBounds g ρ → Harmony g d ν ρ →
    Nonempty (Duals d ν) → NoSignal ρ → False

end
end Four

/- Auxiliary statements for the differential equations and crossing tests. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset
open scoped ContDiff

def translateF (y : P) (φ : P → ℝ) := fun x => φ (x-y)

def IdentityTest := ∀ ε : ℝ, 0 < ε → ∃ χ : P → ℝ,
  Test χ ∧ (∀ y, 0 ≤ χ y) ∧ χ 0 ≠ 0 ∧ (∫ x, χ x) = 1 ∧ tsupport χ ⊆ Metric.ball 0 ε

def CommuteLemma := ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → ∀ v w : P, part v (part w φ) = part w (part v φ)

def LineD2Lemma := ∀ φ : P → ℝ, Test φ → ∀ j : Jet,
  (∫ t, (part eT (part eT φ) (j.pos t) + 2*j.s.v * part eT (part eX φ) (j.pos t) +
       j.s.v^2 * part eX (part eX φ) (j.pos t)) * wave j.u t) = 0

def dualProbe (J : Duo → ℝ) (p : Deck × Deck) := J (p.1.1,p.2.1) * (p.1.2 * p.2.2)

def CrossKill := ∀ {g : ℝ} {ρ : Measure Jet} [IsFiniteMeasure ρ], 0 < g →
  JetBounds g ρ → NoSignal ρ → ∀ φ, Test φ → ∀ J : Duo → ℝ, Continuous J →
    ∀ᵐ j ∂ρ, (∫ i, beamPair g φ (dualProbe J) (i,j) ∂ρ) = 0

/-- Interchanging which factor carries the derivatives in a convolution. -/
def ConvolveLemma := ∀ φ ψ : P → ℝ, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
  HasCompactSupport φ → HasCompactSupport ψ → ∀ w : List P, ∀ x : P,
    (∫ t : P, ψ t * multi w φ (x-t)) = ∫ t : P, φ t * multi w ψ (x-t)

end
end Four

/- Smooth test functions, commuting directional derivatives and translations. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff

lemma contDiff_part {φ : P → ℝ} (h : ContDiff ℝ ∞ φ) (v : P) : ContDiff ℝ ∞ (part v φ) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma part_tsupport (φ : P → ℝ) (v : P) : tsupport (part v φ) ⊆ tsupport φ :=
  tsupport_fderiv_apply_subset ℝ v

lemma Test.part_ok {φ : P → ℝ} (h : Test φ) (v : P) : Test (part v φ) :=
  ⟨contDiff_part h.1 v, (part_tsupport φ v).trans h.2⟩

lemma contDiff_multi {φ : P → ℝ} (h : ContDiff ℝ ∞ φ) (w : List P) : ContDiff ℝ ∞ (multi w φ) := by
  induction w with
  | nil => exact h
  | cons v w ih => exact contDiff_part ih v

lemma multi_tsupport (φ : P → ℝ) (w : List P) : tsupport (multi w φ) ⊆ tsupport φ := by
  induction w with
  | nil => exact Set.Subset.rfl
  | cons v w ih => exact (part_tsupport (multi w φ) v).trans ih

lemma Test.multi_ok {φ : P → ℝ} (h : Test φ) (w : List P) : Test (multi w φ) :=
  ⟨contDiff_multi h.1 w, (multi_tsupport φ w).trans h.2⟩

theorem commuteLemma : CommuteLemma := by
  intro φ h v w
  funext x
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hp (a b : P) : part a (part b φ) x = fderiv ℝ (fderiv ℝ φ) x a b := by
    unfold part
    rw [fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  rw [hp, hp]
  exact (contDiff_infty.mp h 2).contDiffAt.isSymmSndFDerivAt (by simp) v w

lemma multi_part {φ : P → ℝ} (h : ContDiff ℝ ∞ φ) (w : List P) (v : P) :
    multi w (part v φ) = part v (multi w φ) := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    rw [multi, multi, ih]
    exact commuteLemma (multi w φ) (contDiff_multi h w) u v

lemma multi_translate {φ : P → ℝ} (h : ContDiff ℝ ∞ φ) (w : List P) (y : P) :
    multi w (translateF y φ) = translateF y (multi w φ) := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    rw [multi, multi, ih]
    funext x
    have hd := ((contDiff_multi h w).differentiable (by simp) (x - y)).hasFDerivAt
    unfold translateF part
    rw [((hasFDerivAt_comp_sub y).mpr hd).fderiv]

lemma tsupport_translate (φ : P → ℝ) (y : P) :
    tsupport (translateF y φ) = (fun x => x+y) '' tsupport φ := by
  change tsupport (φ ∘ Homeomorph.subRight y) = _
  rw [tsupport_comp_eq_preimage, ← Homeomorph.image_symm]
  rfl

theorem identityTest : IdentityTest := by
  intro ε hε
  have hU : arena ∩ Metric.ball 0 ε ∈ 𝓝 (0 : P) :=
    inter_mem (arena_open.mem_nhds arena_zero) (Metric.ball_mem_nhds _ hε)
  obtain ⟨f, hf, hc, hd, hv, h0⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  have hn : 0 ≤ f := fun x => (hv (Set.mem_range_self x)).1
  have h0' : f 0 ≠ 0 := by simp [h0]
  let c := ∫ x, f x
  have hi : 0 < c :=
    hd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hn h0'
  have hs : tsupport (fun x => f x / c) ⊆ arena ∩ Metric.ball 0 ε :=
    (tsupport_comp_subset (g := fun t : ℝ => t / c) (zero_div _) f).trans hf
  refine ⟨fun x => f x / c, ⟨hd.div_const c, hs.trans Set.inter_subset_left⟩,
    fun x => div_nonneg (hn x) hi.le, div_ne_zero h0' hi.ne', ?_, hs.trans Set.inter_subset_right⟩
  rw [integral_div]
  exact div_self hi.ne'

end
end Four

/- The second derivative along a jet integrates to zero against its affine wave. -/
namespace Four
noncomputable section
open MeasureTheory

private lemma lineD2_expand (hc : CommuteLemma) {φ : P → ℝ} (hφ : Test φ) (v : ℝ) (p : P) :
    part (eT + v • eX) (part (eT + v • eX) φ) p =
      part eT (part eT φ) p + 2 * v * part eT (part eX φ) p + v ^ 2 * part eX (part eX φ) p := by
  have hu (ψ : P → ℝ) : part (eT + v • eX) ψ p = part eT ψ p + v * part eX ψ p := by
    simp only [part, map_add, map_smul, smul_eq_mul]
  rw [hu, hc φ hφ.1 eT _, hc φ hφ.1 eX _, hu, hu, hc φ hφ.1 eX eT]
  ring

/-- For the restriction `f` of the test to the line and its affine weight `w`,
`f' * w - f * w'` is a primitive of `f'' * w`. -/
private lemma lineD2_deriv (j : Jet) {φ : P → ℝ} (hφ : Test φ)
    (h₁ : Test (part (eT + j.s.v • eX) φ)) (t : ℝ) :
    let u := eT + j.s.v • eX
    HasDerivAt (fun r => part u φ (j.pos r) * wave j.u r - φ (j.pos r) * j.u.1)
      (part u (part u φ) (j.pos t) * wave j.u t) t := by
  intro u
  have hpos : HasDerivAt j.pos u t := by
    simpa [u, eT, eX, Prod.smul_mk, Prod.mk_add_mk] using!
      (hasDerivAt_id' t).prodMk (((hasDerivAt_id' t).mul_const j.s.v).const_add j.b)
  have d {ψ : P → ℝ} (hψ : Test ψ) :
      HasDerivAt (fun r => ψ (j.pos r)) (part u ψ (j.pos t)) t :=
    (hψ.1.differentiable (by simp) (j.pos t)).hasFDerivAt.comp_hasDerivAt t hpos
  have hw : HasDerivAt (wave j.u) j.u.1 t := by
    simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const j.u.1).const_add j.u.2
  simpa only [u, add_sub_cancel_right] using
    ((d h₁).fun_mul hw).fun_sub ((d hφ).mul_const j.u.1)

theorem lineD2Lemma (hc : CommuteLemma)
    (hp : ∀ {φ : P → ℝ}, Test φ → ∀ v : P, Test (part v φ)) : LineD2Lemma := by
  intro φ hφ j
  simp_rw [← lineD2_expand hc hφ j.s.v]
  let u := eT + j.s.v • eX
  -- Compact support of each test gives integrability even with the affine weight.
  have hi {ψ : P → ℝ} (hψ : Test ψ) : Integrable (fun t => ψ (j.pos t) * wave j.u t) :=
    beam_integrable j hψ.pulse.1 hψ.compact continuous_snd
  have hi₀ : Integrable (fun t => φ (j.pos t) * j.u.1) :=
    beam_integrable j hφ.pulse.1 hφ.compact (continuous_const (y := j.u.1))
  exact integral_eq_zero_of_hasDerivAt_of_integrable (lineD2_deriv j hφ (hp hφ u))
    (hi (hp (hp hφ u) u)) ((hi (hp hφ u)).sub' hi₀)

end
end Four

/- Line signals are determined by the dual probes of the retained coordinates. -/
namespace Four
noncomputable section
open MeasureTheory Finset

lemma beam_probe (h : Hue → ℝ) (φ : P → ℝ) (j : Jet) :
    beam φ (probeTag h) j = h j.s * ∫ t, φ (j.pos t) * wave j.u t := by
  unfold beam
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
    mul_left_comm (φ (j.pos t)) (h j.s) (wave j.u t))

@[fun_prop] lemma cont_probeTag {h : Hue → ℝ} (hh : Continuous h) : Continuous (probeTag h) :=
  (hh.comp continuous_fst).mul continuous_snd

private lemma weighted_dot {X ι : Type} [MeasurableSpace X] [Fintype ι] {μ : Measure X}
    (a : Vec ι) (D : X → Vec ι) (w : X → ℝ)
    (hi : ∀ i, Integrable (fun x => D x i * w x) μ) :
    (∫ x, (a ⬝ᵥ D x) * w x ∂μ) = a ⬝ᵥ (fun i => ∫ x, D x i * w x ∂μ) := by
  simp only [dotProduct, sum_mul, mul_assoc]
  rw [integral_finsetSum _ (f := fun i x => a i * (D x i * w x))
    (fun i _ => (hi i).const_mul (a i))]
  simp_rw [integral_const_mul]

/-- Subtract the dual probes with coefficients given by the moments of `h`.
The remainder vanishes against every graph, so the crossing test can be zero. -/
private lemma balanced_residual {d : ℕ} {ν : Measure Hue} [IsFiniteMeasure ν]
    (W : Duals d ν) {h : Hue → ℝ} (hh : Continuous h) :
    ∃ a : Vec (Axis d), (∀ b : Vec (Axis d), (∫ s, h s * (b ⬝ᵥ zed d s) ∂ν) = b ⬝ᵥ a) ∧
      Scene.Balance ν d (probeTag fun s => h s - a ⬝ᵥ W.D s) (fun _ => 0) := by
  have hi {f : Hue → ℝ} (hf : Continuous f) : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let a : Vec (Axis d) := fun i => ∫ s, zed d s i * h s ∂ν
  have hm (b : Vec (Axis d)) : (∫ s, h s * (b ⬝ᵥ zed d s) ∂ν) = b ⬝ᵥ a := by
    calc
      _ = ∫ s, (b ⬝ᵥ zed d s) * h s ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm ..)
      _ = b ⬝ᵥ a := weighted_dot b (zed d) h fun i =>
        hi (((continuous_apply i).comp (cont_zed d)).mul hh)
  refine ⟨a, hm, ?_⟩
  intro b
  have cb : Continuous (fun s => b ⬝ᵥ zed d s) := continuous_const.dotProduct (cont_zed d)
  have ca : Continuous (fun s => a ⬝ᵥ W.D s) := continuous_const.dotProduct W.cd
  simp only [Scene.graph, probeTag, sub_mul, mul_zero, integral_zero]
  rw [integral_sub, hm b, weighted_dot a W.D (fun s => b ⬝ᵥ zed d s)
    (fun i => hi (((continuous_apply i).comp W.cd).mul cb))]
  · simp_rw [W.d_spec]
    rw [dotProduct_comm b a, sub_self]
  · exact hi (hh.mul cb)
  · exact hi (ca.mul cb)

private lemma signal_residual {g : ℝ} {ρ : Measure Jet} [IsFiniteMeasure ρ]
    (hb : JetBounds g ρ) {φ : P → ℝ} (hφ : Test φ) {h : Hue → ℝ} (hh : Continuous h)
    {d : ℕ} {D : Hue → Vec (Axis d)} (hD : Continuous D) (a : Vec (Axis d)) :
    signal ρ (fun s => h s - a ⬝ᵥ D s) φ = signal ρ h φ - a ⬝ᵥ first ρ D φ := by
  let w (j : Jet) := ∫ t, φ (j.pos t) * wave j.u t
  have hw (f : Hue → ℝ) : beam φ (probeTag f) = fun j => f j.s * w j :=
    funext (beam_probe f φ)
  have hi (f : Hue → ℝ) (hf : Continuous f) : Integrable (fun j : Jet => f j.s * w j) ρ := by
    rw [← hw f]
    exact Jet.integral_ok hb.boxed (beam_cont hφ.pulse.1 hφ.compact (cont_probeTag hf))
  have ca : Continuous (fun s => a ⬝ᵥ D s) := continuous_const.dotProduct hD
  unfold first
  simp only [signal, hw, sub_mul]
  rw [integral_sub (hi h hh) (hi _ ca), weighted_dot a (fun j : Jet => D j.s) w
    (fun i => hi (fun s => D s i) ((continuous_apply i).comp hD))]

theorem sigLemma : SigLemma := by
  intro g d ν _ ρ _ hb hH W φ hφ h hh
  obtain ⟨a, hm, hbal⟩ := balanced_residual W hh
  have hc : Continuous (fun s => h s - a ⬝ᵥ W.D s) := hh.sub (continuous_const.dotProduct W.cd)
  have hz := hH φ hφ.pulse _ (fun _ => 0) (cont_probeTag hc) continuous_const
    (fun _ => mul_zero _) (fun _ _ _ => rfl) hbal
  rw [hm, dotProduct_comm _ a, ← sub_eq_zero, ← signal_residual hb hφ hh W.cd a]
  simpa only [signal, beamPair, mul_zero, integral_zero] using hz

end
end Four

/- Rigidity of the cubic identity on the palette of a maximal law. -/
namespace Four
noncomputable section
open Filter MeasureTheory

/-- Successive divided differences at four distinct velocities kill the
cubic and quadratic coefficients. -/
private lemma cubic_top {v : Slot → ℝ} (hv : Function.Injective v) {a b c d : ℝ}
    (h : ∀ k, a + v k * b + v k ^ 2 * c + v k ^ 3 * d = 0) : d = 0 ∧ c = 0 := by
  have h₁ (k : Slot) (hk : k ≠ 0) :
      b + (v k + v 0) * c + (v k ^ 2 + v k * v 0 + v 0 ^ 2) * d = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hv.ne hk))
    linear_combination h k - h 0
  have h₂ (k : Slot) (hk : k ≠ 0) (hk' : k ≠ 1) :
      c + (v k + v 1 + v 0) * d = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hv.ne hk'))
    linear_combination h₁ k hk - h₁ 1 (by decide)
  have hd : d = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hv.ne (show (3 : Slot) ≠ 2 by decide)))
    linear_combination h₂ 3 (by decide) (by decide) - h₂ 2 (by decide) (by decide)
  exact ⟨hd, by simpa [hd] using h₂ 2 (by decide) (by decide)⟩

/-- The two highest coefficients give two quantities independent of the port. -/
private lemma flat_invariants {v A B C : Slot → ℝ} (hv : Function.Injective v)
    (ha : Flat v A) (hb : Flat v B) (hc : Flat v C)
    (h : ∀ k, A k + 2 * v k * B k + v k ^ 2 * C k = 0) :
    ∀ k m, C k = C m ∧ 2 * B k + v k * C k = 2 * B m + v m * C m := by
  obtain ⟨a, a', hA⟩ := ha
  obtain ⟨b, b', hB⟩ := hb
  obtain ⟨c, c', hC⟩ := hc
  have hp (k : Slot) :
      a + v k * (a' + 2 * b) + v k ^ 2 * (2 * b' + c) + v k ^ 3 * c' = 0 := by
    have hk := h k
    rw [hA, hB, hC] at hk
    linear_combination hk
  obtain ⟨hd, hq⟩ := cubic_top hv hp
  intro k m
  constructor
  · simp only [hC, hd, mul_zero, add_zero]
  · simp only [hC, hB, hd, mul_zero, add_zero]
    linear_combination (v k - v m) * hq

/-- A continuous function constant on each live pencil is constant on the
palette: apply monochromaticity to all rational cuts simultaneously. -/
private lemma palette_constant {g r : ℝ} {μ : Scene.Law g} (hp : Scene.Price g r)
    (hm : Scene.Chosen μ r) {f : Hue → ℝ} (hf : Continuous f)
    (he : ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ i, x.live i → ∀ k m,
      f (x.line i k).hue = f (x.line i m).hue) :
    ∃ K : ℝ, ∀ᵐ s ∂Scene.palette μ, f s = K := by
  let cut (q : ℚ) (s : Hue) : Bool := if (q : ℝ) < f s then true else false
  have hcut (q : ℚ) : ∃ b, ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ l ∈ x.lines, cut q l.hue = b := by
    apply hm.mono hp (cut q)
    · exact Measurable.ite (measurableSet_lt measurable_const hf.measurable)
        measurable_const measurable_const
    filter_upwards [he] with x hx i hi k m
    simp only [cut, hx i hi k m]
  choose b hb using hcut
  have hall := ae_all_iff.mpr hb
  -- Positive density supplies a hue realizing the common cut values.
  obtain ⟨s₀, h₀⟩ : ∃ s, ∀ q, cut q s = b q := by
    by_contra hn
    apply hm.pos.ne'
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hall] with x hx
    change x.event = 0
    exact if_neg fun hl => hn ⟨(x.line 0 0).hue, fun q => hx q _ (x.line_mem hl 0)⟩
  refine ⟨f s₀, ?_⟩
  have hf' : Continuous (fun s => f s - f s₀) := hf.sub continuous_const
  refine ((Scene.palette_zero hm.ext.1 hm.spend hf').mpr ?_).mono fun _ hs => sub_eq_zero.mp hs
  filter_upwards [hall] with x hx l hl
  apply sub_eq_zero.mpr
  apply eq_of_forall_rat_lt_iff_lt
  intro q
  have ht (s : Hue) : cut q s = true ↔ (q : ℝ) < f s := by simp [cut]
  rw [← ht, ← ht, hx q l hl, h₀ q]

theorem cubicLemma : CubicLemma := by
  intro g r μ d hg hp hm a b c h
  let A (s : Hue) := a ⬝ᵥ zed d s
  let B (s : Hue) := b ⬝ᵥ zed d s
  let C (s : Hue) := c ⬝ᵥ zed d s
  let D (s : Hue) := 2 * B s + s.v * C s
  have ha : Continuous A := continuous_const.dotProduct (cont_zed d)
  have hb : Continuous B := continuous_const.dotProduct (cont_zed d)
  have hc : Continuous C := continuous_const.dotProduct (cont_zed d)
  have hd : Continuous D := (continuous_const.mul hb).add (cont_vel.mul hc)
  have ht : Continuous (fun s => A s + 2 * s.v * B s + s.v ^ 2 * C s) :=
    (ha.add ((continuous_const.mul cont_vel).mul hb)).add ((cont_vel.pow 2).mul hc)
  have hlines := (Scene.palette_zero hm.ext.1 hm.spend ht).mp h
  have hedge : ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ i, x.live i → ∀ k m,
      C (x.line i k).hue = C (x.line i m).hue ∧ D (x.line i k).hue = D (x.line i m).hue := by
    filter_upwards [hm.fits, hlines] with x hx hz i hi
    have hv : StrictMono (x.vel i) := fun k m hkm =>
      (lt_add_of_pos_right _ hg).trans_le (x.good.gap i hi i hi k m hkm)
    exact flat_invariants hv.injective (hx.dot a i hi) (hx.dot b i hi) (hx.dot c i hi)
      (fun k => hz _ (x.line_mem hi k))
  obtain ⟨K, hK⟩ := palette_constant hp hm.toChosen hc
    (hedge.mono fun _ he i hi k m => (he i hi k m).1)
  obtain ⟨L, hL⟩ := palette_constant hp hm.toChosen hd
    (hedge.mono fun _ he i hi k m => (he i hi k m).2)
  -- Fullness turns the three scalar identities into vector identities.
  refine ⟨K, L, ?_, ?_, ?_⟩ <;> apply sub_eq_zero.mp <;> apply hm.full
  · filter_upwards [hK] with s hs
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, eOne_dot, mul_one, sub_eq_zero]
    exact hs
  · filter_upwards [hK, hL] with s hs hl
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, eOne_dot, eVel_dot]
    dsimp only [D, B, C] at hs hl
    rw [hs] at hl
    linear_combination hl
  · filter_upwards [h, hL] with s hs hl
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, eVel_dot]
    dsimp only [D, B, C] at hl
    linear_combination hs - s.v * hl

end
end Four

/- The square probe detects the energy of any nontrivial jet meeting the arena. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory

private def squareTag (p : Deck) : ℝ := p.2 ^ 2

private lemma squareTag_cont : Continuous squareTag := by
  unfold squareTag
  fun_prop

/-- The dual kernel reproduces one of the two factors of the square. -/
private lemma square_balance {d : ℕ} {ν : Measure Hue} (W : Duals d ν) :
    Scene.Balance ν d squareTag (dualProbe W.J) := by
  intro a
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  calc
    (a ⬝ᵥ zed d s) ^ 2 = (a ⬝ᵥ zed d s) *
        ∫ t, mask s t * (W.J (s,t) * (a ⬝ᵥ zed d t)) ∂ν := by rw [W.j_spec, pow_two]
    _ = _ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [Scene.graph, dualProbe]
      ac_rfl

/-- Passing from almost everywhere to the support lets us choose a separate test for each jet. -/
private lemma square_beam_zero (hc : CrossKill) {g : ℝ} {d : ℕ} {ν : Measure Hue}
    {ρ : Measure Jet} [IsFiniteMeasure ρ] (hg : 0 < g) (hb : JetBounds g ρ)
    (hh : Harmony g d ν ρ) (W : Duals d ν) (hn : NoSignal ρ)
    {φ : P → ℝ} (hφ : Test φ) (hp : 0 ≤ φ) {j : Jet} (hj : j ∈ ρ.support) :
    beam φ squareTag j = 0 := by
  have hF : Continuous (dualProbe W.J) :=
    (W.cj.comp (continuous_fst.fst.prodMk continuous_snd.fst)).mul
      (continuous_fst.snd.mul continuous_snd.snd)
  have h0 : ∀ s t : Deck, s.2 = 0 ∨ t.2 = 0 → dualProbe W.J (s,t) = 0 := by
    rintro s t (h | h) <;> simp [dualProbe, h]
  have hi := Jet.integral_prod_ok hb.boxed (beamPair_cont hg hφ.pulse.1 hF)
  have hz : (∫ i, beam φ squareTag i ∂ρ) = 0 := by
    rw [hh φ hφ.pulse _ _ squareTag_cont hF (by simp [squareTag]) h0 (square_balance W),
      integral_integral_swap (f := fun i j => beamPair g φ (dualProbe W.J) (i,j)) hi]
    exact integral_eq_zero_of_ae (hc hg hb hn φ hφ W.J W.cj)
  have hnn : 0 ≤ beam φ squareTag := fun i => integral_nonneg fun t =>
    mul_nonneg (hp (i.pos t)) (sq_nonneg (wave i.u t))
  have hct := beam_cont hφ.pulse.1 hφ.compact squareTag_cont
  have hae := (integral_eq_zero_iff_of_nonneg hnn (Jet.integral_ok hb.boxed hct)).mp hz
  have hclosed : IsClosed {i | beam φ squareTag i = 0} := isClosed_eq hct continuous_const
  exact Measure.support_subset_of_isClosed hclosed hae hj

/-- An affine wave vanishing at two distinct times must have both coefficients zero. -/
private lemma wave_ne_in_arena {j : Jet} (hi : |j.b| < width j.s.v) (hu : j.u ≠ 0) :
    ∃ t, j.pos t ∈ arena ∧ wave j.u t ≠ 0 := by
  obtain ⟨t, ht⟩ := arena_meets j.s j.b hi
  by_contra! hz
  have hc : Continuous j.pos :=
    Jet.continuous_pos.comp (continuous_const.prodMk continuous_id)
  have hnear : ∀ᶠ s in 𝓝 t, j.pos s ∈ arena :=
    hc.continuousAt.eventually_mem (arena_open.mem_nhds ht)
  have hne : ∀ᶠ s in 𝓝[≠] t, s ≠ t := eventually_mem_nhdsWithin
  obtain ⟨s, hst, hs⟩ := (hne.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have hmul : (s - t) * j.u.1 = 0 := by
    rw [sub_mul, sub_eq_zero]
    exact add_left_cancel ((hz s hs).trans (hz t ht).symm)
  have ha := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hst)
  exact hu (Prod.ext ha (by simpa [wave, ha] using hz t ht))

private lemma square_beam_pos {j : Jet} (hi : |j.b| < width j.s.v) (hu : j.u ≠ 0) :
    ∃ φ, Test φ ∧ 0 ≤ φ ∧ 0 < beam φ squareTag j := by
  obtain ⟨t, ht, hw⟩ := wave_ne_in_arena hi hu
  obtain ⟨φ, hs, hc, hd, hr, hφ⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (arena_open.mem_nhds ht)
  have hp : 0 ≤ φ := fun x => (hr (Set.mem_range_self x)).1
  refine ⟨φ, ⟨hd, hs⟩, hp, ?_⟩
  have cj : Continuous (fun s : ℝ => (j,s)) := continuous_const.prodMk continuous_id
  have hct : Continuous (fun s => φ (j.pos s) * squareTag (j.val s)) :=
    (hd.continuous.comp (Jet.continuous_pos.comp cj)).mul
      (squareTag_cont.comp (Jet.continuous_val.comp cj))
  refine integral_pos_of_integrable_nonneg_nonzero (x := t) hct
    (beam_integrable j hd.continuous hc squareTag_cont) (fun s => mul_nonneg (hp _) (sq_nonneg _)) ?_
  simp [squareTag, hφ, Jet.val, hw]

theorem energyLemma (hc : CrossKill) : EnergyLemma := by
  rintro g d ν _ ρ _ hg hb hh ⟨W⟩ hn
  have hs : ∀ᵐ j ∂ρ, j ∈ ρ.support := Measure.support_mem_ae
  apply hb.energy.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [hs, hb.inside] with j hj hi
  have hu : j.u = 0 := by
    by_contra hne
    obtain ⟨φ, hφ, hp, hpos⟩ := square_beam_pos hi hne
    exact hpos.ne' (square_beam_zero hc hg hb hh W hn hφ hp hj)
  simp [hu]

end
end Four

/- A scalar functional on probes with a finite continuous presentation. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff

def Presentation (L : (P → ℝ) → ℝ) :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
    (_ : T2Space X) (_ : SecondCountableTopology X) (m : Measure X) (_ : IsFiniteMeasure m)
    (K : Set X) (h : X → ℝ) (p : X → P), IsCompact K ∧ (∀ᵐ x ∂m, x ∈ K) ∧
    Continuous h ∧ Continuous p ∧ ∀ φ, Test φ → L φ = ∫ x, h x * φ (p x) ∂m

def Constancy := ∀ L : (P → ℝ) → ℝ, Presentation L → ∀ w : List P,
  (∀ φ, Test φ → L (multi w (part eT φ)) = 0) →
  (∀ φ, Test φ → L (multi w (part eX φ)) = 0) →
  ∀ φ, Test φ → ∀ y : P, Test (translateF y φ) → L (multi w (translateF y φ)) = L (multi w φ)

def Mollify := ∀ L : (P → ℝ) → ℝ, Presentation L → ∀ w : List P,
  (∀ φ, Test φ → ∀ y : P, Test (translateF y φ) → L (multi w (translateF y φ)) = L (multi w φ)) →
  ∀ φ ψ, Test φ → Test ψ → (∀ y ∈ tsupport φ, ∀ z ∈ tsupport ψ, y+z ∈ arena) →
    (∫ y, ψ y) * L (multi w φ) = (∫ y, φ y) * L (multi w ψ)

/-- Approximate evaluation on one transverse path. -/
def smoothStep (θ : ℝ → ℝ) (n : ℕ) (x : ℝ) := (n:ℝ) * θ (n*x)

def Delta := ∀ (θ : ℝ → ℝ), Continuous θ → HasCompactSupport θ → (∫ t, θ t) = 1 →
  ∀ (v a : ℝ), v ≠ 0 → ∀ (f : ℝ → ℝ), Continuous f →
    Tendsto (fun n : ℕ => ∫ t : ℝ, f t * smoothStep θ n (v*(a-t))) atTop (𝓝 (f a / |v|))

end
end Four

/- The second derivative along each jet gives a differential constraint on the signals. -/
namespace Four
noncomputable section
open MeasureTheory

private lemma integral_three {X : Type} [MeasurableSpace X] {μ : Measure X} {a b c : X → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    (∫ x, a x ∂μ) + (∫ x, b x ∂μ) + (∫ x, c x ∂μ) = ∫ x, a x + b x + c x ∂μ := by
  rw [integral_add (ha.fun_add hb) hc, integral_add ha hb]

/-- Distribute the line derivative over the three probes before averaging the jets. -/
private lemma beam_second {φ : P → ℝ} (hφ : Test φ) (h : Hue → ℝ) (j : Jet) :
    beam (part eT (part eT φ)) (probeTag h) j +
    beam (part eT (part eX φ)) (probeTag fun s => h s * (2 * s.v)) j +
    beam (part eX (part eX φ)) (probeTag fun s => h s * s.v ^ 2) j = 0 := by
  have hi {ψ : P → ℝ} (hψ : Test ψ) : Integrable (fun t => ψ (j.pos t) * wave j.u t) :=
    beam_integrable j hψ.pulse.1 hψ.compact continuous_snd
  have hz := lineD2Lemma commuteLemma Test.part_ok φ hφ j
  simp_rw [add_mul, mul_assoc (2 * j.s.v), mul_assoc (j.s.v ^ 2)] at hz
  rw [← integral_three (hi ((hφ.part_ok eT).part_ok eT))
      ((hi ((hφ.part_ok eX).part_ok eT)).const_mul (2 * j.s.v))
      ((hi ((hφ.part_ok eX).part_ok eX)).const_mul (j.s.v ^ 2)),
    integral_const_mul, integral_const_mul] at hz
  simpa only [beam_probe, mul_add, mul_assoc, mul_zero] using
    congrArg (fun x => h j.s * x) hz

theorem secLemma : SecLemma := by
  intro g d ν _ ρ _ hb D hL φ hφ
  have htt := (hφ.part_ok eT).part_ok eT
  have htx := (hφ.part_ok eX).part_ok eT
  have hxx := (hφ.part_ok eX).part_ok eX
  let q (s : Hue) := first ρ D (part eT (part eT φ)) ⬝ᵥ zed d s +
    2 * s.v * (first ρ D (part eT (part eX φ)) ⬝ᵥ zed d s) +
    s.v ^ 2 * (first ρ D (part eX (part eX φ)) ⬝ᵥ zed d s)
  have cv : Continuous (fun s : Hue => 2 * s.v) := continuous_const.mul cont_vel
  have cv₂ : Continuous (fun s : Hue => s.v ^ 2) := cont_vel.pow 2
  have cf (ψ : P → ℝ) : Continuous (fun s => first ρ D ψ ⬝ᵥ zed d s) :=
    continuous_const.dotProduct (cont_zed d)
  have cq : Continuous q := ((cf _).add (cv.fun_mul (cf _))).add (cv₂.fun_mul (cf _))
  have hi {f : Hue → ℝ} (hf : Continuous f) : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- LinearSignals transfers the cancellation from jets to the hue distribution.
  have hz (h : Hue → ℝ) (hh : Continuous h) : (∫ s, h s * q s ∂ν) = 0 := by
    have hj {ψ : P → ℝ} {f : Hue → ℝ} (hψ : Test ψ) (hf : Continuous f) :
        Integrable (beam ψ (probeTag f)) ρ :=
      Jet.integral_ok hb.boxed (beam_cont hψ.pulse.1 hψ.compact (cont_probeTag hf))
    have hm : signal ρ h (part eT (part eT φ)) +
        signal ρ (fun s => h s * (2 * s.v)) (part eT (part eX φ)) +
        signal ρ (fun s => h s * s.v ^ 2) (part eX (part eX φ)) = 0 := by
      unfold signal
      rw [integral_three (hj htt hh) (hj htx (hh.fun_mul cv)) (hj hxx (hh.fun_mul cv₂))]
      exact integral_eq_zero_of_ae (.of_forall (beam_second hφ h))
    rw [hL _ htt _ hh, hL _ htx _ (hh.fun_mul cv), hL _ hxx _ (hh.fun_mul cv₂),
      integral_three (hi (hh.fun_mul (cf _))) (hi ((hh.fun_mul cv).fun_mul (cf _)))
        (hi ((hh.fun_mul cv₂).fun_mul (cf _)))] at hm
    simpa only [q, mul_add, mul_assoc] using hm
  have hae : ∀ᵐ s ∂ν, q s * q s = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun s => mul_self_nonneg (q s)) (hi (cq.mul cq))).mp (hz q cq)
  filter_upwards [hae] with s hs
  exact mul_self_eq_zero.mp hs

end
end Four
