import Submission.FlexCoeffs
import Submission.FlexResidual

/-! # Global projective model from four-web profiles

The readout uses true four-event type laws. Their coordinates need not be independent.
Only unary absolute continuity from line types to the four event marginals is required.
The functions `slope` and `intercept` have the same polynomial formulas (and coordinate
ordering) as in `FW16.proj_leaf_coeffs`.
-/
noncomputable section
namespace E101FlexProfile
open Set MeasureTheory Filter E101FlexCoeffs

/-- Two coefficient formulas from projective vector fields, evaluated on one leaf. -/
def slope (d : Fin 8 → ℝ) (m s : ℝ) := d 4-m*d 1+m*(d 5-m*d 2)+(d 6+d 7*m)*s

def intercept (d : Fin 8 → ℝ) (m s : ℝ) := d 3-m*d 0+(d 5-m*d 2)*s+d 7*s^2

/-- A sibling-concurrent scalar flex, tested on the actual event-type law `λ`. -/
def AffineMarks {A : Type*} [MeasurableSpace A] (evLaw : Measure (Fin 4 → A)) (m f : A → ℝ) : Prop :=
  ∀ᵐ e ∂evLaw, ∃ b k : ℝ, ∀ i, f (e i)=b+k*m (e i)

/-- A scalar flag function constant along true events. -/
def ConstantMarks {A : Type*} [MeasurableSpace A] (evLaw : Measure (Fin 4 → A)) (f : A → ℝ) : Prop :=
  ∀ᵐ e ∂evLaw, ∀ i j, f (e i)=f (e j)

/-- No measurable selection of `d` at an event is part of the profile hypothesis. -/
def FourWebLaw {A : Type*} [MeasurableSpace A] (evLaw : Measure (Fin 4 → A)) (m : A → ℝ)
    (U V : A → ℝ → ℝ) : Prop := ∀ᵐ e ∂evLaw, ∃ d : Fin 8 → ℝ, ∀ᵐ s ∂band, ∀ i,
      U (e i) s = slope d (m (e i)) s ∧ V (e i) s = intercept d (m (e i)) s

/-- The joint mark coefficients; each is a function only of the type `a`. -/
def gamma {A : Type*} (V : A → ℝ → ℝ) (a : A) := c0 (V a)

def eta {A : Type*} (V : A → ℝ → ℝ) (a : A) := c1 (V a)

def alphaAdj {A : Type*} (m : A → ℝ) (U V : A → ℝ → ℝ) (a : A) := c0 (U a)-m a*c1 (V a)

def kappa {A : Type*} (V : A → ℝ → ℝ) (a : A) := c2 (V a)

def betaAdj {A : Type*} (m : A → ℝ) (U V : A → ℝ → ℝ) (a : A) := c1 (U a)-m a*c2 (V a)

/-- The five single-type coefficients read out the same event's polynomial constants. -/
theorem coeffs_on_web {A : Type*} {e : Fin 4 → A} {d : Fin 8 → ℝ} {m : A → ℝ}
    {U V : A → ℝ → ℝ} (h : ∀ᵐ s ∂band, ∀ i, U (e i) s = slope d (m (e i)) s ∧
      V (e i) s = intercept d (m (e i)) s) (i : Fin 4) :
    gamma V (e i)=d 3-m (e i)*d 0 ∧ eta V (e i)=d 5-m (e i)*d 2 ∧
    alphaAdj m U V (e i) = d 4-m (e i)*d 1 ∧ kappa V (e i)=d 7 ∧ betaAdj m U V (e i)=d 6 := by
  have ⟨hu0,hu1⟩ := lin_readout (f:=U (e i)) (h.mono fun s hs => (hs i).1)
  have ⟨hv0,hv1,hv2⟩ := quad_readout (f:=V (e i)) (h.mono fun s hs => (hs i).2)
  exact ⟨hv0,hv1,by dsimp [alphaAdj]; rw [hu0,hv1];ring,hv2,by dsimp [betaAdj];rw [hu1,hv2];ring⟩

theorem edge_rules {A : Type*} [MeasurableSpace A] {evLaw : Measure (Fin 4 → A)} {m : A → ℝ}
    {U V : A → ℝ → ℝ} (h : FourWebLaw evLaw m U V) :
    AffineMarks evLaw m (gamma V) ∧ AffineMarks evLaw m (eta V) ∧ AffineMarks evLaw m (alphaAdj m U V) ∧
    ConstantMarks evLaw (kappa V) ∧ ConstantMarks evLaw (betaAdj m U V) := by
  have r : ∀ᵐ e ∂evLaw, ∃ d : Fin 8 → ℝ, ∀ i,
      gamma V (e i)=d 3-m (e i)*d 0 ∧ eta V (e i)=d 5-m (e i)*d 2 ∧
      alphaAdj m U V (e i) = d 4-m (e i)*d 1 ∧ kappa V (e i)=d 7 ∧ betaAdj m U V (e i)=d 6 :=
    h.mono fun e ⟨d,hd⟩ => ⟨d,coeffs_on_web hd⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> filter_upwards [r] with e he <;> obtain ⟨d,hd⟩ := he
  · exact ⟨d 3,-d 0,fun i => (hd i).1.trans (by ring)⟩
  · exact ⟨d 5,-d 2,fun i => (hd i).2.1.trans (by ring)⟩
  · exact ⟨d 4,-d 1,fun i => (hd i).2.2.1.trans (by ring)⟩
  · exact fun i j => (hd i).2.2.2.1.trans (hd j).2.2.2.1.symm
  · exact fun i j => (hd i).2.2.2.2.trans (hd j).2.2.2.2.symm

private theorem profile_on_web {A : Type*} {e : Fin 4 → A} {d : Fin 8 → ℝ} {m : A → ℝ}
    {U V : A → ℝ → ℝ} (h : ∀ᵐ s ∂band, ∀ i, U (e i) s = slope d (m (e i)) s ∧
      V (e i) s = intercept d (m (e i)) s) (i : Fin 4) : ∀ᵐ s ∂band,
    U (e i) s = c0 (U (e i))+c1 (U (e i))*s ∧
    V (e i) s = c0 (V (e i))+c1 (V (e i))*s+c2 (V (e i))*s^2 := by
  have ⟨hu0,hu1⟩ := lin_readout (f:=U (e i)) (h.mono fun s hs => (hs i).1)
  have ⟨hv0,hv1,hv2⟩ := quad_readout (f:=V (e i)) (h.mono fun s hs => (hs i).2)
  filter_upwards [h] with s hs
  rw [hu0,hu1,hv0,hv1,hv2];exact hs i

/-- A conull predicate on all four true event marginals is conull for line types. -/
theorem ae_type_of_slots {A : Type*} [MeasurableSpace A] {evLaw : Measure (Fin 4 → A)} {ν : Measure A}
    (hcover : ν ≪ Measure.sum (fun i : Fin 4 => evLaw.map fun e => e i)) {p : A → Prop}
    (hp : MeasurableSet {a | p a}) (h : ∀ i : Fin 4, ∀ᵐ e ∂evLaw, p (e i)) : ∀ᵐ a ∂ν, p a :=
  hcover.ae_le (Measure.ae_sum_iff.mpr fun i => (ae_map_iff (measurable_pi_apply i).aemeasurable hp).2 (h i))

/-- Measurability of the fiberwise a.e. agreement test; only a.e. intercepts are relevant. -/
theorem measurableSet_ae_fibers {A S : Type*} [MeasurableSpace A] [MeasurableSpace S]
    {σ : Measure S} [SFinite σ] {p : A → S → Prop} (hp : MeasurableSet {z : A×S | p z.1 z.2}) :
    MeasurableSet {a : A | ∀ᵐ s ∂σ, p a s} := by
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν:=σ) hp.compl) measurable_const

theorem ae_readout {A : Type*} [MeasurableSpace A] {evLaw : Measure (Fin 4 → A)} {ν : Measure A}
    (hcover : ν ≪ Measure.sum (fun i : Fin 4 => evLaw.map fun e => e i)) {m : A → ℝ} {U V : A → ℝ → ℝ}
    (hU : Measurable (Function.uncurry U)) (hV : Measurable (Function.uncurry V)) (h : FourWebLaw evLaw m U V) :
    ∀ᵐ a ∂ν, ∀ᵐ s ∂band, U a s = c0 (U a)+c1 (U a)*s ∧ V a s = c0 (V a)+c1 (V a)*s+c2 (V a)*s^2 := by
  have ⟨u0,u1,_⟩ := coeffs_meas hU;have ⟨v0,v1,v2⟩ := coeffs_meas hV
  apply ae_type_of_slots hcover (measurableSet_ae_fibers ?_)
  · intro i;filter_upwards [h] with e he; obtain ⟨d,hd⟩ := he; exact profile_on_web hd i
  exact (measurableSet_eq_fun hU ((u0.comp measurable_fst).add ((u1.comp measurable_fst).mul measurable_snd))).inter
    (measurableSet_eq_fun hV (((v0.comp measurable_fst).add ((v1.comp measurable_fst).mul measurable_snd)).add
      ((v2.comp measurable_fst).mul (measurable_snd.pow_const 2))))

/-- Essential scalar bound on the stationary line-type law. -/
def Bdd {A : Type*} [MeasurableSpace A] (ν : Measure A) (f : A → ℝ) : Prop :=
  ∃ B : ℝ, ∀ᵐ a ∂ν, |f a| ≤ B

theorem Bdd.sub {A : Type*} [MeasurableSpace A] {ν : Measure A} {f g : A → ℝ}
    (hf : Bdd ν f) (hg : Bdd ν g) : Bdd ν (fun a => f a-g a) := by
  obtain ⟨B,hB⟩ := hf; obtain ⟨C,hC⟩ := hg
  exact ⟨B+C,(hB.and hC).mono fun a ha => (abs_sub ..).trans (add_le_add ha.1 ha.2)⟩

theorem Bdd.mul {A : Type*} [MeasurableSpace A] {ν : Measure A} {f g : A → ℝ}
    (hf : Bdd ν f) (hg : Bdd ν g) : Bdd ν (fun a => f a*g a) := by
  obtain ⟨B,hB⟩ := hf; obtain ⟨C,hC⟩ := hg
  refine ⟨B*C,(hB.and hC).mono fun a ha => ?_⟩
  rw [abs_mul];exact mul_le_mul ha.1 ha.2 (abs_nonneg _) ((abs_nonneg _).trans ha.1)

private theorem bdd_coeffs {A : Type*} [MeasurableSpace A] {ν : Measure A} {F : A → ℝ → ℝ} {B : ℝ}
    (hh : ∀ᵐ a ∂ν, ∀ᵐ s ∂band, |F a s| ≤ B) :
    (Bdd ν fun a => c0 (F a)) ∧ (Bdd ν fun a => c1 (F a)) ∧ Bdd ν fun a => c2 (F a) :=
  ⟨⟨_,hh.mono fun _ ha => (bounds ha).1⟩,⟨_,hh.mono fun _ ha => (bounds ha).2.1⟩,⟨_,hh.mono fun _ ha => (bounds ha).2.2⟩⟩

/-- Type-law output of bounded intrinsic flex maximalization and connected ergodic core
selection. Invoked only at three scalar flexes and two edgewise constants. -/
structure IntrinsicFrame {A G : Type*} [MeasurableSpace A] [AddCommGroup G] [Module ℝ G]
    (ν : Measure A) (evLaw : Measure (Fin 4 → A)) (m : A → ℝ) (g : A → G) : Prop where
  span : ∀ f : A → ℝ, Measurable f → Bdd ν f → AffineMarks evLaw m f →
    ∃ L : G →ₗ[ℝ] ℝ, ∀ᵐ a ∂ν, f a=L (g a)
  connected : ∀ f : A → ℝ, Measurable f → Bdd ν f → ConstantMarks evLaw f →
    ∃ d : ℝ, ∀ᵐ a ∂ν, f a=d

/-- From independent eventwise PDE witnesses to ONE common coefficient tuple with two scalar
constants and three linear forms, valid for almost every line type and almost every intercept.
There is no independence of true event siblings or measurable choice of PDE solutions. -/
theorem projective_profiles {A G : Type*} [MeasurableSpace A] [AddCommGroup G] [Module ℝ G]
    {evLaw : Measure (Fin 4 → A)} {ν : Measure A} {m : A → ℝ} {g : A → G}
    (frame : IntrinsicFrame ν evLaw m g)
    (hcover : ν ≪ Measure.sum (fun i : Fin 4 => evLaw.map fun e => e i))
    (hm : Measurable m) (bm : Bdd ν m) {U V : A → ℝ → ℝ}
    (hU : Measurable (Function.uncurry U)) (hV : Measurable (Function.uncurry V))
    {B : ℝ} (hUB : ∀ᵐ a ∂ν, ∀ᵐ s ∂band, |U a s| ≤ B)
    (hVB : ∀ᵐ a ∂ν, ∀ᵐ s ∂band, |V a s| ≤ B)
    (web : FourWebLaw evLaw m U V) : ∃ θ : FlexResidual.Coeff G,
      ∀ᵐ a ∂ν, ∀ᵐ s ∂band, (U a s,V a s) = FlexResidual.projectiveAt (m a) (g a) s θ := by
  obtain ⟨rΓ,rη,rα,rκ,rβ⟩ := edge_rules web
  obtain ⟨mc0,mc1,_⟩ := coeffs_meas hU
  obtain ⟨md0,md1,md2⟩ := coeffs_meas hV
  obtain ⟨bu0,bu1,_⟩ := bdd_coeffs hUB
  obtain ⟨bv0,bv1,bv2⟩ := bdd_coeffs hVB
  obtain ⟨H,hH⟩ := frame.span _ md0 bv0 rΓ
  obtain ⟨N,hN⟩ := frame.span _ md1 bv1 rη
  obtain ⟨L,hL⟩ := frame.span _ (mc0.sub (hm.mul md1)) (bu0.sub (bm.mul bv1)) rα
  obtain ⟨d₁,h1⟩ := frame.connected _ md2 bv2 rκ
  obtain ⟨d₀,h0⟩ := frame.connected _ (mc1.sub (hm.mul md2)) (bu1.sub (bm.mul bv2)) rβ
  refine ⟨(L,N,H,d₀,d₁),?_⟩
  filter_upwards [hL,hN,hH,h0,h1,ae_readout hcover hU hV web] with a haL haN haH h0 h1 ha
  filter_upwards [ha] with s hs
  rw [FlexResidual.projectiveAt_mk,hs.1,hs.2];congr 1
  · rw [←haL,←haN,←h0,←h1];simp only [Pi.sub_apply, Pi.mul_apply];ring
  · rw [←haH,←haN,←h1];ring

/-- Lift the common model to the full law of empirical marks. The marginal need only be
absolutely continuous against `ν × ds`, and velocity coordinates must be the actual profiles
almost surely, not merely have the indicated conditional means. -/
theorem joint_model {A X G : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure X} {ν : Measure A} (type : X → A) (off : X → ℝ) (velocity : X → ℝ × ℝ)
    (ht : Measurable type) (hs : Measurable off) {m : A → ℝ} {g : A → G}
    (hm : Measurable m) (hg : Measurable g) {U V : A → ℝ → ℝ}
    (hU : Measurable (Function.uncurry U)) (hV : Measurable (Function.uncurry V))
    (hμ : μ.map (fun z => (type z,off z)) ≪ ν.prod band)
    (hvel : ∀ᵐ z ∂μ, velocity z=(U (type z) (off z),V (type z) (off z)))
    (θ : FlexResidual.Coeff G) (hθ : ∀ᵐ a ∂ν, ∀ᵐ s ∂band,
      (U a s,V a s) = FlexResidual.projectiveAt (m a) (g a) s θ) :
    ∀ᵐ z ∂μ, velocity z=FlexResidual.projectiveAt (m (type z)) (g (type z)) (off z) θ := by
  obtain ⟨L,N,H,d₀,d₁⟩ := θ
  have mp (F : G →ₗ[ℝ] ℝ) : Measurable fun a => F (g a) := F.continuous_of_finiteDimensional.measurable.comp hg
  have ms : MeasurableSet {z : A × ℝ | (U z.1 z.2,V z.1 z.2) =
      FlexResidual.projectiveAt (m z.1) (g z.1) z.2 (L,N,H,d₀,d₁)} := by
    apply measurableSet_eq_fun (hU.prodMk hV)
    change Measurable fun z : A × ℝ =>
      (L (g z.1)+m z.1*N (g z.1)+(d₀+d₁*m z.1)*z.2,H (g z.1)+z.2*N (g z.1)+d₁*z.2^2)
    exact ((((mp L).comp measurable_fst).add ((hm.comp measurable_fst).mul ((mp N).comp measurable_fst))).add
      ((measurable_const.add (measurable_const.mul (hm.comp measurable_fst))).mul measurable_snd) |>.prodMk
      ((((mp H).comp measurable_fst).add (measurable_snd.mul ((mp N).comp measurable_fst))).add
        (measurable_const.mul (measurable_snd.pow_const 2))))
  have hh := ae_of_ae_map (ht.prodMk hs).aemeasurable (hμ.ae_le ((Measure.ae_prod_iff_ae_ae ms).2 hθ))
  filter_upwards [hh,hvel] with z hz hv;exact hv.trans hz

end E101FlexProfile
