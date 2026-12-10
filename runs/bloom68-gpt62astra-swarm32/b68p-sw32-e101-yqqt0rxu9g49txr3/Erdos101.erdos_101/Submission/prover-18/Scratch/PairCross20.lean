import FormalConjecturesUtil

/-! Macroscopic all-pair intersections of separated real lines. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Erdos101.PairCross

/-- A point's ordinate relative to a line of slope `m` through the origin. -/
def offset (m : ℝ) (x : ℝ × ℝ) : ℝ := x.2 - m * x.1

/-- Intersection of `y=m*x+b` and `y=k*x+c` when `m ≠ k`. -/
def cross (m k b c : ℝ) : ℝ × ℝ :=
  let t := (c-b)/(m-k)
  (t, m*t+b)

@[simp] theorem offset_cross_left (m k b c : ℝ) : offset m (cross m k b c) = b := by
  dsimp [offset, cross]; ring

@[simp] theorem offset_cross_right {m k : ℝ} (h : m ≠ k) (b c : ℝ) :
    offset k (cross m k b c) = c := by
  dsimp [offset, cross]; field_simp [sub_ne_zero.mpr h]; ring

@[simp] theorem cross_offset {m k : ℝ} (h : m ≠ k) (x : ℝ × ℝ) :
    cross m k (offset m x) (offset k x) = x := by
  rcases x with ⟨x,y⟩
  apply Prod.ext <;> dsimp [offset, cross] <;> field_simp [sub_ne_zero.mpr h] <;> ring

private lemma lintegral_div_real (a : ℝ) (ha : a ≠ 0) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : ℝ, f (x/a)) = ENNReal.ofReal |a| * ∫⁻ t : ℝ, f t := by
  have hmap : Measure.map (fun x : ℝ ↦ x / a) volume = ENNReal.ofReal |a| • volume := by
    simpa only [smul_eq_mul, Module.finrank_self, pow_one, inv_inv, div_eq_mul_inv,
      mul_comm a⁻¹] using (Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero ha))
  rw [← lintegral_map hf (show Measurable (fun x : ℝ ↦ x / a) by fun_prop), hmap,
    lintegral_smul_measure, smul_eq_mul]

/-- Offset-plane area and physical intersection area differ by the angular Jacobian. -/
theorem lintegral_cross {m k : ℝ} (h : m ≠ k) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b : ℝ, ∫⁻ c : ℝ, f (cross m k b c)) = ENNReal.ofReal |m-k| * ∫⁻ x, f x := by
  have hinner (b : ℝ) : (∫⁻ c : ℝ, f (cross m k b c)) =
      ENNReal.ofReal |m-k| * ∫⁻ t : ℝ, f (t, m*t+b) := by
    change (∫⁻ c : ℝ, (fun u : ℝ ↦ (fun t : ℝ ↦ f (t, m*t+b)) (u / (m-k))) (c-b)) = _
    exact (lintegral_sub_right_eq_self (μ:=volume) (fun u : ℝ ↦ (fun t : ℝ ↦ f (t,m*t+b)) (u/(m-k))) b).trans
      (lintegral_div_real _ (sub_ne_zero.mpr h) (fun t : ℝ ↦ f (t,m*t+b)) (by fun_prop))
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (f := fun (b t : ℝ) ↦ f (t,m*t+b)) (by unfold Function.uncurry; fun_prop)]
  congr 1
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ y : ℝ, f (t,y) :=
      lintegral_congr fun t ↦ lintegral_add_left_eq_self (μ:=volume) (fun y ↦ f (t,y)) _
    _ = _ := (lintegral_prod f hf.aemeasurable).symm


@[fun_prop] theorem measurable_offset : Measurable (Function.uncurry offset) := by
  unfold Function.uncurry offset; fun_prop

@[fun_prop] theorem measurable_cross : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
    cross w.1.1 w.2.1 w.1.2 w.2.2) := by dsimp [cross]; fun_prop

section Pair
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Full pair pushforward with a possibly type- and offset-dependent integrand. -/
theorem lintegral_allPairs (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (m : A → ℝ) (k : B → ℝ) (hm : Measurable m) (hk : Measurable k)
    (hsep : ∀ a b, m a ≠ k b)
    {f : (A × ℝ) × (B × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂(μ.prod volume).prod (ν.prod volume)) =
      ∫⁻ x : ℝ × ℝ, ∫⁻ w, ENNReal.ofReal |m w.1 - k w.2| *
        f ((w.1, offset (m w.1) x), w.2, offset (k w.2) x) ∂μ.prod ν := by
  let g := fun (w : A × B) (x : ℝ × ℝ) ↦ f ((w.1, offset (m w.1) x),w.2,offset (k w.2) x)
  have hg : Measurable (Function.uncurry g) := by dsimp [g,Function.uncurry,offset]; fun_prop
  calc
    _ = ∫⁻ a, ∫⁻ u : ℝ, ∫⁻ b, ∫⁻ v : ℝ, f ((a,u),b,v) ∂volume ∂ν ∂volume ∂μ := by
      rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ (by fun_prop)]
      apply lintegral_congr; intro a; apply lintegral_congr; intro u
      apply lintegral_prod; fun_prop
    _ = ∫⁻ w, ∫⁻ u : ℝ, ∫⁻ v : ℝ, f ((w.1,u),w.2,v) ∂volume ∂volume ∂μ.prod ν := by
      rw [lintegral_prod _ (by fun_prop)]; apply lintegral_congr; intro a
      apply lintegral_lintegral_swap; unfold Function.uncurry; fun_prop
    _ = ∫⁻ w, ENNReal.ofReal |m w.1 - k w.2| * ∫⁻ x : ℝ × ℝ, g w x ∂volume ∂μ.prod ν := by
      apply lintegral_congr; intro w
      have h := lintegral_cross (m:=m w.1) (k:=k w.2) (f:=g w) (hsep w.1 w.2)
        (hg.comp (measurable_const.prodMk measurable_id))
      simpa [g,hsep] using h
    _ = ∫⁻ w, ∫⁻ x : ℝ × ℝ, ENNReal.ofReal |m w.1 - k w.2| * g w x ∂volume ∂μ.prod ν := by
      apply lintegral_congr; intro w; exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = _ := by apply lintegral_lintegral_swap; unfold Function.uncurry; exact (by dsimp [g,offset]; fun_prop)

end Pair


open ProbabilityTheory

section Kernels
variable {A B P Q : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace P] [MeasurableSpace Q]

/-- Integration of a function of two independently marked lines, conditional on their
underlying types.  This is just Tonelli for the product of two composition products. -/
theorem lintegral_prod_compProd (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (κ : Kernel A P) (η : Kernel B Q) [IsSFiniteKernel κ] [IsSFiniteKernel η]
    {f : (A × P) × (B × Q) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(μ.compProd κ).prod (ν.compProd η)) =
      ∫⁻ w, ∫⁻ u : P × Q, f ((w.1,u.1), w.2,u.2) ∂(Kernel.parallelComp κ η w) ∂μ.prod ν := by
  rw [lintegral_prod _ hf.aemeasurable, Measure.lintegral_compProd (by fun_prop),
    lintegral_prod _ (by apply Measurable.aemeasurable; fun_prop)]
  apply lintegral_congr; intro a
  calc
    _ = ∫⁻ p, ∫⁻ b, ∫⁻ q, f ((a,p),(b,q)) ∂η b ∂ν ∂κ a := by
      apply lintegral_congr; intro p; apply Measure.lintegral_compProd; fun_prop
    _ = ∫⁻ b, ∫⁻ p, ∫⁻ q, f ((a,p),(b,q)) ∂η b ∂κ a ∂ν := by
      apply lintegral_lintegral_swap; apply Measurable.aemeasurable
      exact Measurable.lintegral_kernel_prod_right' (κ:=Kernel.prodMkLeft P η)
        (f:=fun z : (P × B) × Q ↦ f ((a,z.1.1), z.1.2,z.2)) (by fun_prop)
    _ = _ := by
      apply lintegral_congr; intro b
      exact (Kernel.lintegral_parallelComp (κ:=κ) (η:=η) (a,b)
        (g:=fun u : P × Q ↦ f ((a,u.1),b,u.2)) (by fun_prop)).symm

/-- Marked Palm-product formula for ALL transverse pairs: conditional on space `x` and
line types, the two displayed mark kernels multiply. The slope weight is `|m-k|`.
Restricted intercept strips can be encoded inside `f` by indicators, or in the kernels. -/
theorem lintegral_marked_allPairs (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (m : A → ℝ) (k : B → ℝ) (hm : Measurable m) (hk : Measurable k)
    (hsep : ∀ a b, m a ≠ k b)
    (κ : Kernel (A × ℝ) P) (η : Kernel (B × ℝ) Q) [IsSFiniteKernel κ] [IsSFiniteKernel η]
    {f : ((A × ℝ) × P) × ((B × ℝ) × Q) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂((μ.prod volume).compProd κ).prod ((ν.prod volume).compProd η)) =
      ∫⁻ x : ℝ × ℝ, ∫⁻ w, ENNReal.ofReal |m w.1 - k w.2| *
        let u := (w.1,offset (m w.1) x)
        let v := (w.2,offset (k w.2) x)
        ∫⁻ pq : P × Q, f ((u,pq.1), v,pq.2) ∂(κ u).prod (η v) ∂μ.prod ν := by
  rw [lintegral_prod_compProd _ _ _ _ hf]
  have h := lintegral_allPairs μ ν m k hm hk hsep (f:=fun w ↦
    ∫⁻ pq : P × Q, f ((w.1,pq.1), w.2,pq.2) ∂(Kernel.parallelComp κ η w)) (by fun_prop)
  simpa only [Kernel.parallelComp_apply] using h

/-- The finite or σ-finite angular/type-pair factor in the crossing measure. -/
abbrev jacLaw (μ : Measure A) (ν : Measure B) (m : A → ℝ) (k : B → ℝ) : Measure (A × B) :=
  (μ.prod ν).withDensity (fun w ↦ ENNReal.ofReal |m w.1 - k w.2|)

/-- The Jacobian does not discard any product-typical transverse pair of types. -/
theorem prod_ac_jacLaw (μ : Measure A) (ν : Measure B) (m : A → ℝ) (k : B → ℝ)
    (hm : Measurable m) (hk : Measurable k) (hsep : ∀ a b, m a ≠ k b) :
    μ.prod ν ≪ jacLaw μ ν m k := by
  refine withDensity_absolutelyContinuous' (by apply Measurable.aemeasurable; fun_prop) (.of_forall fun w ↦ ?_)
  exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (hsep w.1 w.2)))).ne'

/-- Product of the two independently drawn marks at the offsets specified by space and types. -/
abbrev markProduct (m : A → ℝ) (k : B → ℝ) (hm : Measurable m) (hk : Measurable k)
    (κ : Kernel (A × ℝ) P) (η : Kernel (B × ℝ) Q) : Kernel ((ℝ × ℝ) × (A × B)) (P × Q) :=
  (κ.parallelComp η).comap (fun z ↦ ((z.2.1,offset (m z.2.1) z.1), z.2.2,offset (k z.2.2) z.1))
    (by dsimp [offset]; fun_prop)

/-- The a priori conditional measure on type-mark pairs, indexed by macroscopic space. -/
abbrev crossKernel (μ : Measure A) (ν : Measure B) (m : A → ℝ) (k : B → ℝ)
    (hm : Measurable m) (hk : Measurable k)
    (κ : Kernel (A × ℝ) P) (η : Kernel (B × ℝ) Q) : Kernel (ℝ × ℝ) ((A × B) × (P × Q)) :=
  (Kernel.const _ (jacLaw μ ν m k)).compProd (markProduct m k hm hk κ η)

/-- The pair's position, type pair, and mark pair. -/
def readout (m : A → ℝ) (k : B → ℝ) (z : ((A × ℝ) × P) × ((B × ℝ) × Q)) :
    (ℝ × ℝ) × ((A × B) × (P × Q)) :=
  (cross (m z.1.1.1) (k z.2.1.1) z.1.1.2 z.2.1.2, (z.1.1.1,z.2.1.1),z.1.2,z.2.2)

@[fun_prop] theorem measurable_readout (m : A → ℝ) (k : B → ℝ) (hm : Measurable m) (hk : Measurable k) :
    Measurable (readout (P:=P) (Q:=Q) m k) := by unfold readout cross; fun_prop

/-- An equality of the actual ALL-pair pushforward and the product-mark crossing law.
Both laws live on `position × (types × marks)`. -/
theorem map_readout (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (m : A → ℝ) (k : B → ℝ) (hm : Measurable m) (hk : Measurable k) (hsep : ∀ a b, m a ≠ k b)
    (κ : Kernel (A × ℝ) P) (η : Kernel (B × ℝ) Q) [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    (((μ.prod volume).compProd κ).prod ((ν.prod volume).compProd η)).map (readout m k) =
      volume.compProd (crossKernel μ ν m k hm hk κ η) := by
  apply Measure.ext_of_lintegral; intro f hf
  rw [lintegral_map hf (measurable_readout _ _ hm hk), Measure.lintegral_compProd hf,
    lintegral_marked_allPairs μ ν m k hm hk hsep κ η (f := fun z ↦ f (readout m k z)) (by fun_prop)]
  apply lintegral_congr; intro x
  have hmeas : Measurable (fun w : A × B ↦ ∫⁻ pq : P × Q, f (x,w,pq) ∂(markProduct m k hm hk κ η) (x,w)) :=
    Measurable.lintegral_kernel_prod_right' (κ:=Kernel.sectR (markProduct m k hm hk κ η) x) (hf.comp measurable_prodMk_left)
  rw [crossKernel, Kernel.lintegral_compProd _ _ x (f:=fun u ↦ f (x,u)) (by fun_prop), Kernel.const_apply,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hmeas]
  apply lintegral_congr; intro w; congr 1
  simp [markProduct, readout, Kernel.comap_apply, Kernel.parallelComp_apply, hsep]

/-- Fixing the observation point gives the weighted type-pair law with a product of
single-type mark kernels. -/
theorem crossKernel_apply (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (m : A → ℝ) (k : B → ℝ) (hm : Measurable m) (hk : Measurable k)
    (κ : Kernel (A × ℝ) P) (η : Kernel (B × ℝ) Q) [IsSFiniteKernel κ] [IsSFiniteKernel η] (x : ℝ × ℝ) :
    crossKernel μ ν m k hm hk κ η x = (jacLaw μ ν m k).compProd
      ((κ.comap (fun a ↦ (a,offset (m a) x)) (by unfold offset; fun_prop)).parallelComp
        (η.comap (fun b ↦ (b,offset (k b) x)) (by unfold offset; fun_prop))) := by
  rw [crossKernel, Kernel.compProd_apply_eq_compProd_sectR]
  congr 1
  ext w S hS
  simp [markProduct, Kernel.sectR_apply, Kernel.comap_apply, Kernel.parallelComp_apply]

/-- Bounded transverse slopes and finite type intensities give a finite pair intensity. -/
theorem isFinite_jacLaw (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (m : A → ℝ) (k : B → ℝ) {C : ℝ} (hC : ∀ a b, |m a - k b| ≤ C) :
    IsFiniteMeasure (jacLaw μ ν m k) := by
  constructor
  rw [jacLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _ : A × B, ENNReal.ofReal C ∂μ.prod ν :=
      lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (hC w.1 w.2)
    _ < ∞ := by rw [lintegral_const]; finiteness

/-- Restricting a composition-product on the first coordinate. -/
theorem restrict_compProd_base (μ : Measure A) [SFinite μ] (κ : Kernel A P) [IsSFiniteKernel κ]
    {I : Set A} (hI : MeasurableSet I) :
    (μ.restrict I).compProd κ = (μ.compProd κ).restrict (I ×ˢ univ) := by
  simpa only [Kernel.restrict_const, Kernel.restrict_apply, Measure.compProd] using
    congrArg (fun K : Kernel Unit (A × P) ↦ K ())
      (Kernel.compProd_restrict_left (κ:=Kernel.const Unit μ) (η:=Kernel.prodMkLeft Unit κ) hI)

/-- Marginal law of the type, offset, and mark on an intercept window. -/
abbrev markedStrip (μ : Measure A) (κ : Kernel (A × ℝ) P) (I : Set ℝ) : Measure ((A × ℝ) × P) :=
  (μ.prod (volume.restrict I)).compProd κ

theorem markedStrip_eq (μ : Measure A) [SFinite μ] (κ : Kernel (A × ℝ) P) [IsSFiniteKernel κ]
    {I : Set ℝ} (hI : MeasurableSet I) : markedStrip μ κ I =
    ((μ.prod volume).compProd κ).restrict ((univ ×ˢ I) ×ˢ univ) := by
  have h : μ.prod (volume.restrict I) = (μ.prod volume).restrict (univ ×ˢ I) := by
    simpa using (Measure.prod_restrict (μ:=μ) (ν:= (volume : Measure ℝ)) univ I)
  rw [markedStrip, h, restrict_compProd_base _ _ (MeasurableSet.univ.prod hI)]

/-- A possibly bounded aperture and bounded intercept rosters. If all lines through `D`
with a type in these slots have offset in the correct strip, clipping the two rosters loses
no intersection in `D`. This is an equality of marked measures, not just of totals. -/
theorem map_readout_strip (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (m : A → ℝ) (k : B → ℝ) (hm : Measurable m) (hk : Measurable k) (hsep : ∀ a b, m a ≠ k b)
    (κ : Kernel (A × ℝ) P) (η : Kernel (B × ℝ) Q) [IsSFiniteKernel κ] [IsSFiniteKernel η]
    {I J : Set ℝ} {D : Set (ℝ × ℝ)} (hI : MeasurableSet I) (hJ : MeasurableSet J) (hD : MeasurableSet D)
    (hDI : ∀ x ∈ D, ∀ a, offset (m a) x ∈ I) (hDJ : ∀ x ∈ D, ∀ b, offset (k b) x ∈ J) :
    (((markedStrip μ κ I).prod (markedStrip ν η J)).map (readout m k)).restrict (D ×ˢ univ) =
      (volume.restrict D).compProd (crossKernel μ ν m k hm hk κ η) := by
  rw [restrict_compProd_base _ _ hD, ← map_readout μ ν m k hm hk hsep κ η,
    markedStrip_eq μ κ hI, markedStrip_eq ν η hJ, Measure.prod_restrict,
    Measure.restrict_map (measurable_readout _ _ hm hk) (hD.prod MeasurableSet.univ),
    Measure.restrict_map (measurable_readout _ _ hm hk) (hD.prod MeasurableSet.univ)]
  congr 1
  apply Measure.restrict_restrict_of_subset
  rintro ⟨⟨⟨a,u⟩,p⟩,⟨⟨b,v⟩,q⟩⟩ hz
  have hx : cross (m a) (k b) u v ∈ D := hz.1
  exact ⟨⟨⟨mem_univ _,by simpa using hDI _ hx a⟩,mem_univ _⟩,
    ⟨⟨mem_univ _,by simpa [hsep] using hDJ _ hx b⟩,mem_univ _⟩⟩

/-- Uniqueness of disintegration on a finite observation region: a finite local crossing
kernel giving the same site-first counted measure must be the explicit product-mark kernel
at almost every site. This hypothesis is about all observed crossings, not the marked fours. -/
theorem conditional_eq_crossKernel (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    [MeasurableSpace.CountableOrCountablyGenerated (ℝ × ℝ) ((A × B) × (P × Q))]
    (m : A → ℝ) (k : B → ℝ) (hm : Measurable m) (hk : Measurable k) (hsep : ∀ a b, m a ≠ k b)
    [IsFiniteMeasure (jacLaw μ ν m k)]
    (κ : Kernel (A × ℝ) P) (η : Kernel (B × ℝ) Q) [IsFiniteKernel κ] [IsFiniteKernel η]
    {I J : Set ℝ} {D : Set (ℝ × ℝ)} (hI : MeasurableSet I) (hJ : MeasurableSet J) (hD : MeasurableSet D)
    [IsFiniteMeasure (volume.restrict D)]
    (hDI : ∀ x ∈ D, ∀ a, offset (m a) x ∈ I) (hDJ : ∀ x ∈ D, ∀ b, offset (k b) x ∈ J)
    (K : Kernel (ℝ × ℝ) ((A × B) × (P × Q))) [IsFiniteKernel K]
    (hK : (volume.restrict D).compProd K =
      (((markedStrip μ κ I).prod (markedStrip ν η J)).map (readout m k)).restrict (D ×ˢ univ)) :
    K =ᵐ[volume.restrict D] crossKernel μ ν m k hm hk κ η :=
  Kernel.ae_eq_of_compProd_eq (hK.trans (map_readout_strip μ ν m k hm hk hsep κ η hI hJ hD hDI hDJ))

end Kernels


section Weak
variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [TopologicalSpace A] [TopologicalSpace B] [SecondCountableTopology A]
  [SecondCountableTopology B] [TopologicalSpace.PseudoMetrizableSpace A]
  [TopologicalSpace.PseudoMetrizableSpace B] [OpensMeasurableSpace A] [OpensMeasurableSpace B]

omit [TopologicalSpace A] [TopologicalSpace B] [SecondCountableTopology A] [SecondCountableTopology B]
  [TopologicalSpace.PseudoMetrizableSpace A] [TopologicalSpace.PseudoMetrizableSpace B]
  [OpensMeasurableSpace A] [OpensMeasurableSpace B] in
private theorem prod_eq_smul_prob [Nonempty A] [Nonempty B] (μ : FiniteMeasure A) (ν : FiniteMeasure B) :
    μ.prod ν = (μ.mass * ν.mass) • (μ.normalize.prod ν.normalize).toFiniteMeasure := by
  apply FiniteMeasure.toMeasure_injective
  simp only [FiniteMeasure.toMeasure_prod, FiniteMeasure.toMeasure_smul]
  conv_lhs => rw [μ.self_eq_mass_smul_normalize, ν.self_eq_mass_smul_normalize]
  simp [FiniteMeasure.toMeasure_smul, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, mul_comm ν.mass μ.mass]

/-- Product convergence for finite, not necessarily probability-normalized, line rosters. -/
theorem tendsto_cross_prod {ι : Type*} {L : Filter ι} [Nonempty A] [Nonempty B]
    {μi : ι → FiniteMeasure A} {νi : ι → FiniteMeasure B} {μ : FiniteMeasure A} {ν : FiniteMeasure B}
    (hμ : Tendsto μi L (𝓝 μ)) (hν : Tendsto νi L (𝓝 ν)) :
    Tendsto (fun i ↦ (μi i).prod (νi i)) L (𝓝 (μ.prod ν)) := by
  have hmass := hμ.mass.mul hν.mass
  by_cases h0 : μ = 0
  · subst μ; rw [FiniteMeasure.zero_prod]
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass; simpa using hmass
  by_cases h1 : ν = 0
  · subst ν; rw [FiniteMeasure.prod_zero]
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass; simpa using hmass
  have hp := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    ((FiniteMeasure.tendsto_normalize_of_tendsto hμ h0).prodMk_nhds
      (FiniteMeasure.tendsto_normalize_of_tendsto hν h1))
  have hfin := (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto _).comp hp
  simp only [prod_eq_smul_prob]
  exact hmass.smul hfin

/-- Any continuous event statistic extracted from every pair converges in law. -/
theorem tendsto_pair_map {ι : Type*} {L : Filter ι} [Nonempty A] [Nonempty B]
    [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
    {μi : ι → FiniteMeasure A} {νi : ι → FiniteMeasure B} {μ : FiniteMeasure A} {ν : FiniteMeasure B}
    (hμ : Tendsto μi L (𝓝 μ)) (hν : Tendsto νi L (𝓝 ν))
    (f : A × B → E) (hf : Continuous f) :
    Tendsto (fun i ↦ ((μi i).prod (νi i)).map f) L (𝓝 ((μ.prod ν).map f)) :=
  FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ (tendsto_cross_prod hμ hν) hf

end Weak

section Continuity
variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- Coordinates of all pair intersections, retaining their two labels, on separated slot types. -/
theorem continuous_cross_labels {m b : A → ℝ} {k c : B → ℝ}
    (hm : Continuous m) (hb : Continuous b) (hk : Continuous k) (hc : Continuous c)
    (hsep : ∀ a u, m a ≠ k u) :
    Continuous (fun w : A × B ↦ (cross (m w.1) (k w.2) (b w.1) (c w.2),w)) := by
  dsimp [cross]; fun_prop (disch := exact fun x ↦ sub_ne_zero.mpr (hsep x.1 x.2))

@[fun_prop] theorem continuous_readout {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {m : A → ℝ} {k : B → ℝ} (hm : Continuous m) (hk : Continuous k) (hsep : ∀ a u, m a ≠ k u) :
    Continuous (readout (P:=P) (Q:=Q) m k) := by
  unfold readout cross; fun_prop (disch := exact fun x ↦ sub_ne_zero.mpr (hsep x.1.1.1 x.2.1.1))

@[simp] theorem cross_scale (r m k b c : ℝ) : cross m k (r*b) (r*c) = r • cross m k b c := by
  apply Prod.ext <;> dsimp [cross] <;> ring

end Continuity

end Erdos101.PairCross
