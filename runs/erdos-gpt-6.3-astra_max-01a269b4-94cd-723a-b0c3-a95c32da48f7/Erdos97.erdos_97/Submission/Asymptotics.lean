import Submission.Parameters

/-!
# Limits of factors and finite products

We follow products `Z` close to 1 through two rescalings. Their first order
displacement is tangential, `(Z-1)/t → 2 i X`, and the first change of squared
radius is `(normSq Z-1)/t² → -4 X`. Both coefficients add under multiplication.
For a pair (a marker) the coefficients cancel; its displacement at scale `t²`
will distinguish the different markers.
-/

noncomputable section
namespace Erdos97.Construction
open Complex Filter Topology
open scoped ComplexConjugate

variable {a : Index → ℝ}

/-- First order expansion of a complex quantity close to one. -/
structure Jet (a : Index → ℝ) (f : Param → ℂ) (v : ℂ) : Prop where
  val : Tendsto f (paramFilter a) (𝓝 1)
  vel : Tendsto (fun u => (f u - 1) / (u.1 : ℂ)) (paramFilter a) (𝓝 v)

/-- The data needed to compare points on the same layer. -/
structure Shape (a : Index → ℝ) (f : Param → ℂ) (x : ℝ) : Prop where
  jet : Jet a f (2 * I * (x : ℂ))
  radial : Tendsto (fun u => (normSq (f u) - 1) / u.1^2) (paramFilter a) (𝓝 (-4*x))

variable {f g : Param → ℂ} {v w : ℂ} {x y : ℝ}

lemma Jet.mul (hf : Jet a f v) (hg : Jet a g w) : Jet a (fun u => f u * g u) (v + w) := by
  refine ⟨by simpa only [mul_one] using hf.val.mul hg.val, ?_⟩
  have h := (hf.vel.mul hg.val).add hg.vel
  rw [mul_one] at h
  refine h.congr' (Eventually.of_forall fun u => ?_)
  ring

lemma Jet.conjugate (hf : Jet a f v) : Jet a (fun u => conj (f u)) (conj v) := by
  constructor
  · simpa only [Function.comp_def, map_one] using (continuous_conj.tendsto _).comp hf.val
  · simpa only [Function.comp_def, map_div₀, map_sub, map_one, conj_ofReal] using
      (continuous_conj.tendsto _).comp hf.vel

lemma Shape.mul (hf : Shape a f x) (hg : Shape a g y) :
    Shape a (fun u => f u * g u) (x + y) := by
  constructor
  · simpa only [ofReal_add, mul_add] using hf.jet.mul hg.jet
  · have ht := (continuous_normSq.tendsto _).comp hg.jet.val
    rw [normSq_one] at ht
    have h := (hf.radial.mul ht).add hg.radial
    rw [mul_one, ← mul_add] at h
    refine h.congr' (Eventually.of_forall fun u => ?_)
    simp only [Function.comp_apply, normSq_mul]
    ring

lemma Shape.one : Shape a (fun _ => 1) 0 := by
  refine ⟨⟨tendsto_const_nhds, ?_⟩, ?_⟩ <;> simp <;> exact tendsto_const_nhds

lemma shape_prod {ι : Type*} (s : Finset ι) (f : ι → Param → ℂ) (x : ι → ℝ)
    (hf : ∀ i, Shape a (f i) (x i)) :
    Shape a (fun u => ∏ i ∈ s, f i u) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Shape.one (a := a))
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (hf i).mul ih

lemma turn_normSq {t : ℝ} (ht : t ≠ 0) : normSq (turn t) = scale t := by
  simp [turn, normSq_apply, scale, auxU]
  field_simp
  ring

/-- Compute the rescaled squared radius using the forward circle identity. -/
lemma forward_radial {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    (normSq (factor t x) - 1) / t^2 =
    (1 - (factor t x).re - 2 * ((factor t x - 1) / (t : ℂ)).im) / auxU t := by
  have he := congrArg (fun d : ℝ => d^2) (norm_forward ht x)
  simp only [Complex.sq_norm, normSq_sub, normSq_mul, turn_normSq ht, map_one,
    mul_one] at he
  rw [div_eq_div_iff (pow_ne_zero 2 ht) (auxU_pos t).ne', ← scale_mul ht]
  simp [turn, mul_re] at he ⊢
  linear_combination t^2 * he

lemma forward_vel {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    (factor t x - 1) / (t : ℂ) =
    2 * I * normal t * (x : ℂ) / (1 - I * (t : ℂ) * x) := by
  have ht' := ofReal_ne_zero.mpr ht
  have hd := factor_denom t x
  unfold factor twist normal
  field_simp
  ring

lemma tendsto_auxU (a : Index → ℝ) :
    Tendsto (fun u => auxU u.1) (paramFilter a) (𝓝 1) := by
  simpa [auxU, Function.comp_def] using ((show Continuous auxU by unfold auxU; fun_prop).tendsto 0).comp (tendsto_t a)

lemma tendsto_auxB (a : Index → ℝ) :
    Tendsto (fun u => auxB u.1) (paramFilter a) (𝓝 I) := by
  have h := (((tendsto_t a).ofReal.div_const 2).add_const I).div
    (tendsto_auxU a).ofReal (by simp)
  simpa [auxB, Pi.div_def] using h

lemma jet_normal (a : Index → ℝ) : Jet a (fun u => normal u.1) I := by
  constructor
  · simpa [normal, offset] using (((tendsto_t a).ofReal.mul (tendsto_auxB a)).const_add 1)
  · refine (tendsto_auxB a).congr' ?_
    filter_upwards [eventually_ne_zero a] with u hu
    simp only [normal, offset, add_sub_cancel_left]
    field_simp [ofReal_ne_zero.mpr hu]

lemma shape_factor {z : Param → ℝ} (hz : Tendsto z (paramFilter a) (𝓝 x)) :
    Shape a (fun u => factor u.1 (z u)) x := by
  have ht := (tendsto_t a).ofReal
  have hn := (jet_normal a).val
  have hvel : Tendsto (fun u => (factor u.1 (z u) - 1) / (u.1 : ℂ)) (paramFilter a)
      (𝓝 (2 * I * x)) := by
    have h := ((hn.const_mul (2 * I)).mul hz.ofReal).div
      (((ht.const_mul I).mul hz.ofReal).const_sub 1) (by simp)
    simp only [mul_one, ofReal_zero, mul_zero, zero_mul, sub_zero, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_zero a] with u hu
    exact (forward_vel hu _).symm
  have hval : Tendsto (fun u => factor u.1 (z u)) (paramFilter a) (𝓝 1) := by
    have h := (hvel.mul ht).add_const 1
    simp only [ofReal_zero, mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_zero a] with u hu
    rw [div_mul_cancel₀ _ (ofReal_ne_zero.mpr hu), sub_add_cancel]
  refine ⟨⟨hval, hvel⟩, ?_⟩
  have hre := (continuous_re.tendsto _).comp hval
  have him := (continuous_im.tendsto _).comp hvel
  have h := ((hre.const_sub 1).sub (him.const_mul 2)).div (tendsto_auxU a) one_ne_zero
  have e : (1 - (1 : ℂ).re - 2 * (2 * I * (x : ℂ)).im) / 1 = -4*x := by
    simp [mul_im, mul_re]; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_zero a] with u hu
  exact (forward_radial hu _).symm

def singles (a : Index → ℝ) (u : Param) (i : Index) : ℂ := factor u.1 (a i)

def partners (a : Index → ℝ) (u : Param) (i : Index) : ℂ :=
  factor u.1 (-a i + u.1 * u.2 i)

def pairs (a : Index → ℝ) (u : Param) (i : Index) : ℂ := pairFactor u.1 (a i) (u.2 i)

lemma shape_singles (a : Index → ℝ) (i : Index) :
    Shape a (fun u => singles a u i) (a i) := shape_factor tendsto_const_nhds

lemma shape_pairs (a : Index → ℝ) (i : Index) : Shape a (fun u => pairs a u i) 0 := by
  have hz := ((tendsto_t a).mul (tendsto_b a i)).const_add (-a i)
  rw [zero_mul, add_zero] at hz
  have h := (shape_singles a i).mul (shape_factor hz)
  rw [add_neg_cancel] at h
  exact h

/-- In the first-order expansion only the selected singles count. -/
def weight (a : Index → ℝ) (U : Profile) : ℝ := ∑ d, ∑ j ∈ U d, a (d,j)

def Site.body (p : Site) (F : Marker) (a : Index → ℝ) (u : Param) : ℂ :=
  p.base F (singles a u) (pairs a u)

lemma Site.shape_body (p : Site) (F : Marker) (a : Index → ℝ) :
    Shape a (p.body F a) (weight a p.slots) := by
  have hg : Shape a (fun u => singleProd (singles a u) p.slots) (weight a p.slots) := by
    unfold singleProd weight
    refine shape_prod _ (fun d u => ∏ j ∈ p.slots d, singles a u (d,j)) _ ?_
    intro d
    exact shape_prod _ (fun j u => singles a u (d,j)) _ (fun j => shape_singles a (d,j))
  have hm : Shape a (fun u => markedProd F (pairs a u) p.slots p.groups) 0 := by
    simpa only [markedProd, Finset.sum_const_zero] using
      shape_prod p.groups (fun d u => pairs a u (d, F (p.slots d))) (fun _ => 0)
        (fun d => shape_pairs a (d, F (p.slots d)))
  have h := hg.mul hm
  rw [add_zero] at h
  exact h

/-- The paired displacement only appears at second order. -/
lemma pair_second {t : ℝ} (ht : t ≠ 0) (x b : ℝ) :
    (pairFactor t x b - 1) / (t : ℂ)^2 = 2 * normal t * auxV t x b / auxQ t x b := by
  rw [pairFactor_eq]
  have ht' := ofReal_ne_zero.mpr ht
  have hq := auxQ_ne t x b
  field_simp
  linear_combination -auxQ_sub_auxP t x b

lemma tendsto_pair_second (a : Index → ℝ) (i : Index) :
    Tendsto (fun u => (pairs a u i - 1) / (u.1 : ℂ)^2) (paramFilter a)
      (𝓝 (2 * I * root (a i))) := by
  let f (u : Param) := 2 * normal u.1 * auxV u.1 (a i) (u.2 i) / auxQ u.1 (a i) (u.2 i)
  have hf : Continuous f := by
    have hU : Continuous (fun u : Param => auxU u.1) := by unfold auxU; fun_prop
    have hB : Continuous (fun u : Param => auxB u.1) := by
      unfold auxB
      fun_prop (disch := exact fun _ => auxU_ne _)
    have hO : Continuous (fun u : Param => offset u.1) := by unfold offset; fun_prop
    apply Continuous.div _ _ (fun _ => auxQ_ne _ _ _)
    · unfold normal auxV auxX; fun_prop
    · unfold auxQ auxX; fun_prop
  have he : f (paramLimit a) = 2 * I * root (a i) := by
    simp [f, paramLimit, auxV, offset, normal, auxQ, mul_assoc]
  rw [← he]
  refine ((hf.tendsto _).comp (param_tendsto a)).congr' ?_
  filter_upwards [eventually_ne_zero a] with u hu
  exact (pair_second hu _ _).symm

lemma eventually_pairs_injective (ha : ∀ i, 0 < a i ∧ a i < 1) (hinj : Function.Injective a) :
    ∀ᶠ u in paramFilter a, Function.Injective (pairs a u) := by
  suffices h : ∀ᶠ u in paramFilter a, ∀ i j, i ≠ j → pairs a u i ≠ pairs a u j by
    filter_upwards [h] with u hu i j he using by_contra fun hij => hu i j hij he
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_imp_distrib_left.mpr fun hij => ?_
  have hv : 2 * I * root (a i) ≠ 2 * I * root (a j) := by
    intro he
    have hh := ofReal_injective (mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) he)
    exact hij (hinj (root_inj (ha i) (ha j) hh))
  have h := (tendsto_pair_second a i).sub (tendsto_pair_second a j)
  filter_upwards [h.eventually_ne (sub_ne_zero.mpr hv)] with u hu he
  exact hu (by rw [he, sub_self])

lemma eventually_pair_circle (a : Index → ℝ) :
    ∀ᶠ u in paramFilter a, (∀ i, pairs a u i ≠ 0) ∧
      ∃ s : ℝ, ∀ i, ‖(pairs a u i)⁻¹ - (turn u.1)^2‖ = s := by
  have hn : ∀ᶠ u in paramFilter a, ∀ i, pairs a u i ≠ 0 :=
    eventually_all.mpr fun i => (shape_pairs a i).jet.val.eventually_ne one_ne_zero
  filter_upwards [hn, eventually_solution a] with u hu he
  refine ⟨hu, Real.sqrt (normSq (normal u.1) * ((scale u.1)^2 - 4*u.1^2)), fun i => ?_⟩
  have hp : auxP u.1 (a i) (u.2 i) ≠ 0 := by
    intro h
    apply hu i
    rw [pairs, pairFactor_eq, h, zero_div]
  rw [pairs, norm_def, norm_return_sq he.1 hp (he.2 i)]

end Erdos97.Construction
