import Mathlib

/-!
# Koopman operators and projected color weights

`Action G μ` is a measure-preserving **right** action on states, written with
an additive parameter: `act (x + y) ω = act y (act x ω)`. From unbundled
data `t, ht, ht0 : t 0 = id, htadd` use `⟨t, ht, congrFun ht0, htadd⟩`. Pullback reverses
composition, so `A.T (x + y) v = A.T x (A.T y v)`. No measurability or
continuity in the action parameter is assumed. `koopman` also applies to an
individual measure-preserving measurable equivalence (e.g. a rotation).
`Action.koopman_T` and `koopman_vi` handle its covariance and invariant colors.

For a measurable readout `c0 : Ω → Fin k`, `vi μ c0 hc i` is its color-class
indicator. The main result `fields_spec` gives four properties of the orbits
`Φ A K c0 hc i` of the projected indicators, assuming a characterization of
`K` as the continuous vectors and zero projected covariance on the unit circle.
All assertions about representatives are a.e. *for each* fixed parameter tuple;
there is no intersection over uncountably many shifts.
-/

noncomputable section

namespace KoopmanPlane

open MeasureTheory Filter Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The real Hilbert space of the state law. -/
abbrev H (μ : Measure Ω) := Lp ℝ 2 μ

private lemma pull_congr {f g : Ω → Ω} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (h : f = g) (v : H μ) :
    Lp.compMeasurePreserving f hf v = Lp.compMeasurePreserving g hg v := by
  subst g; rfl

private lemma pull_cancel {f g : Ω → Ω} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (h : g ∘ f = id) (v : H μ) :
    Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving g hg v) = v := by
  rw [← Lp.compMeasurePreserving_comp_apply]
  exact (pull_congr (hg.comp hf) (.id μ) h v).trans (Lp.compMeasurePreserving_id_apply v)

/-- Real `L²` pullback by a measure-preserving measurable automorphism. The inverse
is the pullback by `e.symm`, without any choice of representatives. -/
def koopman (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) : H μ ≃ₗᵢ[ℝ] H μ :=
  LinearIsometryEquiv.ofLinearIsometry (Lp.compMeasurePreservingₗᵢ ℝ e he)
    (Lp.compMeasurePreservingₗ ℝ e.symm (he.symm e))
    (LinearMap.ext fun v => pull_cancel he (he.symm e) (funext e.symm_apply_apply) v)
    (LinearMap.ext fun v => pull_cancel (he.symm e) he (funext e.apply_symm_apply) v)

theorem koopman_ae (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) (v : H μ) :
    ⇑(koopman e he v) =ᵐ[μ] fun ω => v (e ω) := Lp.coeFn_compMeasurePreserving v he

theorem koopman_negPart (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) (v : H μ) :
    koopman e he (Lp.negPart v) = Lp.negPart (koopman e he v) := by
  apply Lp.ext
  filter_upwards [koopman_ae e he (Lp.negPart v),
    he.quasiMeasurePreserving.ae (Lp.coeFn_negPart_eq_max v),
    Lp.coeFn_negPart_eq_max (koopman e he v), koopman_ae e he v] with ω h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans (by rw [h₃, h₄]))

theorem koopman_nonneg (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) {v : H μ}
    (hv : ∀ᵐ ω ∂μ, 0 ≤ v ω) : ∀ᵐ ω ∂μ, 0 ≤ koopman e he v ω := by
  filter_upwards [koopman_ae e he v, he.quasiMeasurePreserving.ae hv] with ω ha hb
  exact ha.symm ▸ hb

@[simp] theorem koopman_const [IsFiniteMeasure μ] (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ)
    (c : ℝ) : koopman e he (Lp.const 2 μ c) = Lp.const 2 μ c := by
  apply Lp.ext
  filter_upwards [koopman_ae e he (Lp.const 2 μ c),
    he.quasiMeasurePreserving.ae (Lp.coeFn_const 2 μ c), Lp.coeFn_const 2 μ c] with ω h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

/-- A family of measure-preserving state transformations. The action law is
contravariant relative to the resulting action `T` on vectors. -/
structure Action (G : Type*) [AddGroup G] (μ : Measure Ω) where
  act : G → Ω → Ω
  mp : ∀ x, MeasurePreserving (act x) μ μ
  zero : ∀ ω, act 0 ω = ω
  add : ∀ x y ω, act (x + y) ω = act y (act x ω)

namespace Action
variable {G : Type*} [AddGroup G] (A : Action G μ)

/-- A state translation and its inverse, translation by the negative parameter. -/
def equiv (x : G) : Ω ≃ᵐ Ω where
  toFun := A.act x
  invFun := A.act (-x)
  left_inv ω := by rw [← A.add, add_neg_cancel, A.zero]
  right_inv ω := by rw [← A.add, neg_add_cancel, A.zero]
  measurable_toFun := (A.mp x).measurable
  measurable_invFun := (A.mp (-x)).measurable

/-- Translation on real `L²`, by pullback on states. -/
def T (x : G) : H μ ≃ₗᵢ[ℝ] H μ := koopman (A.equiv x) (A.mp x)

theorem T_ae (x : G) (v : H μ) : ⇑(A.T x v) =ᵐ[μ] fun ω => v (A.act x ω) :=
  koopman_ae (A.equiv x) (A.mp x) v

@[simp] theorem T_zero (v : H μ) : A.T 0 v = v :=
  (pull_congr (A.mp 0) (.id μ) (funext A.zero) v).trans (Lp.compMeasurePreserving_id_apply v)

theorem T_add (x y : G) (v : H μ) : A.T (x + y) v = A.T x (A.T y v) :=
  (pull_congr (A.mp (x + y)) ((A.mp y).comp (A.mp x)) (funext (A.add x y)) v).trans
    (Lp.compMeasurePreserving_comp_apply v (A.mp y) (A.mp x))

@[simp] theorem T_symm_apply (x : G) (v : H μ) : (A.T x).symm v = A.T (-x) v := rfl

theorem T_negPart (x : G) (v : H μ) : A.T x (Lp.negPart v) = Lp.negPart (A.T x v) :=
  koopman_negPart (A.equiv x) (A.mp x) v

theorem T_nonneg (x : G) {v : H μ} (hv : ∀ᵐ ω ∂μ, 0 ≤ v ω) :
    ∀ᵐ ω ∂μ, 0 ≤ A.T x v ω := koopman_nonneg (A.equiv x) (A.mp x) hv

@[simp] theorem T_const [IsFiniteMeasure μ] (x : G) (c : ℝ) :
    A.T x (Lp.const 2 μ c) = Lp.const 2 μ c := koopman_const (A.equiv x) (A.mp x) c

/-- Fixed-rotation covariance. For spatial rotations take `y = ρ * x` and
supply the state covariance `act x ∘ e = e ∘ act y`. -/
theorem koopman_T (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) {x y : G}
    (h : A.act x ∘ e = e ∘ A.act y) (v : H μ) :
    koopman e he (A.T x v) = A.T y (koopman e he v) := by
  change Lp.compMeasurePreserving _ he (Lp.compMeasurePreserving _ (A.mp x) v) =
    Lp.compMeasurePreserving _ (A.mp y) (Lp.compMeasurePreserving _ he v)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  exact pull_congr _ _ h v

end Action

/-- The real `L²` inner product in the convenient order for pointwise products. -/
theorem inner_eq_integral_mul (u v : H μ) : inner ℝ u v = ∫ ω, u ω * v ω ∂μ := by
  simp only [L2.inner_def, Real.inner_apply]

section Indicators
variable [IsFiniteMeasure μ] {k : ℕ} (c0 : Ω → Fin k) (hc : Measurable c0)

/-- Indicator at the readout site for color `i`. -/
def vi (μ : Measure Ω) [IsFiniteMeasure μ] (c0 : Ω → Fin k) (hc : Measurable c0)
    (i : Fin k) : H μ :=
  indicatorConstLp 2 (hc (measurableSet_singleton i)) (measure_ne_top μ _) (1 : ℝ)

theorem vi_ae (i : Fin k) :
    ⇑(vi μ c0 hc i) =ᵐ[μ] fun ω => if c0 ω = i then (1 : ℝ) else 0 := by
  classical
  filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hc (measurableSet_singleton i))
    (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with ω h
  simpa only [vi, Set.indicator_apply, mem_preimage, mem_singleton_iff] using h

theorem vi_nonneg (i : Fin k) : ∀ᵐ ω ∂μ, 0 ≤ vi μ c0 hc i ω := by
  filter_upwards [vi_ae c0 hc i (μ := μ)] with ω h
  rw [h]; split <;> norm_num

theorem sum_vi : (∑ i, vi μ c0 hc i) = Lp.const 2 μ (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (vi μ c0 hc),
    ae_all_iff.mpr (fun i => vi_ae (μ := μ) c0 hc i), Lp.coeFn_const 2 μ (1 : ℝ)]
    with ω hsum hcolor hone
  simp only [hsum, hone, hcolor, Function.const_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- A rotation fixing the readout fixes each original indicator. -/
theorem koopman_vi (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ)
    (hfix : ∀ᵐ ω ∂μ, c0 (e ω) = c0 ω) (i : Fin k) :
    koopman e he (vi μ c0 hc i) = vi μ c0 hc i := by
  apply Lp.ext
  filter_upwards [koopman_ae e he (vi μ c0 hc i),
    he.quasiMeasurePreserving.ae (vi_ae (μ := μ) c0 hc i), hfix, vi_ae (μ := μ) c0 hc i]
    with ω h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans (by rw [h₃, h₄]))

/-- Properness of the original colors gives exactly the unprojected zero
covariance at each fixed displacement. No projection identity is used here. -/
theorem inner_vi_T_eq_zero_of_ne {G : Type*} [AddGroup G] (A : Action G μ) (d : G)
    (hproper : ∀ᵐ ω ∂μ, c0 ω ≠ c0 (A.act d ω)) (i : Fin k) :
    inner ℝ (vi μ c0 hc i) (A.T d (vi μ c0 hc i)) = 0 := by
  rw [inner_eq_integral_mul]
  apply integral_eq_zero_of_ae
  filter_upwards [vi_ae (μ := μ) c0 hc i, A.T_ae d (vi μ c0 hc i),
    (A.mp d).quasiMeasurePreserving.ae (vi_ae (μ := μ) c0 hc i), hproper]
    with ω h₁ h₂ h₃ hne
  by_cases hi : c0 ω = i
  · have ht : c0 (A.act d ω) ≠ i := fun h => hne (hi.trans h.symm)
    simp [h₁, h₂, h₃, hi, ht]
  · simp [h₁, hi]

end Indicators

section Positivity

/-- The pointwise negative part has the exact (negative) pairing used to test
an orthogonal projection. -/
theorem inner_negPart (v : H μ) : inner ℝ v (Lp.negPart v) = -(‖Lp.negPart v‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_mul, inner_eq_integral_mul, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_negPart_eq_max v] with ω h
  rw [h]
  rcases le_total 0 (v ω) with hn | hn
  · simp [max_eq_right (neg_nonpos.mpr hn)]
  · simp [max_eq_left (neg_nonneg.mpr hn)]

theorem inner_nonneg_of_ae {u v : H μ} (hu : ∀ᵐ ω ∂μ, 0 ≤ u ω) (hv : ∀ᵐ ω ∂μ, 0 ≤ v ω) :
    0 ≤ inner ℝ u v := by
  rw [inner_eq_integral_mul]
  apply integral_nonneg_of_ae
  filter_upwards [hu, hv] with ω h₁ h₂ using mul_nonneg h₁ h₂

/-- Any real `L²` subspace stable under negative parts has positive orthogonal
projection (when the projection exists). -/
theorem starProjection_nonneg_of_negPart_mem (K : Submodule ℝ (H μ)) [K.HasOrthogonalProjection]
    (hneg : ∀ u ∈ K, Lp.negPart u ∈ K) {v : H μ} (hv : ∀ᵐ ω ∂μ, 0 ≤ v ω) :
    ∀ᵐ ω ∂μ, 0 ≤ K.starProjection v ω := by
  let p := K.starProjection v
  let w := Lp.negPart p
  have hwK : w ∈ K := hneg p (K.starProjection_apply_mem v)
  have hwpos : ∀ᵐ ω ∂μ, 0 ≤ w ω := by
    filter_upwards [Lp.coeFn_negPart_eq_max p] with ω h using h.symm ▸ le_max_right _ _
  have hpair : 0 ≤ inner ℝ p w := by
    change 0 ≤ inner ℝ (K.starProjection v) w
    rw [K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr hwK]
    exact inner_nonneg_of_ae hv hwpos
  have hsq : inner ℝ p w = -(‖w‖ ^ 2) := inner_negPart p
  have hw0 : w = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    le_antisymm (by linarith) (sq_nonneg ‖w‖)
  have hz : ∀ᵐ ω ∂μ, w ω = 0 := by rw [hw0]; exact Lp.coeFn_zero ℝ 2 μ
  filter_upwards [hz, Lp.coeFn_negPart_eq_max p] with ω h₀ hmax
  change w ω = max (-p ω) 0 at hmax
  exact neg_nonpos.mp <| (le_max_left _ _).trans (le_of_eq (hmax.symm.trans h₀))

/-- For nonnegative real `L²` weights, zero inner product forces a.e.
pointwise disjointness. Integrability is supplied by `L2.integrable_inner`. -/
theorem ae_disj_of_nonneg_inner_zero {u v : H μ} (hu : ∀ᵐ ω ∂μ, 0 ≤ u ω)
    (hv : ∀ᵐ ω ∂μ, 0 ≤ v ω) (h : inner ℝ u v = 0) :
    ∀ᵐ ω ∂μ, u ω = 0 ∨ v ω = 0 := by
  have hnn : 0 ≤ᵐ[μ] fun ω => u ω * v ω := by
    filter_upwards [hu, hv] with ω h₁ h₂ using mul_nonneg h₁ h₂
  have hint : Integrable (fun ω => u ω * v ω) μ := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) u v
  rw [inner_eq_integral_mul] at h
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h] with ω h₀ using mul_eq_zero.mp h₀

end Positivity

section Fields

variable {G : Type*} [NormedAddCommGroup G] (A : Action G μ)
    (K : Submodule ℝ (H μ))
    (hK : ∀ v : H μ, v ∈ K ↔ Continuous (fun x : G => A.T x v))

include hK in
/-- Negative parts are continuous vectors whenever the original vectors are. -/
theorem negPart_mem {v : H μ} (hv : v ∈ K) : Lp.negPart v ∈ K := by
  apply (hK _).mpr
  simp only [A.T_negPart]
  exact Lp.continuous_negPart.comp ((hK _).mp hv)

include hK in
theorem const_mem [IsFiniteMeasure μ] (c : ℝ) : Lp.const 2 μ c ∈ K := by
  apply (hK _).mpr
  simp_rw [A.T_const]
  exact continuous_const

variable [K.HasOrthogonalProjection]

include hK in
theorem starProjection_nonneg {v : H μ} (hv : ∀ᵐ ω ∂μ, 0 ≤ v ω) :
    ∀ᵐ ω ∂μ, 0 ≤ K.starProjection v ω :=
  starProjection_nonneg_of_negPart_mem K (fun _ => negPart_mem A K hK) hv

variable [IsFiniteMeasure μ]

include hK in
theorem starProjection_const (c : ℝ) : K.starProjection (Lp.const 2 μ c) = Lp.const 2 μ c :=
  K.starProjection_eq_self_iff.mpr (const_mem A K hK c)

variable {k : ℕ} (c0 : Ω → Fin k) (hc : Measurable c0)

/-- Translated, projected color indicator. Specialize `G` to `ℂ` for the plane. -/
def Φ (i : Fin k) (x : G) : H μ := A.T x (K.starProjection (vi μ c0 hc i))

include hK in
theorem continuous_Φ (i : Fin k) : Continuous (Φ A K c0 hc i) :=
  (hK _).mp (K.starProjection_apply_mem _)

include hK in
theorem Φ_nonneg (i : Fin k) (x : G) : ∀ᵐ ω ∂μ, 0 ≤ Φ A K c0 hc i x ω :=
  A.T_nonneg x (starProjection_nonneg A K hK (vi_nonneg c0 hc i))

include hK in
theorem sum_Φ (x : G) : (∑ i, Φ A K c0 hc i x) = Lp.const 2 μ (1 : ℝ) := by
  unfold Φ
  rw [← map_sum, ← map_sum, sum_vi, starProjection_const A K hK, A.T_const]

include hK in
theorem ae_sum_Φ (x : G) : ∀ᵐ ω ∂μ, (∑ i, Φ A K c0 hc i x ω) = 1 := by
  have hs := Lp.coeFn_fun_finsetSum Finset.univ (fun i => Φ A K c0 hc i x)
  rw [sum_Φ A K hK c0 hc x] at hs
  exact hs.symm.trans (Lp.coeFn_const 2 μ (1 : ℝ))

include hK in
/-- Orthogonality at the origin propagates to every translated pair. The
hypothesis is local to a single color and displacement. -/
theorem Φ_disj_of_inner_eq_zero (i : Fin k) (x d : G)
    (hd : inner ℝ (K.starProjection (vi μ c0 hc i)) (A.T d (K.starProjection (vi μ c0 hc i))) = 0) :
    ∀ᵐ ω ∂μ, Φ A K c0 hc i x ω = 0 ∨ Φ A K c0 hc i (x + d) ω = 0 := by
  apply ae_disj_of_nonneg_inner_zero (Φ_nonneg A K hK c0 hc i x) (Φ_nonneg A K hK c0 hc i (x + d))
  unfold Φ
  rw [A.T_add, (A.T x).inner_map_map, hd]

include hK in
/-- The continuity, positivity, partition-of-unity and unit-edge hypotheses for
sampling an a.e.-proper measurable coloring. A finite measure suffices here;
in particular this applies without further hypotheses to any probability law. -/
theorem fields_spec
    (hrad : ∀ (i : Fin k) (d : G), ‖d‖ = 1 →
      inner ℝ (K.starProjection (vi μ c0 hc i)) (A.T d (K.starProjection (vi μ c0 hc i))) = 0) :
    (∀ i, Continuous (Φ A K c0 hc i)) ∧
    (∀ i x, ∀ᵐ ω ∂μ, 0 ≤ Φ A K c0 hc i x ω) ∧
    (∀ x, ∀ᵐ ω ∂μ, (∑ i, Φ A K c0 hc i x ω) = 1) ∧
    (∀ i x d, ‖d‖ = 1 → ∀ᵐ ω ∂μ, Φ A K c0 hc i x ω = 0 ∨ Φ A K c0 hc i (x + d) ω = 0) :=
  ⟨continuous_Φ A K hK c0 hc, Φ_nonneg A K hK c0 hc, ae_sum_Φ A K hK c0 hc,
   fun i x d hd => Φ_disj_of_inner_eq_zero A K hK c0 hc i x d (hrad i d hd)⟩

end Fields

#print axioms koopman
#print axioms Action.T
#print axioms Action.T_zero
#print axioms Action.T_add
#print axioms Action.T_symm_apply
#print axioms Action.T_ae
#print axioms Action.T_negPart
#print axioms Action.koopman_T
#print axioms koopman_vi
#print axioms inner_vi_T_eq_zero_of_ne
#print axioms negPart_mem
#print axioms inner_negPart
#print axioms starProjection_nonneg
#print axioms starProjection_const
#print axioms ae_disj_of_nonneg_inner_zero
#print axioms fields_spec

end KoopmanPlane
