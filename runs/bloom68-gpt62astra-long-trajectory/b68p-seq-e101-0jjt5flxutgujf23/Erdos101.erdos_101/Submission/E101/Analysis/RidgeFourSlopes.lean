import Submission.E101.Analysis.RidgeSymbol

/-!
# Four-slope analytic rigidity

`ae_eq_projective_of_four_slopes` is the plane-a.e. form of the analytic lemma
in `notes/model-audit-pair.md`. The slopes need only be distinct. The profile
functions need only be Lebesgue-a.e. measurable with finite real values; no
local integrability of the field or its coefficients is assumed.
-/

namespace E101.Ridge
open MeasureTheory Measure Filter Polynomial
noncomputable section

/-- Expansion on the lab time and height axes, for either components or covectors. -/
theorem linear_coordinates {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Plane →ₗ[ℝ] E) (q : Plane) : A q = q.1 • A (1,0) + q.2 • A (0,1) := by
  have h : q = q.1 • ((1,0) : Plane) + q.2 • ((0,1) : Plane) := by ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]

/-- Two transverse normals as a linear chart, for positions and vectors alike. -/
def normalChart (v w : ℝ) (h : w ≠ v) : Plane ≃ₗ[ℝ] Plane where
  toFun q := (normal v q, normal w q)
  invFun p := ((p.1-p.2)/(w-v), p.1 + v*((p.1-p.2)/(w-v)))
  left_inv q := by apply Prod.ext <;> dsimp [normal] <;> field_simp [sub_ne_zero.mpr h] <;> ring
  right_inv p := by apply Prod.ext <;> dsimp [normal] <;> field_simp [sub_ne_zero.mpr h] <;> ring
  map_add' p q := by apply Prod.ext <;> simp [normal] <;> ring
  map_smul' a q := by apply Prod.ext <;> simp [normal] <;> ring

private theorem normalChart_shift (v w : ℝ) (h : w ≠ v) (q : Plane) (k s : ℝ) :
    normalChart v w h (q+(s,s*k)) = normalChart v w h q + (s*(k-v),s*(k-w)) := by
  apply Prod.ext <;> simp [normalChart, normal] <;> ring

private def reading (v : ℝ) (a b : ℝ[X]) (q : Plane) := a.eval (normal v q) + q.1*b.eval (normal v q)

private theorem continuous_reading (v : ℝ) (a b : ℝ[X]) : Continuous (reading v a b) := by
  unfold reading normal
  fun_prop

private theorem polynomial_readings {v : Fin 4 → ℝ} (hv : Function.Injective v)
    {Z : Plane → Plane} {P : Fin 4 → Profile} (h : ∀ i, ∀ᵐ q, normal (v i) (Z q) = (P i).value (v i) q) :
    ∃ a b : Fin 4 → ℝ[X], ∀ i, ∀ᵐ q, normal (v i) (Z q) = reading (v i) (a i) (b i) q := by
  have step (i j k : Fin 4) (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) :=
    Profile.regular_of_three (hv.ne hji) (hv.ne hki) (hv.ne hkj) (h i) (h j) (h k)
  have H (i : Fin 4) : (P i).Regular := by
    fin_cases i
    · exact step 0 1 2 (by decide) (by decide) (by decide)
    · exact step 1 0 2 (by decide) (by decide) (by decide)
    · exact step 2 0 1 (by decide) (by decide) (by decide)
    · exact step 3 0 1 (by decide) (by decide) (by decide)
  choose a b hab using fun i ↦ (H i).polynomial_value (v i)
  refine ⟨a,b,fun i ↦ ?_⟩
  filter_upwards [h i,hab i] with q hq hq' using hq.trans hq'

/-- Bundled-profile interface. Projective coefficients are returned in the
original lab chart, not in coordinates depending on the velocities. -/
theorem projective_of_profiles {v : Fin 4 → ℝ} (hv : Function.Injective v)
    {Z : Plane → Plane} {P : Fin 4 → Profile}
    (h : ∀ i, ∀ᵐ q, normal (v i) (Z q) = (P i).value (v i) q) :
    ∃ J : ProjectiveField, Z =ᵐ[volume] J.eval := by
  obtain ⟨a,b,H⟩ := polynomial_readings hv h
  let r (i : Fin 4) := reading (v i) (a i) (b i)
  have hr (i : Fin 4) : Continuous (r i) := continuous_reading ..
  have compat (i : Fin 4) (q : Plane) :
      (v i-v 0)*r 1 q - (v i-v 1)*r 0 q = (v 1-v 0)*r i q := by
    apply congrFun (Measure.eq_of_ae_eq (μ := volume) (f := fun q ↦ (v i-v 0)*r 1 q - (v i-v 1)*r 0 q)
      (g := fun q ↦ (v 1-v 0)*r i q) ?_ (by fun_prop) (by fun_prop)) q
    filter_upwards [H 0,H 1,H i] with p h0 h1 hi
    dsimp only [r]
    rw [← h0, ← h1, ← hi]
    unfold normal; ring
  have h10 : v 1 ≠ v 0 := hv.ne (by decide)
  let T := normalChart (v 0) (v 1) h10
  let m := (v 1-v 0)⁻¹
  let A := a 0 + X * C m * b 0
  let B := -(C m * b 0)
  let K := a 1 - X * C m * b 1
  let D := C m * b 1
  let F := separated A B K D
  have ht (q : Plane) : (normal (v 0) q - normal (v 1) q)*m = q.1 := by
    dsimp [normal,m]; field_simp [sub_ne_zero.mpr h10]; ring
  have hF (q : Plane) : F (T q) = (r 0 q,r 1 q) := by
    apply Prod.ext
    · change A.eval (normal (v 0) q) + normal (v 1) q*B.eval (normal (v 0) q) = r 0 q
      simp only [A,B,r,reading,eval_add,eval_neg,eval_mul,eval_X,eval_C]
      linear_combination (b 0).eval (normal (v 0) q) * ht q
    · change K.eval (normal (v 1) q) + normal (v 0) q*D.eval (normal (v 1) q) = r 1 q
      simp only [K,D,r,reading,eval_sub,eval_mul,eval_X,eval_C]
      linear_combination (b 1).eval (normal (v 1) q) * ht q
  have test (i : Fin 4) : ObliqueTest F (v i-v 0) (v i-v 1) := by
    intro z
    let q := T.symm z
    refine ⟨(v 1-v 0)*r i q,(v 1-v 0)*(b i).eval (normal (v i) q),fun s ↦ ?_⟩
    have hz : T q = z := T.apply_symm_apply _
    have e : T (q+(s,s*v i)) = z+(s*(v i-v 0),s*(v i-v 1)) := (normalChart_shift _ _ h10 q (v i) s).trans (by rw [← hz])
    rw [← e,hF,compat]
    have off : normal (v i) (q+(s,s*v i)) = normal (v i) q := by simp [normal]; ring
    simp only [r,reading,off,Prod.fst_add]; ring
  have det : (v 2-v 0)*(v 3-v 1) - (v 3-v 0)*(v 2-v 1) ≠ 0 := by
    convert! mul_ne_zero (sub_ne_zero.mpr h10) (sub_ne_zero.mpr (hv.ne (by decide : (3:Fin 4) ≠ 2))) using 1; ring
  obtain ⟨J,hJ⟩ := separated_projective A B K D (sub_ne_zero.mpr (hv.ne (by decide)))
    (sub_ne_zero.mpr (hv.ne (by decide))) (sub_ne_zero.mpr (hv.ne (by decide)))
    (sub_ne_zero.mpr (hv.ne (by decide))) det (test 2) (test 3)
  change F = J.eval at hJ
  refine ⟨J.pullback T, ?_⟩
  filter_upwards [H 0,H 1] with q h0 h1
  rw [J.eval_pullback]
  apply T.injective
  rw [T.apply_symm_apply, ← hJ, hF]
  exact Prod.ext h0 h1

/-- **Four-slope rigidity.** Finite a.e.-measurable ridge data give one global
infinitesimal projective field, up to plane Lebesgue-null sets. Measurability
of `Z` need not be supplied: two of its normal readings already determine it a.e. -/
theorem ae_eq_projective_of_four_slopes {v : Fin 4 → ℝ} (hv : Function.Injective v)
    {Z : Plane → Plane} {f g : Fin 4 → ℝ → ℝ}
    (hf : ∀ i, AEMeasurable (f i) volume) (hg : ∀ i, AEMeasurable (g i) volume)
    (h : ∀ i, ∀ᵐ q : Plane, normal (v i) (Z q) = f i (normal (v i) q) + q.1*g i (normal (v i) q)) :
    ∃ (e : Plane) (M : Plane →ₗ[ℝ] Plane) (L : Plane →ₗ[ℝ] ℝ),
      Z =ᵐ[volume] fun q ↦ e + M q + L q • q := by
  let P (i : Fin 4) : Profile := ⟨(hf i).mk _,(hg i).mk _,(hf i).measurable_mk,(hg i).measurable_mk⟩
  have H (i : Fin 4) : ∀ᵐ q, normal (v i) (Z q) = (P i).value (v i) q := by
    filter_upwards [h i, (quasiMeasurePreserving_normal (v i)).ae (hf i).ae_eq_mk,
      (quasiMeasurePreserving_normal (v i)).ae (hg i).ae_eq_mk] with q hq h1 h2
    simpa only [P,Profile.value,← h1,← h2] using hq
  obtain ⟨J,hJ⟩ := projective_of_profiles hv H
  exact ⟨J.e,J.M,J.L,hJ⟩

/-- Fubini in physical line coordinates `(offset,time)` for a measurable plane test. -/
theorem ae_iff_ae_lines (v : ℝ) {p : Plane → Prop} (hm : MeasurableSet {q | p q}) :
    (∀ᵐ q, p q) ↔ ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, p (t,x+v*t) := by
  have hs : MeasurableSet {q : Plane | p (q.1, q.2+v*q.1)} := hm.preimage (by fun_prop)
  rw [← ae_ae_comm (p := fun t x : ℝ ↦ p (t,x+v*t)) hs]
  constructor
  · intro h
    filter_upwards [ae_ae_of_ae_prod h] with t ht using aeShift ht (v*t)
  · intro h
    apply (ae_prod_iff_ae_ae hm).mpr
    filter_upwards [h] with t ht
    simpa using aeShift ht (-(v*t))

/-- Completed-measure variant, obtained by measurable inner and outer
representatives. No evaluation on a prescribed exceptional line. -/
theorem ae_iff_ae_lines₀ (v : ℝ) {p : Plane → Prop} (hm : NullMeasurableSet {q | p q} volume) :
    (∀ᵐ q, p q) ↔ ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, p (t,x+v*t) := by
  constructor
  · intro H
    obtain ⟨s,sub,ms,he⟩ := hm.exists_measurable_subset_ae_eq
    have hs : ∀ᵐ q, q ∈ s := by filter_upwards [H,he.mem_iff] with q h e using e.mpr h
    exact ((ae_iff_ae_lines (p := fun q ↦ q ∈ s) v ms).mp hs).mono fun _ hx ↦ hx.mono fun _ ht ↦ sub ht
  · intro H
    obtain ⟨s,sub,ms,he⟩ := hm.exists_measurable_superset_ae_eq
    have hs := (ae_iff_ae_lines (p := fun q ↦ q ∈ s) v ms).mpr
      (H.mono fun _ hx ↦ hx.mono fun _ ht ↦ sub ht)
    filter_upwards [hs,he.mem_iff] with q h e using e.mp h

/-- Uncurried input is not necessary: a.e. time on a.e. offset suffices. -/
theorem ae_eq_projective_of_linewise {v : Fin 4 → ℝ} (hv : Function.Injective v)
    {Z : Plane → Plane} (hZ : AEMeasurable Z volume) {f g : Fin 4 → ℝ → ℝ}
    (hf : ∀ i, AEMeasurable (f i) volume) (hg : ∀ i, AEMeasurable (g i) volume)
    (h : ∀ i, ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, normal (v i) (Z (t,x+v i*t)) = f i x+t*g i x) :
    ∃ (e : Plane) (M : Plane →ₗ[ℝ] Plane) (L : Plane →ₗ[ℝ] ℝ),
      Z =ᵐ[volume] fun q ↦ e + M q + L q • q := by
  apply ae_eq_projective_of_four_slopes hv hf hg
  intro i
  apply (ae_iff_ae_lines₀ (v i) ?_).mpr
  · simpa [normal] using h i
  · have hm := quasiMeasurePreserving_normal (v i)
    exact nullMeasurableSet_eq_fun (hZ.snd.sub (hZ.fst.const_mul _))
      (((hf i).comp_quasiMeasurePreserving hm).add
        (measurable_fst.aemeasurable.mul ((hg i).comp_quasiMeasurePreserving hm)))

/-- Verification in the reverse direction, also for vertical lines: for a
projective field the normal to *any* direction annihilates the quadratic
coefficient of the restriction to a line in that direction. -/
theorem ProjectiveField.normal_on_line (J : ProjectiveField) (N : Plane →ₗ[ℝ] ℝ)
    (q d : Plane) (hd : N d = 0) (s : ℝ) :
    N (J.eval (q+s • d)) = N (J.eval q) + s*(N (J.M d) + J.L d * N q) := by
  simp [eval,hd]; ring

end
end E101.Ridge
