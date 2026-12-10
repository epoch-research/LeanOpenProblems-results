import FormalConjecturesUtil

/-!
# Continuous vectors for translations of the discrete plane
Given a real Hilbert-space action of discrete planar translations extending across rotations,
a rotation-fixed vector's component perpendicular to the usual continuous vectors is perpendicular
to the continuous subspace for the horizontal translation subgroup as well.
-/

open Filter Topology
open scoped RealInnerProductSpace
namespace PlaneTranslations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- No continuity is assumed in the translation parameter. -/
structure Rep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  U : ℂ → H ≃ₗᵢ[ℝ] H
  add_apply : ∀ z w x, U (z+w) x = U z (U w x)

variable (T : Rep H)

lemma Rep.comm (z w : ℂ) (x : H) : T.U z (T.U w x) = T.U w (T.U z x) := by
  rw [← T.add_apply, ← T.add_apply, add_comm]

/-- Subspace of vectors with continuous orbit along a given parameterization. -/
def Rep.contSub {A : Type*} [TopologicalSpace A] (q : A → ℂ) : ClosedSubmodule ℝ H where
  carrier := {x | Continuous fun t => T.U (q t) x}
  zero_mem' := by simpa using (continuous_const : Continuous fun _ : A => (0 : H))
  add_mem' := by
    intro x y hx hy
    simpa only [Set.mem_ofPred_eq, map_add, Pi.add_def] using! Continuous.add hx hy
  smul_mem' := by
    intro r x hx
    simpa only [Set.mem_ofPred_eq, map_smul, Pi.smul_def] using! Continuous.const_smul hx r
  isClosed' := by
    apply closure_subset_iff_isClosed.mp
    intro x hx
    apply continuous_of_uniform_approx_of_continuous
    intro u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact ⟨_, hy, fun t => hεu (by simpa using hxy : dist (T.U (q t) x) (T.U (q t) y) < ε)⟩

lemma Rep.contSub_mem {A : Type*} [TopologicalSpace A] {q : A → ℂ} {x : H} :
    x ∈ T.contSub q ↔ Continuous (fun t => T.U (q t) x) := Iff.rfl

lemma Rep.U_mem_contSub_iff {A : Type*} [TopologicalSpace A] {q : A → ℂ} (z : ℂ) (x : H) :
    T.U z x ∈ T.contSub q ↔ x ∈ T.contSub q := by
  simp only [T.contSub_mem]
  simp_rw [T.comm _ z]
  constructor
  · intro h
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      (T.U z).symm.continuous.comp h
  · intro h
    exact (T.U z).continuous.comp h

variable [CompleteSpace H]

lemma projection_intertwine (L K : ClosedSubmodule ℝ H) (R : H ≃ₗᵢ[ℝ] H)
    (hRK : ∀ x, R x ∈ L ↔ x ∈ K) (x : H) :
    L.toSubmodule.starProjection (R x) = R (K.toSubmodule.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (hRK _).mpr (K.toSubmodule.starProjection_apply_mem x)
  · intro w hw
    rw [← R.map_sub, R.inner_map_eq_flip]
    apply Submodule.starProjection_inner_eq_zero
    exact (hRK _).mp (by simpa using hw)

lemma Rep.proj_translate {A : Type*} [TopologicalSpace A] (q : A → ℂ) (z : ℂ) (x : H) :
    (T.contSub q).toSubmodule.starProjection (T.U z x) =
      T.U z ((T.contSub q).toSubmodule.starProjection x) :=
  projection_intertwine _ _ _ (T.U_mem_contSub_iff z) x

lemma Rep.proj_mem_contSub {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (p : A → ℂ) (q : B → ℂ) {x : H} (hx : x ∈ T.contSub q) :
    (T.contSub p).toSubmodule.starProjection x ∈ T.contSub q := by
  rw [T.contSub_mem] at hx ⊢
  simpa only [Function.comp_def, T.proj_translate] using
    (T.contSub p).toSubmodule.starProjection.continuous.comp hx

lemma Rep.zero_apply (x : H) : T.U 0 x = x := by
  apply (T.U 0).injective
  simpa only [← T.add_apply, zero_add]

/-- The sum of two parameterizations with continuous orbit still has continuous orbit. -/
lemma Rep.sum_cont {A : Type*} [TopologicalSpace A] {p q : A → ℂ} {x : H}
    (hp : x ∈ T.contSub p) (hq : x ∈ T.contSub q) :
    x ∈ T.contSub (fun t => p t + q t) := by
  rw [T.contSub_mem] at hp hq ⊢
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ := tendsto_iff_dist_tendsto_zero.mp (hp.continuousAt (x := t))
  have h₂ := tendsto_iff_dist_tendsto_zero.mp (hq.continuousAt (x := t))
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g := fun u => dist (T.U (p u) x) (T.U (p t) x) + dist (T.U (q u) x) (T.U (q t) x))
  · apply Eventually.of_forall
    intro u
    calc
      _ ≤ dist (T.U (p u + q u) x) (T.U (p t + q u) x) +
            dist (T.U (p t + q u) x) (T.U (p t + q t) x) := dist_triangle _ _ _
      _ = _ := by
        rw [T.add_apply, T.add_apply, T.add_apply, T.comm (p u) (q u), T.comm (p t) (q u)]
        rw [(T.U (q u)).dist_map, T.comm (q u) (p t), (T.U (p t)).dist_map]
  · simpa only [zero_add] using h₁.add h₂

/-- Parameterization of the line with nonnegative integral slope. -/
def slope (n : ℕ) (r : ℝ) : ℂ := ⟨r, n * r⟩

lemma Rep.plane_of_two_slopes {m n : ℕ} (hmn : m ≠ n) {x : H}
    (hm : x ∈ T.contSub (slope m)) (hn : x ∈ T.contSub (slope n)) :
    x ∈ T.contSub id := by
  let f (z : ℂ) : ℝ := (z.im - n * z.re) / ((m:ℝ) - n)
  let g (z : ℂ) : ℝ := z.re - f z
  have hden : (m:ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := Complex.continuous_re.sub hf
  have he : (fun z : ℂ => slope m (f z) + slope n (g z)) = id := by
    funext z
    apply Complex.ext
    · simp [slope, g]
    · change m * f z + n * g z = z.im
      dsimp [f, g]
      field_simp
      ring
  rw [← he]
  apply T.sum_cont
  · exact (T.contSub_mem.mp hm).comp hf
  · exact (T.contSub_mem.mp hn).comp hg

lemma Rep.slopeProj_ortho {v : H} (hv : v ∈ (T.contSub id).toSubmoduleᗮ)
    {m n : ℕ} (hmn : m ≠ n) :
    inner ℝ ((T.contSub (slope m)).toSubmodule.starProjection v)
      ((T.contSub (slope n)).toSubmodule.starProjection v) = 0 := by
  rw [Submodule.inner_starProjection_left_eq_right]
  apply (Submodule.mem_orthogonal' _ _).1 hv
  apply T.plane_of_two_slopes hmn
  · exact (T.contSub (slope m)).toSubmodule.starProjection_apply_mem _
  · apply T.proj_mem_contSub
    exact (T.contSub (slope n)).toSubmodule.starProjection_apply_mem _

/-- Plane rotation covariance into an isometric representation intertwiner. -/
def Rep.Intertwines (a : ℂ) (R : H ≃ₗᵢ[ℝ] H) : Prop :=
  ∀ z x, R (T.U z x) = T.U (a*z) (R x)

lemma Rep.rot_mem {A : Type*} [TopologicalSpace A] {q : A → ℂ} {a : ℂ}
    {R : H ≃ₗᵢ[ℝ] H} (hR : T.Intertwines a R) (x : H) :
    R x ∈ T.contSub (fun t => a*q t) ↔ x ∈ T.contSub q := by
  simp only [T.contSub_mem]; simp_rw [← hR _ _]
  refine ⟨fun h => ?_, fun h => R.continuous.comp h⟩
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using R.symm.continuous.comp h

lemma Rep.rot_mem_plane {a : ℂ} (ha : a ≠ 0) {R : H ≃ₗᵢ[ℝ] H}
    (hR : T.Intertwines a R) (x : H) : R x ∈ T.contSub id ↔ x ∈ T.contSub id := by
  apply Iff.trans (b := R x ∈ T.contSub (fun t : ℂ => a * id t)) _ (T.rot_mem hR x)
  simp only [T.contSub_mem, id_eq]
  constructor
  · intro h; exact h.comp (continuous_const.mul continuous_id)
  · intro h; simpa only [Function.comp_def, Pi.mul_apply, id_eq, mul_inv_cancel_left₀ ha] using
      h.comp (continuous_const (y := a⁻¹) |>.mul continuous_id)

lemma Rep.rot_proj_plane {a : ℂ} (ha : a ≠ 0) {R : H ≃ₗᵢ[ℝ] H}
    (hR : T.Intertwines a R) (x : H) :
    (T.contSub id).toSubmodule.starProjection (R x) = R ((T.contSub id).toSubmodule.starProjection x) :=
  projection_intertwine _ _ _ (T.rot_mem_plane ha hR) x

/-- The vector is surrounded by a family of isometric rotation intertwiners. -/
def Rep.RotFixed (v : H) : Prop := ∀ a : ℂ, ‖a‖ = 1 →
  ∃ R : H ≃ₗᵢ[ℝ] H, R v = v ∧ T.Intertwines a R

lemma Rep.rotFixed_singular {v : H} (hv : T.RotFixed v) :
    T.RotFixed (v - (T.contSub id).toSubmodule.starProjection v) := by
  intro a ha
  obtain ⟨R, hRv, hRa⟩ := hv a ha
  have ha' : a ≠ 0 := fun e => by simp [e] at ha
  exact ⟨R, by rw [map_sub, ← T.rot_proj_plane ha' hRa, hRv], hRa⟩

lemma Rep.norm_slopeProj_eq (n : ℕ) {v : H} (hv : T.RotFixed v) :
    ‖(T.contSub (slope n)).toSubmodule.starProjection v‖ =
    ‖(T.contSub Complex.ofReal).toSubmodule.starProjection v‖ := by
  let d : ℂ := ⟨1, n⟩
  let c : ℝ := ‖d‖
  have hd : d ≠ 0 := by intro e; have := congrArg Complex.re e; norm_num [d] at this
  have hc : 0 < c := norm_pos_iff.mpr hd
  let a : ℂ := d / (c:ℂ)
  have ha : ‖a‖ = 1 := by simp [a, Complex.norm_real, c, hd]
  obtain ⟨R, hR, hRa⟩ := hv a ha
  let q (t : ℝ) : ℂ := (c*t:ℝ)
  have he : (fun t => a*q t) = slope n := by
    funext t
    have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    change d / (c:ℂ) * ((c*t:ℝ):ℂ) = _
    rw [Complex.ofReal_mul, ← mul_assoc, div_mul_cancel₀ _ hc']
    apply Complex.ext <;> simp [d, slope, Complex.mul_re, Complex.mul_im]
  have hf (y : H) : R y ∈ T.contSub (slope n) ↔ y ∈ T.contSub Complex.ofReal := by
    rw [← he, T.rot_mem hRa]
    simp only [T.contSub_mem]
    constructor
    · intro h
      simpa only [Function.comp_def, q, Pi.div_apply, id_eq, div_eq_inv_mul,
        mul_inv_cancel_left₀ hc.ne'] using h.comp (continuous_id.div_const c)
    · intro h; exact h.comp (continuous_const.mul continuous_id)
  have hrot := projection_intertwine _ _ R hf v
  rw [hR] at hrot
  rw [hrot, R.norm_map]

private lemma hilbert_many_orthogonal {w : ℕ → H} {v : H} {b : ℝ}
    (horth : ∀ m n, m ≠ n → inner ℝ (w m) (w n) = 0)
    (hvb : ∀ n, inner ℝ v (w n) = b^2) (hwb : ∀ n, ‖w n‖ = b) : b = 0 := by
  by_contra hb
  have hb' : 0 < b^2 := sq_pos_of_ne_zero hb
  obtain ⟨N,hN⟩ := exists_nat_gt (‖v‖^2/b^2)
  have hl := (div_lt_iff₀ hb').mp hN
  let s := Finset.range N
  have hsum : inner ℝ v (∑ i ∈ s, w i) = (N:ℝ)*b^2 := by
    simp [inner_sum, hvb, s]
  have hsum' : inner ℝ (∑ i ∈ s, w i) (∑ i ∈ s, w i) = (N:ℝ)*b^2 := by
    rw [sum_inner]
    calc
      _ = ∑ _i ∈ s, b^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [inner_sum, Finset.sum_eq_single_of_mem i hi (fun j _ hj => horth i j hj.symm),
          real_inner_self_eq_norm_sq, hwb]
      _ = _ := by simp [s]
  rw [real_inner_self_eq_norm_sq] at hsum'
  have h := sq_nonneg ‖v-∑i ∈ s, w i‖
  rw [norm_sub_sq_real, hsum, hsum'] at h
  linarith

lemma Rep.horizontal_ortho {v : H} (hv : T.RotFixed v)
    (hvs : v ∈ (T.contSub id).toSubmoduleᗮ) : v ∈ (T.contSub Complex.ofReal).toSubmoduleᗮ := by
  let b : ℝ := ‖(T.contSub Complex.ofReal).toSubmodule.starProjection v‖
  let w (n : ℕ) := (T.contSub (slope n)).toSubmodule.starProjection v
  have hwb (n : ℕ) : ‖w n‖ = b := T.norm_slopeProj_eq n hv
  have hb := hilbert_many_orthogonal (w := w) (v := v) (b := b)
    (fun _ _ h => T.slopeProj_ortho hvs h) (fun n => ?_) hwb
  · exact ((T.contSub Complex.ofReal).toSubmodule.starProjection_apply_eq_zero_iff).mp (norm_eq_zero.mp hb)
  · have h := Submodule.starProjection_inner_eq_zero v (w n)
      ((T.contSub (slope n)).toSubmodule.starProjection_apply_mem v)
    change inner ℝ (v-w n) (w n) = 0 at h
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hwb, sub_eq_zero] at h
    exact h

/-- The singular component for a rotation-fixed vector in the plane is singular along the real axis.
No continuity of the original action in the translation or rotation parameters is used. -/
theorem Rep.horizontal_singular {v : H} (hv : T.RotFixed v) (w : H)
    (hw : Continuous (fun t : ℝ => T.U (t:ℂ) w)) :
    inner ℝ (v - (T.contSub id).toSubmodule.starProjection v) w = 0 :=
  (Submodule.mem_orthogonal' _ _).1
    (T.horizontal_ortho (T.rotFixed_singular hv) (Submodule.sub_starProjection_mem_orthogonal _))
    w hw

/-- Radial matrix coefficient (on the nonnegative real axis in applications). -/
def Rep.coeff (v : H) (r : ℝ) := inner ℝ (T.U (r:ℂ) v) v

lemma Rep.radial {v : H} (hv : T.RotFixed v) (z : ℂ) :
    inner ℝ (T.U z v) v = T.coeff v ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Rep.coeff]
  let a := z / (‖z‖:ℂ)
  have hn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  obtain ⟨R, hRv, hRa⟩ := hv a (by simp [a, hz])
  have he : a * (‖z‖:ℂ) = z := div_mul_cancel₀ _ hn
  rw [Rep.coeff]
  symm
  rw [← R.inner_map_map (T.U (‖z‖:ℂ) v) v, hRa, hRv, he]

lemma Rep.inner_translate (v w : H) (a b : ℂ) :
    inner ℝ (T.U a v) (T.U b w) = inner ℝ (T.U (a-b) v) w := by
  rw [← (T.U b).inner_map_map (T.U (a-b) v) w, ← T.add_apply]; abel_nf

lemma Rep.gram_radial {v : H} (hv : T.RotFixed v) (a b : ℂ) :
    inner ℝ (T.U a v) (T.U b v) = T.coeff v ‖a-b‖ :=
  (T.inner_translate ..).trans (T.radial hv _)

lemma Rep.coeff_split (v : H) (z : ℂ) :
    let P := (T.contSub id).toSubmodule.starProjection
    inner ℝ (T.U z v) v = inner ℝ (T.U z (v-P v)) (v-P v) + inner ℝ (T.U z (P v)) (P v) := by
  let K := (T.contSub id).toSubmodule
  let c := K.starProjection v
  let s := v - c
  change inner ℝ (T.U z v) v = inner ℝ (T.U z s) s + inner ℝ (T.U z c) c
  have hs : s ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hc : c ∈ K := K.starProjection_apply_mem _
  have hcs : inner ℝ (T.U z c) s = 0 := hs _ ((T.U_mem_contSub_iff z c).mpr hc)
  have hs' : T.U z s ∈ Kᗮ := by
    apply K.starProjection_apply_eq_zero_iff.mp
    rw [show K.starProjection (T.U z s) = T.U z (K.starProjection s) from T.proj_translate ..,
      K.starProjection_apply_eq_zero_iff.mpr hs, map_zero]
  have hsc : inner ℝ (T.U z s) c = 0 := (Submodule.mem_orthogonal' K _).mp hs' _ hc
  have hv : v = s+c := (sub_add_cancel ..).symm
  conv_lhs => rw [hv, map_add, inner_add_left, inner_add_right, inner_add_right, hcs, hsc,
    zero_add, add_zero]

#print axioms Rep.horizontal_singular
#print axioms Rep.gram_radial
#print axioms Rep.coeff_split
end PlaneTranslations
