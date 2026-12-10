import FormalConjecturesUtil

/-!
# A spatial collinearity consequence of the unit sign-cube condition

The map `lift z = (z², ‖z‖⁴ - 2‖z‖²)` sends four complementary half-sums
of any four unit directions to one real line in complex-times-real space.
-/

open Complex ComplexConjugate

namespace Erdos104.LiftedQuartic

noncomputable def height (p : ℂ) : ℝ := (normSq p)^2 - 2 * normSq p

noncomputable def lift (p : ℂ) : ℂ × ℝ := (p^2, height p)

noncomputable def half (u v w t : ℂ) : ℂ := (-u+v+w+t)/2

private noncomputable def kappa (u v w t : ℂ) : ℂ :=
  -((u*v-w*t)*(u*w-v*t)*(u*t-v*w))/(4*(u*v*w*t)^2)

private lemma nonzero {u : ℂ} (h : u * conj u = 1) : u ≠ 0 := fun hu => by simp [hu] at h

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
private lemma identities (u v w t : ℂ)
    (hu : u*conj u = 1) (hv : v*conj v = 1)
    (hw : w*conj w = 1) (ht : t*conj t = 1) :
    (u*v*w*t) * conj ((half v u w t)^2-(half u v w t)^2) =
      -((half v u w t)^2-(half u v w t)^2) ∧
    ((height (half v u w t)-height (half u v w t) : ℝ) : ℂ) =
      kappa u v w t * ((half v u w t)^2-(half u v w t)^2) := by
  have hu' := nonzero hu
  have hv' := nonzero hv
  have hw' := nonzero hw
  have ht' := nonzero ht
  constructor
  · simp only [half, map_sub, map_add, map_pow, map_div₀, map_neg, map_ofNat,
      eq_inv_of_mul_eq_one_right hu, eq_inv_of_mul_eq_one_right hv,
      eq_inv_of_mul_eq_one_right hw, eq_inv_of_mul_eq_one_right ht]
    field_simp
    ring
  · dsimp only [height, kappa]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, ← Complex.mul_conj]
    simp only [half, map_add, map_div₀, map_neg,
      map_ofNat, eq_inv_of_mul_eq_one_right hu, eq_inv_of_mul_eq_one_right hv,
      eq_inv_of_mul_eq_one_right hw, eq_inv_of_mul_eq_one_right ht]
    field_simp
    ring

private lemma hhas {u : ℂ} (h : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num

private lemma affine_real {p q r θ κ : ℂ}
    (hθ : θ ≠ 0)
    (h1 : θ*conj (q^2-p^2) = -(q^2-p^2))
    (h2 : θ*conj (r^2-p^2) = -(r^2-p^2))
    (h3 : ((height q-height p : ℝ) : ℂ) = κ*(q^2-p^2))
    (h4 : ((height r-height p : ℝ) : ℂ) = κ*(r^2-p^2)) :
    Collinear ℝ ({lift p, lift q, lift r} : Set (ℂ × ℝ)) := by
  by_cases h : q^2-p^2=0
  · have hqp : lift q = lift p := by
      apply Prod.ext
      · exact sub_eq_zero.mp h
      · show height q = height p
        apply sub_eq_zero.mp
        exact_mod_cast (show ((height q-height p : ℝ) : ℂ) = 0 by rw [h3,h,mul_zero])
    rw [hqp]; simpa using (collinear_pair ℝ (lift p) (lift r))
  have hc : conj (q^2-p^2) ≠ 0 := (map_ne_zero _).2 h
  let k := (r^2-p^2)/(q^2-p^2)
  have hreal : conj k = k := by
    dsimp only [k]
    rw [map_div₀, div_eq_div_iff hc h]
    apply mul_left_cancel₀ hθ
    linear_combination (q^2-p^2)*h2 - (r^2-p^2)*h1
  have hk : (k.re : ℂ) = k := Complex.conj_eq_iff_re.mp hreal
  have hkr : (k.re : ℂ)*(q^2-p^2) = r^2-p^2 := by
    rw [hk]; exact div_mul_cancel₀ _ h
  have hkH : k.re * (height q-height p) = height r-height p := by
    apply Complex.ofReal_inj.mp
    push_cast
    push_cast at h3 h4
    rw [h3,h4]
    linear_combination κ*hkr
  refine (collinear_iff_of_mem (k := ℝ) (s := ({lift p,lift q,lift r} : Set (ℂ × ℝ)))
    (p₀ := lift p) (by simp)).mpr ⟨lift q-lift p, ?_⟩
  intro x hx
  rcases hx with rfl | rfl | hr
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · change x = lift r at hr
    subst x
    refine ⟨k.re, Prod.ext ?_ ?_⟩
    · change r^2 = k.re • (q^2-p^2) + p^2
      rw [Complex.real_smul]; linear_combination -hkr
    · change height r = k.re*(height q - height p)+height p
      linarith

/-- Any three of the four complementary half-sums of four unit complex
numbers lift to a collinear triple on the fixed quartic surface. -/
theorem lift_collinear (u v w t : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hw : ‖w‖=1) (ht : ‖t‖=1) :
    Collinear ℝ ({lift (half u v w t), lift (half v u w t), lift (half w v u t)} : Set (ℂ × ℝ)) := by
  rcases identities u v w t (hhas hu) (hhas hv) (hhas hw) (hhas ht) with ⟨h1,h3⟩
  rcases identities u w v t (hhas hu) (hhas hw) (hhas hv) (hhas ht) with ⟨h2,h4⟩
  have e : half u w v t = half u v w t := by dsimp [half]; ring
  have f : half w u v t = half w v u t := by dsimp [half]; ring
  have g : kappa u w v t = kappa u v w t := by dsimp [kappa]; ring
  rw [e,f,show u*w*v*t=u*v*w*t by ring] at h2
  rw [e,f,g] at h4
  have H := mul_ne_zero (mul_ne_zero (mul_ne_zero (nonzero (hhas hu)) (nonzero (hhas hv)))
    (nonzero (hhas hw))) (nonzero (hhas ht))
  exact affine_real H h1 h2 h3 h4

/-- The fourth norm identity forces a single straight line after the spatial
lift; in particular this applies to the independent sign-flip situation. -/
theorem collinear_of_branched {p q r c : ℂ}
    (hp : dist p c = 1) (hq : dist q c = 1) (hr : dist r c = 1)
    (hz : ‖p+q+r-c‖ = 1) :
    Collinear ℝ ({lift p,lift q,lift r} : Set (ℂ × ℝ)) := by
  have hc (a : ℂ) (ha : dist a c = 1) : ‖c-a‖ = 1 := by rwa [← Complex.dist_eq, dist_comm]
  convert lift_collinear (c-p) (c-q) (c-r) (p+q+r-c) (hc p hp) (hc q hq) (hc r hr) hz using 1
  congr 2 <;> dsimp [half] <;> congr 3 <;> ring

end Erdos104.LiftedQuartic
