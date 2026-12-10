import Submission.EulerConstants

/-! # A polynomial identity on five unary records of a labelled high chord

Only logarithmic derivatives of the site gauges occur; the constant residual gain is
allowed to vary freely on every edge. -/

namespace Erdos104.GainDerivative

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Finite samples, from a field of arbitrarily large transcendence degree, can be
processed without choosing a derivation on the large field. -/
theorem on_finite [CharZero k] [IsAlgClosed k] (s : Finset K) :
    ∃ F : IntermediateField k K, (s : Set K) ⊆ F ∧
      ∃ D : Derivation k F F, EulerConstants.HasConstants D := by
  let F := IntermediateField.adjoin k (s : Set K)
  have : Algebra.EssFiniteType k F :=
    IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_finset s)
  refine ⟨F, IntermediateField.subset_adjoin k _, EulerConstants.exists_deriv⟩

/-- Three labelled field coordinates of a site: split coordinates `(z,w)` and its unary gauge. -/
structure Site (K : Type*) where
  z : K
  w : K
  g : K

/-- The five coordinates are split positions, their two derivatives, and the logarithmic
singular-gauge derivative. -/
def record (D : Derivation k K K) (p : Site K) : Fin 5 → K :=
  ![p.z, p.w, D p.z, D p.w, D p.g / p.g]

section Polynomial
variable {R : Type*} [CommRing R] (a b : Fin 5 → R)

def chord : R := (a 0 - b 0)*(a 1-b 1)

def velocity : R := (a 2-b 2)*(a 1-b 1) + (a 0-b 0)*(a 3-b 3)

def logGap : R := a 4-b 4

/-- A universal polynomial residual: independent of the motion field, the samples and their
number of field generators. -/
def residual : R := velocity a b ^ 2 - chord a b * (chord a b - 4) * logGap a b ^ 2

end Polynomial

variable (D : Derivation k K K)

lemma gain_log {g j u : K} {t : k} (hg : g ≠ 0) (hj : j ≠ 0)
    (hu : u = g/j * algebraMap k K t) : D u = (D g/g - D j/j)*u := by
  rw [hu, D.leibniz, D.map_algebraMap, D.leibniz_div]
  simp only [smul_eq_mul, mul_zero, zero_add]
  field_simp

lemma chord_speed {H u s : K} (hu : u ≠ 0) (he : H = 2-u-u⁻¹)
    (hs : D u = s*u) : D H = (u⁻¹ - u)*s := by
  rw [he, map_sub, map_sub, D.leibniz_inv, hs]
  have h2 : D (2:K) = 0 := by simpa only [← map_ofNat (algebraMap k K) 2] using D.map_algebraMap (2:k)
  rw [h2,smul_eq_mul]
  field_simp
  ring

private lemma chord_identity {H u : K} (hu : u ≠ 0) (he : H = 2-u-u⁻¹) :
    (u⁻¹-u)^2 = H*(H-4) := by
  rw [he]
  field_simp
  ring

/-- A true high chord whose gain differs from the unary-gauge ratio by a scalar has a
five-record polynomial certificate. At every such pair the eventual square denominator is nonzero. -/
theorem true_certificate (hD : EulerConstants.HasConstants D)
    (p q : Site K) {u : K} {t : k} (hp : p.g ≠ 0) (hq : q.g ≠ 0) (hu : u ≠ 0)
    (hr : u = p.g/q.g * algebraMap k K t)
    (he : (p.z-q.z)*(p.w-q.w) = 2-u-u⁻¹)
    (high : ∀ c : k, algebraMap k K c ≠ (p.z-q.z)*(p.w-q.w)) :
    residual (record D p) (record D q) = 0 ∧ logGap (record D p) (record D q) ≠ 0 := by
  let H := (p.z-q.z)*(p.w-q.w)
  let s := D p.g/p.g-D q.g/q.g
  have hs : D u=s*u := gain_log D hp hq hr
  have hh : D H = (u⁻¹-u)*s := chord_speed D hu he hs
  have hv : velocity (record D p) (record D q) = D H := by
    change (D p.z-D q.z)*(p.w-q.w)+(p.z-q.z)*(D p.w-D q.w) = D ((p.z-q.z)*(p.w-q.w))
    rw [D.leibniz,map_sub,map_sub,smul_eq_mul,smul_eq_mul]
    ring
  have hc : chord (record D p) (record D q) = H := rfl
  have hg : logGap (record D p) (record D q) = s := rfl
  constructor
  · rw [residual,hv,hc,hg,hh,mul_pow,chord_identity hu he,sub_self]
  · rw [hg]
    intro h
    obtain ⟨c,hc'⟩ := hD H (by rw [hh,h,mul_zero])
    exact high c hc'

/-- Conversion to the sign convention `H(4-H)` on extending to a field in which `-1`
is a square. -/
theorem square_of_residual {F : Type*} [Field F] (a b : Fin 5 → F)
    (hr : residual a b = 0) (hg : logGap a b ≠ 0) {i : F} (hi : i^2 = -1) :
    IsSquare (chord a b * (4-chord a b)) := by
  obtain hr := sub_eq_zero.mp hr
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨i * (velocity a b / logGap a b), ?_⟩
  rw [mul_pow, hi, div_pow, hr]
  field_simp
  ring

end Erdos104.GainDerivative
