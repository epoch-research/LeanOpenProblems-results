import Mathlib

/-! An indicial equation for deep tangencies of solutions of a first-order
implicit algebraic ordinary differential equation in a formal disc. -/

namespace Erdos104.Fuchs

open MvPolynomial

section Taylor
variable {R : Type*} [CommRing R]

noncomputable abbrev val₂ (P : MvPolynomial (Fin 2) R) (a b : R) : R := eval ![a,b] P

/-- Taylor to first order in a common scale, with an integral (not merely
fraction-field valued) quadratic remainder. -/
lemma jet_expansion (P : MvPolynomial (Fin 2) R) (a b u v T : R) :
    ∃ c, val₂ P (a+T*u) (b+T*v) = val₂ P a b + T*(val₂ (pderiv 0 P) a b*u +
      val₂ (pderiv 1 P) a b*v) + T^2*c := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp [val₂]⟩
  | add P Q iP iQ =>
    obtain ⟨c, hc⟩ := iP
    obtain ⟨d, hd⟩ := iQ
    refine ⟨c+d, ?_⟩
    simp only [val₂, map_add] at hc hd ⊢
    rw [hc,hd]
    ring
  | mul_X P i ih =>
    obtain ⟨c, hc⟩ := ih
    let j := val₂ (pderiv 0 P) a b*u + val₂ (pderiv 1 P) a b*v
    have hi : i=0 ∨ i=1 := by fin_cases i <;> decide
    rcases hi with rfl|rfl
    · refine ⟨c*(a+T*u)+j*u, ?_⟩
      simp only [val₂] at hc
      simp [val₂,pderiv_X,hc,j]
      ring
    · refine ⟨c*(b+T*v)+j*v, ?_⟩
      simp only [val₂] at hc
      simp [val₂,pderiv_X,hc,j]
      ring
end Taylor

section Disc
open PowerSeries
variable {F : Type*} [Field F]
local notation "U" => PowerSeries F
local notation "π" => (PowerSeries.X : U)
local notation "D" => PowerSeries.derivative F

/-- If `p(t,y,y')` has several integral solutions near `y`, the possible
orders `k+1` of their differences from `y` all satisfy the same indicial
equation once `k` exceeds the order of the separant `p_{y'}`. -/
theorem indicial (p : MvPolynomial (Fin 2) U) (y b u : U) (s k : ℕ) (hsk : s<k)
    (hu : constantCoeff u ≠ 0) (h₀ : val₂ p y (D y) = 0)
    (h₁ : val₂ p (y+π^(k+1)*u) (D (y+π^(k+1)*u)) = 0)
    (hsep : val₂ (pderiv 1 p) y (D y) = π^s * b) :
    coeff s (π * val₂ (pderiv 0 p) y (D y)) + (k+1 : F)*constantCoeff b = 0 := by
  let a := val₂ (pderiv 0 p) y (D y)
  let v := (k+1 : U)*u+π*(D u)
  have hd : D (y+π^(k+1)*u) = D y + π^k*v := by
    have hπ : D (π^(k+1)) = (k+1 : U)*π^k := by
      rw [derivative_pow, derivative_X, mul_one, Nat.add_sub_cancel]
      simp
    rw [map_add, Derivation.leibniz, hπ, pow_succ]
    simp only [smul_eq_mul, v]
    ring
  rw [hd, pow_succ, mul_assoc] at h₁
  obtain ⟨c,hc⟩ := jet_expansion p y (D y) (π*u) v (π^k)
  rw [h₁, h₀, hsep, zero_add] at hc
  change (0:U) = π^k*(a*(π*u)+(π^s*b)*v)+(π^k)^2*c at hc
  have lineq : (π*a+(k+1 : U)*(π^s*b))*u = -(π^k*c+π^(s+1)*(b*(D u))) := by
    have hcancel : π^k * ((π*a+(k+1 : U)*(π^s*b))*u + (π^k*c+π^(s+1)*(b*(D u)))) = 0 := by
      dsimp only [v] at hc ⊢
      rw [hc, pow_succ π s]
      ring
    have hz := (mul_eq_zero.mp hcancel).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
    exact eq_neg_of_add_eq_zero_left hz
  have hdiv : π^(s+1) ∣ π*a+(k+1 : U)*(π^s*b) := by
    rw [← (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu)).dvd_mul_right, lineq]
    apply dvd_neg.mpr
    exact dvd_add ((pow_dvd_pow π hsk).mul_right c) (dvd_mul_right _ _)
  have hcoef := (X_pow_dvd_iff.mp hdiv) s (by omega)
  rw [map_add] at hcoef
  have ht : (k+1 : U)*(π^s*b) = π^s*((k+1 : F) • b) := by
    simp [Algebra.smul_def, mul_left_comm]
  rw [ht, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    Algebra.smul_def] at hcoef
  simpa [a] using hcoef

/-- In residue characteristic zero the deep-order menu has at most one
integer. Does not bound that integer or its ramification multiplicity. -/
theorem unique_deep_order [CharZero F] (p : MvPolynomial (Fin 2) U) (y b u₁ u₂ : U)
    (s k l : ℕ) (hsk : s<k) (hsl : s<l) (hb : constantCoeff b ≠ 0)
    (hu₁ : constantCoeff u₁ ≠ 0) (hu₂ : constantCoeff u₂ ≠ 0) (h₀ : val₂ p y (D y) = 0)
    (h₁ : val₂ p (y+π^(k+1)*u₁) (D (y+π^(k+1)*u₁)) = 0)
    (h₂ : val₂ p (y+π^(l+1)*u₂) (D (y+π^(l+1)*u₂)) = 0)
    (hsep : val₂ (pderiv 1 p) y (D y) = π^s * b) : k=l := by
  have h := indicial p y b u₁ s k hsk hu₁ h₀ h₁ hsep
  have h' := indicial p y b u₂ s l hsl hu₂ h₀ h₂ hsep
  have hk : (k+1 : F)*constantCoeff b = (l+1 : F)*constantCoeff b := add_left_cancel (h.trans h'.symm)
  exact Nat.cast_injective (add_right_cancel (mul_right_cancel₀ hb hk) : (k:F)=(l:F))

/-- Restriction on contact with an ordinary solution branch: two separate
solutions may cross but cannot have the same first derivative at a point
where the equation solves implicitly for that derivative. -/
theorem no_deep_unit [CharZero F] (p : MvPolynomial (Fin 2) U) (y : U)
    (h₀ : val₂ p y (D y) = 0) (hb : constantCoeff (val₂ (pderiv 1 p) y (D y)) ≠ 0)
    {k : ℕ} (hk : 0 < k) {u : U} (hu : constantCoeff u ≠ 0)
    (h₁ : val₂ p (y+π^(k+1)*u) (D (y+π^(k+1)*u)) = 0) : False := by
  have hh := indicial p y (val₂ (pderiv 1 p) y (D y)) u 0 k hk hu h₀ h₁ (by simp)
  simp only [coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X, zero_mul, zero_add] at hh
  exact (mul_ne_zero (Nat.cast_add_one_ne_zero k) hb) hh

/-- At one fixed disc, all contacts with a fixed nonsingular solution have
a finite uniform bound, even if the separant vanishes to positive order. -/
theorem contact_cap [CharZero F] (p : MvPolynomial (Fin 2) U) (y : U)
    (h₀ : val₂ p y (D y) = 0) (hb : val₂ (pderiv 1 p) y (D y) ≠ 0) :
    ∃ M : ℕ, ∀ {k : ℕ} {u : U}, constantCoeff u ≠ 0 →
      val₂ p (y+π^(k+1)*u) (D (y+π^(k+1)*u)) = 0 → k ≤ M := by
  classical
  let c := val₂ (pderiv 1 p) y (D y)
  let s := c.order.toNat
  let b := divXPowOrder c
  have hsep : c = π^s*b := X_pow_order_mul_divXPowOrder.symm
  have hunit : constantCoeff b ≠ 0 := constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hb
  by_cases H : ∃ k : ℕ, ∃ u : U, s < k ∧ constantCoeff u ≠ 0 ∧
    val₂ p (y+π^(k+1)*u) (D (y+π^(k+1)*u)) = 0
  · obtain ⟨K,u₀,hK,hu₀,hs₀⟩ := H
    refine ⟨K, fun {k} {u} hu hs => ?_⟩
    by_cases hsk : s < k
    · exact le_of_eq (unique_deep_order p y b u u₀ s k K hsk hK hunit hu hu₀ h₀ hs hs₀ hsep)
    · omega
  · refine ⟨s, fun {k} {u} hu hs => ?_⟩
    exact le_of_not_gt fun h => H ⟨k,u,h,hu,hs⟩

/-- Pay `k` digits to the value of an interpolating equation when its
arguments agree with a root to `k+1` digits in the position. -/
theorem jet_payment (p : MvPolynomial (Fin 2) U) (y : U) (k : ℕ) (u : U)
    (h₀ : val₂ p y (D y) = 0) :
    π^k ∣ val₂ p (y+π^(k+1)*u) (D (y+π^(k+1)*u)) := by
  let v := (k+1 : U)*u+π*(D u)
  have hd : D (y+π^(k+1)*u) = D y + π^k*v := by
    have hπ : D (π^(k+1)) = (k+1 : U)*π^k := by
      rw [derivative_pow, derivative_X, mul_one, Nat.add_sub_cancel]
      simp
    rw [map_add, Derivation.leibniz, hπ, pow_succ]
    simp only [smul_eq_mul,v]
    ring
  rw [hd,pow_succ, mul_assoc]
  obtain ⟨c,hc⟩ := jet_expansion p y (D y) (π*u) v (π^k)
  rw [hc,h₀,zero_add]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_pow_self _ two_ne_zero) _)
end Disc
end Erdos104.Fuchs
