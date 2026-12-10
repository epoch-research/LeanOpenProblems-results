import FormalConjecturesUtil

/-!
# Valuative normal form at a regular jet

At an integral zero-jet `(x,y)`, with integral polynomial `P`, a perturbation
whose `Y` coordinate is strictly larger than its `X` coordinate is measured
exactly by the change in `Y` whenever the `Y` derivative of `P` is a unit.
We also record the parity test for a simple intersection with a vertical
coordinate of a unit-circle lens.
-/

open Polynomial
open scoped Polynomial.Bivariate WithZero

namespace Erdos104.JetVal

private theorem polynomial_lift {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {p : S[X]} (hc : ∀ i, ∃ r : R, φ r = p.coeff i) :
    ∃ q : R[X], q.map φ = p := by
  classical
  choose c h using hc
  refine ⟨∑ i ∈ p.support, monomial i (c i), ?_⟩
  simp [Polynomial.map_sum, map_monomial, h, ← Polynomial.sum_def, Polynomial.sum_monomial_eq]

/-- Taylor expansion with a first-order `X` error and a second-order `Y` error,
whose coefficients are in exactly the original coefficient ring. -/
theorem exists_jet_expansion {R : Type*} [CommRing R] (p : R[X][Y]) (x y x' y' : R) :
    ∃ u w : R, p.evalEval x' y' - p.evalEval x y =
      (u * (x'-x) + w * (y'-y)^2) + p.derivative.evalEval x y * (y'-y) := by
  obtain ⟨u,hu⟩ := (p.eval (C y')).evalSubFactor x' x
  obtain ⟨w,hw⟩ := (p.map (evalRingHom x)).binomExpansion y (y'-y)
  rw [add_sub_cancel, map_evalRingHom_eval, map_evalRingHom_eval, derivative_map,
    map_evalRingHom_eval] at hw
  change p.evalEval x' y' - p.evalEval x y' = u * _ at hu
  exact ⟨u,w,by linear_combination hu + hw⟩

variable {K G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]

private theorem exists_integral_polynomial (v : Valuation K G) {p : K[X][Y]}
    (hp : ∀ i j, v ((p.coeff i).coeff j) ≤ 1) :
    ∃ t : v.integer[X][Y], t.map (mapRingHom v.integer.subtype) = p := by
  refine polynomial_lift _ (fun i => ?_)
  apply polynomial_lift _
  exact fun j => ⟨⟨_, hp i j⟩, rfl⟩

/-- Evaluation of the vertical derivative is integral on the valuation ring. -/
theorem derivative_integral (v : Valuation K G) {p : K[X][Y]}
    (hp : ∀ i j, v ((p.coeff i).coeff j) ≤ 1) {x y : K}
    (hx : v x ≤ 1) (hy : v y ≤ 1) : v (p.derivative.evalEval x y) ≤ 1 := by
  obtain ⟨t, rfl⟩ := exists_integral_polynomial v hp
  have he := map_mapRingHom_evalEval (v.integer.subtype) t.derivative
    (⟨x,hx⟩ : v.integer) (⟨y,hy⟩ : v.integer)
  rw [derivative_map]
  have h := (v.mem_integer_iff _).mp ((t.derivative.evalEval
    (⟨x,hx⟩ : v.integer) (⟨y,hy⟩ : v.integer)).property)
  exact he.symm ▸ h

/-- Lifting from the valuation ring keeps both error coefficients integral. -/
theorem exists_integral_jet_expansion (v : Valuation K G) {p : K[X][Y]}
    (hp : ∀ i j, v ((p.coeff i).coeff j) ≤ 1) {x y x' y' : K}
    (hx : v x ≤ 1) (hy : v y ≤ 1) (hx' : v x' ≤ 1) (hy' : v y' ≤ 1) :
    ∃ u w : K, v u ≤ 1 ∧ v w ≤ 1 ∧ p.evalEval x' y' - p.evalEval x y =
      (u * (x'-x) + w * (y'-y)^2) + p.derivative.evalEval x y * (y'-y) := by
  classical
  let R := v.integer
  let φ := R.subtype
  obtain ⟨t,ht⟩ := exists_integral_polynomial v hp
  change t.map (mapRingHom φ) = p at ht
  let a : R := ⟨x,hx⟩
  let b : R := ⟨y,hy⟩
  let c : R := ⟨x',hx'⟩
  let d : R := ⟨y',hy'⟩
  obtain ⟨u,w,hw⟩ := exists_jet_expansion t a b c d
  have h := congrArg φ hw
  simp only [map_sub, map_add, map_mul, map_pow, ← map_mapRingHom_evalEval,
    ← derivative_map, ht] at h
  exact ⟨u.1,w.1,u.2,w.2,h⟩

/-- A regular vertical derivative gives an exact valuation on jet differences. -/
theorem regular_jet (v : Valuation K G) {p : K[X][Y]}
    (hp : ∀ i j, v ((p.coeff i).coeff j) ≤ 1) {x y x' y' : K}
    (hx : v x ≤ 1) (hy : v y ≤ 1) (hx' : v x' ≤ 1) (hy' : v y' ≤ 1)
    (hu : v (p.derivative.evalEval x y) = 1)
    (hd : v (x'-x) < v (y'-y)) (hs : v (y'-y) < 1) :
    v (p.evalEval x' y' - p.evalEval x y) = v (y'-y) := by
  obtain ⟨u,w,hu',hw,hr⟩ := exists_integral_jet_expansion v hp hx hy hx' hy'
  rw [hr, v.map_add_eq_of_lt_right, map_mul, hu, one_mul]
  rw [map_mul, hu, one_mul]
  apply v.map_add_lt
  · rw [map_mul]
    exact ((mul_le_mul_of_nonneg_right hu' zero_le).trans_eq (one_mul _)).trans_lt hd
  · rw [map_mul, map_pow]
    refine ((mul_le_mul_of_nonneg_right hw zero_le).trans_eq (one_mul _)).trans_lt ?_
    simpa only [sq, mul_one] using
      (mul_lt_mul_of_pos_left hs (lt_of_le_of_lt zero_le hd))

/-- For an integral coefficient polynomial, any integral jet perturbation changes
its value by at most the larger coordinate change. -/
theorem jet_nonexpansive (v : Valuation K G) {p : K[X][Y]}
    (hp : ∀ i j, v ((p.coeff i).coeff j) ≤ 1) {x y x' y' : K}
    (hx : v x ≤ 1) (hy : v y ≤ 1) (hx' : v x' ≤ 1) (hy' : v y' ≤ 1) :
    v (p.evalEval x' y' - p.evalEval x y) ≤ max (v (x'-x)) (v (y'-y)) := by
  obtain ⟨u,w,hu,hw,hr⟩ := exists_integral_jet_expansion v hp hx hy hx' hy'
  rw [hr]
  apply v.map_add_le
  · apply v.map_add_le
    · rw [map_mul]
      exact ((mul_le_mul_of_nonneg_right hu zero_le).trans_eq (one_mul _)).trans (le_max_left ..)
    · rw [map_mul, map_pow, sq]
      refine ((mul_le_mul_of_nonneg_right hw zero_le).trans_eq (one_mul _)).trans ?_
      exact ((mul_le_mul_of_nonneg_right (v.map_sub_le hy' hy) zero_le).trans_eq (one_mul _)).trans
        (le_max_right ..)
  · rw [map_mul]
    exact ((mul_le_mul_of_nonneg_right (derivative_integral v hp hx hy) zero_le).trans_eq (one_mul _)).trans (le_max_right ..)

private theorem univar_bound (v : Valuation K G) {p : K[X]} {A : G} {a : ℕ} (x : K)
    (hp : ∀ i, v (p.coeff i) ≤ A) (hd : p.natDegree ≤ a) :
    v (p.eval x) ≤ A * (max 1 (v x))^a := by
  rw [eval_eq_sum, sum_def]
  apply v.map_sum_le
  intro i hi
  rw [map_mul, map_pow]
  refine mul_le_mul' (hp i) ?_
  calc (v x)^i ≤ (max 1 (v x))^i := pow_le_pow_left' (le_max_right ..) _
       _ ≤ (max 1 (v x))^a := by
         apply pow_le_pow_right' (le_max_left ..)
         exact (le_natDegree_of_mem_supp _ hi).trans hd

/-- Bidegree pole bound in multiplicative conventions. -/
theorem eval_valuation_le (v : Valuation K G) {p : K[X][Y]} {A : G} {a b : ℕ} (x y : K)
    (hp : ∀ i j, v ((p.coeff i).coeff j) ≤ A)
    (hdx : ∀ i, (p.coeff i).natDegree ≤ a) (hdy : p.natDegree ≤ b) :
    v (p.evalEval x y) ≤ A * (max 1 (v x))^a * (max 1 (v y))^b := by
  rw [← map_evalRingHom_eval]
  apply univar_bound
  · intro i
    rw [coeff_map]
    exact univar_bound v x (hp i) (hdx i)
  · exact natDegree_map_le.trans hdy

/-- On a nonvertical lens where a `z` coordinate has contact order one,
the `w` coordinate cannot have contact order zero: this would make the
chord discriminant have odd valuation. -/
theorem simple_lens (v : Valuation K ℤᵐ⁰) {z w a b k : K}
    (hz : v (z-a) = WithZero.exp (-1)) (h4 : v (4 : K) = 1)
    (hdisc : ∃ t : K, t^2 = k * (k-4)) (hk : k = (z-a)*(w-b)) :
    v (w-b) ≠ 1 := by
  intro hw
  have hD : v k = WithZero.exp (-1) := by rw [hk, map_mul, hz, hw, mul_one]
  have hD4 : v (k-4) = 1 := by
    rw [v.map_sub_eq_of_lt_right, h4]
    rw [hD, h4, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by decide)
  obtain ⟨t,ht⟩ := hdisc
  have he := congrArg (fun u => (v u).log) ht
  rw [map_pow, WithZero.log_pow, map_mul, hD, hD4, mul_one, WithZero.log_exp] at he
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at he
  omega

end Erdos104.JetVal
