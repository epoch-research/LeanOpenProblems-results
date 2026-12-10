import FormalConjecturesUtil

/-! # Normal form at a separable power series root

Given a formal branch over `K[[X]]` with nonzero partial derivative over the fraction field,
translate by a sufficiently long polynomial jet. The tail solves `B = b + X R(X,B)`.
-/

noncomputable section
open Polynomial
open scoped PowerSeries

namespace Erdos104.PlaceShift

variable {K : Type*} [Field K]

/-- Evaluate a polynomial in the second variable at a formal branch, keeping the first variable. -/
abbrev atBranch (P : K[X][X]) (f : K⟦X⟧) := P.eval₂ Polynomial.coeToPowerSeries.ringHom f

lemma lift_Xpow (p : K[X]) (n : ℕ) (h : (PowerSeries.X (R := K))^n ∣ p.toPowerSeries) :
    X^n ∣ p := by
  rw [X_pow_dvd_iff]
  exact fun i hi => by simpa using PowerSeries.X_pow_dvd_iff.mp h i hi

/-- Remainder after translating the second coordinate by `A` and subtracting its first jet. -/
lemma shifted_jet (P : K[X][X]) (A : K[X]) (k : ℕ) :
    ∃ E : K[X][X], ∀ B : K⟦X⟧,
      atBranch P (A.toPowerSeries + PowerSeries.X^k * B) = (P.eval A).toPowerSeries +
        (P.derivative.eval A).toPowerSeries * PowerSeries.X^k * B +
          atBranch E B * (PowerSeries.X^k * B)^2 := by
  let J := (taylor A) P
  use J.divX.divX.comp (C (X^k) * X)
  intro B
  let S := PowerSeries.X^k * B
  have h₁ := congrArg (fun p : K[X][X] => atBranch p S) (X_mul_divX_add J)
  have h₂ := congrArg (fun p : K[X][X] => atBranch p S) (X_mul_divX_add J.divX)
  have h₀ : atBranch J S = atBranch P (A.toPowerSeries+S) := by
    simp [J, taylor_apply, atBranch, eval₂_comp, add_comm]
  have hJ₀ : J.coeff 0 = P.eval A := taylor_coeff_zero ..
  have hJ₁ : J.divX.coeff 0 = P.derivative.eval A := by simp [J, coeff_divX, taylor_coeff_one]
  simp only [atBranch, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, hJ₀, hJ₁,
    coeToPowerSeries.ringHom_apply] at h₁ h₂
  change S * atBranch J.divX S + (P.eval A).toPowerSeries = atBranch J S at h₁
  change S * atBranch J.divX.divX S + (P.derivative.eval A).toPowerSeries = atBranch J.divX S at h₂
  rw [h₀, ← h₂] at h₁
  have hE : atBranch (J.divX.divX.comp (C ((X:K[X])^k) * X)) B =
      atBranch J.divX.divX S := by
    simp only [atBranch, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X,
      coeToPowerSeries.ringHom_apply, coe_pow, coe_X, S]
  rw [hE, mul_assoc ((P.derivative.eval A).toPowerSeries : K⟦X⟧)]
  change atBranch P (A.toPowerSeries + S) = (P.eval A).toPowerSeries + (P.derivative.eval A).toPowerSeries * S + atBranch J.divX.divX S * S^2
  rw [← h₁]; ring

/-- The leading coefficient of the branch derivative survives translation by a longer jet. -/
lemma shift_deriv (p : K[X][X]) (A : K[X]) (B y V : K⟦X⟧) (d : ℕ)
    (hy : y = PowerSeries.X^(d+1)*B + A.toPowerSeries) (hV : PowerSeries.constantCoeff V ≠ 0)
    (hder : atBranch p y = PowerSeries.X^d * V) :
    ∃ u : K[X], p.eval A = X^d * u ∧ u.coeff 0 ≠ 0 := by
  let f := @Polynomial.coeToPowerSeries.ringHom K _
  have h : y - A.toPowerSeries ∣ atBranch p y - (p.eval A).toPowerSeries := by
    have e := Polynomial.sub_dvd_eval_sub y (f A) (p.map f)
    rw [eval_map, eval_map, eval₂_at_apply f A] at e
    exact e
  obtain ⟨g,hg⟩ := h
  rw [hder, hy, add_sub_cancel_right] at hg
  have e : (p.eval A).toPowerSeries = PowerSeries.X^d * (V - PowerSeries.X*B*g) := by
    rw [pow_succ] at hg
    linear_combination -hg
  obtain ⟨u,hu⟩ := lift_Xpow _ d ⟨_,e⟩
  refine ⟨u,hu,?_⟩
  rw [hu] at e
  simp only [coe_mul, coe_pow, coe_X] at e
  have eu := mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) e
  simpa using hV ∘ (fun h => show PowerSeries.constantCoeff V = 0 by
    have z := congrArg PowerSeries.constantCoeff eu
    simpa [h] using z.symm)

/-- With `k = ord_X P_Y + 1`, the tail of the branch satisfies a
polynomial fixed point equation contractive in `X`. -/
theorem separable_shift (P : K[X][X]) (y : K⟦X⟧) (hroot : atBranch P y = 0)
    (hsep : atBranch P.derivative y ≠ 0) :
    ∃ (A : K[X]) (k : ℕ) (B : K⟦X⟧) (b : K) (R : K[X][X]),
      y = PowerSeries.X^k * B + A.toPowerSeries ∧ B = PowerSeries.C b + PowerSeries.X * atBranch R B := by
  let D := atBranch P.derivative y
  let d := D.order.toNat
  let k := d+1
  let A := y.trunc k
  let B := PowerSeries.mk (fun j => PowerSeries.coeff (j+k) y)
  have htr : y = PowerSeries.X^k * B + A.toPowerSeries := PowerSeries.eq_X_pow_mul_shift_add_trunc k y
  have hU : PowerSeries.constantCoeff D.divXPowOrder ≠ 0 :=
    fun e => hsep (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp e)
  obtain ⟨u,hu,huz⟩ := shift_deriv P.derivative A B y D.divXPowOrder d htr hU
    PowerSeries.X_pow_order_mul_divXPowOrder.symm
  obtain ⟨E,hE⟩ := shifted_jet P A k
  have e := hE B
  rw [add_comm (A.toPowerSeries : K⟦X⟧), ← htr, hroot, hu] at e
  simp only [coe_mul, coe_pow, coe_X] at e
  let x : K⟦X⟧ := PowerSeries.X
  have hdiv : (P.eval A).toPowerSeries = x^(d+k) * (-(u.toPowerSeries*B + x*atBranch E B*B^2)) := by
    dsimp [k, x] at e ⊢
    simp only [pow_add, pow_succ] at e ⊢
    linear_combination -e
  obtain ⟨v,hv⟩ := lift_Xpow _ _ ⟨_,hdiv⟩
  rw [hv] at hdiv
  simp only [coe_mul, coe_pow, coe_X] at hdiv
  have hv' := mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) hdiv
  let u₀ := u.coeff 0
  let v₀ := v.coeff 0
  let R : K[X][X] := -C (C u₀⁻¹) * (C v.divX + C u.divX * X + E * X^2)
  refine ⟨A,k,B,-(u₀⁻¹*v₀),R,htr,?_⟩
  have eu := congrArg ((↑) : K[X] → K⟦X⟧) (u.X_mul_divX_add)
  have ev := congrArg ((↑) : K[X] → K⟦X⟧) (v.X_mul_divX_add)
  simp only [coe_add, coe_mul, coe_X, coe_C] at eu ev
  rw [← eu, ← ev] at hv'
  have hne : (PowerSeries.C u₀ : K⟦X⟧) ≠ 0 := by simpa [u₀] using huz
  have hinv : (PowerSeries.C u₀⁻¹ * PowerSeries.C u₀ : K⟦X⟧) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ huz, map_one]
  change B = PowerSeries.C (-(u₀⁻¹*v₀)) + x * atBranch R B
  simp only [R, atBranch, eval₂_neg, eval₂_mul, eval₂_add, eval₂_C, eval₂_X, eval₂_pow,
    coeToPowerSeries.ringHom_apply, coe_C, map_neg, map_mul] at *
  change x * v.divX.toPowerSeries + PowerSeries.C v₀ =
    -((x * u.divX.toPowerSeries + PowerSeries.C u₀) * B + x * atBranch E B * B^2) at hv'
  change B = -(PowerSeries.C u₀⁻¹* PowerSeries.C v₀) + x *
    (-(PowerSeries.C u₀⁻¹) * (v.divX.toPowerSeries + u.divX.toPowerSeries * B + atBranch E B * B^2))
  linear_combination PowerSeries.C u₀⁻¹ * hv' - B * hinv

end Erdos104.PlaceShift
