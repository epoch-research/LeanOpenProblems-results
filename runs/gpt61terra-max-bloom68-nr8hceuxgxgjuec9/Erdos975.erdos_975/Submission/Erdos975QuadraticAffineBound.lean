import Submission.Erdos975SourceAudit

/-!
# Root counts after an arbitrary affine substitution

A root of `f(aX+b)` maps to a root of `f`; each fiber has at most `a`
elements, since the additive group of `ZMod q` is cyclic.  The resulting
bound is valid at every positive modulus, even when `a` is not invertible.
When `a` is invertible, the root sets are explicitly equivalent.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975QuadraticAffineBound

open Erdos975SourceAudit

/-- An affine change of variable with natural slope. -/
noncomputable def affinePrecomp (f : ℤ[X]) (a : ℕ) (b : ℤ) : ℤ[X] :=
  f.comp (C (a : ℤ) * X + C b)

lemma affinePrecomp_eval (f : ℤ[X]) (a : ℕ) (b : ℤ) (q : ℕ) (x : ZMod q) :
    ((affinePrecomp f a b).map (Int.castRingHom (ZMod q))).eval x =
      (f.map (Int.castRingHom (ZMod q))).eval ((a : ZMod q) * x + (b : ZMod q)) := by
  simp [affinePrecomp, Polynomial.map_comp, Polynomial.eval_comp]

/-- The ordinary coprime case gives equality, at composite moduli as well. -/
noncomputable def affineRootsEquiv (f : ℤ[X]) (a : ℕ) (b : ℤ) (q : ℕ)
    (hcop : a.Coprime q) :
    {x : ZMod q // ((affinePrecomp f a b).map (Int.castRingHom (ZMod q))).IsRoot x} ≃
    {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).IsRoot x} := by
  let hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  let E : ZMod q ≃ ZMod q := (MulAction.toPerm hu.unit).trans (Equiv.addRight (b : ZMod q))
  apply E.subtypeEquiv
  intro x
  have hE : E x = ((a : ZMod q) * x + (b : ZMod q)) := by
    simp [E, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul, IsUnit.unit_spec]
  change ((affinePrecomp f a b).map (Int.castRingHom (ZMod q))).eval x = 0 ↔
    (f.map (Int.castRingHom (ZMod q))).eval (E x) = 0
  rw [affinePrecomp_eval, hE]

lemma affine_rootCoeff_eq_of_coprime (f : ℤ[X]) (a : ℕ) (b : ℤ) (q : ℕ)
    (hcop : a.Coprime q) :
    polynomialRootCoeff (affinePrecomp f a b) q = polynomialRootCoeff f q := by
  by_cases hq : q = 0
  · simp [hq]
  · have hc := Nat.card_congr (affineRootsEquiv f a b q hcop)
    simpa [polynomialRootCoeff, hq] using congrArg (fun n : ℕ ↦ (n : ℝ)) hc

/-- For positive slope, the root count after substitution is bounded by the
original root count times the slope, with no coprimality requirement. -/
theorem affine_root_card_le (f : ℤ[X]) (a : ℕ) (ha : 0 < a) (b : ℤ) (q : ℕ) (hq : 0 < q) :
    Nat.card {x : ZMod q // ((affinePrecomp f a b).map
      (Int.castRingHom (ZMod q))).IsRoot x} ≤
      a * Nat.card {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).IsRoot x} := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  let R := {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).IsRoot x}
  let T := {x : ZMod q // ((affinePrecomp f a b).map
    (Int.castRingHom (ZMod q))).IsRoot x}
  let K := {x : ZMod q // a • x = 0}
  let repr : ZMod q → ZMod q := fun y ↦
    if h : ∃ x : ZMod q, (a : ZMod q) * x + (b : ZMod q) = y then Classical.choose h else 0
  have hrepr (x : ZMod q) :
      (a : ZMod q) * repr ((a : ZMod q) * x + (b : ZMod q)) + (b : ZMod q) =
        (a : ZMod q) * x + (b : ZMod q) := by
    have hx : ∃ z : ZMod q, (a : ZMod q) * z + (b : ZMod q) =
        (a : ZMod q) * x + (b : ZMod q) := ⟨x, rfl⟩
    dsimp [repr]
    rw [dif_pos hx]
    exact Classical.choose_spec hx
  have hker (x : ZMod q) :
      a • (x - repr ((a : ZMod q) * x + (b : ZMod q))) = 0 := by
    rw [nsmul_eq_mul, mul_sub, sub_eq_zero]
    exact (add_right_cancel (hrepr x)).symm
  have htarget (x : T) :
      (f.map (Int.castRingHom (ZMod q))).IsRoot ((a : ZMod q) * x.1 + (b : ZMod q)) := by
    change (f.map (Int.castRingHom (ZMod q))).eval _ = 0
    rw [← affinePrecomp_eval]
    exact x.2
  let F : T → R × K := fun x ↦
    (⟨(a : ZMod q) * x.1 + (b : ZMod q), htarget x⟩,
      ⟨x.1 - repr ((a : ZMod q) * x.1 + (b : ZMod q)), hker x.1⟩)
  have hF : Function.Injective F := by
    intro x y h
    have hfirst : (a : ZMod q) * x.1 + (b : ZMod q) =
        (a : ZMod q) * y.1 + (b : ZMod q) :=
      congrArg (fun z : R × K ↦ z.1.1) h
    have hsecond : x.1 - repr ((a : ZMod q) * x.1 + (b : ZMod q)) =
        y.1 - repr ((a : ZMod q) * y.1 + (b : ZMod q)) :=
      congrArg (fun z : R × K ↦ z.2.1) h
    rw [hfirst] at hsecond
    apply Subtype.ext
    exact sub_left_injective hsecond
  have hc := Nat.card_le_card_of_injective F hF
  rw [Nat.card_prod] at hc
  have hk : Nat.card K ≤ a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsAddCyclic.card_nsmul_eq_zero_le ha
  change Nat.card T ≤ a * Nat.card R
  exact hc.trans (by nlinarith [Nat.mul_le_mul_left (Nat.card R) hk])

/-- Real-valued coefficient version of the affine root bound. -/
theorem affine_rootCoeff_le (f : ℤ[X]) (a : ℕ) (ha : 0 < a) (b : ℤ) (q : ℕ) :
    polynomialRootCoeff (affinePrecomp f a b) q ≤ (a : ℝ) * polynomialRootCoeff f q := by
  by_cases hq : q = 0
  · simp [hq]
  · have hc := affine_root_card_le f a ha b q (Nat.pos_of_ne_zero hq)
    have hc' : (Nat.card {x : ZMod q // ((affinePrecomp f a b).map
          (Int.castRingHom (ZMod q))).IsRoot x} : ℝ) ≤
        (a : ℝ) * (Nat.card {x : ZMod q // (f.map
          (Int.castRingHom (ZMod q))).IsRoot x} : ℝ) := by exact_mod_cast hc
    simpa only [polynomialRootCoeff, ArithmeticFunction.coe_mk, if_neg hq] using hc'

#print axioms affine_root_card_le
#print axioms affine_rootCoeff_le
#print axioms affine_rootCoeff_eq_of_coprime
end Erdos975QuadraticAffineBound
