import FormalConjecturesUtil

/-! # An ordinary tangent with two further simple intersections

For a one-parameter pencil of polynomials over `K⟦X⟧`, a transverse first
coefficient at a multiple special-fiber root forbids ANY formal-series lift.
If all other special-fiber roots are simple, their lifts (when they exist)
are unique. This gives a root count also over the full Laurent series field.
-/

namespace Erdos104.QuarticTangent
open Polynomial PowerSeries

variable {K : Type*} [Field K]

/-- The first-order evaluation formula comparing two paths with the same specialization. -/
lemma coeff_one_eval_sub (p : Polynomial K⟦X⟧) (u v : K⟦X⟧)
    (h : constantCoeff u = constantCoeff v) :
    coeff 1 (p.eval u) - coeff 1 (p.eval v) =
    (coeff 1 u - coeff 1 v) * (p.map PowerSeries.constantCoeff).derivative.eval (constantCoeff v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, Polynomial.map_add, map_add] at *
    linear_combination hp + hq
  | monomial n c =>
    simp only [eval_monomial, map_monomial, derivative_monomial, coeff_one_mul,
      coeff_one_pow, map_pow, h]
    ring

/-- A root with zero vertical derivative and nonzero parameter derivative cannot lift. -/
theorem no_tangent_lift {p : Polynomial K⟦X⟧} {x : K}
    (hx : (p.map PowerSeries.constantCoeff).derivative.eval x = 0)
    (ht : coeff 1 (p.eval (PowerSeries.C x)) ≠ 0)
    (u : K⟦X⟧) (hu : constantCoeff u = x) : p.eval u ≠ 0 := by
  intro hr
  have e := coeff_one_eval_sub p u (PowerSeries.C x) (by simpa using hu)
  rw [PowerSeries.constantCoeff_C, hx, hr, map_zero, mul_zero, zero_sub, neg_eq_zero] at e
  exact ht e

/-- At a simple point, one cannot have two different lift roots in the same disk. -/
theorem simple_lift_unique {p : Polynomial K⟦X⟧} {u v : K⟦X⟧}
    (hu : p.eval u = 0) (hv : p.eval v = 0) (hs : constantCoeff u = constantCoeff v)
    (hd : (p.map PowerSeries.constantCoeff).derivative.eval (constantCoeff v) ≠ 0) : u = v := by
  by_contra h
  obtain ⟨q, hq⟩ := (Polynomial.dvd_iff_isRoot.mpr hu)
  have hh : q.eval v = 0 := by
    simpa [hq, sub_ne_zero.mpr (Ne.symm h)] using hv
  obtain ⟨r, hr⟩ := (Polynomial.dvd_iff_isRoot.mpr hh)
  apply hd
  rw [hq, hr]
  simp [hs, Polynomial.derivative_mul]

/-- Intersect a plane equation `p(Z,W)` with `W=mZ+b+X`, a parallel-line pencil
whose displacement `X` is formal. The outer polynomial variable of `p` is `W`. -/
noncomputable def pencil (p : K[X][X]) (m b : K) : Polynomial K⟦X⟧ :=
  p.eval₂ (Polynomial.mapRingHom PowerSeries.C)
    (Polynomial.C (PowerSeries.C m) * Polynomial.X +
     Polynomial.C (PowerSeries.C b + PowerSeries.X))

noncomputable def lineSection (p : K[X][X]) (m b : K) : K[X] :=
  p.eval (Polynomial.C m * Polynomial.X + Polynomial.C b)

lemma pencil_reduce (p : K[X][X]) (m b : K) :
    (pencil p m b).map PowerSeries.constantCoeff = lineSection p m b := by
  change (Polynomial.mapRingHom PowerSeries.constantCoeff) (p.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  have hc : (Polynomial.mapRingHom (PowerSeries.constantCoeff (R := K))).comp
      (Polynomial.mapRingHom PowerSeries.C) = RingHom.id _ := by
    ext x
    · simp
    · simp
  rw [hc]
  simp [lineSection]

lemma pencil_eval (p : K[X][X]) (m b x : K) :
    (pencil p m b).eval (PowerSeries.C x) =
    ((p.map (evalRingHom x)).map PowerSeries.C).eval
      (PowerSeries.C (m*x+b) + PowerSeries.X) := by
  change (evalRingHom (PowerSeries.C x)) (p.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂, Polynomial.eval_map, eval₂_map]
  have hc : (evalRingHom (PowerSeries.C x)).comp (Polynomial.mapRingHom PowerSeries.C) =
      PowerSeries.C.comp (evalRingHom x) := by
    ext <;> simp
  rw [hc]
  congr 1
  simp [add_assoc]

lemma pencil_transverse (p : K[X][X]) (m b x : K) :
    coeff 1 ((pencil p m b).eval (PowerSeries.C x)) =
      (p.map (evalRingHom x)).derivative.eval (m*x+b) := by
  let y := m*x+b
  let f := p.map (evalRingHom x)
  have hc : PowerSeries.constantCoeff.comp (PowerSeries.C (R := K)) = RingHom.id _ := by
    ext; simp
  have h := coeff_one_eval_sub (f.map PowerSeries.C)
    (PowerSeries.C y + PowerSeries.X) (PowerSeries.C y) (by simp)
  rw [Polynomial.eval_map_apply, Polynomial.map_map _ PowerSeries.constantCoeff f, hc, Polynomial.map_id] at h
  simp only [PowerSeries.coeff_C, one_ne_zero, if_false, sub_zero, map_add,
    PowerSeries.coeff_one_X, zero_add, one_mul, PowerSeries.constantCoeff_C] at h
  rw [pencil_eval]
  exact h

/-- The vertical partial of `p` is nonzero at the point, but its derivative
along the line vanishes. There can be no integral Laurent branch through it. -/
theorem no_lift_at_tangency (p : K[X][X]) (m b x : K)
    (hx : (lineSection p m b).derivative.eval x = 0)
    (hy : (p.map (evalRingHom x)).derivative.eval (m*x+b) ≠ 0)
    (u : K⟦X⟧) (hu : constantCoeff u = x) : (pencil p m b).eval u ≠ 0 := by
  apply no_tangent_lift (p := pencil p m b) (x := x) _ _ _ hu
  · rwa [pencil_reduce]
  · rwa [pencil_transverse]

/-- A unit leading coefficient prevents a pole for a root in a fraction field. -/
lemma integral_root {L : Type*} [Field L] [Algebra K⟦X⟧ L] [IsFractionRing K⟦X⟧ L]
    {q : Polynomial K⟦X⟧} (hq : IsUnit q.leadingCoeff) {x : L} (hx : aeval x q = 0) :
    ∃ u : K⟦X⟧, algebraMap K⟦X⟧ L u = x ∧ q.eval u = 0 := by
  have hi : IsIntegral K⟦X⟧ x := by
    refine ⟨q * Polynomial.C (↑hq.unit⁻¹ : K⟦X⟧), ?_, ?_⟩
    · change (q * _).leadingCoeff = 1
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      calc
        _ = (↑hq.unit : K⟦X⟧) * (↑hq.unit⁻¹ : K⟦X⟧) := congrArg (fun t ↦ t * _) hq.unit_spec.symm
        _ = 1 := hq.unit.val_inv
    · change aeval x _ = 0
      rw [map_mul, hx, zero_mul]
  obtain ⟨u, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨u, rfl, (IsFractionRing.injective K⟦X⟧ L) <| by
    simpa [aeval_def, eval₂_at_apply] using hx⟩

open LaurentSeries in
/-- An ordinary quartic secant through a double tangent and two distinct simple
crossings has at most two `K((X))`-valued roots along the transverse pencil. -/
theorem pencil_roots_le_two (p : K[X][X]) (m b x y z a : K)
    (ha : a ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hf : lineSection p m b = Polynomial.C a * (Polynomial.X-Polynomial.C x)^2 *
      (Polynomial.X-Polynomial.C y) * (Polynomial.X-Polynomial.C z))
    (hy : (p.map (evalRingHom x)).derivative.eval (m*x+b) ≠ 0)
    (hunit : IsUnit (pencil p m b).leadingCoeff) (S : Finset K⸨X⸩)
    (hS : ∀ u ∈ S, aeval u (pencil p m b) = 0) : S.card ≤ 2 := by
  classical
  let J := pencil p m b
  have red : J.map PowerSeries.constantCoeff = _ := (pencil_reduce p m b).trans hf
  have Dx : (lineSection p m b).derivative.eval x = 0 := by
    simp [hf, Polynomial.derivative_mul, Polynomial.derivative_pow]
  have Dy : (J.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 := by
    simp [red, Polynomial.derivative_mul, Polynomial.derivative_pow, sub_eq_zero, hyz, Ne.symm hxy, ha]
  have Dz : (J.map PowerSeries.constantCoeff).derivative.eval z ≠ 0 := by
    simp [red, Polynomial.derivative_mul, Polynomial.derivative_pow, sub_eq_zero, Ne.symm hxz, Ne.symm hyz, ha]
  have choose_lift (u : K⸨X⸩) : ∃ f : K⟦X⟧, u ∈ S →
      algebraMap K⟦X⟧ K⸨X⸩ f = u ∧ J.eval f = 0 := by
    by_cases hm : u ∈ S
    · exact (integral_root hunit (hS u hm)).imp fun f h _ ↦ h
    · exact ⟨0, fun h ↦ (hm h).elim⟩
  choose lift hl using choose_lift
  have hmemb {u : K⸨X⸩} (hm : u ∈ S) : PowerSeries.constantCoeff (lift u) = y ∨
      PowerSeries.constantCoeff (lift u) = z := by
    have he : (J.map PowerSeries.constantCoeff).eval (constantCoeff (lift u)) = 0 := by
      simp [(hl u hm).2]
    have nox : constantCoeff (lift u) ≠ x := fun hz ↦ no_lift_at_tangency p m b x Dx hy
      (lift u) hz (hl u hm).2
    simpa [red, ha, nox, sub_eq_zero] using he
  refine (Finset.card_le_card_of_injOn (s := S) (t := {y,z})
    (fun u ↦ PowerSeries.constantCoeff (lift u)) (fun u hu ↦ ?_) (fun u hu v hv huv ↦ ?_)).trans
    Finset.card_le_two
  · simpa using hmemb hu
  · have hd : (J.map PowerSeries.constantCoeff).derivative.eval (constantCoeff (lift v)) ≠ 0 :=
      (hmemb hv).elim (fun h ↦ h ▸ Dy) (fun h ↦ h ▸ Dz)
    have h := simple_lift_unique (hl u hu).2 (hl v hv).2 huv hd
    rw [← (hl u hu).1, ← (hl v hv).1, h]

end Erdos104.QuarticTangent
