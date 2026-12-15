import Submission.Erdos975LocalConvergence
import Mathlib.Dynamics.Newton

/-!
# Simple roots modulo prime powers

For an arbitrary integral polynomial, every simple root modulo a prime has a
unique lift modulo each positive power of that prime.  We derive this from
Mathlib's Newton theorem for nilpotent errors; no monicity or irreducibility is
needed.  Hence, if every mod-`p` root is simple, the root count is independent
of the positive exponent.  This file does not establish a global root mean.
-/

open Polynomial
namespace Erdos975SimpleHensel

open Erdos975SourceAudit

variable (p k : ℕ) [hp : Fact p.Prime] (hk : 0 < k)

/-- Reduction from the `k`-th prime-power quotient to the prime field. -/
def reduction : ZMod (p ^ k) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)

lemma nilpotent_iff_reduction_eq_zero (x : ZMod (p ^ k)) :
    IsNilpotent x ↔ reduction p k hk x = 0 := by
  letI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  constructor
  · intro hx
    exact isNilpotent_iff_eq_zero.mp (hx.map (reduction p k hk))
  · intro hx
    have hd : p ∣ x.val := by
      change ZMod.cast x = (0 : ZMod p) at hx
      rw [ZMod.cast_eq_val] at hx
      exact (ZMod.natCast_eq_zero_iff x.val p).mp hx
    obtain ⟨b, hb⟩ := hd
    have hx' : x = (p : ZMod (p ^ k)) * (b : ZMod (p ^ k)) := by
      rw [← ZMod.natCast_zmod_val x, hb, Nat.cast_mul]
    rw [hx']
    apply Commute.isNilpotent_mul_right (Commute.all _ _)
    exact ⟨k, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩

lemma isUnit_iff_reduction_ne_zero (x : ZMod (p ^ k)) :
    IsUnit x ↔ reduction p k hk x ≠ 0 := by
  letI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hcast : reduction p k hk x = (x.val : ZMod p) := by
    change ZMod.cast x = _
    exact ZMod.cast_eq_val x
  have hi : IsUnit x ↔ ¬ p ∣ x.val := by
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_natCast_iff_not_dvd_pow (a := x.val) hp.out hk)
  have hz : reduction p k hk x ≠ 0 ↔ ¬ p ∣ x.val := by
    rw [hcast]
    exact not_congr (ZMod.natCast_eq_zero_iff x.val p)
  exact hi.trans hz.symm

/-- Evaluation in a residue ring commutes with reduction to the prime field. -/
lemma eval_reduction (f : ℤ[X]) (x : ZMod (p ^ k)) :
    reduction p k hk ((f.map (Int.castRingHom (ZMod (p ^ k)))).eval x) =
      (f.map (Int.castRingHom (ZMod p))).eval (reduction p k hk x) :=
  int_poly_eval_natural f (reduction p k hk) x

lemma aeval_eq_mapped_eval (f : ℤ[X]) (x : ZMod (p ^ k)) :
    aeval x f = (f.map (Int.castRingHom (ZMod (p ^ k)))).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rfl

/-- Unique Hensel lift in `ZMod (p^k)` of a specified simple residue, in the
strong form that also works when the leading coefficient vanishes modulo `p`. -/
theorem existsUnique_lift_of_simple (f : ℤ[X]) (x : ZMod (p ^ k))
    (hroot : (f.map (Int.castRingHom (ZMod p))).IsRoot (reduction p k hk x))
    (hderiv : ((f.derivative).map (Int.castRingHom (ZMod p))).eval
      (reduction p k hk x) ≠ 0) :
    ∃! y : ZMod (p ^ k), reduction p k hk y = reduction p k hk x ∧
      (f.map (Int.castRingHom (ZMod (p ^ k)))).IsRoot y := by
  have hn : IsNilpotent (aeval x f) := by
    apply (nilpotent_iff_reduction_eq_zero p k hk _).2
    rw [aeval_eq_mapped_eval, eval_reduction]
    exact hroot
  have hu : IsUnit (aeval x f.derivative) := by
    apply (isUnit_iff_reduction_ne_zero p k hk _).2
    rw [aeval_eq_mapped_eval, eval_reduction]
    exact hderiv
  have h := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero hn hu
  have h' : ∃! y : ZMod (p ^ k), reduction p k hk x = reduction p k hk y ∧
      (f.map (Int.castRingHom (ZMod (p ^ k)))).IsRoot y := by
    simpa only [nilpotent_iff_reduction_eq_zero p k hk, map_sub, sub_eq_zero,
      aeval_eq_mapped_eval, Polynomial.IsRoot] using h
  simpa only [eq_comm] using h'

/-- Restrict reduction to polynomial roots. -/
def rootReduction (f : ℤ[X]) :
    {x : ZMod (p ^ k) // (f.map (Int.castRingHom (ZMod (p ^ k)))).IsRoot x} →
    {x : ZMod p // (f.map (Int.castRingHom (ZMod p))).IsRoot x} :=
  fun x ↦ ⟨reduction p k hk x, by
    change (f.map (Int.castRingHom (ZMod p))).eval (reduction p k hk x) = 0
    rw [← eval_reduction, x.property, map_zero]⟩

/-- If the reduced polynomial has no multiple roots, reduction is a bijection
on roots for every positive exponent. -/
theorem rootReduction_bijective (f : ℤ[X])
    (hsimple : ∀ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x →
      ((f.derivative).map (Int.castRingHom (ZMod p))).eval x ≠ 0) :
    Function.Bijective (rootReduction p k hk f) := by
  constructor
  · intro x y hxy
    have heq : reduction p k hk x.1 = reduction p k hk y.1 := congrArg Subtype.val hxy
    have hroot := (rootReduction p k hk f x).property
    obtain ⟨z, hz, huniq⟩ := existsUnique_lift_of_simple p k hk f x.1 hroot
      (hsimple _ hroot)
    have hx : x.1 = z := huniq x.1 ⟨rfl, x.property⟩
    have hy : y.1 = z := huniq y.1 ⟨heq.symm, y.property⟩
    exact Subtype.ext (hx.trans hy.symm)
  · intro r
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective (dvd_pow_self p hk.ne') r.1
    change reduction p k hk x = r.1 at hx
    have hroot : (f.map (Int.castRingHom (ZMod p))).IsRoot (reduction p k hk x) := by
      simpa [hx] using r.property
    have hderiv := hsimple _ hroot
    obtain ⟨y, hy, _⟩ := existsUnique_lift_of_simple p k hk f x hroot hderiv
    exact ⟨⟨y, hy.2⟩, Subtype.ext (hy.1.trans hx)⟩

noncomputable def rootEquivOfSimple (f : ℤ[X])
    (hsimple : ∀ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x →
      ((f.derivative).map (Int.castRingHom (ZMod p))).eval x ≠ 0) :
    {x : ZMod (p ^ k) // (f.map (Int.castRingHom (ZMod (p ^ k)))).IsRoot x} ≃
    {x : ZMod p // (f.map (Int.castRingHom (ZMod p))).IsRoot x} :=
  Equiv.ofBijective (rootReduction p k hk f) (rootReduction_bijective p k hk f hsimple)

/-- The resulting equality of root coefficients is uniform in the exponent. -/
theorem rootCoeff_prime_power_eq_prime_of_simple (hk : 0 < k) (f : ℤ[X])
    (hsimple : ∀ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x →
      ((f.derivative).map (Int.castRingHom (ZMod p))).eval x ≠ 0) :
    polynomialRootCoeff f (p ^ k) = polynomialRootCoeff f p := by
  have hc := Nat.card_congr (rootEquivOfSimple p k hk f hsimple)
  simpa [polynomialRootCoeff, hp.out.ne_zero, pow_ne_zero _ hp.out.ne_zero] using
    congrArg (fun n : ℕ ↦ (n : ℝ)) hc

#print axioms existsUnique_lift_of_simple
#print axioms rootCoeff_prime_power_eq_prime_of_simple

end Erdos975SimpleHensel
