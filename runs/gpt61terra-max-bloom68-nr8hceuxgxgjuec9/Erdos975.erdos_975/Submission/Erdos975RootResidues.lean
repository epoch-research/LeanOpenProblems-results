import Submission.Erdos975RootMeanConsequences

/-!
# Congruence roots as ordinary integer divisibility

The root coefficient used in the analytic proof counts roots in `ZMod q`.
Here it is identified with the number of representatives `0 ≤ r < q` for
which `q` divides the integer value `f(r)`.  This interpretation requires
no positivity assumption on the polynomial values.  It also transports the
ordinary and harmonic root means to this elementary formulation.

These root-count statements do not assert a divisor-sum asymptotic.
-/

open Polynomial Filter Finset Topology
namespace Erdos975RootResidues

open Erdos975SourceAudit Erdos975RootMeanConsequences

/-- Reduction of an integer polynomial value modulo any modulus, including
zero, is a root exactly when the modulus divides the integer value. -/
theorem isRoot_intCast_iff_dvd (f : ℤ[X]) (q : ℕ) (z : ℤ) :
    (f.map (Int.castRingHom (ZMod q))).IsRoot (z : ZMod q) ↔
      (q : ℤ) ∣ f.eval z := by
  have heval := Polynomial.eval_map_apply (p := f) (Int.castRingHom (ZMod q)) z
  change (f.map (Int.castRingHom (ZMod q))).eval (z : ZMod q) =
    ((f.eval z : ℤ) : ZMod q) at heval
  change (f.map (Int.castRingHom (ZMod q))).eval (z : ZMod q) = 0 ↔ _
  rw [heval]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval z) q

/-- The same divisibility criterion for a natural representative. -/
theorem isRoot_natCast_iff_dvd (f : ℤ[X]) (q n : ℕ) :
    (f.map (Int.castRingHom (ZMod q))).IsRoot (n : ZMod q) ↔
      (q : ℤ) ∣ f.eval (n : ℤ) := by
  simpa only [Int.cast_natCast] using isRoot_intCast_iff_dvd f q (n : ℤ)

/-- Number of roots among the standard representatives `0, …, q - 1`.
At `q = 0` this convention gives zero, matching arithmetic functions. -/
noncomputable def congruenceRootCount (f : ℤ[X]) (q : ℕ) : ℕ := by
  classical
  exact ((range q).filter (fun n : ℕ ↦ (q : ℤ) ∣ f.eval (n : ℤ))).card

/-- The representative count is exactly the `ZMod` root coefficient at every
modulus (the value at zero is suppressed on both sides). -/
theorem congruenceRootCount_eq_rootCoeff (f : ℤ[X]) (q : ℕ) :
    (congruenceRootCount f q : ℝ) = polynomialRootCoeff f q := by
  classical
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [congruenceRootCount, polynomialRootCoeff]
  · letI : NeZero q := ⟨hq.ne'⟩
    have hequiv : ((range q).filter (fun n : ℕ ↦ (q : ℤ) ∣ f.eval (n : ℤ))).card =
        (Finset.univ.filter (fun r : ZMod q ↦
          (f.map (Int.castRingHom (ZMod q))).IsRoot r)).card := by
      apply Finset.card_bij (fun (n : ℕ) _ ↦ (n : ZMod q))
      · intro n hn
        simp only [mem_filter, mem_univ, true_and]
        exact (isRoot_natCast_iff_dvd f q n).2 (mem_filter.mp hn).2
      · intro a ha b hb hab
        have ha' : a < q := mem_range.mp (mem_filter.mp ha).1
        have hb' : b < q := mem_range.mp (mem_filter.mp hb).1
        have h := congrArg ZMod.val hab
        simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using h
      · intro r hr
        refine ⟨r.val, ?_, ZMod.natCast_zmod_val r⟩
        apply mem_filter.mpr
        refine ⟨mem_range.mpr (ZMod.val_lt r), ?_⟩
        apply (isRoot_natCast_iff_dvd f q r.val).1
        have hr' := (mem_filter.mp hr).2
        simpa only [ZMod.natCast_zmod_val] using hr'
    change (((range q).filter (fun n : ℕ ↦ (q : ℤ) ∣ f.eval (n : ℤ))).card : ℝ) = _
    rw [hequiv]
    simp only [polynomialRootCoeff, ArithmeticFunction.coe_mk, if_neg hq.ne']
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Ordinary, real-cutoff and harmonic positive root means, stated entirely
using divisibility of integer values at standard representatives. -/
theorem congruence_positive_mean_and_harmonic_of_irreducible (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∃ c > (0 : ℝ),
      Tendsto (fun N : ℕ ↦ (∑ q ∈ Ioc 0 N, (congruenceRootCount f q : ℝ)) / (N : ℝ))
        atTop (𝓝 c) ∧
      Tendsto (fun x : ℝ ↦ (∑ q ∈ Ioc 0 ⌊x⌋₊, (congruenceRootCount f q : ℝ)) / x)
        atTop (𝓝 c) ∧
      Tendsto (fun N : ℕ ↦ (∑ q ∈ Ioc 0 N,
        (congruenceRootCount f q : ℝ) / (q : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 c) := by
  obtain ⟨c, hc, hmean, hreal, hhar⟩ :=
    positive_root_mean_and_harmonic_of_irreducible f hfdeg hirr
  exact ⟨c, hc,
    by simpa only [congruenceRootCount_eq_rootCoeff] using hmean,
    by simpa only [congruenceRootCount_eq_rootCoeff] using hreal,
    by simpa only [congruenceRootCount_eq_rootCoeff] using hhar⟩

/-- Primitive irreducibility alone suffices for the integer-divisibility form. -/
theorem congruence_positive_mean_and_harmonic_of_primitive_irreducible (f : ℤ[X])
    (hprim : f.IsPrimitive) (hirr : Irreducible f) :
    ∃ c > (0 : ℝ),
      Tendsto (fun N : ℕ ↦ (∑ q ∈ Ioc 0 N, (congruenceRootCount f q : ℝ)) / (N : ℝ))
        atTop (𝓝 c) ∧
      Tendsto (fun x : ℝ ↦ (∑ q ∈ Ioc 0 ⌊x⌋₊, (congruenceRootCount f q : ℝ)) / x)
        atTop (𝓝 c) ∧
      Tendsto (fun N : ℕ ↦ (∑ q ∈ Ioc 0 N,
        (congruenceRootCount f q : ℝ) / (q : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 c) :=
  congruence_positive_mean_and_harmonic_of_irreducible f
    (Erdos975RootPositiveMean.natDegree_ne_zero_of_primitive_irreducible f hprim hirr) hirr

#print axioms isRoot_intCast_iff_dvd
#print axioms congruenceRootCount_eq_rootCoeff
#print axioms congruence_positive_mean_and_harmonic_of_irreducible
#print axioms congruence_positive_mean_and_harmonic_of_primitive_irreducible

end Erdos975RootResidues
