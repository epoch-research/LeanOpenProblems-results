import Submission.Erdos975SourceAudit
import Submission.Erdos975Periodic
import Submission.Erdos975QuadraticTransferGrowth

/-!
# Root predicates and periodic counts for integral polynomials

This module identifies the root coefficient with the number of natural root
representatives in one period, and relates roots to divisors whenever a
polynomial value is nonnegative.  It does not assume a root-mean theorem.
-/

open Polynomial Filter Finset Topology Nat

namespace Erdos975QuadraticTransferRoots

open Erdos975SourceAudit Erdos975Periodic Erdos975QuadraticTransferGrowth

/-- Root modulo `q`, expressed on a natural representative. -/
def rootPredicate (f : ℤ[X]) (q n : ℕ) : Prop :=
  (f.map (Int.castRingHom (ZMod q))).IsRoot (n : ZMod q)

noncomputable instance (f : ℤ[X]) (q : ℕ) : DecidablePred (rootPredicate f q) := by
  unfold rootPredicate Polynomial.IsRoot
  infer_instance

/-- Reduction modulo `q` is periodic with period `q`. -/
theorem rootPredicate_periodic (f : ℤ[X]) (q : ℕ) :
    Function.Periodic (rootPredicate f q) q := by
  intro n
  simp [rootPredicate, Nat.cast_add]

/-- On nonnegative values the root test is the usual divisibility test on
natural values, including at the zero modulus. -/
theorem rootPredicate_iff_dvd (f : ℤ[X]) (q n : ℕ)
    (hn : 0 ≤ f.eval (n : ℤ)) : rootPredicate f q n ↔ q ∣ value f n := by
  have hval : ((value f n : ℕ) : ℤ) = f.eval (n : ℤ) :=
    Int.toNat_of_nonneg hn
  have hvalcast : ((value f n : ℕ) : ZMod q) = ((f.eval (n : ℤ) : ℤ) : ZMod q) := by
    have h := congrArg (fun z : ℤ ↦ (z : ZMod q)) hval
    simpa only [Int.cast_natCast] using h
  have heval : (f.map (Int.castRingHom (ZMod q))).eval (n : ZMod q) =
      ((f.eval (n : ℤ) : ℤ) : ZMod q) := by
    have h := Polynomial.eval_map_apply (p := f) (Int.castRingHom (ZMod q)) (n : ℤ)
    change (f.map (Int.castRingHom (ZMod q))).eval (((n : ℤ) : ZMod q)) =
      ((f.eval (n : ℤ) : ℤ) : ZMod q) at h
    simpa only [Int.cast_natCast] using h
  unfold rootPredicate Polynomial.IsRoot
  rw [heval, ← hvalcast]
  exact ZMod.natCast_eq_zero_iff _ _

/-- Exactly `ρ_f(q)` roots occur in any complete positive period. -/
theorem root_period_card (f : ℤ[X]) (q : ℕ) (hq : 0 < q) :
    (((Ioc 0 q).filter (rootPredicate f q)).card : ℝ) = polynomialRootCoeff f q := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  have hp : Function.Periodic (rootPredicate f q) q := rootPredicate_periodic f q
  have hcard : ((Ioc 0 q).filter (rootPredicate f q)).card =
      ((range q).filter (rootPredicate f q)).card := by
    have hset : Ioc 0 q = Ico 1 (1 + q) := by
      ext n
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [hset, Nat.filter_Ico_card_eq_of_periodic 1 q (rootPredicate f q) hp,
      Nat.count_eq_card_filter_range]
  have hequiv : ((range q).filter (rootPredicate f q)).card =
      (Finset.univ.filter (fun r : ZMod q ↦
        (f.map (Int.castRingHom (ZMod q))).IsRoot r)).card := by
    apply Finset.card_bij (fun (n : ℕ) _ ↦ (n : ZMod q))
    · intro n hn
      simpa only [mem_filter, mem_univ, true_and, rootPredicate] using (mem_filter.mp hn).2
    · intro a ha b hb hab
      have ha' : a < q := mem_range.mp (mem_filter.mp ha).1
      have hb' : b < q := mem_range.mp (mem_filter.mp hb).1
      have h := congrArg ZMod.val hab
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using h
    · intro r hr
      refine ⟨r.val, ?_, ?_⟩
      · apply mem_filter.mpr
        refine ⟨mem_range.mpr (ZMod.val_lt r), ?_⟩
        have hr' := (mem_filter.mp hr).2
        simpa [rootPredicate, ZMod.natCast_zmod_val] using hr'
      · exact ZMod.natCast_zmod_val r
  rw [hcard, hequiv]
  simp only [polynomialRootCoeff, ArithmeticFunction.coe_mk, if_neg hq.ne']
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Root coefficients are nonnegative, including at zero. -/
theorem rho_nonneg (f : ℤ[X]) (q : ℕ) : 0 ≤ polynomialRootCoeff f q := by
  simp only [polynomialRootCoeff, ArithmeticFunction.coe_mk]
  split_ifs <;> positivity

/-- The periodic root count up to a cutoff. -/
noncomputable def rootCount (f : ℤ[X]) (q N : ℕ) : ℝ :=
  Erdos975Periodic.count (rootPredicate f q) N

/-- A root count over a whole number of periods is exact. -/
theorem rootCount_full_periods (f : ℤ[X]) (q k : ℕ) (hq : 0 < q) :
    rootCount f q (q * k) = (k : ℝ) * polynomialRootCoeff f q := by
  unfold rootCount
  rw [count_full_periods _ _ _ (rootPredicate_periodic f q), root_period_card f q hq]

/-- Uniform root-counting estimate with a one-period error. -/
theorem rootCount_bounds (f : ℤ[X]) (q N : ℕ) (hq : 0 < q) :
    polynomialRootCoeff f q * ((N : ℝ) / q - 1) ≤ rootCount f q N ∧
    rootCount f q N ≤ polynomialRootCoeff f q * ((N : ℝ) / q + 1) := by
  have h := count_error_bounds (rootPredicate f q) q N hq (rootPredicate_periodic f q)
  rw [root_period_card f q hq] at h
  exact h

/-- For a modulus above the cutoff, at most two periods of roots are needed. -/
theorem rootCount_le_two_rho (f : ℤ[X]) (q N : ℕ) (hq : 0 < q) (hNq : N ≤ q) :
    rootCount f q N ≤ 2 * polynomialRootCoeff f q := by
  have h := (rootCount_bounds f q N hq).2
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hratio : (N : ℝ) / q ≤ 1 := by
    apply (div_le_one hqR).2
    exact_mod_cast hNq
  have hρ := rho_nonneg f q
  nlinarith

#print axioms rootPredicate_iff_dvd
#print axioms root_period_card
#print axioms rootCount_bounds

end Erdos975QuadraticTransferRoots
