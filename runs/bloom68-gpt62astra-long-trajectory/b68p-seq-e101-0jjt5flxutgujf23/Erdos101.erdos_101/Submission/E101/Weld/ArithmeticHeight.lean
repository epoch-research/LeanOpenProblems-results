import Submission.E101.Weld.ArithmeticPrimitive
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.DedekindDomain.SInteger

/-! # Northcott for the actual scalars in a bounded `S`-unit log box

Use all infinite places (including complex places), and just the finite
primes of the fixed `S`. Log coordinates here are *unweighted*; the complex
multiplicity reappears explicitly in the height estimate. -/
namespace E101.Weld.Arithmetic
open Finset NumberField Function Real
open scoped Classical NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (S : Finset (Prime K))

abbrev Places := InfinitePlace K ⊕ ↥S
abbrev LogSpace := Places S → ℝ
abbrev UnitGroup := (S : Set (Prime K)).unit K

/-- The normalized finite absolute values, not an enumeration of rational
primes which would omit some of the places above a split prime. -/
def abv : Places S → AbsoluteValue K ℝ
  | .inl v => v.val
  | .inr p => (FinitePlace.equivHeightOneSpectrum.symm p.val).val

def logs (x : K) : LogSpace S := fun t => log (abv S t x)

theorem logs_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : logs S (a*b) = logs S a + logs S b := by
  funext t; exact (congrArg log (map_mul (abv S t) a b)).trans (log_mul ((abv S t).pos ha).ne' ((abv S t).pos hb).ne')

def unitLog : Additive (UnitGroup S) →+ LogSpace S where
  toFun u := logs S (u.toMul.val : K)
  map_zero' := by ext t; simp [logs]
  map_add' u z := logs_mul S u.toMul.val.ne_zero z.toMul.val.ne_zero

private theorem abs_off (u : UnitGroup S) {p : Prime K} (hp : p ∉ S) :
    (FinitePlace.equivHeightOneSpectrum.symm p) (u.val : K) = 1 := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply,FinitePlace.norm_embedding,
    NumberField.HeightOneSpectrum.adicAbv_def,u.property p hp,map_one,NNReal.coe_one]

/-- Fixed log bounds bound a true height in the *one* number field. This
counts signs and torsion as well as the free abelian part. -/
theorem height_bound (u : UnitGroup S) {B : ℝ} (h : ‖logs S (u.val : K)‖ ≤ B) :
    Height.logHeight₁ (u.val : K) ≤ (∑ w : InfinitePlace K, w.mult * B) + S.card * B := by
  have pos (t : Places S) : log⁺ (abv S t (u.val : K)) ≤ B :=
    max_le ((norm_nonneg _).trans h) ((le_abs_self _).trans ((norm_le_pi_norm (logs S (u.val : K)) t).trans h))
  rw [NumberField.logHeight₁_eq,← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  have sub : support (fun p : Prime K => log⁺ ((FinitePlace.equivHeightOneSpectrum.symm p) (u.val : K))) ⊆ S := by
    intro p hp; by_contra hn; apply hp; change log⁺ ((FinitePlace.equivHeightOneSpectrum.symm p) (u.val : K)) = 0; rw [abs_off S u hn,posLog_one]
  rw [finsum_eq_sum_of_support_subset _ sub]
  apply add_le_add (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (pos (.inl w)) (Nat.cast_nonneg _))
  calc _ ≤ ∑ _p ∈ S, B := sum_le_sum fun p hp => pos (.inr ⟨p,hp⟩)
       _ = _ := by simp

/-- The menu is fixed before the wire bank, and has no zero. -/
def logMenu (B : ℝ) : Finset K := ((NumberField.finite_setOfPred_logHeight₁_le K
  ((∑ w : InfinitePlace K, w.mult * B) + S.card * B)).toFinset).erase 0

theorem mem_logMenu (u : UnitGroup S) {B : ℝ} (h : ‖logs S (u.val : K)‖ ≤ B) :
    (u.val : K) ∈ logMenu S B := by
  apply mem_erase.mpr; exact ⟨u.val.ne_zero,by simpa only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using height_bound S u h⟩

theorem nonzero_of_mem_logMenu {a : K} {B : ℝ} (h : a ∈ logMenu S B) : a ≠ 0 := (mem_erase.mp h).1

end
end E101.Weld.Arithmetic
