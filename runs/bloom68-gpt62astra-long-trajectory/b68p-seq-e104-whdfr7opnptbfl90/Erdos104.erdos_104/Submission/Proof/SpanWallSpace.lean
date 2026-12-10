import Submission.Proof.LocalDerivResidue
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Effective pole divisors and their spaces on an algebraic function field

`L B` is a subspace of the field, not a model with a dimension axiom.
Removing one allowed pole order costs at most one constant-field dimension:
cancel the leading coefficient using a residue digit in the actual valuation ring.
The base case is the height-zero theorem. No Riemann–Roch or genus input.
-/

namespace Audit104.SpanWall
noncomputable section
open Audit104.Height Module
open scoped Classical
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Effective divisors on **all** normalized places used by `Height`. -/
abbrev Div (k F : Type*) [Field k] [Field F] [Algebra k F] := Place k F →₀ ℕ

theorem pole_mul_le (P : Place k F) (x y : F) : P.pole (x*y) ≤ P.pole x + P.pole y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  unfold Place.pole
  rw [P.ord_mul hx hy]; omega

theorem pole_pow (P : Place k F) (x : F) (n : ℕ) : P.pole (x^n) = n * P.pole x := by
  have h := Valuation.ord_zpow P.valuation x (n : ℤ)
  change P.ord (x ^ (n : ℤ)) = (n : ℤ) * P.ord x at h
  rw [zpow_natCast] at h
  simp only [Place.pole, h, ← mul_neg]
  rcases le_or_gt 0 (-P.ord x) with hp | hp
  · rw [Int.toNat_mul (by positivity) hp, Int.toNat_natCast]
  · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp.le),
      Int.toNat_of_nonpos hp.le, mul_zero]

theorem pole_smul_le (P : Place k F) (a : k) (x : F) : P.pole (a • x) ≤ P.pole x := by
  simpa only [Algebra.smul_def, P.pole_const, zero_add] using pole_mul_le P (algebraMap k F a) x

/-- Functions with poles simultaneously bounded by `B`, including the zero function. -/
def L (B : Div k F) : Submodule k F where
  carrier := {x | ∀ P, P.pole x ≤ B P}
  zero_mem' P := by simp
  add_mem' {x y} hx hy P := (P.pole_add_le_max x y).trans (max_le (hx P) (hy P))
  smul_mem' a x hx P := (pole_smul_le P a x).trans (hx P)

@[simp] theorem mem_L {B : Div k F} {x : F} : x ∈ L B ↔ ∀ P, P.pole x ≤ B P := Iff.rfl

theorem L_mono {B C : Div k F} (h : B ≤ C) : L B ≤ L C := fun _ hx P ↦ (hx P).trans (h P)

theorem mul_mem_L {B C : Div k F} {x y : F} (hx : x ∈ L B) (hy : y ∈ L C) :
    x * y ∈ L (B + C) := fun P ↦ (pole_mul_le P x y).trans (add_le_add (hx P) (hy P))

theorem degree_eq_finsum (B : Div k F) : B.degree = ∑ᶠ P, B P := by
  rw [Finsupp.degree_apply, finsum_eq_sum_of_support_subset _ (s := B.support)]
  exact fun _ h ↦ Finsupp.mem_support_iff.mpr h

variable [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F]

variable (k) in
/-- Pole divisor of a field element, including the zero convention of the height API. -/
def poleDiv (x : F) : Div k F := Finsupp.ofSupportFinite _ (finite_pole k x)

@[simp] theorem poleDiv_apply (x : F) (P : Place k F) : poleDiv k x P = P.pole x := rfl

@[simp] theorem degree_poleDiv (x : F) : (poleDiv k x).degree = height k x :=
  degree_eq_finsum _

variable (k) in
/-- Pole envelope of the plane point `[1:x:y]`: use a maximum, not two copies
of the union of the poles. Its degree is the affine point's projective height. -/
def pointDiv (x y : F) : Div k F := poleDiv k x ⊔ poleDiv k y

@[simp] theorem pointDiv_apply (x y : F) (P : Place k F) :
    pointDiv k x y P = max (P.pole x) (P.pole y) := rfl

theorem degree_pointDiv_le (x y : F) : (pointDiv k x y).degree ≤ height k x + height k y := by
  rw [← degree_poleDiv x, ← degree_poleDiv y, ← map_add]
  exact Finsupp.degree_mono (show pointDiv k x y ≤ poleDiv k x + poleDiv k y from fun P ↦ by
    change max (P.pole x) (P.pole y) ≤ P.pole x + P.pole y; omega)

omit [CharZero k] in
/-- One principal-part digit, even when `P` was already a pole in `B`. -/
private theorem L_step (B : Div k F) (P : Place k F) : ∃ u : F, u ≠ 0 ∧
    L (B + Finsupp.single P 1) ≤ L B ⊔ k ∙ u := by
  let C := B + Finsupp.single P 1
  have hoff (x : F) (hx : x ∈ L C) (Q : Place k F) (hne : Q ≠ P) : Q.pole x ≤ B Q := by
    simpa [C, Finsupp.single_eq_of_ne hne] using hx Q
  by_cases h : L C ≤ L B
  · exact ⟨1, one_ne_zero, h.trans le_sup_left⟩
  obtain ⟨u, hu, hu'⟩ := SetLike.not_le_iff_exists.mp h
  have hu₀ : u ≠ 0 := fun he ↦ hu' (he ▸ (L B).zero_mem)
  have hlow : B P < P.pole u := by
    by_contra! hh
    exact hu' (fun Q ↦ if hQ : Q = P then hQ ▸ hh else hoff u hu Q hQ)
  have hup (x : F) (hx : x ∈ L C) : P.pole x ≤ B P + 1 := by simpa [C] using hx P
  have huord : P.ord u = -(B P : ℤ) - 1 := by
    have := hup u hu; unfold Place.pole at *; omega
  refine ⟨u, hu₀, fun x hx ↦ ?_⟩
  by_cases hx₀ : x = 0
  · exact hx₀ ▸ (L B ⊔ k ∙ u).zero_mem
  have hxu : x/u ∈ P.integers := by
    apply P.mem_integers_iff_ord_nonneg.mpr
    rw [P.ord_div hx₀ hu₀, huord]
    have := hup x hx; unfold Place.pole at this; omega
  obtain ⟨a, ha⟩ := LocalDeriv.exists_residue P hxu
  refine Submodule.mem_sup.mpr ⟨x - a • u, ?_, a • u, Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,
    sub_add_cancel ..⟩
  intro Q
  by_cases hQ : Q = P
  · subst Q
    have he : x - a • u = (x/u - algebraMap k F a) * u := by rw [Algebra.smul_def]; field_simp
    rw [he]
    rcases eq_or_ne (x/u - algebraMap k F a) 0 with hz | hz
    · simp [hz]
    · have := (P.valuation_lt_one_iff_ord_pos hz).mp ha
      simp only [Place.pole, P.ord_mul hz hu₀, huord]; omega
  · exact (Q.pole_sub_le_max ..).trans (max_le (hoff x hx Q hQ)
      ((pole_smul_le Q a u).trans (hoff u hu Q hQ)))

/-- Both conclusions matter: `finrank` alone would give a vacuous zero on an
infinite-dimensional space. -/
theorem L_dimension (B : Div k F) : FiniteDimensional k (L B) ∧ finrank k (L B) ≤ B.degree + 1 := by
  induction hn : B.degree using Nat.strong_induction_on generalizing B with
  | h n ih =>
    by_cases hz : B = 0
    · subst B
      have h : L (0 : Div k F) ≤ k ∙ (1:F) := by
        intro x hx
        have hp : poleDiv k x = 0 := Finsupp.ext fun P ↦ Nat.le_zero.mp (hx P)
        have hh : height k x = 0 := by rw [← degree_poleDiv x, hp, map_zero]
        obtain ⟨c,rfl⟩ := (height_eq_zero_iff k x).mp hh
        exact Submodule.mem_span_singleton.mpr ⟨c, by simp [Algebra.smul_def]⟩
      refine ⟨Submodule.finiteDimensional_of_le h, (Submodule.finrank_mono h).trans ?_⟩
      simp [finrank_span_singleton (K := k) (one_ne_zero : (1:F) ≠ 0)]
    · obtain ⟨P, hP⟩ : ∃ P, B P ≠ 0 := by
        by_contra! h; exact hz (Finsupp.ext h)
      let A := B - Finsupp.single P 1
      have he : A + Finsupp.single P 1 = B := Finsupp.sub_add_single_one_cancel hP
      have hd : A.degree + 1 = B.degree := by rw [← he, map_add, Finsupp.degree_single]
      obtain ⟨hfin, hdim⟩ := ih A.degree (by omega) A rfl
      obtain ⟨u, hu, h⟩ := L_step A P
      rw [he] at h
      refine ⟨Submodule.finiteDimensional_of_le h, (Submodule.finrank_mono h).trans ?_⟩
      have hs := (L A).finrank_sup_add_finrank_inf_eq (k ∙ u)
      rw [finrank_span_singleton hu] at hs; omega

instance (B : Div k F) : FiniteDimensional k (L B) := (L_dimension B).1

theorem finrank_L_le (B : Div k F) : finrank k (L B) ≤ B.degree + 1 := (L_dimension B).2

end
end Audit104.SpanWall
