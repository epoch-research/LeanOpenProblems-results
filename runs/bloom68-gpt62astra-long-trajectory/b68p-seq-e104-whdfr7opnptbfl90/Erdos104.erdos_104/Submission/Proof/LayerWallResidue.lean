import Submission.Proof.SpanWallInterpolation
import Submission.Proof.LocalDeriv
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Primitive specialization without a generic-reading assumption

Normalize by a minimum-order **nonzero** coefficient in the given DVR. Its
coefficient is then one, including after reduction. All finite zeroes of this
one equation specialize together. The map back to the constant field is the
inverse of the natural constant-to-residue isomorphism, not an arbitrary
abstract identification of algebraically closed fields.
-/

namespace Audit104.LayerWall
noncomputable section
open Audit104.Height Audit104.LocalDeriv Audit104.SpanWall Finset
open scoped Classical
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

/-- Field-valued matching test that includes identical functions. -/
def Reads (x : F) (a : k) : Prop := P.valuation (x-algebraMap k F a) < 1

theorem integral_of_reads {x : F} {a : k} (h : Reads P x a) : x ∈ P.integers := by
  have hd : x-algebraMap k F a ∈ P.integers := P.mem_integers_iff.mpr h.le
  simpa using add_mem hd (P.algebraMap_mem_integers a)

def constResidue : k →+* IsLocalRing.ResidueField P.integers :=
  (IsLocalRing.residue P.integers).comp ((algebraMap k F).codRestrict P.integers P.algebraMap_mem_integers)

private theorem residue_eq_const {x : P.integers} {a : k} :
    IsLocalRing.residue P.integers x = constResidue P a ↔ Reads P x a := by
  let b : P.integers := ⟨algebraMap k F a,P.algebraMap_mem_integers a⟩
  change IsLocalRing.residue _ x = IsLocalRing.residue _ b ↔ _
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact _root_.Valuation.mem_maximalIdeal_iff (v := P.valuation)

variable [IsAlgClosed k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- Inverse to reduction of the constants, in particular for `k = ℂ`. -/
def residueEquiv : IsLocalRing.ResidueField P.integers ≃+* k :=
  (RingEquiv.ofBijective (constResidue P) ⟨(constResidue P).injective, by
    intro a
    obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨c,hc⟩ := exists_residue P x.2
    exact ⟨c,((residue_eq_const P).mpr hc).symm⟩⟩).symm

def read : P.integers →+* k := (residueEquiv P).toRingHom.comp (IsLocalRing.residue _)

theorem read_eq_iff (x : P.integers) (a : k) : read P x = a ↔ Reads P (x : F) a := by
  rw [← residue_eq_const P]
  exact (residueEquiv P).toEquiv.eq_symm_apply.symm

section Primitive
omit [IsAlgClosed k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- Explicit primitive integral model, with no bound on a common denominator
at any other place and no assertion that the degree stays constant. -/
theorem primitive_model {p : PlanePoly F} (hp : p ≠ 0) :
    ∃ (s : F) (q : MvPolynomial (Fin 2) P.integers), s ≠ 0 ∧
      MvPolynomial.map (SubringClass.subtype P.integers) q = MvPolynomial.C s * p ∧
      (∃ m, q.coeff m = 1) ∧ q.totalDegree ≤ p.totalDegree := by
  obtain ⟨m,hm,hmin⟩ := p.support.exists_min_image (fun n ↦ P.ord (p.coeff n)) (MvPolynomial.support_nonempty.mpr hp)
  let r := p.coeff m
  have hr : r ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hi (n : Fin 2 →₀ ℕ) : p.coeff n / r ∈ P.integers := by
    rcases eq_or_ne (p.coeff n) 0 with he | he
    · simp [he]
    · apply P.mem_integers_iff_ord_nonneg.mpr
      rw [P.ord_div he hr]; exact sub_nonneg.mpr (hmin n (MvPolynomial.mem_support_iff.mpr he))
  let a (n : Fin 2 →₀ ℕ) : P.integers := ⟨_,hi n⟩
  let q : MvPolynomial (Fin 2) P.integers := ∑ n ∈ p.support, MvPolynomial.monomial n (a n)
  have hc (n : Fin 2 →₀ ℕ) : q.coeff n = a n := by
    by_cases hn : n ∈ p.support
    · simp [q,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,hn]
    · have hz : a n = 0 := Subtype.ext (by change p.coeff n / r = 0; rw [MvPolynomial.notMem_support_iff.mp hn,zero_div])
      simp [q,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,hn,hz]
  refine ⟨r⁻¹,q,inv_ne_zero hr,?_,⟨m,?_⟩,?_⟩
  · ext n
    rw [MvPolynomial.coeff_map, hc, MvPolynomial.coeff_C_mul]
    change p.coeff n / r = _; rw [div_eq_mul_inv,mul_comm]
  · rw [hc]; exact Subtype.ext (div_self hr)
  · exact MvPolynomial.totalDegree_finsetSum_le fun n hn ↦
      (MvPolynomial.totalDegree_monomial_le ..).trans (MvPolynomial.le_totalDegree hn)
end Primitive

/-- Every zero with the stated (finite, matched) position/velocity reading is
on the same constant-field wall at this place. Degree may drop, not nonzeroness. -/
theorem specialize {p : PlanePoly F} (hp : p ≠ 0) : ∃ r : PlanePoly k,
    r ≠ 0 ∧ r.totalDegree ≤ p.totalDegree ∧ ∀ (x v : F) (a b : k),
      Reads P x a → Reads P v b → atPoint p x v = 0 → atPoint r a b = 0 := by
  obtain ⟨s,q,_,hq,⟨m,hm⟩,hd⟩ := primitive_model P hp
  let r := MvPolynomial.map (read P) q
  have hcoeff : r.coeff m = 1 := by rw [MvPolynomial.coeff_map, hm, map_one]
  refine ⟨r,fun he ↦ one_ne_zero (by simpa only [he, MvPolynomial.coeff_zero] using hcoeff.symm),
    (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hd,?_⟩
  intro x v a b hx hv hz
  let X : P.integers := ⟨x,integral_of_reads P hx⟩
  let Y : P.integers := ⟨v,integral_of_reads P hv⟩
  let incl := SubringClass.subtype P.integers
  have inclv : incl ∘ ![X,Y] = ![x,v] := by funext i; fin_cases i <;> rfl
  have hi : MvPolynomial.eval ![X,Y] q = 0 := by
    apply Subtype.ext
    change incl (MvPolynomial.eval _ q) = 0
    rw [MvPolynomial.map_eval, inclv,hq,map_mul,MvPolynomial.eval_C]
    exact mul_eq_zero_of_right _ hz
  have hr : read P ∘ ![X,Y] = ![a,b] := by
    funext i; fin_cases i
    · exact (read_eq_iff P X a).mpr hx
    · exact (read_eq_iff P Y b).mpr hv
  have he := congrArg (read P) hi
  rw [MvPolynomial.map_eval,hr,map_zero] at he
  exact he

end
end Audit104.LayerWall
