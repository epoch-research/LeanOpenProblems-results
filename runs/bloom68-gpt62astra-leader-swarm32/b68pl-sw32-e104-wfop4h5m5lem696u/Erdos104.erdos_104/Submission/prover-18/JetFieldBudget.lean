import Submission.FieldScalar
import Submission.JetTCInterface
import Submission.GenusBasis

/-! # The differential field input for weighted contacts

A bounded-pole field basis on a curve yields the five order and height
requirements used in the finite weighted-contact interpolation problem.
-/

open TauCeti Module Finset
open scoped IntermediateField
namespace Erdos104.PlaceBudget
open Erdos104.FunctionHeight Erdos104.JetInterpolation

variable {k F K : Type*} [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K]
  [Algebra F K] [IsScalarTower k F K] [FiniteDimensional F K] [IsAlgClosed k]

omit [Algebra k F] [IsScalarTower k F K] [FiniteDimensional F K] in
private lemma height_from_pole_bound {D : K→K} (hK : IsFunctionField k K) (C:ℤ)
    (hR : ∀ S : Finset (Place k K), ∑w∈S,((Place.ramificationIdx F w:ℤ)-1)≤C)
    (hP : ∀w : Place k K, ∀f:K, max (-w.ord (D f)) 0 ≤
      2 * max (-w.ord f) 0 + ((Place.ramificationIdx F w:ℤ)-1)) (f : K) :
    height hK (D f) ≤ 2 * height hK f + C := by
  classical
  let S := (poleDiv hK (D f)).support ∪ (poleDiv hK f).support
  have hs (z : K) (hz : (poleDiv hK z).support⊆S) :
      height hK z = ∑w∈S, max (-w.ord z) 0 := by
    rw [height, Divisor.degree_apply_of_isAlgClosed hK,
      Finset.sum_subset hz (fun w _ hw ↦ Finsupp.notMem_support_iff.mp hw)]
    exact Finset.sum_congr rfl (fun w _ ↦ coeff_poleDiv hK z w)
  rw [hs _ Finset.subset_union_left, hs _ Finset.subset_union_right]
  calc
    _ ≤ _ := Finset.sum_le_sum (s:=S) (fun w _ ↦ hP w f)
    _ ≤ _ := by rw [sum_add_distrib, ← Finset.mul_sum]; linarith only [hR S]

/-- From a bounded monomial/pole bank and genus estimate: supply the entire
field-side record for the jet theorem. `tests` may be empty. -/
theorem jetField_of_bank [CharZero k] [Algebra.IsSeparable F K]
    (hF : IsFunctionField k F) (hK : IsFunctionField k K) (x : F)
    (hx : Transcendental k x) (hxg : k⟮x⟯ = ⊤) (tests : Finset (Place k K))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι F K) (E : Divisor k K)
    (hb : ∀w j, - E w ≤ w.ord (b j)) (B H : ℕ)
    (hd : Divisor.degree E ≤ (↑(B*H):ℤ)) (hg : genus k K ≤ B*H) :
    Nonempty (JetInterpolation.TC.JetField hK tests (2+2*B) H) := by
  classical
  obtain ⟨D,hD⟩ := exists_loss hF hK x hx hxg tests
  let r : Place k K→₀ℕ := ∑w∈tests, Finsupp.single w (Place.ramificationIdx F w-1)
  have hrapp {w : Place k K} (hw : w∈tests) : (r w:ℤ) = (Place.ramificationIdx F w:ℤ)-1 := by
    have hc : r w = Place.ramificationIdx F w - 1 := by
      simp only [r,Finsupp.finsetSum_apply,Finsupp.single_apply]
      rw [Finset.sum_eq_single_of_mem w hw]
      · simp
      · intro i _ h; simp [h]
    rw [hc,Nat.cast_sub (Place.ramificationIdx_pos F w),Nat.cast_one]
  have hr : (mass (Place k K) r:ℤ) ≤ 2*Divisor.degree E := by
    have hm : mass (Place k K) r = ∑w∈tests, (Place.ramificationIdx F w - 1) := by
      simp only [r, map_sum, mass, Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply]
    rw [hm, Nat.cast_sum]
    simpa only [Nat.cast_sub (Place.ramificationIdx_pos _ _),Nat.cast_one] using
      ramification_budget hF hK b E hb tests
  have hX : (↑((2+2*B)*H):ℤ) = 2*(H:ℤ)+2*(↑(B*H):ℤ) := by push_cast; ring
  refine ⟨D,r,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (mass (Place k K) r:ℤ) ≤ (↑((2+2*B)*H):ℤ) by
      rw [hX]; linarith only [hr,hd,Int.natCast_nonneg H])
  · exact hg.trans (Nat.mul_le_mul_right H (by omega))
  · intro f hf
    have h := height_from_pole_bound hK _ (ramification_budget hF hK b E hb) hD.poles f
    rw [hX]; linarith only [hf,h,hd]
  · intro w hw f hf
    rw [hrapp hw]; exact hD.regular w hw f hf
  · intro w hw f hf
    rw [hrapp hw,sub_add_cancel]
    exact hD.contact w hw f hf.ne'

/-- Rational-function base case, with the literal record consumed by the contact estimate. -/
theorem ratFunc_jetField [CharZero k] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
    (hK : IsFunctionField k K) (tests : Finset (Place k K))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι (RatFunc k) K) (E : Divisor k K)
    (hb : ∀w j, - E w ≤ w.ord (b j)) (B H : ℕ)
    (hd : Divisor.degree E ≤ (↑(B*H):ℤ)) (hg : genus k K ≤ B*H) :
    Nonempty (JetInterpolation.TC.JetField hK tests (2+2*B) H) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  exact jetField_of_bank ofRatFunc hK RatFunc.X RatFunc.transcendental_X RatFunc.adjoin_X
    tests b E hb B H hd hg

end Erdos104.PlaceBudget
