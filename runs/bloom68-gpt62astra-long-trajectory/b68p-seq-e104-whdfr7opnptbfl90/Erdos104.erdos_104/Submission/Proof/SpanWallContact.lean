import Submission.Proof.SpanWallInterpolation
import Submission.Proof.LocalDeriv

/-!
# A finite zero/contact test for a moving plane equation

A hit is a half-unit tick in the convention of `HeightReduction`. At a given
place the partner can change on *every* tick; overlapping hits are counted only
once. Local polynomial subtraction loses at most the **one** common coefficient
pole order. Globally we count the effective divisor of the evaluated section,
not just the positive orders of its underlying function (which would double
charge the places where a coefficient has a pole).
-/

namespace Audit104.SpanWall
noncomputable section
open Audit104.Height LocalDeriv
open scoped Classical
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem prec_add {P : Place k F} {t : ℤ} {a b : F}
    (ha : AtLeast P t a) (hb : AtLeast P t b) : AtLeast P t (a+b) := by
  rcases ha with rfl | ha
  · rwa [zero_add]
  rcases hb with rfl | hb
  · rw [add_zero]; exact Or.inr ha
  rcases eq_or_ne (a+b) 0 with h | h
  · exact Or.inl h
  · exact Or.inr ((le_min ha hb).trans (P.min_ord_le_ord_add h))

private theorem prec_sum {P : Place k F} {t : ℤ} {α : Type*} (s : Finset α) (f : α → F)
    (hf : ∀ i ∈ s, AtLeast P t (f i)) : AtLeast P t (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl (Finset.sum_empty)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact prec_add (hf _ (Finset.mem_insert_self ..)) (ih (fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)))

private theorem prec_mul {P : Place k F} {s t : ℤ} {a b : F}
    (ha : AtLeast P s a) (hb : AtLeast P t b) : AtLeast P (s+t) (a*b) := by
  rcases eq_or_ne a 0 with rfl | ha₀
  · exact Or.inl (zero_mul _)
  rcases eq_or_ne b 0 with rfl | hb₀
  · exact Or.inl (mul_zero _)
  exact Or.inr ((add_le_add (ha.resolve_left ha₀) (hb.resolve_left hb₀)).trans_eq (P.ord_mul ha₀ hb₀).symm)

private theorem prec_sub_mul {P : Place k F} {t : ℤ} {a b c d : F} (hc : c ∈ P.integers)
    (hb : b ∈ P.integers) (hac : AtLeast P t (a-c)) (hbd : AtLeast P t (b-d)) :
    AtLeast P t (a*b-c*d) := by
  rw [show a*b-c*d = (a-c)*b + c*(b-d) by ring]
  apply prec_add
  · simpa only [add_zero] using prec_mul hac (Or.inr (P.mem_integers_iff_ord_nonneg.mp hb) : AtLeast P 0 b)
  · simpa only [zero_add] using prec_mul (Or.inr (P.mem_integers_iff_ord_nonneg.mp hc) : AtLeast P 0 c) hbd

private theorem prec_sub_pow {P : Place k F} {t : ℤ} {a c : F} (ha : a ∈ P.integers)
    (hc : c ∈ P.integers) (hac : AtLeast P t (a-c)) (n : ℕ) : AtLeast P t (a^n-c^n) := by
  induction n with
  | zero => exact Or.inl (by simp)
  | succ n ih => simp only [pow_succ]; exact prec_sub_mul (P.integers.pow_mem hc n) ha ih hac

/-- Local affine subtraction with possibly nonintegral moving coefficients. Zero
coordinate differences (and zero evaluations) have unlimited precision. -/
theorem atPoint_sub_order {C : Div k F} {p : PlanePoly F} (hc : ∀ m, p.coeff m ∈ L C)
    {P : Place k F} {n : ℤ} {x y u v : F}
    (hx : x ∈ P.integers) (hy : y ∈ P.integers) (hu : u ∈ P.integers) (hv : v ∈ P.integers)
    (hxu : AtLeast P n (x-u)) (hyv : AtLeast P n (y-v)) :
    AtLeast P (n-C P) (atPoint p x y - atPoint p u v) := by
  rw [atPoint_sum, atPoint_sum, ← Finset.sum_sub_distrib]
  apply prec_sum
  intro m _
  rw [← mul_sub]
  have hm := hc m P
  have hc' : AtLeast P (-(C P : ℤ)) (p.coeff m) := Or.inr (by unfold Place.pole at hm; omega)
  have hd := prec_sub_mul (P.integers.pow_mem hu (m 0)) (P.integers.pow_mem hy (m 1))
    (prec_sub_pow hx hu hxu (m 0)) (prec_sub_pow hy hv hyv (m 1))
  simpa only [sub_eq_add_neg, add_comm n] using prec_mul hc' hd

/-- Translate the actual projective key into affine precision on an integral chart. -/
theorem prec_of_key {P : Place k F} {u x : F} (hx : x ∈ P.integers) (hu : u ∈ P.integers)
    {n : ℕ} (hn : 0 < n) (h : P.classKey n x = P.classKey n u) : AtLeast P n (x-u) := by
  rcases eq_or_ne x u with rfl | hne
  · exact Or.inl (sub_self _)
  have ht := (P.reduction_eq_iff_of_ne hn hne).mp ((P.classKey_eq_iff ..).mp h)
  have he := P.cast_contact_of_integral hne (P.mem_integers_iff_ord_nonneg.mp hx)
    (P.mem_integers_iff_ord_nonneg.mp hu)
  exact Or.inr (by omega)

variable [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F]

/-- Effective representative of `B + div(z)` for a nonzero section of `L B`. -/
def sectionDiv (B : Div k F) (z : F) : Div k F := (B - poleDiv k z) + poleDiv k z⁻¹

theorem degree_sectionDiv {B : Div k F} {z : F} (hz : z ∈ L B) : (sectionDiv B z).degree = B.degree := by
  have he : B - poleDiv k z + poleDiv k z = B := tsub_add_cancel_of_le (show poleDiv k z ≤ B from hz)
  have hh := congrArg Finsupp.degree he
  simpa only [sectionDiv, map_add, degree_poleDiv, height_inv] using hh

theorem cast_sectionDiv {B : Div k F} {z : F} (hz : z ∈ L B) (P : Place k F) :
    (sectionDiv B z P : ℤ) = B P + P.ord z := by
  have := hz P
  have := P.ord_eq_zeroOrder_sub_pole z
  simp only [sectionDiv, Finsupp.add_apply, Finsupp.tsub_apply, poleDiv_apply, P.pole_inv, Nat.cast_add]
  omega

omit [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] in
theorem sum_le_degree (B : Div k F) (S : Finset (Place k F)) : ∑ P ∈ S, B P ≤ B.degree := by
  rw [degree_eq_finsum, finsum_eq_sum_of_support_subset _ (s := S ∪ B.support)
    (fun i hi ↦ Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hi))]
  exact Finset.sum_le_sum_of_subset Finset.subset_union_left

variable {I : Type*}

/-- Half-tick zero test with a loss paid **once per place**, not once per partner
or per tick. `ticks P` can be any finite union of allocated hit intervals. -/
theorem force_of_affine_ticks {C : Div k F} {D : ℕ} {p : PlanePoly F} (hp : IsWall C D p)
    {X Y : I → F} (hz : ∀ i, atPoint p (X i) (Y i) = 0) (x y : F) (S : Finset (Place k F))
    (ticks : Place k F → Finset ℕ) (loss : Place k F → ℕ)
    (hit : ∀ P ∈ S, ∀ j ∈ ticks P, ∃ i,
      x ∈ P.integers ∧ y ∈ P.integers ∧ X i ∈ P.integers ∧ Y i ∈ P.integers ∧
      AtLeast P (↑(j/2+1) - loss P) (x-X i) ∧ AtLeast P (↑(j/2+1) - loss P) (y-Y i))
    (bill : 2*(C.degree + D*(pointDiv k x y).degree + ∑ P ∈ S, loss P) < ∑ P ∈ S, (ticks P).card) :
    atPoint p x y = 0 := by
  let z := atPoint p x y
  let B := C + D • pointDiv k x y
  have hB : z ∈ L B := atPoint_mem_L hp.degree_le hp.coeff_mem x y
  have hdeg : B.degree = C.degree + D*(pointDiv k x y).degree := by simp [B]
  by_contra hne
  have hcard (P : Place k F) (hP : P ∈ S) : (ticks P).card ≤ 2*(sectionDiv B z P + loss P) := by
    rw [← Finset.card_range (2*_)]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨i,hx,hy,hu,hv,hd,he⟩ := hit P hP j hj
    have h := atPoint_sub_order hp.coeff_mem hx hy hu hv hd he
    rw [hz i, sub_zero] at h
    have hlocal := h.resolve_left hne
    have hsec := cast_sectionDiv hB P
    have hle : C P ≤ B P := Nat.le_add_right ..
    apply Finset.mem_range.mpr
    change _ ≤ P.ord z at hlocal
    omega
  have hh := Finset.sum_le_sum hcard
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hh
  have hs := (sum_le_degree (sectionDiv B z) S).trans_eq (degree_sectionDiv hB)
  omega

/-- Unshifted concrete plane-contact endpoint. Both key equalities are for
**one sampled point** at that tick, not two unrelated coordinate witnesses. -/
theorem force_of_plane_hits {C : Div k F} {D : ℕ} {p : PlanePoly F} (hp : IsWall C D p)
    {X Y : I → F} (hz : ∀ i, atPoint p (X i) (Y i) = 0) (x y : F) (S : Finset (Place k F))
    (ticks : Place k F → Finset ℕ)
    (hit : ∀ P ∈ S, ∀ j ∈ ticks P, ∃ i,
      x ∈ P.integers ∧ y ∈ P.integers ∧ X i ∈ P.integers ∧ Y i ∈ P.integers ∧
      P.classKey (j/2+1) x = P.classKey (j/2+1) (X i) ∧
      P.classKey (j/2+1) y = P.classKey (j/2+1) (Y i))
    (bill : 2*(C.degree + D*(pointDiv k x y).degree) < ∑ P ∈ S, (ticks P).card) :
    atPoint p x y = 0 := by
  refine force_of_affine_ticks hp hz x y S ticks (fun _ ↦ 0) ?_ (by simpa using bill)
  intro P hP j hj
  obtain ⟨i,hx,hy,hu,hv,hk,hl⟩ := hit P hP j hj
  exact ⟨i,hx,hy,hu,hv,by simpa using prec_of_key hx hu (by omega) hk,
    by simpa using prec_of_key hy hv (by omega) hl⟩

end
end Audit104.SpanWall
