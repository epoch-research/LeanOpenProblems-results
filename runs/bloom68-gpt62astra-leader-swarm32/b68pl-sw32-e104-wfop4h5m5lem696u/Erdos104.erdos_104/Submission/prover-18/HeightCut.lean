import FormalConjecturesUtil

/-!
# Small-height fields in an arbitrarily ordered height range

This applies, for example, to an ultraproduct of function fields equipped with
unscaled nonnegative degree heights. Only doubling under squaring is required.
A field element algebraic over the height-o(H) cut lies in that cut. No
Noetherian or completeness assumption is needed for the underlying ordered group.
-/

namespace Erdos104.HeightCut

open Finset Polynomial

variable {K G : Type*} [Field K] [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Elementary logarithmic height axioms (the trivial-height constants are not specified). -/
structure Rules (h : K → G) : Prop where
  nonneg (a : K) : 0 ≤ h a
  zero_eq : h 0 = 0
  one_eq : h 1 = 0
  add_le (a b : K) : h (a+b) ≤ h a + h b
  mul_le (a b : K) : h (a*b) ≤ h a + h b
  inv_eq (a : K) : h a⁻¹ = h a
  neg_eq (a : K) : h (-a) = h a
  sq_eq (a : K) : h (a^2) = 2 • h a

/-- External smallness relative to `H`, tested at all standard natural multiples. -/
def Tiny (H a : G) : Prop := ∀ n : ℕ, n • a ≤ H

lemma tiny_mono {H a b : G} (hab : a ≤ b) (hb : Tiny H b) : Tiny H a :=
  fun n ↦ (nsmul_le_nsmul_right hab n).trans (hb n)

lemma tiny_add {H a b : G} (ha : Tiny H a) (hb : Tiny H b) : Tiny H (a+b) := by
  intro n
  rcases le_total a b with h | h
  · calc n • (a+b) ≤ n • (2 • b) := nsmul_le_nsmul_right (by rw [two_nsmul]; gcongr) n
         _ = (2*n) • b := (mul_nsmul ..).symm
         _ ≤ H := hb _
  · calc n • (a+b) ≤ n • (2 • a) := nsmul_le_nsmul_right (by rw [two_nsmul]; gcongr) n
         _ = (2*n) • a := (mul_nsmul ..).symm
         _ ≤ H := ha _

lemma tiny_sum {ι : Type*} {H : G} (hH : 0 ≤ H) {s : Finset ι} {c : ι → G}
    (hc : ∀ i∈s, Tiny H (c i)) : Tiny H (∑ i∈s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Tiny,hH]
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    exact tiny_add (hc _ (mem_insert_self ..)) (ih fun i hi ↦ hc i (mem_insert_of_mem hi))

/-- Subfield cut of elements of height `o(H)`. -/
def small {h : K → G} (R : Rules h) (H : G) (hH : 0 ≤ H) : Subfield K where
  carrier := {a | Tiny H (h a)}
  add_mem' := fun {a b} ha hb ↦ tiny_mono (R.add_le ..) (tiny_add ha hb)
  mul_mem' := fun {a b} ha hb ↦ tiny_mono (R.mul_le ..) (tiny_add ha hb)
  one_mem' := by simp [Tiny, R.one_eq,hH]
  zero_mem' := by simp [Tiny, R.zero_eq,hH]
  inv_mem' := by intro a ha; change Tiny H (h a⁻¹); simpa [R.inv_eq] using ha
  neg_mem' := by intro a ha; change Tiny H (h (-a)); simpa [R.neg_eq] using ha

@[simp] lemma mem_small {h : K → G} {R : Rules h} {H : G} {hH : 0 ≤ H} {x : K} :
    x ∈ small R H hH ↔ Tiny H (h x) := Iff.rfl

private lemma height_sum_le {h : K → G} (R : Rules h) {ι : Type*} (s : Finset ι) (f : ι → K) :
    h (∑ i∈s, f i) ≤ ∑ i∈s, h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [R.zero_eq]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (R.add_le ..).trans (add_le_add_right ih _)

private lemma height_pow_le {h : K → G} (R : Rules h) (x : K) (i : ℕ) : h (x^i) ≤ i • h x := by
  induction i with
  | zero => simp [R.one_eq]
  | succ i ih =>
    rw [pow_succ, succ_nsmul]
    exact (R.mul_le ..).trans (add_le_add_left ih _)

omit [IsOrderedAddMonoid G] in
private lemma height_two_pow {h : K → G} (R : Rules h) (x : K) (m : ℕ) :
    h (x^(2^m : ℕ)) = (2^m : ℕ) • h x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ 2 m, pow_mul, R.sq_eq,ih,mul_nsmul]

/-- Absorption: a single power `x^(2^m)` reduces into the low powers spanning
`F[x]`.  Take `m` at least the sum of their exponents. -/
theorem finite_bound {h : K → G} (R : Rules h) (F : Subfield K) (x : K)
    (hx : IsAlgebraic F x) : ∃ d : ℕ, ∃ c : ℕ → F, h x ≤ ∑ i∈range d, h (c i : K) := by
  let P := minpoly F x
  let D := P.natDegree
  let m := ∑ i∈range D, i
  let N := 2^m
  let r : F[X] := X^N %ₘ P
  have hr : r.natDegree < D := natDegree_modByMonic_lt _ (minpoly.monic hx.isIntegral)
    (minpoly.ne_one F x)
  let d := r.natDegree + 1
  have hre : r.aeval x = x ^ N := by
    simp [r,P,minpoly.aeval_modByMonic_minpoly]
  have hsum : x^N = ∑ i∈range d, (r.coeff i : K)*x^i := by
    rw [← hre, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    rfl
  have hN : N • h x ≤ (∑ i∈range d, h (r.coeff i : K)) + (∑ i∈range d, i) • h x := by
    calc N • h x = h (x^N) := (height_two_pow R x m).symm
         _ = h (∑ i∈range d, (r.coeff i : K)*x^i) := congrArg h hsum
         _ ≤ _ := height_sum_le R _ _
         _ ≤ ∑ i∈range d, (h (r.coeff i : K) + i • h x) := by
            exact sum_le_sum (fun i _ ↦ (R.mul_le ..).trans (add_le_add_right (height_pow_le R x i) _))
         _ = _ := by rw [sum_add_distrib, sum_smul]
  have hd : d ≤ D := hr
  have hp : (∑ i∈range d, i) ≤ m := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono hd) (by simp)
  have hn : 1 + ∑ i∈range d, i ≤ N := by have := Nat.lt_two_pow_self (n:=m); dsimp [N]; omega
  have hle := (nsmul_le_nsmul_left (R.nonneg x) hn).trans hN
  rw [add_nsmul,one_nsmul] at hle
  exact ⟨d,r.coeff, le_of_add_le_add_right hle⟩

/-- The small-height subfield is relatively algebraically closed in the whole field. -/
theorem mem_of_algebraic {h : K → G} (R : Rules h) (H : G) (hH : 0 ≤ H) {x : K}
    (hx : IsAlgebraic (small R H hH) x) : x ∈ small R H hH := by
  obtain ⟨d,c,hc⟩ := finite_bound R _ x hx
  exact tiny_mono hc (tiny_sum hH (fun i _ ↦ (c i).prop))

end Erdos104.HeightCut
