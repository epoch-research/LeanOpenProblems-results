import Mathlib

/-! # Finite rotation orbits, by three samples of a fractional linear function

The multiplier ring of a rational subspace in an algebraic field is a field. If the
pullbacks of the subspace by `(a+n)/(b+n)` have finite range, three of them agree.
Two differences of their normalized multipliers recover `b` in the multiplier field.
In the application `a` is the complex conjugate of a nonreal `b`, so each sample is
an actual rotation. No topology on rational subspaces and no differentiation is used.
-/
namespace HNFormal
open Set

section Algebra
variable {F : Type*} [Field F] [CharZero F]

/-- Pull a rational subspace back by multiplication by `u`. -/
def pull (u : F) (S : Submodule ℚ F) : Submodule ℚ F :=
  S.comap (Algebra.lmul ℚ F u)

@[simp] theorem mem_pull {u x : F} {S : Submodule ℚ F} : x ∈ pull u S ↔ u*x ∈ S := Iff.rfl

/-- The elements that multiply the subspace into itself form a rational subalgebra. -/
def multiplierAlgebra (S : Submodule ℚ F) : Subalgebra ℚ F where
  carrier := {a | ∀ x ∈ S, a*x ∈ S}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := fun ha hb x hx => by simpa [add_mul] using S.add_mem (ha x hx) (hb x hx)
  mul_mem' := fun ha hb x hx => by simpa [mul_assoc] using ha _ (hb x hx)
  algebraMap_mem' := fun r x hx => by simpa only [← Algebra.smul_def] using S.smul_mem r hx

/-- In an algebraic field the multiplier algebra is closed under inverse as well. -/
def multiplierField [Algebra.IsAlgebraic ℚ F] (S : Submodule ℚ F) : IntermediateField ℚ F :=
  subalgebraEquivIntermediateField (multiplierAlgebra S)

@[simp] theorem mem_multiplierField [Algebra.IsAlgebraic ℚ F] {S : Submodule ℚ F} {a : F} :
    a ∈ multiplierField S ↔ ∀ x ∈ S, a*x ∈ S := Iff.rfl

theorem ratio_mem_of_pull_eq [Algebra.IsAlgebraic ℚ F] {u v : F} {S : Submodule ℚ F}
    (hv : v ≠ 0) (he : pull u S = pull v S) : u/v ∈ multiplierField S := by
  intro x hx
  have hm : x/v ∈ pull v S := by simpa only [mem_pull, ← mul_div_assoc, mul_div_cancel_left₀ _ hv] using hx
  rw [← he] at hm
  simpa only [mem_pull, div_mul_eq_mul_div, mul_div_assoc'] using hm

/-- Two samples of a nonzero `c/(b+n)`, known to lie in a subfield, recover its pole. -/
private theorem pole_of_two (K : IntermediateField ℚ F) (b c : F) (i j : ℕ)
    (hc : c ≠ 0) (hij : i ≠ j) (hi : c/(b+i) ∈ K) (hj : c/(b+j) ∈ K) : b ∈ K := by
  have hi' : (b+i)/c ∈ K := by simpa only [inv_div] using K.inv_mem hi
  have hj' : (b+j)/c ∈ K := by simpa only [inv_div] using K.inv_mem hj
  have hsub : ((i:F)-j)/c ∈ K := by
    convert K.sub_mem hi' hj' using 1
    ring
  have hd : (i:F)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  have hci : c ∈ K := by
    convert K.div_mem (K.sub_mem (K.natCast_mem i) (K.natCast_mem j)) hsub using 1
    field_simp
  simpa [hc] using K.sub_mem (K.mul_mem hi' hci) (K.natCast_mem i)

/-- Finite range supplies three strictly ordered parameters with the very same value. -/
private theorem three_samples {Y : Type*} (T : ℕ → Y) (h : (range T).Finite) :
    ∃ i j k : ℕ, i < j ∧ j < k ∧ T i = T k ∧ T j = T k := by
  have := h.to_subtype
  obtain ⟨y,hy⟩ := Finite.exists_infinite_fiber (rangeFactorization T)
  let s := rangeFactorization T ⁻¹' {y}
  have hs : s.Infinite := infinite_coe_iff.mp hy
  obtain ⟨i,hi,-⟩ := hs.exists_gt 0
  obtain ⟨j,hj,hij⟩ := hs.exists_gt i
  obtain ⟨k,hk,hjk⟩ := hs.exists_gt j
  change rangeFactorization T i = y at hi
  change rangeFactorization T j = y at hj
  change rangeFactorization T k = y at hk
  exact ⟨i,j,k,hij,hjk,congrArg Subtype.val (hi.trans hk.symm),
    congrArg Subtype.val (hj.trans hk.symm)⟩

/-- Finite orbit along a nonconstant fractional linear family forces its pole to
preserve the rational subspace. -/
theorem multiplier_of_finite_range [Algebra.IsAlgebraic ℚ F] (S : Submodule ℚ F)
    (a b : F) (hab : a ≠ b) (ha : ∀ n : ℕ, a+n ≠ 0) (hb : ∀ n : ℕ, b+n ≠ 0)
    (hfin : (range fun n : ℕ => pull ((a+n)/(b+n)) S).Finite) : b ∈ multiplierField S := by
  let u (n : ℕ) : F := (a+n)/(b+n)
  obtain ⟨i,j,k,hij,hjk,hik,hjk'⟩ := three_samples (fun n => pull (u n) S) hfin
  have huk : u k ≠ 0 := div_ne_zero (ha k) (hb k)
  let c : F := (a-b)/(a+k)
  have hc : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) (ha k)
  apply pole_of_two (multiplierField S) b c i j hc hij.ne
  · have h := ratio_mem_of_pull_eq huk hik
    have hd : (k:F)-i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (hij.trans hjk).ne')
    convert (multiplierField S).div_mem ((multiplierField S).sub_mem h (multiplierField S).one_mem)
      ((multiplierField S).sub_mem ((multiplierField S).natCast_mem k) ((multiplierField S).natCast_mem i)) using 1
    dsimp [u,c]; field_simp [ha k, hb k, hb i, hd]; ring
  · have hd : (k:F)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk.ne')
    have h' := ratio_mem_of_pull_eq huk hjk'
    convert (multiplierField S).div_mem ((multiplierField S).sub_mem h' (multiplierField S).one_mem)
      ((multiplierField S).sub_mem ((multiplierField S).natCast_mem k) ((multiplierField S).natCast_mem j)) using 1
    dsimp [u,c]; field_simp [ha k, hb k, hb j, hd]; ring

end Algebra
end HNFormal
