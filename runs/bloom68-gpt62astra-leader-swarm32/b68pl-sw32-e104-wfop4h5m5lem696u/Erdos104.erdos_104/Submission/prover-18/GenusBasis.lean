import Submission.CurveInterpolation

/-! A basis with bounded poles bounds the genus, without sheaf cohomology. -/
namespace Erdos104.FunctionHeight
open TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField
noncomputable section
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (hF : IsFunctionField k F)

/-- Over a finite extension of `k(t)` the intrinsic function-field predicate holds. -/
theorem ofRatFunc [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] : IsFunctionField k F :=
  isFunctionField_iff_functionField.mpr inferInstance

/-- A `k(x)`-basis of functions with common effective pole divisor at most `C` gives
`g ≤ deg C + 1 − [F:k(x)]`. One can certify the spanning basis by interpolation on a generic
fiber or on all the conjugate seed-tuples over `k(x)`. -/
theorem genus_le_of_basis [IsAlgClosed k] {ι : Type*} [Fintype ι] (x : F)
    (hx : Transcendental k x) (b : Module.Basis ι k⟮x⟯ F) (C : Divisor k F)
    (hb : ∀ i, poleDiv hF (b i) ≤ C) : (genus k F : ℤ) ≤ Divisor.degree C + 1 - height hF x := by
  classical
  have hfin := hF.finiteDimensional_adjoin hx
  have hpos : 0 < height hF x := by rw [height_eq_finrank hF hx]; exact_mod_cast Module.finrank_pos
  have hx0 : x ≠ 0 := fun e => hx (e ▸ isAlgebraic_zero)
  let z := Units.mk0 x hx0
  let u := fun i => Units.mk0 (b i) (b.ne_zero i)
  have hC i : Divisor.poles hF (u i) ≤ C := by
    simpa only [poleDiv, dif_neg (b.ne_zero i), u] using hb i
  have hdim : Fintype.card ι = Module.finrank k⟮x⟯ F := Module.finrank_eq_card_basis b |>.symm
  obtain ⟨c, hc⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hF (exactConstants (k:=k) (F:=F))
  let l := (c - Divisor.degree C).toNat
  have hdB : Divisor.degree (Divisor.poles hF z) = height hF x := by simp [height, poleDiv, hx0, z]
  have hd : Divisor.degree (l • Divisor.poles hF z + C) = (l : ℤ) * height hF x + Divisor.degree C := by
    simp [hdB]
  have hbig : c ≤ Divisor.degree (l • Divisor.poles hF z + C) := by
    rw [hd]; have hh := Int.self_le_toNat (c - Divisor.degree C)
    have := le_mul_of_one_le_right (Int.natCast_nonneg l) (show 1 ≤ height hF x by omega)
    dsimp [l] at *; omega
  have hl := Divisor.card_mul_succ_le_dim_nsmul_poles_add hF z hx u b.linearIndependent hC l
  have hl' : (height hF x) * ((l:ℤ)+1) ≤ Divisor.dim (l • Divisor.poles hF z + C) := by
    rw [hdim] at hl
    rw [height_eq_finrank hF hx]; exact_mod_cast hl
  rw [hc _ hbig, hd] at hl'
  linarith only [hl']

/-- A useful common-denominator certificate from a multidegree box of monomials. -/
theorem monomial_bound {ι : Type*} [Fintype ι] (s : ι → F) (d m : ι → ℕ)
    (hm : ∀ i, m i ≤ d i) : poleDiv hF (∏ i, s i ^ m i) ≤ ∑ i, d i • poleDiv hF (s i) := by
  classical
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi IH =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (poleDiv_mul_le hF _ _).trans <| add_le_add
      (by rw [poleDiv_pow]; exact nsmul_le_nsmul_left (poleDiv_nonneg hF _) (hm i)) IH

end
end Erdos104.FunctionHeight
