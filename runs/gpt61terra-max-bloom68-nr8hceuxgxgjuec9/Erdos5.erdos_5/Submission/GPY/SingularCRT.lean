import Submission.GPY.SingularLocal

/-!
# Finite Euler-product average over a complete CRT period

This file combines the local double count with the Chinese remainder theorem.
For any finite family of pairwise coprime moduli at least 2, the product of
the normalized local factors has *exact mean one* over all ordered tuples of
residue classes modulo the product of the moduli.

This is a finite, exact component of Gallagher's mean singular-series
argument.  It does **not** control the infinite-prime tail or the average over
short incomplete boxes, so it is not the full Gallagher theorem.
-/

open Finset
open scoped BigOperators Function

namespace GPY.SingularCRT

open GPY.SingularLocal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reduction modulo each of a finite family of positive moduli. -/
def residueMap (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (x : Fin (∏ i, q i)) : ∀ i, Fin (q i) :=
  fun i => ⟨x.val % q i, Nat.mod_lt _ (hq i)⟩

/-- The simultaneous reduction map is bijective by the finite CRT. -/
theorem residueMap_bijective (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j))) :
    Function.Bijective (residueMap q hq) := by
  classical
  apply (Fintype.bijective_iff_surjective_and_card _).2
  constructor
  · intro y
    let a : ι → ℕ := fun i => (y i).val
    have hq0 : ∀ i ∈ (Finset.univ : Finset ι), q i ≠ 0 := by
      intro i hi
      exact (hq i).ne'
    have hpair' : Set.Pairwise (↑(Finset.univ : Finset ι)) (Nat.Coprime on q) := by
      simpa only [Finset.coe_univ, Set.pairwise_univ, Function.onFun] using hpair
    let z := Nat.chineseRemainderOfFinset a q Finset.univ hq0 hpair'
    have hz : (z : ℕ) < ∏ i, q i :=
      Nat.chineseRemainderOfFinset_lt_prod a q hq0 hpair'
    refine ⟨⟨z, hz⟩, ?_⟩
    funext i
    apply Fin.ext
    change (z : ℕ) % q i = (y i).val
    apply Nat.mod_eq_of_modEq (z.property i (Finset.mem_univ i))
    exact (y i).isLt
  · simp only [Fintype.card_fin, Fintype.card_pi]

/-- The finite Chinese-remainder equivalence with its explicit forward map. -/
noncomputable def residueEquiv (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j))) :
    Fin (∏ i, q i) ≃ ∀ i, Fin (q i) :=
  Equiv.ofBijective (residueMap q hq) (residueMap_bijective q hq hpair)

/-- Apply the CRT to each coordinate of an ordered tuple, and interchange the
order of the modulus and tuple coordinates. -/
noncomputable def tupleResidueEquiv (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j))) (k : ℕ) :
    (Fin k → Fin (∏ i, q i)) ≃ (∀ i, Fin k → Fin (q i)) :=
  (Equiv.piCongrRight (fun _ : Fin k => residueEquiv q hq hpair)).trans
    (Equiv.piComm (fun (_ : Fin k) (i : ι) => Fin (q i)))

/-- The equivalence really is reduction modulo each of the moduli, coordinate
by coordinate. -/
theorem tupleResidueEquiv_apply (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (k : ℕ) (x : Fin k → Fin (∏ i, q i)) (i : ι) (j : Fin k) :
    tupleResidueEquiv q hq hpair k x i j =
      ⟨(x j).val % q i, Nat.mod_lt _ (hq i)⟩ := rfl

/-- Exact sum of a finite Euler product over a complete CRT period.  In the
prime case each local factor is the usual singular-series factor. -/
theorem complete_period_factor_sum (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j))) (k : ℕ) :
    (∑ x : Fin k → Fin (∏ i, q i),
      ∏ i, localFactor k (fun j =>
        (⟨(x j).val % q i, Nat.mod_lt _ (by have := hq i; omega)⟩ : Fin (q i)))) =
      ((∏ i, q i : ℕ) : ℝ) ^ k := by
  classical
  let hp : ∀ i, 0 < q i := fun i => by have := hq i; omega
  let e := tupleResidueEquiv q hp hpair k
  let F : (∀ i, Fin k → Fin (q i)) → ℝ := fun x =>
    ∏ i, localFactor k (x i)
  have hsum : (∑ x : Fin k → Fin (∏ i, q i), F (e x)) =
      ∑ y : ∀ i, Fin k → Fin (q i), F y := e.sum_comp F
  have hlocal : (∑ y : ∀ i, Fin k → Fin (q i), F y) =
      ∏ i, (q i : ℝ) ^ k := by
    simpa only [F, Fintype.card_fin] using
      (sum_independent_factors (fun i => Fin (q i)) k (fun i => by simpa using hq i))
  have hproduct : (∏ i, (q i : ℝ) ^ k) = ((∏ i, q i : ℕ) : ℝ) ^ k := by
    rw [Finset.prod_pow, Nat.cast_prod]
  calc
    _ = ∑ x : Fin k → Fin (∏ i, q i), F (e x) := by rfl
    _ = ∑ y : ∀ i, Fin k → Fin (q i), F y := hsum
    _ = ∏ i, (q i : ℝ) ^ k := hlocal
    _ = _ := hproduct

/-- The corresponding normalized mean is one. -/
theorem complete_period_factor_mean (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j))) (k : ℕ) :
    (∑ x : Fin k → Fin (∏ i, q i),
      ∏ i, localFactor k (fun j =>
        (⟨(x j).val % q i, Nat.mod_lt _ (by have := hq i; omega)⟩ : Fin (q i)))) /
      ((∏ i, q i : ℕ) : ℝ) ^ k = 1 := by
  rw [complete_period_factor_sum q hq hpair k]
  have hprod : 0 < ∏ i, q i := Finset.prod_pos (by intro i hi; have := hq i; omega)
  have hne : (((∏ i, q i : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (ne_of_gt hprod)
  exact div_self (pow_ne_zero _ hne)

#print axioms residueMap_bijective
#print axioms tupleResidueEquiv_apply
#print axioms complete_period_factor_sum
#print axioms complete_period_factor_mean

end GPY.SingularCRT
