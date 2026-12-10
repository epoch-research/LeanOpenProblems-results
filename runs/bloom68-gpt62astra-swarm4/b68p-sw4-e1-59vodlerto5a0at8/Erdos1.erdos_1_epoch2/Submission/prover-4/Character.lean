import FormalConjecturesUtil

/-! # Positive character coefficients and their divisibility criterion -/

open scoped BigOperators Matrix

namespace E1Counter

variable {L : ℕ}

/-- Choose nonzero integral coefficients whose `d`-normalized row is strictly
positive after multiplication by the unimodular matrix `U`. -/
theorem choose_character_coeffs (U : Matrix (Fin L) (Fin L) ℤ) (hU : IsUnit U.det)
    (d : Fin L → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ k : Fin L → ℤ, (∀ i, k i ≠ 0) ∧
      ∀ j, 0 < ∑ i, ((k i : ℝ) / (d i : ℝ)) * (U i j : ℝ) := by
  classical
  -- The column sums of the inverse form a row `u` satisfying `u U = 1ᵀ`.
  let u : Fin L → ℤ := (fun _ : Fin L => (1 : ℤ)) ᵥ* U⁻¹
  have hu : u ᵥ* U = fun _ => (1 : ℤ) := by
    simp only [u, Matrix.vecMul_vecMul, U.nonsing_inv_mul hU, Matrix.vecMul_one]
  let S (j : Fin L) := ∑ i, |U i j|
  let M : ℤ := 2 + ∑ j, S j
  have hS (j : Fin L) : 0 ≤ S j := Finset.sum_nonneg fun i _ => abs_nonneg (U i j)
  have hM : 2 ≤ M := by
    dsimp only [M]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => hS j)]
  let v (i : Fin L) := M * u i + 1
  have hv (i : Fin L) : v i ≠ 0 := by
    intro hi
    have hone : M ∣ (1 : ℤ) := ⟨-u i, by dsimp only [v] at hi; rw [mul_neg]; omega⟩
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hone
    omega
  have hpos (j : Fin L) : 0 < ∑ i, v i * U i j := by
    have hu' : ∑ i, u i * U i j = 1 := congrFun hu j
    calc
      0 < M + ∑ i, U i j := by
        have hj : S j ≤ ∑ r, S r := Finset.single_le_sum (fun r _ => hS r) (Finset.mem_univ j)
        have habs : |∑ i, U i j| ≤ S j := Finset.abs_sum_le_sum_abs _ _
        dsimp only [M]
        linarith [neg_le_abs (∑ i, U i j)]
      _ = ∑ i, v i * U i j := by
        simp only [v, add_mul, one_mul, mul_assoc, Finset.sum_add_distrib,
          ← Finset.mul_sum, hu', mul_one]
  refine ⟨fun i => (d i : ℤ) * v i, fun i => mul_ne_zero (Nat.cast_ne_zero.mpr (hd i).ne') (hv i), ?_⟩
  intro j
  have hdiv (i : Fin L) : (((d i : ℤ) * v i : ℤ) : ℝ) / (d i : ℝ) = (v i : ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hd i).ne')]
  simp only [hdiv]
  exact_mod_cast hpos j

/-- The integral character row with common modulus `∏ i, q i`. Its `i`-th
summand uses the product omitting `q i`, avoiding any integer division. -/
def charRow (U : Matrix (Fin L) (Fin L) ℤ) (k : Fin L → ℤ) (q : Fin L → ℕ)
    (j : Fin L) : ℤ :=
  ∑ i, k i * U i j * ((∏ h ∈ Finset.univ.erase i, q h : ℕ) : ℤ)

/-- Divisibility of the character value by the common modulus forces each
coordinate of `U.mulVec z` to vanish modulo its corresponding `q i`. -/
theorem dvd_mulVec_of_charRow_dvd (U : Matrix (Fin L) (Fin L) ℤ) (k : Fin L → ℤ)
    (q : Fin L → ℕ) (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (hcop : ∀ i, Nat.Coprime (q i) (k i).natAbs) (z : Fin L → ℤ)
    (hz : ((∏ i, q i : ℕ) : ℤ) ∣ ∑ j, charRow U k q j * z j) :
    ∀ i, (q i : ℤ) ∣ U.mulVec z i := by
  classical
  let Q (i : Fin L) := ∏ h ∈ Finset.univ.erase i, q h
  let A (i : Fin L) := (k i * (Q i : ℤ)) * U.mulVec z i
  have hdot : ∑ j, charRow U k q j * z j = ∑ i, A i := by
    simp only [charRow, A, Q, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hdot] at hz
  intro i
  have hp : q i ∣ ∏ h, q h := Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  have hsum := (Int.natCast_dvd_natCast.mpr hp).trans hz
  -- All summands except `A i` still contain the factor `q i`.
  have hother : (q i : ℤ) ∣ ∑ h ∈ Finset.univ.erase i, A h := by
    refine Finset.dvd_sum fun h hh => ?_
    have hq : q i ∣ Q h := Finset.dvd_prod_of_mem q
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hh).1.symm, Finset.mem_univ i⟩)
    exact ((Int.natCast_dvd_natCast.mpr hq).mul_left (k h)).mul_right _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsum
  have hi : (q i : ℤ) ∣ A i := (dvd_add_right hother).mp hsum
  -- Both the coefficient and the erased product are coprime to `q i`.
  have hk : IsCoprime (q i : ℤ) (k i) := Int.isCoprime_iff_nat_coprime.mpr (hcop i)
  have hQ : Nat.Coprime (q i) (Q i) := Nat.Coprime.prod_right fun h hh =>
    hpair (Finset.mem_erase.mp hh).1.symm
  exact (hk.mul_right hQ.isCoprime).dvd_of_dvd_mul_left hi

end E1Counter
