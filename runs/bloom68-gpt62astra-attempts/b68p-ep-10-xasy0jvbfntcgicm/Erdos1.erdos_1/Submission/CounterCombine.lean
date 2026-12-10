import Submission.CounterCore

namespace Erdos1.Counter

/-- Combine carry blocks at pairwise coprime moduli using independent outer weights. -/
theorem combine {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (w : ι → ℤ) (hw : Independent w) (q : ι → ℕ) (hq : ∀ i, q i ≠ 0)
    (hp : Pairwise fun i j => Nat.Coprime (q i) (q j))
    (hc : ∀ i, Nat.Coprime (q i) (w i).natAbs)
    (b : (i : ι) → κ i → ℤ) (hb : ∀ i, Carry (q i : ℤ) (b i)) :
    Independent (fun p : Sigma κ => (w p.1 * (((∏ i, q i) / q p.1 : ℕ) : ℤ)) * b p.1 p.2) := by
  classical
  intro e he hrel
  let Q := ∏ i, q i
  let P (i : ι) := ∏ j ∈ Finset.univ.erase i, q j
  have hprod (i : ι) : P i * q i = Q := Finset.prod_erase_mul _ q (Finset.mem_univ i)
  have hquot (i : ι) : (∏ j, q j) / q i = P i := by
    change Q / q i = P i
    rw [← hprod i, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (hq i))]

  let D (i : ι) := ∑ j, e ⟨i, j⟩ * b i j
  let T (i : ι) := (w i * (P i : ℤ)) * D i
  have hsum : ∑ i, T i = 0 := by
    rw [Fintype.sum_sigma] at hrel
    simpa only [T, D, hquot, Finset.mul_sum, mul_left_comm] using hrel

  -- Modulo q i only the i-th summand survives, with a coprime coefficient.
  have hdvd (i : ι) : (q i : ℤ) ∣ D i := by
    have hoff : (q i : ℤ) ∣ ∑ j ∈ Finset.univ.erase i, T j := by
      apply Finset.dvd_sum
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hP : q i ∣ P j :=
        Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hP) _) _
    have hdiag : (q i : ℤ) ∣ T i := by
      apply (dvd_add_left hoff).mp
      rw [Finset.add_sum_erase _ T (Finset.mem_univ i), hsum]
      exact dvd_zero _
    have hcopP : Nat.Coprime (q i) (P i) :=
      Nat.Coprime.prod_right (fun j hj => hp (Finset.ne_of_mem_erase hj).symm)
    have hcopw : IsCoprime (q i : ℤ) (w i) := Int.isCoprime_iff_nat_coprime.mpr (hc i)
    exact (hcopw.mul_right hcopP.isCoprime).dvd_of_dvd_mul_left hdiag

  choose z hz hD hzero using fun i => hb i (fun j => e ⟨i, j⟩) (fun j => he ⟨i, j⟩) (hdvd i)
  -- After lifting, each summand has the common factor Q = P i * q i.
  have hscaled : (Q : ℤ) * (∑ i, z i * w i) = 0 := calc
    _ = ∑ i, T i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [T, D]
      rw [← hprod i, Nat.cast_mul, hD i]
      ring
    _ = 0 := hsum
  have hQ : (Q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hq i)
  have hzall := hw z hz ((mul_eq_zero.mp hscaled).resolve_left hQ)
  rintro ⟨i, j⟩
  exact hzero i (hzall i) j

end Erdos1.Counter
