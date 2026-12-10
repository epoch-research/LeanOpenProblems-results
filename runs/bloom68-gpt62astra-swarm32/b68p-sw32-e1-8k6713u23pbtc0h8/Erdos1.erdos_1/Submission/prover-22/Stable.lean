import FormalConjecturesUtil

/-!
# Bounded integer perturbations of an admissible lattice

An integral left-invertible-over-ℚ matrix controls every fixed integral linear
error term in terms of the same maximum norm. This estimate shows that adding
a bounded perturbation to a dilated lattice can cost only a constant additive
amount in the dilation parameter needed to guarantee a prescribed minimum.
-/

namespace ErdosOne

open Matrix BigOperators

/-- Sup norm of a linear error in terms of any collection of full-rank rows.
The statement in terms of a common upper bound `u` avoids a nonempty-index
assumption when taking the maximum over rows. -/
theorem matrix_error_bound {R D : Type*} [Fintype R] [Fintype D] [DecidableEq D]
    (A E : Matrix R D ℤ) (sel : D → R)
    (hdet : (A.submatrix sel id).det ≠ 0) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ (z : D → ℤ) (u : ℤ), 0 ≤ u →
      (∀ i, |(A *ᵥ z) i| ≤ u) → ∀ i, |(E *ᵥ z) i| ≤ C * u := by
  classical
  let L := A.submatrix sel id
  let F := E * L.adjugate
  let c : R → ℤ := fun i ↦ ∑ j, |F i j|
  have hc (i) : 0 ≤ c i := Finset.sum_nonneg (fun j _ ↦ abs_nonneg _)
  refine ⟨∑ i, c i, Finset.sum_nonneg (fun i _ ↦ hc i), ?_⟩
  intro z u hu hz i
  have hF : F *ᵥ (L *ᵥ z) = L.det • (E *ᵥ z) := by
    simp only [F, mulVec_mulVec, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_mulVec]
  have hFi : (F *ᵥ (L *ᵥ z)) i = L.det * (E *ᵥ z) i := congrFun hF i
  have hLd : 1 ≤ |L.det| := Int.one_le_abs hdet
  calc |(E *ᵥ z) i| ≤ |L.det| * |(E *ᵥ z) i| :=
          le_mul_of_one_le_left (abs_nonneg _) hLd
       _ = |(F *ᵥ (L *ᵥ z)) i| := by rw [hFi, abs_mul]
       _ ≤ ∑ j, |F i j * (L *ᵥ z) j| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ j, |F i j| * u := by
          refine Finset.sum_le_sum (fun j _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hz (sel j)) (abs_nonneg _)
       _ = c i * u := (Finset.sum_mul ..).symm
       _ ≤ (∑ i, c i) * u :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hc j) (Finset.mem_univ i)) hu

/-- If every nonzero `z` has a coordinate `|(A *ᵥ z) i| ≥ t`, then at dilation
`s ≥ C` a fixed perturbation of `s • A` has minimum at least `(s-C)*t`.
Here `C` is a nonnegative integer depending only on `A`, `E` and the row minor. -/
theorem bounded_perturbation_min {R D : Type*} [Fintype R] [Fintype D] [DecidableEq D]
    (A E : Matrix R D ℤ) (sel : D → R) (hdet : (A.submatrix sel id).det ≠ 0)
    (t : ℤ) (hmin : ∀ z : D → ℤ, z ≠ 0 → ∃ i, t ≤ |(A *ᵥ z) i|) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ s : ℤ, C ≤ s → ∀ z : D → ℤ, z ≠ 0 →
      ∃ i, (s - C)*t ≤ |((s • A + E) *ᵥ z) i| := by
  obtain ⟨C, hC0, hC⟩ := matrix_error_bound A E sel hdet
  refine ⟨C, hC0, ?_⟩
  intro s hs z hz
  obtain ⟨i, hi⟩ := hmin z hz
  let : Nonempty R := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_max (fun a ↦ |(A *ᵥ z) a|)
  refine ⟨j, ?_⟩
  have hEj := hC z _ (abs_nonneg _) hj j
  have hsj : s * |(A *ᵥ z) j| ≤ |s * (A *ᵥ z) j + (E *ᵥ z) j| + |(E *ᵥ z) j| := by
    calc s * |(A *ᵥ z) j| = |s * (A *ᵥ z) j| := by rw [abs_mul, abs_of_nonneg (hC0.trans hs)]
         _ ≤ _ := by simpa only [add_neg_cancel_right, abs_neg] using
                       abs_add_le (s * (A *ᵥ z) j + (E *ᵥ z) j) (-(E *ᵥ z) j)
  rw [add_mulVec, smul_mulVec]
  change _ ≤ |s * (A *ᵥ z) j + (E *ᵥ z) j|
  calc (s-C)*t ≤ (s-C) * |(A *ᵥ z) j| := mul_le_mul_of_nonneg_left (hi.trans (hj i)) (sub_nonneg.mpr hs)
       _ ≤ _ := by rw [sub_mul]; linarith

/-- Specialized short-vector estimate for the augmented matrix with last row
negative the sum of the other rows. -/
theorem stable_snoc {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (hdet : M.det ≠ 0)
    (hslab : ∀ z : Fin d → ℤ, (∀ i, |(M *ᵥ z) i| < 2) →
      |∑ i, (M *ᵥ z) i| < 2 → z = 0)
    (E : Matrix (Fin (d+1)) (Fin d) ℤ) :
    let P : Matrix (Fin (d+1)) (Fin d) ℤ := Fin.snoc M (fun j ↦ -∑ i, M i j)
    ∃ T : ℕ, ∀ (k : ℕ) (z : Fin d → ℤ),
      (∀ i, |((((2 ^ k + T : ℕ) : ℤ) • P + E) *ᵥ z) i| < 2 ^ (k+1)) → z = 0 := by
  classical
  dsimp only
  let P : Matrix (Fin (d+1)) (Fin d) ℤ := Fin.snoc M (fun j ↦ -∑ i, M i j)
  have hc (i : Fin d) : P i.castSucc = M i := @Fin.snoc_castSucc d (fun _ => Fin d → ℤ) _ M i
  have hend : P (Fin.last d) = (fun j ↦ -∑ i, M i j) := @Fin.snoc_last d (fun _ => Fin d → ℤ) _ M
  have hm : P.submatrix Fin.castSucc id = M := by
    ext i j
    exact congrFun (hc i) j
  have hmin (z : Fin d → ℤ) (hz : z ≠ 0) : ∃ i, 2 ≤ |(P *ᵥ z) i| := by
    by_contra! hn
    apply hz
    apply hslab
    · intro i
      simpa only [mulVec, hc] using hn i.castSucc
    · have hl : (P *ᵥ z) (Fin.last d) = -∑ i, (M *ᵥ z) i := by
        simp only [mulVec, dotProduct, hend, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
      simpa only [hl, abs_neg] using hn (Fin.last d)
  obtain ⟨C, hC, h⟩ := bounded_perturbation_min P E Fin.castSucc (by rwa [hm]) 2 hmin
  refine ⟨C.toNat, ?_⟩
  intro k z hz
  by_contra hn
  let s : ℤ := (2 ^ k + C.toNat : ℕ)
  have hs : s = (2:ℤ)^k + C := by simp [s, Int.toNat_of_nonneg hC]
  have hp : (0:ℤ) ≤ 2^k := by positivity
  obtain ⟨i, hi⟩ := h s (by omega) z hn
  have hh := hz i
  change |((s • P + E) *ᵥ z) i| < _ at hh
  rw [pow_succ] at hh
  have hh2 : s - C = (2:ℤ)^k := by omega
  rw [hh2] at hi
  omega

end ErdosOne
