import Submission.AuxDefs

/-! Denominator clearing and the lattice minimum of the perturbed columns. -/

namespace DSS.Realization

open Matrix

variable {n : ℕ}

/-- The real matrix obtained by adjoining the negative sum of the rows. -/
noncomputable def realBal (D : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin (n+1)) (Fin n) ℝ :=
  of fun i j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun k ↦ (D k j : ℝ)) (-∑ k, (D k j : ℝ)) i

@[simp] theorem realBal_castSucc (D : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    realBal D i.castSucc j = D i j := by simp [realBal]

@[simp] theorem realBal_last (D : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) :
    realBal D (Fin.last n) j = -∑ k, (D k j : ℝ) := by simp [realBal]

/-- Clear the entries of `D` simultaneously, retaining the scalar in the real comparison. -/
theorem clearDenom (D : Matrix (Fin n) (Fin n) ℚ) (hd : D.det ≠ 0) :
    ∃ (h : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), 0 < h ∧ A.det ≠ 0 ∧
      ∀ i j, (A i j : ℝ) = (h : ℝ) * (D i j : ℝ) := by
  classical
  let d (p : Fin n × Fin n) := (D p.1 p.2).den
  let h := ∏ p, d p
  have hh : 0 < h := Finset.prod_pos fun p _ ↦ (D p.1 p.2).den_pos
  have hf (i j : Fin n) : ∃ a : ℤ, (a : ℚ) = (h : ℚ) * D i j := by
    have hdiv : d (i, j) ∣ h := Finset.dvd_prod_of_mem d (Finset.mem_univ (i, j))
    obtain ⟨k, hk⟩ := hdiv
    change h = (D i j).den * k at hk
    refine ⟨(D i j).num * (k : ℤ), ?_⟩
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose A hA using hf
  have heq : (Int.castRingHom ℚ).mapMatrix (of A) = (h : ℚ) • D := by
    ext i j
    exact hA i j
  have heqd := (Int.castRingHom ℚ).map_det (of A)
  rw [heq, det_smul] at heqd
  refine ⟨h, of A, hh, ?_, fun i j ↦ ?_⟩
  · intro hz
    rw [hz, map_zero] at heqd
    exact (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hh.ne')) hd) heqd.symm
  · change (A i j : ℝ) = _
    exact_mod_cast hA i j

/-- Extend scalars after balancing and perturbing. -/
theorem perturbed_real {D : Matrix (Fin n) (Fin n) ℚ} {h : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ i j, (A i j : ℝ) = (h : ℝ) * (D i j : ℝ))
    (E : Matrix (Fin (n+1)) (Fin n) ℤ) (t : ℤ) :
    (t • bal A + E).map (Int.castRingHom ℝ) =
      ((t : ℝ) * (h : ℝ)) • realBal D + E.map (Int.castRingHom ℝ) := by
  ext i j
  induction i using Fin.lastCases with
  | last => simp [bal, zsmul_eq_mul, hA, Finset.mul_sum, mul_assoc]
  | cast i => simp [bal, zsmul_eq_mul, hA, mul_assoc]

private theorem top_mulVec (D : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℝ) (i : Fin n) :
    (realBal D *ᵥ x) i.castSucc = (D.map (Rat.castHom ℝ) *ᵥ x) i := by
  simp [mulVec, dotProduct]

private theorem last_mulVec (D : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℝ) :
    (realBal D *ᵥ x) (Fin.last n) = -∑ i, (D.map (Rat.castHom ℝ) *ᵥ x) i := by
  simp [mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_comm

private theorem real_mulVec_cast (D : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℤ) (i : Fin n) :
    (D.map (Rat.castHom ℝ) *ᵥ (fun j ↦ (z j : ℝ))) i =
      ((D *ᵥ (fun j ↦ (z j : ℚ))) i : ℝ) := by
  simp [mulVec, dotProduct]

private theorem slab_norm (D : Matrix (Fin n) (Fin n) ℚ) (hs : Slab D)
    (z : Fin n → ℤ) (hz : z ≠ 0) : 1 ≤ ‖realBal D *ᵥ (fun j ↦ (z j : ℝ))‖ := by
  by_contra! hsmall
  have hcoords := (pi_norm_lt_iff zero_lt_one).mp hsmall
  apply hz
  apply hs z
  · intro i
    have hi := hcoords i.castSucc
    rw [Real.norm_eq_abs, top_mulVec, real_mulVec_cast] at hi
    exact_mod_cast hi
  · have hi := hcoords (Fin.last n)
    simp only [Real.norm_eq_abs, last_mulVec, abs_neg, real_mulVec_cast, ← Rat.cast_sum] at hi
    exact_mod_cast hi

open scoped Matrix.Norms.Operator in
/-- The inverse on the first `n` coordinates bounds any fixed error operator. -/
private theorem bound_error (D : Matrix (Fin n) (Fin n) ℚ) (hd : D.det ≠ 0)
    (F : Matrix (Fin (n+1)) (Fin n) ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fin n → ℝ, ‖F *ᵥ x‖ ≤ K * ‖realBal D *ᵥ x‖ := by
  let G := (Rat.castHom ℝ).mapMatrix D
  have hdet : IsUnit G.det := by
    rw [isUnit_iff_ne_zero, ← RingHom.map_det]
    change (D.det : ℝ) ≠ 0
    exact_mod_cast hd
  let L := F * G⁻¹
  have hLG : L * G = F := G.nonsing_inv_mul_cancel_right F hdet
  refine ⟨‖L‖, norm_nonneg _, fun x ↦ ?_⟩
  calc
    ‖F *ᵥ x‖ = ‖L *ᵥ (G *ᵥ x)‖ := by rw [mulVec_mulVec, hLG]
    _ ≤ _ := L.linfty_opNorm_mulVec _
    _ ≤ _ := mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i ↦ (top_mulVec D x i) ▸ norm_le_pi_norm (realBal D *ᵥ x) i.castSucc) (norm_nonneg _)

/-- Once `th ≥ q + K`, the image of the integer columns misses the open `q`-cube off zero. -/
theorem latticeMin (D : Matrix (Fin n) (Fin n) ℚ) (hd : D.det ≠ 0) (hs : Slab D)
    {h : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ i j, (A i j : ℝ) = (h : ℝ) * (D i j : ℝ))
    (E : Matrix (Fin (n+1)) (Fin n) ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) (t : ℤ), 0 < q → (q : ℝ) + K ≤ (t : ℝ) * h →
      ∀ z : Fin n → ℤ, (∀ i, |((t • bal A + E) *ᵥ z) i| < (q : ℤ)) → z = 0 := by
  obtain ⟨K, hK, hbound⟩ := bound_error D hd (E.map (Int.castRingHom ℝ))
  refine ⟨K, hK, fun q t hq ht z hsmall ↦ ?_⟩
  by_contra hz
  let x : Fin n → ℝ := fun j ↦ z j
  let y := realBal D *ᵥ x
  let w := E.map (Int.castRingHom ℝ) *ᵥ x
  let s := (t : ℝ) * (h : ℝ)
  have hy : 1 ≤ ‖y‖ := slab_norm D hs z hz
  have hw : ‖w‖ ≤ K * ‖y‖ := hbound x
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsn : 0 ≤ s := (add_nonneg hqr.le hK).trans ht
  have hC : (s • y + w) = (fun i ↦ (((t • bal A + E) *ᵥ z) i : ℝ)) := by
    calc
      _ = (t • bal A + E).map (Int.castRingHom ℝ) *ᵥ x := by
        rw [perturbed_real hA, add_mulVec, smul_mulVec]
      _ = _ := funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec _ _ i).symm
  have hc : ‖s • y + w‖ < (q : ℝ) := by
    rw [hC, pi_norm_lt_iff hqr]
    intro i
    rw [Real.norm_eq_abs]
    exact_mod_cast hsmall i
  have htri := norm_sub_le (s • y + w) w
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn] at htri
  have hsK : (q : ℝ) ≤ s - K := by change (q : ℝ) + K ≤ s at ht; linarith
  nlinarith [mul_le_mul_of_nonneg_right hsK (norm_nonneg y),
    mul_le_mul_of_nonneg_left hy hqr.le]

end DSS.Realization
