import Submission.Framework
import Submission.TransferApprox

/-! # Integer digits from a guarded frame

The height hypothesis identifies the limiting normal (a row of the adjugate).
Expand the frame a little, creating an open row-sum certificate of admissibility
while retaining the strict bound on that row. Use a primitive approximation in
this open set; the quotient-ring lifting lemma is what rules out **all** short
integer relations. -/

namespace Guarded

open Filter Matrix Topology

namespace Transfer

variable {n : ℕ}

/-- Because the height is concentrated in one column, the corresponding adjugate
row is constant. -/
private theorem adjugate_row_of_height (M : Matrix (Fin n) (Fin n) ℚ) (p : Fin n) (h : ℚ)
    (hh : Height M p h) (hhp : 0 < h) (i : Fin n) : M.adjugate p i = M.det / h := by
  have hrow : (1 : Fin n → ℚ) ᵥ* M = Pi.single p h := by
    funext j
    simpa [vecMul, dotProduct, Pi.single_apply] using hh j
  have heq := congrArg (· ᵥ* M.adjugate) hrow
  simp only [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, single_vecMul] at heq
  apply (eq_div_iff hhp.ne').mpr
  simpa [Pi.smul_apply, smul_eq_mul, mul_comm, Matrix.row] using (congrFun heq i).symm

/-- The second inequality transfers cube admissibility by comparison to the old
frame, without requiring strict admissibility of that original frame. -/
private def fit (M : Matrix (Fin n) (Fin n) ℚ) (p : Fin n) (e : ℚ) :
    Set (Matrix (Fin n) (Fin n) ℚ) :=
  {A | ∀ i, |A.adjugate p i| < e ∧ (∑ j, |(M * A.adjugate) i j|) < |A.det|}

private theorem fit_isOpen (M : Matrix (Fin n) (Fin n) ℚ) (p : Fin n) (e : ℚ) :
    IsOpen (fit M p e) := by
  rw [fit, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_
  · exact isOpen_lt ((continuous_id.matrix_adjugate.matrix_elem p i).abs) continuous_const
  · apply isOpen_lt _ continuous_id.matrix_det.abs
    exact continuous_finsetSum _ fun j _ =>
      (((continuous_const (y := M)).matrix_mul continuous_id.matrix_adjugate).matrix_elem i j).abs

private theorem fit_nonempty (M : Matrix (Fin n) (Fin n) ℚ) (p : Fin n) (h e : ℚ)
    (hh : Height M p h) (hhp : 0 < h) (hdet : M.det ≠ 0) (he : |M.det| < e*h) :
    (fit M p e).Nonempty := by
  have hcont : Continuous (fun c : ℚ => c^(n-1) * (|M.det| / h)) := by fun_prop
  have hsmall : ∀ᶠ c in 𝓝 (1 : ℚ), c^(n-1) * (|M.det| / h) < e :=
    hcont.continuousAt.eventually_lt_const (by simpa using (div_lt_iff₀ hhp).mpr he)
  have hright : ∀ᶠ c in 𝓝[>] (1 : ℚ), 1 < c := self_mem_nhdsWithin
  obtain ⟨c, hc, hce⟩ := (hright.and (hsmall.filter_mono nhdsWithin_le_nhds)).exists
  have hcp : 0 < c := zero_lt_one.trans hc
  refine ⟨c • M, fun i => ⟨?_, ?_⟩⟩
  · simpa only [adjugate_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, abs_mul,
      abs_pow, abs_of_pos hcp, adjugate_row_of_height M p h hh hhp i, abs_div, abs_of_pos hhp]
      using hce
  · have hdiag (a : ℚ) : (∑ j, |(a • (1 : Matrix (Fin n) (Fin n) ℚ)) i j|) = |a| := by
      simp [Matrix.one_apply, apply_ite, smul_eq_mul]
    rw [adjugate_smul, Matrix.mul_smul, mul_adjugate, smul_smul, hdiag, det_smul]
    simp only [Fintype.card_fin, abs_mul, abs_pow, abs_of_pos hcp]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hc (by have := p.isLt; omega))
      (abs_pos.mpr hdet)

private theorem good_of_fit (M A : Matrix (Fin n) (Fin n) ℚ) (hgood : Good M)
    (hcomp : ∀ i, (∑ j, |(M * A.adjugate) i j|) < |A.det|) : Good A := by
  intro y hy
  apply hgood y
  intro i
  let v := fun j => (y j : ℚ)
  let b := A *ᵥ v
  have hmul : (M * A.adjugate) *ᵥ b = A.det • (M *ᵥ v) := by
    dsimp only [b]
    rw [mulVec_mulVec, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_mulVec]
  have hlt : |A.det| * |(M *ᵥ v) i| < |A.det| := calc
    _ = |((M * A.adjugate) *ᵥ b) i| := by rw [hmul, Pi.smul_apply, smul_eq_mul, abs_mul]
    _ ≤ ∑ j, |(M * A.adjugate) i j * b j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(M * A.adjugate) i j| := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hy j).le
    _ < _ := hcomp i
  exact lt_of_not_ge fun h => hlt.not_ge (le_mul_of_one_le_right (abs_nonneg _) h)

end Transfer

open Transfer

/-- For a guarded frame of height `h`, arbitrarily tight strict bounds above the
ratio `|M.det| / h` can be achieved by integer weights at a binary digit scale. -/
theorem frame_digits {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (p : Fin n) (h : ℚ)
    (hgood : Good M) (hh : Height M p h) (hhp : 0 < h) (hdet : M.det ≠ 0)
    (e : ℚ) (he : |M.det| < e*h) :
    ∃ (l : ℕ) (a : Fin n → ℤ), 0 < l ∧
      (∀ i, |(a i : ℚ)| * (2^l : ℚ) < e * (2^l : ℚ)^n) ∧
      (∀ z : Fin n → ℤ, (∀ i, |z i| < (2^l : ℤ)) → (∑ i, a i * z i) = 0 → z = 0) := by
  obtain ⟨l, W, t, hl, ht, hfit⟩ := exists_primitive_dyadic p (fit M p e) (fit_isOpen M p e)
    (fit_nonempty M p h e hh hhp hdet he)
  let q := (2 : ℚ)^l
  let V := 1 + t • W
  let A := q⁻¹ • ratMat V
  have hq : 0 < q := by dsimp [q]; positivity
  change ∀ i, |A.adjugate p i| < e ∧ (∑ j, |(M * A.adjugate) i j|) < |A.det| at hfit
  have hdA : A.det ≠ 0 := abs_pos.mp <|
    lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hfit p).2
  have hdV : V.det ≠ 0 := by
    intro hz
    apply hdA
    dsimp only [A]
    rw [det_smul, ← (Int.castRingHom ℚ).map_det, hz, map_zero, mul_zero]
  refine ⟨l, V.adjugate p, hl, ?_, ?_⟩
  · intro i
    have hcoef := (hfit i).1
    have hnorm : A.adjugate p i = (V.adjugate p i : ℚ) / q^(n-1) := by
      dsimp only [A]
      rw [adjugate_smul, ← (Int.castRingHom ℚ).map_adjugate]
      simp [RingHom.mapMatrix_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [hnorm, abs_div, abs_of_pos (pow_pos hq _)] at hcoef
    have hn : n-1+1 = n := by have := p.isLt; omega
    calc |(V.adjugate p i : ℚ)| * q < (e * q^(n-1)) * q :=
          mul_lt_mul_of_pos_right ((div_lt_iff₀ (pow_pos hq _)).mp hcoef) hq
      _ = e * q^n := by rw [mul_assoc, ← pow_succ, hn]
  · intro z hz hrel
    obtain ⟨y, hy⟩ := integer_preimage W p t ht hdV z hrel
    have hcast : ratMat V *ᵥ (fun j => (y j : ℚ)) = fun j => (z j : ℚ) := by
      funext i
      exact ((Int.castRingHom ℚ).map_mulVec V y i).symm.trans (congrArg (Int.castRingHom ℚ) (congrFun hy i))
    have hy0 : y = 0 := by
      apply good_of_fit M A hgood (fun i => (hfit i).2) y
      intro i
      dsimp only [A]
      rw [smul_mulVec, hcast, Pi.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv,
        abs_div, abs_of_pos hq]
      apply (div_lt_one hq).mpr
      dsimp only [q]
      exact_mod_cast hz i
    simpa [hy0] using hy.symm

end Guarded
