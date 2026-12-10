import Submission.SmallSlice
import Submission.TransferApprox
import Submission.TransferStable

/-! Primitive integer approximations to strict dilates of the odd-cycle slices. -/
namespace Erdos1.Transfer

open Matrix Filter
open scoped Topology Matrix

private theorem dilate_lt (δ ε : ℝ) (h : δ < ε) (d : ℕ) :
    ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ d * δ < ε := by
  have hlim : Tendsto (fun x : ℝ => x ^ d * δ) (𝓝[>] (1 : ℝ)) (𝓝 δ) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using ((tendsto_id (x := (𝓝 (1 : ℝ)))).pow d).mul_const δ
  have hside : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), 1 < x := self_mem_nhdsWithin
  exact (hside.and (hlim.eventually_lt_const h)).exists

/-- Arbitrarily small determinant slices realized as limits of the non-first columns
of unimodular integer matrices, with uniform control of all nonzero lattice vectors. -/
theorem primitive_small_slices (ε : ℝ) (he : 0 < ε) :
    ∃ (d : ℕ) (S : Matrix (Fin (d+1)) (Fin d) ℝ)
      (M : ℕ → Matrix (Fin (d+1)) (Fin (d+1)) ℤ), 1 ≤ d ∧
      (∀ j, ∑ i, S i j = 0) ∧ 0 < |(S.submatrix Fin.castSucc id).det| ∧
      |(S.submatrix Fin.castSucc id).det| < ε ∧
      (∀ n, IsUnit (M n).det) ∧
      (∀ i j, Tendsto (fun n : ℕ => (M n i j.succ : ℝ) / 2 ^ n) atTop (𝓝 (S i j))) ∧
      ∀ᶠ n : ℕ in atTop, ∀ z : Fin d → ℤ, z ≠ 0 →
        ∃ i, 1 ≤ |∑ j, ((M n i j.succ : ℝ) / 2^n) * (z j : ℝ)| := by
  classical
  obtain ⟨d,T,hd,hcol,hpos,hsmall,hfree⟩ :=
    LatticeGlue.arbitrarily_small_slices (ε/2) (by positivity)
  let A := T.submatrix Fin.castSucc id
  let δ : ℝ := (↑|A.det| : ℝ)
  have hδ : 0 < δ := (Rat.cast_pos (K := ℝ)).mpr hpos
  have hδle : δ ≤ ε / 2 := hsmall
  obtain ⟨ρ,hρ,hρδ⟩ := dilate_lt δ ε (by linarith) d
  have hρpos : 0 < ρ := by linarith
  have hA : A.det ≠ 0 := abs_pos.mp hpos
  obtain ⟨V,M,hV,hM,hlim⟩ := primitive_approx T hcol hA ρ
  let Vq := V.map (fun x : ℤ => (x : ℚ))
  let Wq := T * Vq
  let W : Matrix (Fin (d+1)) (Fin d) ℝ := Wq.map (fun x : ℚ => (x : ℝ))
  have hVabs : |Vq.det| = 1 := by
    change |(V.map Int.cast).det| = (1 : ℚ)
    rw [← Int.cast_det]
    rcases Int.isUnit_iff.mp hV with hu|hu <;> simp [hu]
  have hWd : |(W.submatrix Fin.castSucc id).det| = δ := by
    change |((Wq.submatrix Fin.castSucc id).map (fun x : ℚ => (x : ℝ))).det| = _
    rw [← Rat.cast_det, ← Rat.cast_abs]
    change (↑|(A * Vq).det| : ℝ) = ↑|A.det|
    rw [det_mul, abs_mul, hVabs, mul_one]
  have hWfree : ∀ z : Fin d → ℤ, z ≠ 0 → ∃ i, 1 ≤ |(W *ᵥ fun j => (z j : ℝ)) i| := by
    intro z hz
    have hvz : V *ᵥ z ≠ 0 := by
      intro hzero
      apply hz
      exact Matrix.mulVec_injective_of_det_ne_zero hV.ne_zero (hzero.trans (Matrix.mulVec_zero V).symm)
    obtain ⟨i,hi⟩ := hfree (V *ᵥ z) hvz
    have hm : (fun j => ((V *ᵥ z) j : ℚ)) = Vq *ᵥ (fun j => (z j : ℚ)) := by
      ext j
      simp [Vq, mulVec, dotProduct]
    rw [hm, mulVec_mulVec] at hi
    refine ⟨i, ?_⟩
    change 1 ≤ |∑ j, (Wq i j : ℝ) * (z j : ℝ)|
    exact_mod_cast hi
  let B (n : ℕ) : Matrix (Fin (d+1)) (Fin d) ℝ := Matrix.of fun i j => (M n i j.succ : ℝ) / 2^n
  have hS : |((ρ • W).submatrix Fin.castSucc id).det| = ρ^d * δ := by
    change |(ρ • W.submatrix Fin.castSucc id).det| = _
    rw [det_smul,abs_mul,abs_pow,abs_of_pos hρpos,hWd,Fintype.card_fin]
  have hcolW : ∀ j, ∑ i, Wq i j = 0 := by
    intro j
    simp only [Wq, mul_apply]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hcol]
  refine ⟨d, ρ • W, M, hd, ?_, hS ▸ mul_pos (pow_pos hρpos _) hδ, hS ▸ hρδ, hM, hlim, ?_⟩
  · intro j
    change ∑ i, ρ * (Wq i j : ℝ) = 0
    rw [← Finset.mul_sum, ← Rat.cast_sum, hcolW j, Rat.cast_zero, mul_zero]
  · exact eventually_admissible W (abs_pos.mp (hWd ▸ hδ)) hWfree ρ hρ B hlim

end Erdos1.Transfer
