import Submission.AuxDefs
import Submission.RealizeCofactors

/-! Realization of a rational slab by a single integral row at a dyadic scale. -/

namespace DSS

open Matrix

/-- In a unimodular completion the last adjugate row cuts out exactly the
integer span of the original columns. Hence their minimum controls the row's
integer relations. -/
private theorem adjNoShort {n q : ℕ} (C : Matrix (Fin (n+1)) (Fin n) ℤ) (v : Fin (n+1) → ℤ)
    (hu : IsUnit (aug C v).det)
    (hmin : ∀ z : Fin n → ℤ, (∀ i, |(C *ᵥ z) i| < (q : ℤ)) → z = 0) :
    NoShort ((aug C v).adjugate (Fin.last n)) q := by
  intro x hrel hx
  let P := aug C v
  let y := P⁻¹ *ᵥ x
  have hrel' : (P.adjugate *ᵥ x) (Fin.last n) = 0 := hrel
  have hlast : y (Fin.last n) = 0 := by
    dsimp only [y]
    rw [P.nonsing_inv_apply hu, smul_mulVec, Pi.smul_apply, hrel', smul_zero]
  have hxy : P *ᵥ y = x := by
    dsimp only [y]
    rw [mulVec_mulVec, P.mul_nonsing_inv hu, one_mulVec]
  let z (j : Fin n) := y j.castSucc
  have hC : C *ᵥ z = x := by
    rw [← hxy]
    funext i
    change (∑ j : Fin n, C i j * y j.castSucc) = ∑ j : Fin (n+1), aug C v i j * y j
    rw [Fin.sum_univ_castSucc (fun j ↦ aug C v i j * y j)]
    simp [aug, hlast]
  have hz := hmin z (by rwa [hC])
  rw [← hC, hz, mulVec_zero]

/-- Realize the prescribed slab estimate by an integral row with no short relation. -/
theorem realizeRows {n : ℕ} (hn : 0 < n) (D : Matrix (Fin n) (Fin n) ℚ)
    (hd : D.det ≠ 0) (hs : Slab D)
    (pert : ∀ (A : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 →
      ∃ (E : Matrix (Fin (n+1)) (Fin n) ℤ) (v : Fin (n+1) → ℤ),
        ∀ t : ℤ, IsUnit ((aug (t • bal A + E) v).det)) :
    ∃ (m : ℕ) (a : Fin (n+1) → ℤ), 0 < m ∧ NoShort a (2^m) ∧
      ∀ i, |(a i : ℝ)| ≤ 2 * |(D.det : ℝ)| * ((2 : ℝ)^m)^n := by
  obtain ⟨h, A, hh, hdA, hA⟩ := Realization.clearDenom D hd
  obtain ⟨E, v, hu⟩ := pert A hdA
  obtain ⟨K, _, hmin⟩ := Realization.latticeMin D hd hs hA E
  obtain ⟨m, t, hm, ht, hb⟩ := Realization.chooseScale D hd hh hA E v K n
  refine ⟨m, _, hn.trans_le hm, adjNoShort _ v (hu t) ?_, hb⟩
  apply hmin (2^m) t (by positivity)
  exact_mod_cast ht

end DSS
