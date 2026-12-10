import Submission.EpisodeFamily
import Submission.StairScale
import Submission.TriGroup

/-!
# Transfer the graded group examples to ordinary integer subset sums

The triangular matrix gives group relations among the differences of the labels
from the last label. Adjoining the negative column sum balances every relation.
The no-balanced-ternary property is then exactly the integral minimum needed by
`stair_matrix_to_DSS`.
-/
namespace E1Walk

private theorem relative_min {G : Type} [AddCommGroup G] {d : ℕ}
    (a : Fin (d+1) → G)
    (hsound : ∀ z : Fin (d+1) → ℤ, (∀ i, |z i| ≤ 1) → ∑ i, z i = 0 →
      ∑ i, z i • a i = 0 → z = 0)
    (H : Matrix (Fin d) (Fin d) ℤ) (htri : ∀ i j, j < i → H i j = 0)
    (hpos : ∀ i, 0 < H i i)
    (hrel : ∀ j, ∑ i, H i j • (a i.castSucc - a (Fin.last d)) = 0) :
    ∀ z : Fin d → ℤ, z ≠ 0 → (∃ i, 2 ≤ |H.mulVec z i|) ∨ 2 ≤ |∑ i, H.mulVec z i| := by
  classical
  intro z hz
  by_contra! h
  let v := H.mulVec z
  let x : Fin (d+1) → ℤ := Fin.lastCases (-∑ i, v i) v
  have hb (i : Fin (d+1)) : |x i| ≤ 1 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [x, v] using (show |∑ j, H.mulVec z j| ≤ 1 by omega)
    · simpa [x, v] using (show |H.mulVec z j| ≤ 1 by have := h.1 j; omega)
  have hx : ∑ i, x i = 0 := by simp [x, Fin.sum_univ_castSucc]
  have hsum : ∑ i, v i • (a i.castSucc - a (Fin.last d)) = 0 := by
    dsimp only [v, Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_smul, mul_comm (H _ _) (z _), mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hrel, smul_zero, Finset.sum_const_zero]
  have hw : ∑ i, x i • a i = 0 := by
    simpa [x, Fin.sum_univ_castSucc, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul,
      sub_eq_add_neg, Finset.sum_add_distrib] using hsum
  have hzv := hsound x hb hx hw
  have hzero : H.mulVec z = 0 := funext fun i => by
    simpa [x, v] using congrFun hzv i.castSucc
  have hdet : 0 < H.det := by
    rw [Matrix.det_of_isUpperTriangular (show H.IsUpperTriangular from htri)]
    exact Finset.prod_pos fun i _ => hpos i
  exact hz (Matrix.mulVec_injective_of_det_ne_zero hdet.ne' (by simpa using hzero))

/-- The peak-to-number-of-subsets ratio can be made arbitrarily small. -/
theorem examples (k : ℕ) : ∃ (N : ℕ) (A : Finset ℕ), N ≠ 0 ∧ A ⊆ Finset.Icc 1 N ∧
    (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧ (k+4)*N ≤ 12*2^A.card := by
  classical
  obtain ⟨d,G,gG,fG,a,hcard,hweak⟩ := exists_weak k
  obtain ⟨H,htri,hpos,hrel,hD⟩ := E1D.exists_tri_rel (fun i : Fin d => a i.castSucc - a (Fin.last d))
  obtain ⟨r,N,A,_,hN,ha,hsub,hi,hp⟩ := E1D.stair_matrix_to_DSS H htri hpos
    (relative_min a hweak H htri hpos hrel)
  refine ⟨N,A,hN,hsub,hi,?_⟩
  rw [← ha] at hp
  apply (Nat.mul_le_mul_right_iff (by positivity : 0 < (2:ℕ)^(d+1))).mp
  calc
    _ = (k+4)*(N*2^(d+1)) := Nat.mul_assoc ..
    _ ≤ (k+4)*(6*(∏ j, (H j j).natAbs)*2^A.card) := Nat.mul_le_mul_left _ hp
    _ ≤ (k+4)*(6*Fintype.card G*2^A.card) := by gcongr
    _ = 6*2^A.card*((k+4)*Fintype.card G) := by ac_rfl
    _ ≤ 6*2^A.card*(2*2^(d+1)) := Nat.mul_le_mul_left _ hcard
    _ = _ := by ring

end E1Walk
