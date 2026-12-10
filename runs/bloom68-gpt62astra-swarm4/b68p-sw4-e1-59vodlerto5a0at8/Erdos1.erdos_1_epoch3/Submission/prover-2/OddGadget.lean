import Submission.OddInterface
import Submission.prover2_amp_tag

/-! The odd-cycle tag gadget: first subtract all integer coordinates from the tag,
then mix each coordinate with half of its cyclic predecessor. -/

namespace OddAmp
open Matrix Finset

namespace Gadget

/-- The predecessor of `0` is the last coordinate. -/
def predIndex (n : ℕ) : Fin (n+1) → Fin (n+1) :=
  Fin.cases (Fin.last n) Fin.castSucc

/-- `I + a S`, with `S` the cyclic backward shift on coordinate vectors. -/
def cycle (n : ℕ) (a : ℚ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  fun i j => (if j = i then 1 else 0) + (if j = predIndex n i then a else 0)

lemma cycle_zero (n : ℕ) (a : ℚ) (j : Fin (n+1)) :
    cycle n a 0 j = (if j = 0 then 1 else 0) + (if j = Fin.last n then a else 0) := rfl

lemma cycle_succ (n : ℕ) (a : ℚ) (i : Fin n) (j : Fin (n+1)) :
    cycle n a i.succ j = (if j = i.succ then 1 else 0) + (if j = i.castSucc then a else 0) := by
  unfold cycle
  rw [show predIndex n i.succ = i.castSucc by simp [predIndex]]

/-- Deleting row zero and column zero leaves a lower triangular matrix with unit diagonal.
Deleting row zero and the last column gives an upper triangular matrix with diagonal `a`. -/
lemma det_cycle (n : ℕ) (a : ℚ) :
    (cycle n a).det = 1 + (-1:ℚ)^n * a^(n+1) := by
  have dl : ((cycle n a).submatrix Fin.succ Fin.succ).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · apply prod_eq_one
      intro i _
      simp [Matrix.submatrix_apply, cycle_succ, Fin.ext_iff]
    · intro i j hij
      change i.val < j.val at hij
      simp [Matrix.submatrix_apply, cycle_succ, Fin.ext_iff, show j.val ≠ i.val by omega,
        show j.val + 1 ≠ i.val by omega]
  have du : ((cycle n a).submatrix Fin.succ Fin.castSucc).det = a^n := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [Matrix.submatrix_apply, cycle_succ, Fin.ext_iff]
    · intro i j hij
      change j.val < i.val at hij
      simp [Matrix.submatrix_apply, cycle_succ, Fin.ext_iff, show j.val ≠ i.val by omega,
        show j.val ≠ i.val + 1 by omega]
  rw [Matrix.det_succ_row_zero]
  simp only [cycle_zero, mul_add, add_mul, sum_add_distrib, mul_ite, ite_mul, mul_zero,
    zero_mul, mul_one, sum_ite_eq', mem_univ, if_true, Fin.val_zero, pow_zero,
    Fin.succAbove_zero, Fin.succAbove_last, Fin.val_last, dl, du]
  ring

/-- Replace the zeroth coordinate `t` by `t - ∑ zᵢ`; leave all others unchanged. -/
def shear (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  fun i j => if i = 0 then (if j = 0 then 1 else -1) else (if j = i then 1 else 0)

lemma det_shear (n : ℕ) : (shear n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · apply prod_eq_one
    intro i _
    by_cases h : i = 0 <;> simp [shear,h]
  · intro i j hij
    change j < i at hij
    have hi : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hij)
    simp [shear, hi, ne_of_lt hij]

lemma shear_zero (n : ℕ) (v : Fin (n+1) → ℚ) :
    (shear n *ᵥ v) 0 = v 0 - ∑ i : Fin n, v i.succ := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, shear, sub_eq_add_neg, sum_neg_distrib]

lemma shear_succ (n : ℕ) (v : Fin (n+1) → ℚ) (i : Fin n) :
    (shear n *ᵥ v) i.succ = v i.succ := by
  simp [Matrix.mulVec, dotProduct, shear, ite_mul]

lemma cycle_action (n : ℕ) (a : ℚ) (v : Fin (n+1) → ℚ) (i : Fin (n+1)) :
    (cycle n a *ᵥ v) i = v i + a * v (predIndex n i) := by
  simp [Matrix.mulVec, dotProduct, cycle, add_mul, sum_add_distrib, ite_mul]

private lemma sum_pred (n : ℕ) (f : Fin (n+1) → ℚ) :
    (∑ i, f (predIndex n i)) = ∑ i, f i := by
  rw [Fin.sum_univ_succ (fun i => f (predIndex n i)), Fin.sum_univ_castSucc f]
  simp [predIndex, add_comm]

lemma sum_cycle (n : ℕ) (a : ℚ) (j : Fin (n+1)) : ∑ i, cycle n a i j = 1+a := by
  unfold cycle
  rw [sum_add_distrib, sum_pred n (fun k => if j = k then a else 0)]
  simp

lemma shear_cols (n : ℕ) : Cols (shear n) 0 1 := by
  intro j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [Fin.sum_univ_succ, shear]
  intro k; exact (Fin.succ_ne_zero k).symm

lemma cols (n : ℕ) (a : ℚ) : Cols (cycle n a * shear n) 0 (1+a) := by
  intro j
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp_rw [← sum_mul, sum_cycle]
  rw [← mul_sum, shear_cols n j]
  split <;> simp

private lemma sum_pairs (s : ℕ → ℤ) (h : ℕ) :
    ∑ i ∈ range h, (s (2*i) + s (2*i+1)) = ∑ k ∈ range (2*h), s k := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, ih, show 2*(h+1) = (2*h+1)+1 by omega,
      sum_range_succ _ (2*h+1), sum_range_succ _ (2*h)]
    abel

lemma decoder (h : ℕ) : Decoder (cycle (2*h) (1/2) * shear (2*h)) 0 := by
  intro z t hz
  let x : Fin (2*h+1) → ℚ := fun j => if j = 0 then t else (z j : ℚ)
  let y := shear (2*h) *ᵥ x
  let s : ℕ → ℤ := fun k => if hk : k < 2*h then z (⟨k,hk⟩ : Fin (2*h)).succ else 0
  let p : ℕ → ℤ := fun i => s (2*i)
  let q : ℕ → ℤ := fun i => s (2*i+1)
  have sv (k : Fin (2*h)) : s k = z k.succ := by
    simp only [s, dif_pos k.isLt]
  have ys (k : Fin (2*h)) : y k.succ = (s k : ℚ) := by rw [sv]; simp [y, shear_succ, x]
  have nodes (i : ℕ) (hi : i ≤ h) :
      y ⟨2*i, by omega⟩ = OddTag.prev (y 0) q i := by
    cases i with
    | zero => rfl
    | succ i =>
      let k : Fin (2*h) := ⟨2*i+1, by omega⟩
      have e : (⟨2*(i+1), by omega⟩ : Fin (2*h+1)) = k.succ := by
        apply Fin.ext; change 2*(i+1) = (2*i+1)+1; omega
      rw [e]
      exact ys k
  have hrow (i : Fin (2*h+1)) : |y i + y (predIndex (2*h) i)/2| < 1 := by
    have hh := hz i
    rw [← Matrix.mulVec_mulVec] at hh
    change |(cycle (2*h) (1/2) *ᵥ y) i| < 1 at hh
    rwa [cycle_action, show (1/2:ℚ)*y (predIndex (2*h) i) = y (predIndex (2*h) i)/2 by ring] at hh
  have step (k : Fin (2*h)) : |(s k:ℚ) + y k.castSucc/2| < 1 := by
    have hh := hrow k.succ
    rwa [ys, show predIndex (2*h) k.succ = k.castSucc by simp [predIndex]] at hh
  have hp (i : ℕ) (hi : i < h) : |(p i:ℚ) + OddTag.prev (y 0) q i/2| < 1 := by
    let k : Fin (2*h) := ⟨2*i, by omega⟩
    have hk := step k
    rwa [show y k.castSucc = OddTag.prev (y 0) q i from nodes i hi.le] at hk
  have hq (i : ℕ) (hi : i < h) : |(q i:ℚ) + (p i:ℚ)/2| < 1 := by
    let k : Fin (2*h) := ⟨2*i+1, by omega⟩
    have hk := step k
    rwa [show y k.castSucc = (p i:ℚ) from ys ⟨2*i, by omega⟩] at hk
  have hc := hrow 0
  change |y 0 + y (Fin.last (2*h))/2| < 1 at hc
  rw [show y (Fin.last (2*h)) = OddTag.prev (y 0) q h from nodes h le_rfl] at hc
  obtain ⟨hl,hzero⟩ := OddTag.tag h (y 0) p q hp hq hc
  have hsump : ((∑ i ∈ range h, (p i + q i) : ℤ) : ℚ) = ∑ k : Fin (2*h), (z k.succ:ℚ) := by
    change ((∑ i ∈ range h, (s (2*i) + s (2*i+1)) : ℤ) : ℚ) = _
    rw [sum_pairs, ← Fin.sum_univ_eq_sum_range]
    simp only [Int.cast_sum, sv]
  have ht : y 0 + ((∑ i ∈ range h, (p i + q i) : ℤ) : ℚ) = t := by
    rw [hsump]
    simp [y, shear_zero, x]
  rw [ht] at hl hzero
  refine ⟨hl, ?_⟩
  intro ht0 j
  refine Fin.cases (fun hj => (hj rfl).elim) (fun k _ => ?_) j
  rw [← sv k]
  let i := k.val / 2
  have hk := k.isLt
  have hi : i < h := by dsimp [i]; omega
  rcases (show k.val = 2*i ∨ k.val = 2*i+1 by dsimp [i]; omega) with he|he
  · rw [he]; exact ((hzero ht0).2 i hi).1
  · rw [he]; exact ((hzero ht0).2 i hi).2

end Gadget

/-- Every odd dimension admits a rational scalar-tag decoder with the prescribed
column sums and exact determinant. -/
theorem blockExists (h : ℕ) :
    ∃ D : Matrix (Fin (2*h+1)) (Fin (2*h+1)) ℚ,
      Decoder D 0 ∧ Cols D 0 (3/2) ∧ |D.det| = 1 + (1/2:ℚ)^(2*h+1) := by
  refine ⟨Gadget.cycle (2*h) (1/2) * Gadget.shear (2*h), Gadget.decoder h, ?_, ?_⟩
  · simpa only [show 1 + (1/2:ℚ) = 3/2 by norm_num] using Gadget.cols (2*h) (1/2)
  · have hs : (-1:ℚ)^(2*h) = 1 := by rw [pow_mul]; norm_num
    rw [Matrix.det_mul, Gadget.det_cycle, Gadget.det_shear, mul_one, hs, one_mul,
      abs_of_nonneg (by positivity)]

#print axioms blockExists
end OddAmp
