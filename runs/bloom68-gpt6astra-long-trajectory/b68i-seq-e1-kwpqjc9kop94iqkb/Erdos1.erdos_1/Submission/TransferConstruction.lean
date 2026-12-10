import Submission.TransferAlgebra
import Submission.TransferLinear
import Submission.TransferBinary

/-! The elementary progression construction at a large binary scale. -/

open scoped BigOperators
open Matrix

namespace Erdos1Disproof

noncomputable section

def transferRealVec {I : Type*} (x : I → ℤ) : I → ℝ := fun i => (x i : ℝ)
def transferRealMat {I J : Type*} (A : Matrix I J ℤ) : Matrix I J ℝ :=
  A.map ((↑) : ℤ → ℝ)

@[simp] theorem transferRealVec_mulVec {I J : Type*} [Fintype J]
    (A : Matrix I J ℤ) (x : J → ℤ) :
    transferRealVec (A *ᵥ x) = transferRealMat A *ᵥ transferRealVec x := by
  ext i
  simp [transferRealVec, transferRealMat, Matrix.mulVec, dotProduct]

@[simp] theorem transferRealMat_mul {I J K : Type*} [Fintype J]
    (A : Matrix I J ℤ) (B : Matrix J K ℤ) :
    transferRealMat (A * B) = transferRealMat A * transferRealMat B := by
  ext i j
  simp [transferRealMat, Matrix.mul_apply]

@[simp] theorem transferRealMat_transpose {I J : Type*} (A : Matrix I J ℤ) :
    transferRealMat A.transpose = (transferRealMat A).transpose := rfl

@[simp] theorem transferRealMat_one {I : Type*} [DecidableEq I] :
    transferRealMat (1 : Matrix I I ℤ) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [transferRealMat, Matrix.one_apply, hij]

@[simp] theorem transferRealVec_smul {I : Type*} (r : ℤ) (x : I → ℤ) :
    transferRealVec (r • x) = (r : ℝ) • transferRealVec x := by
  ext i
  simp [transferRealVec]

@[simp] theorem transferRealVec_dotProduct {I : Type*} [Fintype I] (x y : I → ℤ) :
    ((x ⬝ᵥ y : ℤ) : ℝ) = transferRealVec x ⬝ᵥ transferRealVec y := by
  simp [transferRealVec, dotProduct]

/-- The fixed rational lattice matrix used as the leading term. -/
def smithRealMatrix {n : ℕ} (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (D : Fin (n + 1) → ℕ) (a : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (a : ℝ)⁻¹ • (transferRealMat U * Matrix.diagonal (fun i => (D i : ℝ)))

theorem smithRealMatrix_det_ne_zero {n : ℕ}
    (U V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hVU : V * U = 1)
    (D : Fin (n + 1) → ℕ) (hD : ∀ i, 0 < D i) {a : ℕ} (ha : 0 < a) :
    (smithRealMatrix U D a).det ≠ 0 := by
  have hInv : transferRealMat V * transferRealMat U = 1 := by
    rw [← transferRealMat_mul, hVU, transferRealMat_one]
  have hU : (transferRealMat U).det ≠ 0 :=
    isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_left_inverse hInv)
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have hD' : ∏ i, (D i : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast ne_of_gt (hD i))
  simp only [smithRealMatrix, Matrix.det_smul, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha')) (mul_ne_zero hU hD')

theorem progression_real_matrix {n : ℕ}
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (D : Fin (n + 1) → ℕ) {a : ℕ} (ha : 0 < a) (h t : ℕ) :
    transferRealMat (U * progressionMatrix D h t) =
      ((a * h ^ 2 * (∏ i, D i) * t : ℕ) : ℝ) • smithRealMatrix U D a +
        transferRealMat U * shiftMatrix ℝ n := by
  have hM : transferRealMat (progressionMatrix D h t) =
      ((h ^ 2 * (∏ i, D i) * t : ℕ) : ℝ) •
        Matrix.diagonal (fun i => (D i : ℝ)) + shiftMatrix ℝ n := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [transferRealMat, progressionMatrix, shiftMatrix]
    · simp [transferRealMat, progressionMatrix, shiftMatrix,
        Matrix.diagonal_apply_ne _ hij]
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have hs : ((a * h ^ 2 * (∏ i, D i) * t : ℕ) : ℝ) * (a : ℝ)⁻¹ =
      ((h ^ 2 * (∏ i, D i) * t : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [transferRealMat_mul, hM, Matrix.mul_add, Matrix.mul_smul,
    smithRealMatrix, smul_smul, hs]

theorem progression_real_target {n : ℕ}
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (D : Fin (n + 1) → ℕ) {a h : ℕ} (ha : 0 < a) (hh : 0 < h)
    (u : Fin (n + 1) → ℤ) (theta : ℝ)
    (hnormal : (transferRealMat U).transpose *ᵥ (fun _ => theta) =
      fun i => (u i : ℝ) / (h : ℝ)) (t : ℕ) :
    transferRealVec (progressionTarget D h t u) =
      ((a * h ^ 2 * (∏ i, D i) * t : ℕ) : ℝ) •
        ((smithRealMatrix U D a).transpose *ᵥ (fun _ => theta)) +
        (fun i => if i = 0 then (1 : ℝ) else 0) := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hh
  rw [smithRealMatrix, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    hnormal]
  ext i
  simp only [transferRealVec, progressionTarget, Matrix.mulVec_diagonal,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, Nat.cast_mul, Nat.cast_pow]
  field_simp

/-- Transfer a rational Smith-coordinate slab with strict slack to a positive
independent integer row.  The budget is the half-determinant of the slab. -/
theorem row_of_smith_slab {n : ℕ}
    (U V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hUV : U * V = 1) (hVU : V * U = 1)
    (D : Fin (n + 1) → ℕ) (hD : ∀ i, 0 < D i)
    (a h : ℕ) (ha : 0 < a) (hh : 0 < h)
    (u : Fin (n + 1) → ℤ) (theta rho : ℝ)
    (htheta : 0 < theta) (htheta1 : theta < 1) (hrho : 1 < rho)
    (hnormal : (transferRealMat U).transpose *ᵥ (fun _ => theta) =
      fun i => (u i : ℝ) / (h : ℝ))
    (hgap : ∀ w : Fin (n + 1) → ℤ, w ≠ 0 →
      rho ≤ max ‖smithRealMatrix U D a *ᵥ transferRealVec w‖
        |(fun _ : Fin (n + 1) => theta) ⬝ᵥ
          (smithRealMatrix U D a *ᵥ transferRealVec w)|)
    (B : ℝ) (hbudget : ((∏ i, D i : ℕ) : ℝ) / (2 * (a : ℝ) ^ (n + 1)) < B) :
    ∃ l N : ℕ, 0 < l ∧ N ≠ 0 ∧ ∃ b : Fin l → ℤ,
      (∀ i, 0 < b i ∧ b i ≤ (N : ℤ)) ∧ IndependentRow b ∧
      (N : ℝ) < B * (2 : ℝ) ^ l := by
  let K := ∏ i, D i
  let c₀ := a * h ^ 2 * K
  let H := smithRealMatrix U D a
  let E := transferRealMat U * shiftMatrix ℝ n
  let g : Fin (n + 1) → ℝ := fun i => if i = 0 then 1 else 0
  have hK : 0 < K := Finset.prod_pos (fun i _ => hD i)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  obtain ⟨T, hT, hstab⟩ := affine_transfer_stability H E
    (smithRealMatrix_det_ne_zero U V hVU D hD ha) g theta rho (c₀ : ℝ)
    htheta htheta1 hrho hgap
  obtain ⟨k, hR⟩ := pow_unbounded_of_one_lt (T + (c₀ : ℝ) + 2)
    (by norm_num : (1 : ℝ) < 2)
  let t := 2 ^ k / c₀
  let Q := c₀ * t
  have hQle : (Q : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.mul_div_le (2 ^ k) c₀
  have hRlt : (2 : ℝ) ^ k < (Q : ℝ) + (c₀ : ℝ) := by
    have hn : 2 ^ k < Q + c₀ := by
      simpa only [Q, t, Nat.mul_add, Nat.mul_one] using Nat.lt_mul_div_succ (2 ^ k) hc₀
    exact_mod_cast hn
  have hQT : T < (Q : ℝ) := by linarith
  have ht : 0 < t := by
    by_contra hnot
    have ht0 : t = 0 := Nat.eq_zero_of_not_pos hnot
    have hQ0 : Q = 0 := by simp [Q, ht0]
    rw [hQ0, Nat.cast_zero] at hQT
    linarith
  have hk : 0 < k := by
    by_contra hnot
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hnot
    rw [hk0, pow_zero] at hR
    have hc : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
    linarith
  obtain ⟨hpositive, hlarge⟩ := hstab (Q : ℝ) hQT
  let M₀ := progressionMatrix D h t
  let z := progressionTarget D h t u
  let M := U * M₀
  let q := progressionOrder D h t
  let b := V.transpose *ᵥ (M₀.adjugate.transpose *ᵥ z)
  have hq : 0 < q := progression_order_pos D hD hh ht
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hM : transferRealMat M = (Q : ℝ) • H + E := by
    simpa only [M, M₀, Q, c₀, K, H, E] using progression_real_matrix U D ha h t
  have hz : transferRealVec z =
      (Q : ℝ) • (H.transpose *ᵥ (fun _ => theta)) + g := by
    simpa only [z, Q, c₀, K, H, g] using progression_real_target U D ha hh u theta hnormal t
  have hrowZ : M.transpose *ᵥ b = (q : ℤ) • z := by
    simpa only [M, b, M₀, q, progression_det] using transfer_row_identity U V M₀ hVU z
  have hrowR : (transferRealMat M).transpose *ᵥ transferRealVec b =
      (q : ℝ) • transferRealVec z := by
    simpa only [transferRealVec_mulVec, transferRealMat_transpose,
      transferRealVec_smul, Int.cast_natCast] using congrArg transferRealVec hrowZ
  let bnorm := (q : ℝ)⁻¹ • transferRealVec b
  have hsol : ((Q : ℝ) • H + E).transpose *ᵥ bnorm =
      (Q : ℝ) • (H.transpose *ᵥ (fun _ => theta)) + g := by
    rw [← hM]
    dsimp only [bnorm]
    rw [Matrix.mulVec_smul, hrowR, smul_smul, inv_mul_cancel₀ (ne_of_gt hqR),
      one_smul, hz]
  have hb : ∀ i, 0 < b i ∧ b i < (q : ℤ) := by
    intro i
    have hi := hpositive bnorm hsol i
    change 0 < (q : ℝ)⁻¹ * (b i : ℝ) ∧ (q : ℝ)⁻¹ * (b i : ℝ) < 1 at hi
    simp only [inv_mul_eq_div] at hi
    have hi0 : (0 : ℝ) < (b i : ℝ) := by
      simpa only [zero_mul] using (lt_div_iff₀ hqR).mp hi.1
    have hi1 : (b i : ℝ) < (q : ℝ) := by
      simpa only [one_mul] using (div_lt_iff₀ hqR).mp hi.2
    exact ⟨by exact_mod_cast hi0, by exact_mod_cast hi1⟩
  let row : Fin ((n + 1) + 1) → ℤ := Fin.cons (q : ℤ) b
  have hrowpos : ∀ i, 0 < row i ∧ row i ≤ (q : ℤ) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change 0 < (q : ℤ) ∧ (q : ℤ) ≤ (q : ℤ)
      exact ⟨by exact_mod_cast hq, le_rfl⟩
    · exact ⟨(hb j).1, (hb j).2.le⟩
  have hker := progression_kernel D hD hh ht u
  have hbox : ∀ c : Fin ((n + 1) + 1) → ℤ,
      (∀ i, |c i| ≤ (2 : ℤ) ^ k - 1) →
      (∑ i, c i * row i) = 0 → c = 0 := by
    intro c hc hrel
    let x : Fin (n + 1) → ℤ := fun i => c i.succ
    let y := c 0
    have hrel' : b ⬝ᵥ x + (q : ℤ) * y = 0 := by
      rw [Fin.sum_univ_succ] at hrel
      simpa only [row, Fin.cons_zero, Fin.cons_succ, dotProduct, x, y,
        mul_comm, add_comm] using hrel
    obtain ⟨w, hx, hy⟩ := transfer_entire_kernel U V M₀ hUV z q hq
      (progression_det D h t) hker x y hrel'
    have hw : w = 0 := by
      by_contra hw
      have hl := hlarge w hw
      have hxb : ‖((Q : ℝ) • H + E) *ᵥ transferRealVec w‖ ≤ (2 : ℝ) ^ k := by
        rw [← hM, ← transferRealVec_mulVec, ← hx]
        apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        intro i
        have hci : |x i| ≤ (2 : ℤ) ^ k := le_trans (hc i.succ) (by omega)
        have hciR : |(x i : ℝ)| ≤ (2 : ℝ) ^ k := by exact_mod_cast hci
        simpa only [transferRealVec, Real.norm_eq_abs] using hciR
      have hzb : |((Q : ℝ) • (H.transpose *ᵥ (fun _ => theta)) + g) ⬝ᵥ
          transferRealVec w| ≤ (2 : ℝ) ^ k := by
        rw [← hz, ← transferRealVec_dotProduct]
        have hcy : |y| ≤ (2 : ℤ) ^ k := le_trans (hc 0) (by omega)
        rw [hy, abs_neg] at hcy
        exact_mod_cast hcy
      have hm := max_le hxb hzb
      change (Q : ℝ) + (c₀ : ℝ) <
        max ‖((Q : ℝ) • H + E) *ᵥ transferRealVec w‖
          |((Q : ℝ) • (H.transpose *ᵥ (fun _ => theta)) + g) ⬝ᵥ transferRealVec w| at hl
      linarith
    have hx0 : x = 0 := by simpa only [hw, Matrix.mulVec_zero] using hx
    have hy0 : y = 0 := by simpa only [hw, dotProduct_zero, neg_zero] using hy
    funext i
    exact Fin.cases hy0 (fun j => congrFun hx0 j) i
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hap : (0 : ℝ) < (a : ℝ) ^ (n + 1) := pow_pos haR _
  have hdetScale : (q : ℝ) * (a : ℝ) ^ (n + 1) =
      (K : ℝ) * (Q : ℝ) ^ (n + 1) := by
    simp only [q, progressionOrder, Q, c₀, K, Nat.cast_mul, Nat.cast_pow, mul_pow]
    ring
  have hp : (Q : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ ((n + 1) * k) := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q) hQle (n + 1)
    simpa only [← pow_mul, Nat.mul_comm k (n + 1)] using hp
  have hqb : (q : ℝ) * (a : ℝ) ^ (n + 1) ≤
      (K : ℝ) * (2 : ℝ) ^ ((n + 1) * k) := by
    rw [hdetScale]
    exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
  have hKb : (K : ℝ) < B * (2 * (a : ℝ) ^ (n + 1)) :=
    (div_lt_iff₀ (mul_pos (by norm_num) hap)).mp hbudget
  have hsize : (q : ℝ) < 2 * B * (2 : ℝ) ^ ((n + 1) * k) := by
    apply (mul_lt_mul_iff_left₀ hap).mp
    have hm := mul_lt_mul_of_pos_right hKb
      (pow_pos (by norm_num : (0 : ℝ) < 2) ((n + 1) * k))
    nlinarith
  exact row_of_coefficient_box hk q hq row hrowpos hbox B hsize

end
end Erdos1Disproof
