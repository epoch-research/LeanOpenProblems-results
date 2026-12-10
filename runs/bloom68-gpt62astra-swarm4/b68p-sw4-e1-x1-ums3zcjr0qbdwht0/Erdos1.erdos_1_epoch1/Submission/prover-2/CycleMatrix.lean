import Submission.OddCycleGadget
/-! Exact finite matrix for the odd cyclic substitution block. -/
namespace OddCycleGadget
open Matrix

def cyc (n : ℕ) (c : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (if i=j then 1 else 0) + (if finRotate n i = j then c else 0)

lemma cyc_mulVec {n : ℕ} (c : ℚ) (w : Fin n → ℚ) (i : Fin n) :
    ((cyc n c) *ᵥ w) i = w i + c*w (finRotate n i) := by
  classical
  simp only [Matrix.mulVec, dotProduct, cyc, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib]
  simp

lemma cyc_colsum {n : ℕ} (c : ℚ) (j : Fin n) : ∑ i, cyc n c i j = 1+c := by
  classical
  simp only [cyc, ← Equiv.eq_symm_apply, Finset.sum_add_distrib]
  simp

lemma rotate_castSucc {n : ℕ} (i : Fin n) : finRotate (n+1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

lemma rotate_ne_self {n : ℕ} (hn : 0<n) (i : Fin (n+1)) : finRotate (n+1) i ≠ i := by
  induction i using Fin.lastCases with
  | last => rw [finRotate_last]; exact fun h => by have := congrArg Fin.val h; simp at this; omega
  | cast i => rw [rotate_castSucc]; exact fun h => by have := congrArg Fin.val h; simp at this

private lemma det_head {n : ℕ} (hn : 0<n) (c : ℚ) :
    ((cyc (n+1) c).submatrix Fin.succ Fin.succ).det = 1 := by
  have htri : ((cyc (n+1) c).submatrix Fin.succ Fin.succ).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hh : i.succ ≠ j.succ := fun h => hij.ne' (Fin.succ_injective _ h)
    have hne : finRotate (n+1) i.succ ≠ j.succ := by
      by_cases hi : i.val+1 < n
      · change finRotate (n+1) ⟨i.val+1,_⟩ ≠ _
        rw [finRotate_of_lt hi]; intro hh
        have he := congrArg Fin.val hh
        simp at he
        omega
      · have hi' : i.succ = Fin.last n := Fin.ext (by simp; omega)
        rw [hi', finRotate_last]; exact (Fin.succ_ne_zero j).symm
    simp [Matrix.submatrix_apply, cyc, hh, hne, -finRotate_apply]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [Matrix.submatrix_apply,cyc,rotate_ne_self hn,-finRotate_apply]

private lemma det_wrap {n : ℕ} (c : ℚ) :
    ((cyc (n+1) c).submatrix Fin.castSucc Fin.succ).det = c^n := by
  have htri : ((cyc (n+1) c).submatrix Fin.castSucc Fin.succ).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hh : i.castSucc ≠ j.succ := fun h => by have he := congrArg Fin.val h; simp at he; omega
    have hne : i.succ ≠ j.succ := fun h => hij.ne (Fin.succ_injective _ h)
    simp [Matrix.submatrix_apply,cyc,rotate_castSucc,hh,hne,-finRotate_apply]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  have hh (i : Fin n) : i.castSucc ≠ i.succ := by intro h; have he := congrArg Fin.val h; simp at he
  simp [Matrix.submatrix_apply,cyc,rotate_castSucc,hh,-finRotate_apply]

lemma det_cyc {n : ℕ} (hn : 0<n) (c : ℚ) :
    (cyc (n+1) c).det = 1+(-1)^n*c^(n+1) := by
  classical
  rw [Matrix.det_succ_column_zero]
  have hne : Fin.last n ≠ 0 := by intro h; have he := congrArg Fin.val h; simp at he; omega
  have hrot {i : Fin (n+1)} : finRotate (n+1) i=0 ↔ i=Fin.last n := by
    rw [←finRotate_last (n:=n), Equiv.apply_eq_iff_eq]
  calc
    _ = ∑ i : Fin (n+1), ((if i=0 then (1:ℚ) else 0) +
      (if i=Fin.last n then (-1)^n*c^(n+1) else 0)) := by
      apply Finset.sum_congr rfl; intro i hi
      by_cases h : i=0
      · subst i; simp [cyc, hne.symm, hrot, det_head hn, -finRotate_apply]
      · by_cases hh : i=Fin.last n
        · subst i; simp only [h, ↓reduceIte, cyc, hrot, Fin.val_last, Fin.succAbove_last,
            det_wrap, zero_add]; ring
        · simp [cyc,h,hh,hrot,-finRotate_apply]
    _ = _ := by simp [Finset.sum_add_distrib]

lemma det_cyc_odd (k : ℕ) (c : ℚ) : (cyc (2*k+3) c).det = 1+c^(2*k+3) := by
  rw [det_cyc (n:=2*k+2) (by omega)]
  simp only [pow_add, pow_mul]; norm_num; ring

/-- Port and integral-tail decoding in the Fin-indexed rational matrix representation. -/
lemma cyc_decode (k : ℕ) (a : ℚ) (z : Fin (2*k+2) → ℤ)
    (h : ∀ i, |((cyc (2*k+3) (1/2)) *ᵥ (Fin.cons a (fun j => (z j : ℚ)))) i| < 1) :
    |a+(∑ j, z j : ℤ)| < 1 ∧ ((∃ v : ℤ, a = v) → a=0 ∧ z=0) := by
  let w : Fin (2*k+3) → ℚ := Fin.cons a (fun j => (z j : ℚ))
  let zz (i : ℕ) : ℤ := if hi : i<2*k+2 then z ⟨i,hi⟩ else 0
  have hs (i : ℕ) (hi : i<2*k+2) :
      w ⟨i+1,by omega⟩ = (zz i : ℚ) := by
    change w ((⟨i,hi⟩ : Fin (2*k+2)).succ) = _
    simp only [w, Fin.cons_succ, zz, dif_pos hi]
  have hw : w 0 = a := rfl
  have hall (i : Fin (2*k+3)) : |2*w i + w (finRotate _ i)| < 2 := by
    have hh := h i
    rw [cyc_mulVec] at hh
    change |w i + 1/2*w (finRotate _ i)|<1 at hh
    rw [abs_lt] at *; constructor <;> linarith
  have h0 : |2*a+(zz 0 : ℚ)|<2 := by
    have hh := hall 0
    rw [hw, show finRotate (2*k+3) 0 = ⟨0+1,by omega⟩ from finRotate_of_lt (n:=2*k+2) (k:=0) (by omega)] at hh
    rwa [hs 0 (by omega)] at hh
  have hm (i : ℕ) (hi : i<2*k+1) : |2*(zz i : ℚ)+(zz (i+1) : ℚ)|<2 := by
    have hh := hall ⟨i+1,by omega⟩
    rw [finRotate_of_lt (show i+1<2*k+2 by omega), hs i (by omega), hs (i+1) (by omega)] at hh
    exact hh
  have hl : |2*(zz (2*k+1) : ℚ)+a|<2 := by
    have hh := hall (Fin.last (2*k+2))
    rw [finRotate_last, hw] at hh
    exact (hs (2*k+1) (by omega)) ▸ hh
  have hsum : (∑ i ∈ Finset.range (2*k+2), zz i) = ∑ j, z j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [zz]
  constructor
  · have hR := one_port_real zz (a:ℝ) k (by exact_mod_cast h0)
        (fun i hi => by exact_mod_cast hm i hi) (by exact_mod_cast hl)
    rw [hsum] at hR
    exact_mod_cast hR
  · rintro ⟨v,hv⟩
    rw [hv] at h0 hl ⊢
    have hI := integer_block zz v k (by exact_mod_cast h0)
        (fun i hi => by exact_mod_cast hm i hi) (by exact_mod_cast hl)
    constructor
    · exact_mod_cast hI.1
    · funext j
      simpa [zz,j.isLt] using hI.2 j (by omega)
end OddCycleGadget
