import Submission.PascalHarm13

/-! The integer splitter matrix for a Pascal triangle with a threshold feedback edge. -/

open Matrix Finset
namespace PascalMatrix2

abbrev Idx (m : ℕ) := Fin m × Fin (m+1)

def root {m : ℕ} (hm : 0 < m) : Idx m := (⟨0,hm⟩,0)

def valAt {m : ℕ} (a : ℕ) (hm : 0 < m) (z : Idx m → ℤ) (i j : ℕ) : ℤ :=
  if hi : i < m then if hj : j < m+1 then z (⟨i,hi⟩,⟨j,hj⟩) else 0
  else if a ≤ j then z (root hm) else 0

private def hit {m : ℕ} (p q : Idx m) : ℤ := if p = q then 1 else 0

@[simp] private theorem dot_hit {m : ℕ} (p : Idx m) (z : Idx m → ℤ) :
    hit p ⬝ᵥ z = z p := by simp [dotProduct,hit,ite_mul]

private def coord {m : ℕ} (i j : ℕ) : Idx m → ℤ :=
  if hi : i < m then if hj : j < m+1 then hit (⟨i,hi⟩,⟨j,hj⟩) else 0 else 0

private def base {m : ℕ} : Matrix (Idx m) (Idx m) ℤ := fun p =>
  (2 : ℤ) • hit p - (if p.2.val ≤ p.1.val then
    coord (p.1.val+1) p.2.val + coord (p.1.val+1) (p.2.val+1) else 0)

private def ret {m : ℕ} (a : ℕ) (p : Idx m) : ℤ :=
  if p.2.val ≤ p.1.val ∧ m ≤ p.1.val + 1 then
     (if a ≤ p.2.val then 1 else 0) + (if a ≤ p.2.val+1 then 1 else 0)
  else 0

def mat {m : ℕ} (a : ℕ) (hm : 0 < m) : Matrix (Idx m) (Idx m) ℤ := fun p =>
  base p - ret a p • hit (root hm)

private theorem mulVec_base {m : ℕ} (z : Idx m → ℤ) (p : Idx m) :
    (base *ᵥ z) p = 2*z p - (if p.2.val ≤ p.1.val then
      coord (p.1.val+1) p.2.val ⬝ᵥ z + coord (p.1.val+1) (p.2.val+1) ⬝ᵥ z else 0) := by
  change base p ⬝ᵥ z = _
  unfold base
  rw [sub_dotProduct, smul_dotProduct, dot_hit]
  by_cases h : p.2.val ≤ p.1.val <;> simp [h,add_dotProduct]

theorem mulVec_mat {m : ℕ} (a : ℕ) (hm : 0 < m) (z : Idx m → ℤ) (p : Idx m) :
    (mat a hm *ᵥ z) p = 2*z p - (if p.2.val ≤ p.1.val then
      valAt a hm z (p.1.val+1) p.2.val + valAt a hm z (p.1.val+1) (p.2.val+1) else 0) := by
  change (base p - ret a p • hit (root hm)) ⬝ᵥ z = _
  rw [sub_dotProduct,smul_dotProduct,dot_hit]
  change (base *ᵥ z) p - ret a p * z (root hm) = _
  rw [mulVec_base]
  by_cases h : p.2.val ≤ p.1.val
  · have hJ : p.2.val+1 < m+1 := by have := p.1.isLt; omega
    by_cases hi : p.1.val+1 < m
    · simp [h, hi, not_le_of_gt hi, p.2.isLt,hJ,valAt,coord,ret]
    · simp [h, hi, le_of_not_gt hi,valAt,coord,ret]
      split_ifs <;> ring
  · simp [h,ret]

private theorem coord_eq_zero {m i j : ℕ} {q : Idx m} (hne : i ≠ q.1.val) :
    coord i j q = 0 := by
  unfold coord
  split <;> try rfl
  split <;> try rfl
  rename_i hi hj
  apply if_neg
  intro e
  exact hne (congrArg (fun p : Idx m => p.1.val) e)

private theorem base_earlier {m : ℕ} {p q : Idx m} (h : q.1.val ≤ p.1.val) :
    base p q = 2 * hit p q := by
  have H : p.1.val+1 ≠ q.1.val := by omega
  by_cases hg : p.2.val ≤ p.1.val <;> simp [base,hg, coord_eq_zero H]

private theorem det_base {m : ℕ} : (@base m).det = 2 ^ (Fintype.card (Idx m)) := by
  let T : Matrix (Lex (Idx m)) (Lex (Idx m)) ℤ := base.submatrix ofLex ofLex
  have h : T.IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    have hf := (Prod.Lex.lt_iff'.1 hj).1
    have he : ofLex i ≠ ofLex j := fun e => (ne_of_gt hj) (ofLex.injective e)
    change base (ofLex i) (ofLex j) = 0
    rw [base_earlier hf]
    simp [hit, he]
  rw [← Matrix.det_submatrix_equiv_self ofLex (@base m), Matrix.det_of_isUpperTriangular h]
  simp [T, base_earlier le_rfl, hit]

private def V {m : ℕ} (a : ℕ) (p : Idx m) : ℤ :=
  if p.2.val ≤ p.1.val then PascalHarm13.pot a m p.1.val p.2.val else 0

private theorem base_V {m a : ℕ} (p : Idx m) :
    (base *ᵥ V a) p = (2:ℤ)^m * ret a p := by
  rw [mulVec_base]
  by_cases h : p.2.val ≤ p.1.val
  · have hj : p.2.val+1 < m+1 := by have := p.1.isLt; omega
    have hs := PascalHarm13.pot_step (a:=a) (j:=p.2.val) p.1.isLt
    by_cases hi : p.1.val+1 < m
    · have hx : p.2.val ≤ p.1.val+1 := by omega
      simp [V, h, coord, ret, hi, not_le_of_gt hi, p.2.isLt, hj, hx, hs]
    · have he : p.1.val+1 = m := by have := p.1.isLt; omega
      rw [he, PascalHarm13.pot_end, PascalHarm13.pot_end] at hs
      simp [V,h,coord,hi,ret,le_of_not_gt hi,hs]
      split_ifs <;> ring
  · simp [h,V,ret]

private theorem update_mat {m a : ℕ} (hm : 0 < m) :
    (@base m).updateCol (root hm) ((mat a hm).col (root hm)) = mat a hm := by
  ext p q
  by_cases h : q = root hm
  · subst q; simp [Matrix.col]
  · simp [updateCol_ne h,mat,hit,Ne.symm h]

private theorem det_mat_aux {m a : ℕ} (hm : 0 < m) :
    (2:ℤ)^m * (mat a hm).det = ((2:ℤ)^m - V a (root hm)) * (@base m).det := by
  let r := root hm
  let D : ℤ := 2^m
  let c := D • hit r - V a
  have hcol : (D • (mat a hm).col r) = fun p => ∑ q, c q • base p q := by
    funext p
    have hev := base_V (m:=m) (a:=a) p
    calc (D • (mat a hm).col r) p = D * base p r - (base *ᵥ V a) p := by
          simp [r,D,mat,hit,hev, Matrix.col]; ring
         _ = _ := by
          simp only [c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
          congr 1
          · simp [hit,mul_ite,ite_mul]
          · simp only [mulVec, dotProduct, mul_comm]
  calc D * (mat a hm).det = D * ((@base m).updateCol r ((mat a hm).col r)).det := by rw [update_mat]
       _ = ((@base m).updateCol r (D • (mat a hm).col r)).det := by rw [det_updateCol_smul]
       _ = c r * (@base m).det := by rw [hcol,det_updateCol_sum]; rfl
       _ = _ := by simp [c,r,hit,D]

/-- Normalized determinant equals the proportion of terminal paths below the feedback threshold. -/
theorem det_mat {m : ℕ} (a : ℕ) (hm : 0 < m) :
    ((mat a hm).det : ℝ) = 2^(Fintype.card (Idx m)) *
      (1 - ((PascalHarm13.mass a m 0 0 : ℕ) : ℝ) / 2^m) := by
  have h := det_mat_aux (a:=a) hm
  rw [det_base] at h
  have hV : V a (root hm) = PascalHarm13.mass a m 0 0 := by simp [V, root, PascalHarm13.pot]
  rw [hV] at h
  have he : (2:ℝ)^m * ((mat a hm).det:ℝ) = ((2:ℝ)^m - (PascalHarm13.mass a m 0 0:ℝ)) * 2^(Fintype.card (Idx m)) := by exact_mod_cast h
  field_simp
  linarith

end PascalMatrix2
