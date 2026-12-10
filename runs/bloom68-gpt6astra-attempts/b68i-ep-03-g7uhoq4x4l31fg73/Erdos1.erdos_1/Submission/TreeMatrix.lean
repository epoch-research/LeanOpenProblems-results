import Submission.Core

/-! The leaf-flow matrix of a finite decision tree. -/

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace DSSCounterexample
namespace TreeMatrixAux

open DecisionTree Matrix

/-- Leaves also serve as coordinate labels, with one distinguished common coordinate. -/
abbrev Idx : DecisionTree → Type
  | .leaf _ => Unit
  | .fork p m => Idx p ⊕ Idx m

noncomputable instance idxFintype (t : DecisionTree) : Fintype (Idx t) := by
  induction t with
  | leaf b => exact inferInstanceAs (Fintype Unit)
  | fork p m hp hm => exact inferInstanceAs (Fintype (Idx p ⊕ Idx m))

noncomputable instance idxDecidableEq (t : DecisionTree) : DecidableEq (Idx t) := by
  induction t with
  | leaf b => exact inferInstanceAs (DecidableEq Unit)
  | fork p m hp hm => exact inferInstanceAs (DecidableEq (Idx p ⊕ Idx m))

def common : (t : DecisionTree) → Idx t
  | .leaf _ => ()
  | .fork p _ => Sum.inl (common p)

def marked : (t : DecisionTree) → Idx t → Bool
  | .leaf b, _ => b
  | .fork p m, .inl i => marked p i
  | .fork p m, .inr i => marked m i

noncomputable def base : (t : DecisionTree) → Matrix (Idx t) (Idx t) ℤ
  | .leaf _, _, _ => 1
  | .fork p m, .inl i, .inl j => base p i j
  | .fork p m, .inr _, .inl j => if j = common p then 1 else 0
  | .fork p m, .inl _, .inr j => if j = common m then 1 else 0
  | .fork p m, .inr i, .inr j => if j = common m then -1 else base m i j

@[simp] theorem base_common (t : DecisionTree) (i : Idx t) :
    base t i (common t) = 1 := by
  induction t with
  | leaf b => rfl
  | fork p m hp hm => cases i <;> simp [base, common, hp]

noncomputable def cost (t : DecisionTree) (i : Idx t) : ℤ :=
  if marked t i then 1 else 2

noncomputable def mat (t : DecisionTree) : Matrix (Idx t) (Idx t) ℤ :=
  (base t).updateCol (common t) (cost t)

@[simp] theorem mat_common (t : DecisionTree) (i : Idx t) :
    mat t i (common t) = cost t i := by simp [mat]

theorem mat_other (t : DecisionTree) (i j : Idx t) (hj : j ≠ common t) :
    mat t i j = base t i j := by simp [mat, Matrix.updateCol_ne hj]

@[simp] theorem sum_fork (p m : DecisionTree) (v : Idx (.fork p m) → ℤ) :
    ∑ i, v i = (∑ i, v (.inl i)) + ∑ i, v (.inr i) :=
  Fintype.sum_sum_type v

@[simp] theorem vec_base_common (t : DecisionTree) (v : Idx t → ℤ) :
    vecMul v (base t) (common t) = ∑ i, v i := by
  simp [Matrix.vecMul, dotProduct]

theorem vec_base_left (p m : DecisionTree) (v : Idx (.fork p m) → ℤ)
    (j : Idx p) (hj : j ≠ common p) :
    vecMul v (base (.fork p m)) (.inl j) = vecMul (fun i => v (.inl i)) (base p) j := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, base, hj]

theorem vec_base_right (p m : DecisionTree) (v : Idx (.fork p m) → ℤ)
    (j : Idx m) (hj : j ≠ common m) :
    vecMul v (base (.fork p m)) (.inr j) = vecMul (fun i => v (.inr i)) (base m) j := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, base, hj]

@[simp] theorem vec_base_root (p m : DecisionTree) (v : Idx (.fork p m) → ℤ) :
    vecMul v (base (.fork p m)) (.inr (common m)) =
      (∑ i, v (.inl i)) - ∑ i, v (.inr i) := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, base, sub_eq_add_neg]

/-- Internal cube constraints make every integer leaf coefficient have the root's weak sign. -/
theorem flow_nonneg (t : DecisionTree) (v : Idx t → ℤ)
    (hint : ∀ j, j ≠ common t → |vecMul v (base t) j| ≤ 1)
    (hroot : 0 ≤ ∑ i, v i) : ∀ i, 0 ≤ v i := by
  induction t with
  | leaf b =>
      intro i
      change 0 ≤ ∑ i : Unit, v i at hroot
      cases i
      simpa using hroot
  | fork p m hp hm =>
      have hd := hint (.inr (common m)) (Sum.inr_ne_inl)
      rw [vec_base_root, abs_le] at hd
      rw [sum_fork] at hroot
      have hp0 : 0 ≤ ∑ i, v (.inl i) := by omega
      have hm0 : 0 ≤ ∑ i, v (.inr i) := by omega
      have hp' := hp (fun i => v (.inl i)) (fun j hj => by
        simpa only [vec_base_left p m v j hj] using
          hint (.inl j) (fun h => hj (Sum.inl.inj h))) hp0
      have hm' := hm (fun i => v (.inr i)) (fun j hj => by
        simpa only [vec_base_right p m v j hj] using
          hint (.inr j) (Sum.inr_ne_inl)) hm0
      intro i
      cases i with
      | inl i => exact hp' i
      | inr i => exact hm' i

@[simp] theorem base_row_sum_fork_left (p m : DecisionTree) (i : Idx p) :
    ∑ j, base (.fork p m) (.inl i) j = (∑ j, base p i j) + 1 := by
  simp [Fintype.sum_sum_type, base]

@[simp] theorem base_row_sum_fork_right (p m : DecisionTree) (i : Idx m) :
    ∑ j, base (.fork p m) (.inr i) j = (∑ j, base m i j) - 1 := by
  have he : (fun j => if j = common m then (-1 : ℤ) else base m i j) =
      Function.update (base m i) (common m) (-1) := by
    ext j
    simp [Function.update_apply, eq_comm]
  simp only [Fintype.sum_sum_type, base, he]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Finset.sum_update_of_mem]
  · simp
  · exact Finset.mem_univ _

/-- Each accepted unmodified path has the prescribed coordinate sum. -/
theorem accepted_row_sum (t : DecisionTree) (h : ℤ) (hg : t.Good h)
    (i : Idx t) (hi : marked t i = true) : ∑ j, base t i j = h + 1 := by
  induction t generalizing h with
  | leaf b =>
      have hh : h = 0 := hg hi
      subst h
      change (∑ j : Unit, (1 : ℤ)) = 0 + 1
      simp
  | fork p m hp hm =>
      rcases hg with ⟨hgp, hgm⟩
      cases i with
      | inl i =>
          rw [base_row_sum_fork_left, hp (h - 1) hgp i hi]
          ring
      | inr i =>
          rw [base_row_sum_fork_right, hm (h + 1) hgm i hi]
          ring

@[simp] theorem cost_pos (t : DecisionTree) (i : Idx t) : 0 < cost t i := by
  unfold cost
  split <;> norm_num

theorem accepted_mat_row_sum (t : DecisionTree) (h : ℤ) (hg : t.Good h)
    (i : Idx t) (hi : marked t i = true) : ∑ j, mat t i j = h + 1 := by
  have he : mat t i = base t i := by
    ext j
    by_cases hj : j = common t
    · subst j
      simp [cost, hi]
    · exact mat_other t i j hj
  rw [he]
  exact accepted_row_sum t h hg i hi

@[simp] theorem vec_mat_common (t : DecisionTree) (v : Idx t → ℤ) :
    vecMul v (mat t) (common t) = ∑ i, v i * cost t i := by
  simp [Matrix.vecMul, dotProduct]

theorem ternary_internal (t : DecisionTree) (v : Idx t → ℤ)
    (hv : Ternary (vecMul v (mat t))) :
    ∀ j, j ≠ common t → |vecMul v (base t) j| ≤ 1 := by
  intro j hj
  convert hv j using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  change v i * base t i j = v i * mat t i j
  rw [mat_other t i j hj]

theorem positive_rigidity (t : DecisionTree) (h : ℤ) (hg : t.Good h)
    (v : Idx t → ℤ) (hv : Ternary (vecMul v (mat t)))
    (hroot : 0 ≤ ∑ i, v i) : v = 0 ∨ ∑ j, vecMul v (mat t) j = h + 1 := by
  have hn := flow_nonneg t v (ternary_internal t v hv) hroot
  have hc : (∑ i, v i * cost t i) ≤ 1 := by
    simpa using (abs_le.mp (hv (common t))).2
  have hle : (∑ i, v i) ≤ ∑ i, v i * cost t i := by
    apply Finset.sum_le_sum
    intro i hi
    have hp := cost_pos t i
    nlinarith [hn i]
  have hr1 : ∑ i, v i ≤ 1 := hle.trans hc
  by_cases hz : (∑ i, v i) = 0
  · left
    ext i
    have hvi := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    simp only [hz] at hvi
    exact le_antisymm hvi (hn i)
  · right
    have hr : (∑ i, v i) = 1 := by omega
    have hmarked : ∀ i, v i ≠ 0 → marked t i = true := by
      intro i hi
      have hvi : 1 ≤ v i := by have := hn i; omega
      have hb : v i * cost t i ≤ 1 := le_trans
        (Finset.single_le_sum (fun j _ => mul_nonneg (hn j) (le_of_lt (cost_pos t j)))
          (Finset.mem_univ i)) hc
      cases hm : marked t i
      · simp [cost, hm] at hb
        omega
      · rfl
    calc
      ∑ j, vecMul v (mat t) j = ∑ i, v i * (∑ j, mat t i j) := by
        simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ i, v i * (h + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hvi : v i = 0
        · simp [hvi]
        · rw [accepted_mat_row_sum t h hg i (hmarked i hvi)]
      _ = h + 1 := by rw [← Finset.sum_mul, hr, one_mul]

theorem rigidity (t : DecisionTree) (h : ℤ) (hg : t.Good h)
    (v : Idx t → ℤ) (hv : Ternary (vecMul v (mat t))) :
    v = 0 ∨ ∑ j, vecMul v (mat t) j = h + 1 ∨
      ∑ j, vecMul v (mat t) j = -(h + 1) := by
  by_cases hp : 0 ≤ ∑ i, v i
  · rcases positive_rigidity t h hg v hv hp with hz | hh
    · exact Or.inl hz
    · exact Or.inr (Or.inl hh)
  · have hn : Ternary (vecMul (-v) (mat t)) := by
      intro i
      simpa [Matrix.neg_vecMul] using hv i
    have hsum : 0 ≤ ∑ i, (-v) i := by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      omega
    rcases positive_rigidity t h hg (-v) hn hsum with hz | hh
    · left
      simpa using hz
    · right; right
      simp only [Matrix.neg_vecMul, Pi.neg_apply, Finset.sum_neg_distrib] at hh
      omega

section Merge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Replace two columns by their sum and difference. -/
def merge (A : Matrix ι ι ℤ) (i j : ι) : Matrix ι ι ℤ :=
  (A.updateCol i (fun k => A k i + A k j)).updateCol j (fun k => A k i - A k j)

theorem det_merge (A : Matrix ι ι ℤ) (i j : ι) (hij : i ≠ j) :
    (merge A i j).det = -2 * A.det := by
  let E := A.updateCol i (fun k => A k i + A k j)
  have he : merge A i j = E.updateCol j
      (((-2 : ℤ) • (fun k => E k j)) + (fun k => E k i)) := by
    unfold merge
    apply congrArg (E.updateCol j)
    ext k
    simp [E, hij.symm]
    ring
  rw [he, det_updateCol_add, det_updateCol_smul, updateCol_eq_self,
    det_updateCol_eq_zero hij, add_zero]
  rw [show E.det = A.det from det_updateCol_add_self A hij]

end Merge

theorem base_fork_eq_merge (p m : DecisionTree) :
    base (.fork p m) = merge (fromBlocks (base p) 0 0 (base m))
      (.inl (common p)) (.inr (common m)) := by
  ext i j
  cases i <;> cases j <;>
    simp [merge, Matrix.updateCol_apply, Function.update_apply, base, eq_comm]
  aesop

@[simp] theorem det_base_fork (p m : DecisionTree) :
    (base (.fork p m)).det = -2 * (base p).det * (base m).det := by
  rw [base_fork_eq_merge, det_merge _ _ _ Sum.inl_ne_inr,
    det_fromBlocks_zero₂₁]
  ring

/-- The all-common-one matrix has the familiar power-of-two determinant. -/
theorem abs_det_base (t : DecisionTree) :
    |((base t).det : ℝ)| = (2 : ℝ) ^ Fintype.card (Idx t) / 2 := by
  induction t with
  | leaf b =>
      have he : (base (.leaf b)).det = 1 := Matrix.det_unique _
      rw [he]
      norm_num [Idx, Fintype.card_unit]
  | fork p m hp hm =>
      have he := congrArg (fun z : ℤ => |(z : ℝ)|) (det_base_fork p m)
      rw [he]
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, abs_mul, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hp, hm]
      change 2 * (2 ^ Fintype.card (Idx p) / 2) * (2 ^ Fintype.card (Idx m) / 2) =
        2 ^ Fintype.card (Idx p ⊕ Idx m) / (2 : ℝ)
      rw [Fintype.card_sum, pow_add]
      ring

noncomputable def weight : (t : DecisionTree) → Idx t → ℝ
  | .leaf _, _ => 1
  | .fork p m, .inl i => weight p i / 2
  | .fork p m, .inr i => weight m i / 2

@[simp] theorem weight_sum (t : DecisionTree) : ∑ i, weight t i = 1 := by
  induction t with
  | leaf b => simp [weight]
  | fork p m hp hm =>
      simp only [Fintype.sum_sum_type, weight, ← Finset.sum_div, hp, hm]
      norm_num

/-- The mean common entry is two minus the accepted fair-routing mass. -/
theorem weight_cost (t : DecisionTree) :
    (∑ i, weight t i * (cost t i : ℝ)) = 2 - (t.mass : ℝ) := by
  induction t with
  | leaf b => cases b <;> norm_num [weight, cost, marked, mass]
  | fork p m hp hm =>
      rw [Fintype.sum_sum_type]
      change (∑ i, weight p i / 2 * (cost p i : ℝ)) +
        (∑ i, weight m i / 2 * (cost m i : ℝ)) = _
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div, ← Finset.sum_div, hp, hm]
      simp only [mass, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
      ring

/-- Fair routing cancels every internal coordinate. -/
theorem routing (t : DecisionTree) (j : Idx t) :
    (∑ i, weight t i * (base t i j : ℝ)) = if j = common t then 1 else 0 := by
  induction t with
  | leaf b => cases j; simp [base, weight, common]
  | fork p m hp hm =>
      cases j with
      | inl j =>
          by_cases hj : j = common p
          · subst j
            norm_num [Fintype.sum_sum_type, weight, base, common, ← Finset.sum_div, weight_sum]
          · simp [Fintype.sum_sum_type, weight, base, common, hj, div_mul_eq_mul_div,
              ← Finset.sum_div, hp]
      | inr j =>
          by_cases hj : j = common m
          · subst j
            norm_num [Fintype.sum_sum_type, weight, base, common, ← Finset.sum_div, weight_sum]
            exact Sum.inr_ne_inl
          · simp [Fintype.sum_sum_type, weight, base, common, hj, div_mul_eq_mul_div,
              ← Finset.sum_div, hm]

/-- A cofactor identity; unlike the inverse-matrix proof it needs no nonsingularity premise. -/
theorem det_updateCol_of_route {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (c : ι) (w a : ι → ℝ)
    (hw : vecMul w A = Pi.single c 1) :
    (A.updateCol c a).det = A.det * ∑ i, w i * a i := by
  have hadj : vecMul (Pi.single c 1) A.adjugate = A.det • w := by
    rw [← hw, vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
  have he : ∀ i, A.adjugate c i = A.det * w i := by
    intro i
    simpa using congrFun hadj i
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  simp only [mulVec, dotProduct, he, mul_assoc, Finset.mul_sum]

theorem det_mat (t : DecisionTree) :
    ((mat t).det : ℝ) = ((base t).det : ℝ) * (2 - (t.mass : ℝ)) := by
  have hw : vecMul (weight t) ((base t).map (Int.castRingHom ℝ)) =
      Pi.single (common t) 1 := by
    ext j
    simpa [vecMul, dotProduct, Pi.single_apply, eq_comm] using routing t j
  have hd := det_updateCol_of_route ((base t).map (Int.castRingHom ℝ)) (common t)
    (weight t) (fun i => (cost t i : ℝ)) hw
  rw [weight_cost] at hd
  simp only [Int.cast_det]
  simpa only [mat, Matrix.map_updateCol, Int.coe_castRingHom, Function.comp_def] using hd

theorem mass_bounds (t : DecisionTree) : 0 ≤ (t.mass : ℝ) ∧ (t.mass : ℝ) ≤ 1 := by
  induction t with
  | leaf b => cases b <;> norm_num [mass]
  | fork p m hp hm =>
      simp only [mass, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
      constructor <;> linarith

theorem abs_det_mat (t : DecisionTree) :
    |((mat t).det : ℝ)| = (2 : ℝ) ^ Fintype.card (Idx t) * (1 - (t.mass : ℝ) / 2) := by
  have hm : 0 ≤ 2 - (t.mass : ℝ) := by linarith [(mass_bounds t).2]
  rw [det_mat, abs_mul, abs_det_base, abs_of_nonneg hm]
  ring

theorem det_mat_ne_zero (t : DecisionTree) : (mat t).det ≠ 0 := by
  intro hz
  have hd := abs_det_mat t
  rw [hz, Int.cast_zero, abs_zero] at hd
  have hp : 0 < (2 : ℝ) ^ Fintype.card (Idx t) := by positivity
  have hm := (mass_bounds t).2
  nlinarith

end TreeMatrixAux
/-- Every finite marked decision tree gives an integral square matrix with the
exact routing determinant and only the prescribed nonzero ternary heights. -/
theorem tree_matrix (t : DecisionTree) (H : ℤ) (hg : t.Good (H - 1)) :
    ∃ d : ℕ, 0 < d ∧ ∃ M : Matrix (Fin d) (Fin d) ℤ,
      M.det ≠ 0 ∧
      (|(M.det : ℝ)| = (2 : ℝ) ^ d * (1 - (t.mass : ℝ) / 2)) ∧
      (∀ v : Fin d → ℤ, Ternary (Matrix.vecMul v M) →
        v = 0 ∨ (∑ i, (Matrix.vecMul v M) i) = H ∨
          (∑ i, (Matrix.vecMul v M) i) = -H) := by
  let d := Fintype.card (TreeMatrixAux.Idx t)
  let e : TreeMatrixAux.Idx t ≃ Fin d := Fintype.equivFin _
  let M : Matrix (Fin d) (Fin d) ℤ := (TreeMatrixAux.mat t).submatrix e.symm e.symm
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨TreeMatrixAux.common t⟩
  refine ⟨d, hd, M, ?_, ?_, ?_⟩
  · simpa only [M, Matrix.det_submatrix_equiv_self] using TreeMatrixAux.det_mat_ne_zero t
  · simpa only [M, Matrix.det_submatrix_equiv_self] using TreeMatrixAux.abs_det_mat t
  · intro v hv
    have hvec : Matrix.vecMul v M =
        (Matrix.vecMul (v ∘ e) (TreeMatrixAux.mat t)) ∘ e.symm :=
      Matrix.submatrix_vecMul_equiv _ _ _ _
    have hv' : Ternary (Matrix.vecMul (v ∘ e) (TreeMatrixAux.mat t)) := by
      intro i
      simpa only [hvec, Function.comp_apply, Equiv.symm_apply_apply] using hv (e i)
    have hsum : (∑ i, (Matrix.vecMul v M) i) =
        ∑ i, (Matrix.vecMul (v ∘ e) (TreeMatrixAux.mat t)) i := by
      rw [hvec]
      exact e.symm.sum_comp _
    have hr := TreeMatrixAux.rigidity t (H - 1) hg (v ∘ e) hv'
    simp only [sub_add_cancel] at hr
    rcases hr with hz | hp | hn
    · left
      ext i
      simpa using congrFun hz (e.symm i)
    · exact Or.inr (Or.inl (hsum.trans hp))
    · exact Or.inr (Or.inr (hsum.trans hn))

end DSSCounterexample


