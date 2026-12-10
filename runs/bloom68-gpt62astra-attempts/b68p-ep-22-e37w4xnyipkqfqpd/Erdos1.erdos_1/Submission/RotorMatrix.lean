import Submission.RootCycleFlow
import Submission.DriftTransfer

/-! # From a cycle law and tree-mask count to an integer drift matrix -/

namespace RotorMatrix

open RootCycleFlow

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Assemble a matrix from its columns (in the convention used by `Drift`). -/
private def cols (f : I → I → ℤ) : Matrix I I ℤ := (Matrix.of f).transpose

omit [DecidableEq I] in
private theorem cols_mulVec (f : I → I → ℤ) (z : I → ℤ) :
    (cols f).mulVec z = ∑ i, z i • f i := by
  funext i
  simp [cols, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- One edge is selected at each vertex, the sink contributing the zero vector. -/
private def selected (u v : I → Option I) (x : I → Bool) : Matrix I I ℤ :=
  cols fun j => e (some j) - e (step u v x (some j))

omit [Fintype I] in
private theorem e_apply_of_ne (s : Option I) (i : I) (h : s ≠ some i) : e s i = 0 := by
  cases s with
  | none => rfl
  | some j =>
    have hij : i ≠ j := fun he => h (congrArg some he.symm)
    simp [e, hij]

/-- Block by first hitting time of the sink. Edges strictly lower the time,
so every diagonal block is the identity. -/
private theorem det_selected_tree {u v : I → Option I} {x : I → Bool} (ht : Tree u v x) :
    (selected u v x).det = 1 := by
  classical
  let d (i : I) := Nat.find (ht i)
  have drop {i j : I} (hj : step u v x (some j) = some i) : d i < d j := by
    have h : (step u v x)^[d j] (some j) = none := Nat.find_spec (ht j)
    cases hn : d j with
    | zero => rw [hn] at h; cases h
    | succ n =>
      rw [hn, Function.iterate_succ_apply, hj] at h
      exact Nat.lt_succ_of_le (Nat.find_min' (ht i) h)
  have entry (i j : I) (hle : d j ≤ d i) :
      selected u v x i j = if i = j then 1 else 0 := by
    have hn : step u v x (some j) ≠ some i := fun he => (not_lt_of_ge hle) (drop he)
    change e (some j) i - e (step u v x (some j)) i = _
    rw [e_apply_of_ne _ _ hn, sub_zero]
    exact Pi.single_apply j 1 i
  have upper : (selected u v x).BlockTriangular d := by
    intro i j h
    rw [entry i j h.le, if_neg]
    exact fun he => h.ne (congrArg d he.symm)
  have block (n : ℕ) : (selected u v x).toSquareBlock d n = 1 := by
    ext i j
    change selected u v x i.val j.val = (1 : Matrix {a // d a = n} {a // d a = n} ℤ) i j
    rw [entry i j (by rw [i.property, j.property]), Matrix.one_apply]
    simp only [Subtype.val_inj]
  rw [upper.det]
  simp [block]

/-- The indicator vector of a selected cycle is a nonzero kernel vector:
the sum of the columns on the cycle telescopes. -/
private theorem det_selected_not_tree {u v : I → Option I} {x : I → Bool} (ht : ¬Tree u v x) :
    (selected u v x).det = 0 := by
  classical
  obtain ⟨C, hC⟩ := cycle_of_not_tree ht
  obtain ⟨i, hi⟩ := hC.prop.1
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun j => if j ∈ C then 1 else 0, ?_, ?_⟩
  · intro hz
    simpa [hi] using congrFun hz i
  · rw [selected, cols_mulVec]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_mem_eq, Finset.sum_sub_distrib,
      cycle_sum hC e, sub_self]

open Classical in
/-- Multilinear expansion picks a labeled outgoing edge independently at every vertex. -/
private theorem det_rows (u v : I → Option I) :
    (cols (row u v)).det = ((Finset.univ.filter (Tree u v)).card : ℤ) := by
  classical
  let g (i : I) (b : Bool) : I → ℤ := e (some i) - e (if b then u i else v i)
  have hsum (i : I) : (∑ b, g i b) = row u v i := by
    simp only [Fintype.sum_bool, g, Bool.false_eq_true, ↓reduceIte, row, two_smul]
    abel
  have expansion := (Matrix.detRowAlternating (n := I) (R := ℤ)).toMultilinearMap.map_sum g
  change (Matrix.of (fun i => ∑ b, g i b)).det =
    ∑ x : I → Bool, (Matrix.of (fun i => g i (x i))).det at expansion
  calc
    (cols (row u v)).det = (cols (fun i => ∑ b, g i b)).det := by simp only [hsum]
    _ = ∑ x : I → Bool, (selected u v x).det := by
      simpa only [cols, selected, Matrix.det_transpose, g, step] using expansion
    _ = ∑ x : I → Bool, if Tree u v x then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : Tree u v x
      · simpa only [if_pos hx] using det_selected_tree hx
      · simpa only [if_neg hx] using det_selected_not_tree hx
    _ = _ := Finset.sum_boole _ _

omit [DecidableEq I] in
private theorem allMinus_tree {u v : I → Option I} {r : I} {H : ℤ}
    (law : CycleLaw u v r H) (hH : 0 < H) : Tree u v (fun _ => false) := by
  by_contra bad
  obtain ⟨C, hC⟩ := cycle_of_not_tree bad
  have h := (law _ _ hC).2
  simp [sign] at h
  omega

/-- If `D * M = A`, multiplication by `D` sends every column-lattice vector
of `M` into the span of the rotor relations. -/
private theorem drift_of_product {u v : I → Option I} {r : I} {H : ℕ}
    (law : CycleLaw u v r (H : ℤ)) (hH : (0 : ℤ) < H) (M : Matrix I I ℤ)
    (hm : cols (digit v) * M = cols (row u v)) : DriftRadix.Drift M H := by
  intro z hz hne
  have bits (i : I) : M.mulVec z i = -1 ∨ M.mulVec z i = 0 ∨ M.mulVec z i = 1 := by
    have := abs_le.mp (hz i)
    omega
  apply ternary_drift_bound law hH bits hne
  apply (Submodule.Quotient.mk_eq_zero _).2
  apply (Submodule.mem_span_range_iff_exists_fun ℤ).2
  refine ⟨z, ?_⟩
  calc
    _ = (cols (row u v)).mulVec z := (cols_mulVec _ _).symm
    _ = (cols (digit v)).mulVec (M.mulVec z) := by rw [Matrix.mulVec_mulVec, hm]
    _ = _ := cols_mulVec _ _

omit [DecidableEq I] in
private theorem reindex_drift {J : Type*} [Fintype J] (a : J ≃ I) {M : Matrix I I ℤ} {H : ℕ}
    (h : DriftRadix.Drift M H) : DriftRadix.Drift (M.submatrix a a) H := by
  intro z hz hn
  rw [Matrix.submatrix_mulVec_equiv] at hz hn ⊢
  simp only [Function.comp_apply, a.sum_comp] at hz ⊢
  exact h _ (fun i => by simpa using hz (a.symm i)) (fun he => hn (by rw [he]; rfl))

open Classical in
/-- Extract an integral drift matrix of dimension `Fintype.card I` from a positive
cycle law and a bound on the number of labeled tree masks. -/
theorem extract (u v : I → Option I) (r : I) (H : ℕ) (hH : 0 < H)
    (law : RootCycleFlow.CycleLaw u v r (H : ℤ)) (c : ℝ)
    (hcount : ((Finset.univ.filter (fun x : I → Bool => RootCycleFlow.Tree u v x)).card : ℝ) ≤
      c * 2 ^ Fintype.card I) :
    ∃ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℤ), M.det ≠ 0 ∧
      (M.det.natAbs : ℝ) ≤ c * 2 ^ k ∧ DriftRadix.Drift M H := by
  classical
  let A := cols (row u v)
  let D := cols (digit v)
  let M := D⁻¹ * A
  let trees := Finset.univ.filter (Tree u v)
  have hH' : (0 : ℤ) < H := by exact_mod_cast hH
  have hminus := allMinus_tree law hH'
  have hD : D.det = 1 := det_selected_tree hminus
  have hm : D * M = A := D.mul_nonsing_inv_cancel_left A (by rw [hD]; exact isUnit_one)
  have hdet : M.det = (trees.card : ℤ) := calc
    M.det = (D * M).det := by rw [Matrix.det_mul D M, hD, one_mul]
    _ = A.det := congrArg Matrix.det hm
    _ = _ := det_rows u v
  have hpos : 0 < trees.card := Finset.card_pos.mpr
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hminus⟩⟩
  let a := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, M.submatrix a a, ?_, ?_, ?_⟩
  · rw [Matrix.det_submatrix_equiv_self, hdet]
    exact Int.natCast_ne_zero.mpr hpos.ne'
  · simpa only [Matrix.det_submatrix_equiv_self, hdet, Int.natAbs_natCast] using hcount
  · exact reindex_drift a (drift_of_product law hH' M hm)

end RotorMatrix
