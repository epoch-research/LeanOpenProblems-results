import Submission.Base

/-! # A triangular matrix of integer leaf sums

The tag row sums all leaf rows. The row indexed by an internal node sums
just the leaf rows in its left subtree. Coordinates are sorted by level,
with the tag in level zero. -/

namespace Erdos1Construction

namespace HaarMatrix

private theorem card_leaf (d : ℕ) : Fintype.card (Leaf d) = 2 ^ d := by
  induction d with
  | zero => change Fintype.card Unit = 2 ^ 0; simp
  | succ d ih =>
    change Fintype.card (Leaf d ⊕ Leaf d) = 2 ^ (d + 1)
    rw [Fintype.card_sum, ih, pow_succ]; omega

private theorem card_coords (d : ℕ) : Fintype.card (Option (Node d)) = 2 ^ d := by
  induction d with
  | zero => change Fintype.card (Option Empty) = 2 ^ 0; simp
  | succ d ih =>
    change Fintype.card (Option (Option (Node d ⊕ Node d))) = 2 ^ (d + 1)
    simp only [Fintype.card_option, Fintype.card_sum] at ih ⊢
    rw [pow_succ]; omega

private theorem sum_succ (d : ℕ) (f : Leaf (d + 1) → ℤ) :
    ∑ p, f p = (∑ p : Leaf d, f (.inl p)) + ∑ p : Leaf d, f (.inr p) :=
  Fintype.sum_sum_type (show Leaf d ⊕ Leaf d → ℤ from f)

/-- Level of a node relative to the root. -/
private def level : (d : ℕ) → Node d → ℕ
  | 0, v => nomatch v
  | _ + 1, none => 0
  | d + 1, some (.inl v) => level d v + 1
  | d + 1, some (.inr v) => level d v + 1

private def key (d : ℕ) : Option (Node d) → ℕ
  | none => 0
  | some v => level d v + 1

private theorem ordered_coords (d : ℕ) :
    ∃ e : Fin (2^d) ≃ Option (Node d), Monotone (fun i => key d (e i)) := by
  let b := (Fintype.equivFinOfCardEq (card_coords d)).symm
  let f := fun i : Fin (2^d) => key d (b i)
  exact ⟨(Tuple.sort f).trans b, Tuple.monotone_sort f⟩

/-- Indicator of the left half of the subtree at `v`. -/
private def half : (d : ℕ) → Node d → Leaf d → ℤ
  | 0, v, _ => nomatch v
  | _ + 1, none, .inl _ => 1
  | _ + 1, none, .inr _ => 0
  | d + 1, some (.inl v), .inl p => half d v p
  | _ + 1, some (.inl _), .inr _ => 0
  | _ + 1, some (.inr _), .inl _ => 0
  | d + 1, some (.inr v), .inr p => half d v p

/-- Number of leaves contributing to a node's own diagonal entry. -/
private def width : (d : ℕ) → Node d → ℤ
  | 0, v => nomatch v
  | d + 1, none => 2 ^ d
  | d + 1, some (.inl v) => width d v
  | d + 1, some (.inr v) => width d v

private theorem width_pos (d : ℕ) (v : Node d) : 1 ≤ width d v := by
  induction d with
  | zero => exact nomatch v
  | succ d ih =>
    rcases v with _ | (v | v)
    · exact one_le_pow₀ (by norm_num : 1 ≤ (2 : ℤ))
    · exact ih v
    · exact ih v

/-- The two equally large halves cancel at every detail of a whole tree. -/
private theorem path_sum (d : ℕ) (v : Node d) : ∑ p, path d p v = 0 := by
  induction d with
  | zero => exact nomatch v
  | succ d ih =>
    rcases v with _ | (v | v) <;> simp [sum_succ, path, ih]

private theorem half_diag (d : ℕ) (v : Node d) :
    ∑ p, half d v p * path d p v = width d v := by
  induction d with
  | zero => exact nomatch v
  | succ d ih =>
    rcases v with _ | (v | v) <;> simp [sum_succ, path, half, width, card_leaf, ih]

/-- In a row indexed by `v`, any other node at the same or a later level
has zero entry. Within a single child tree this is the induction hypothesis;
in the root row it follows from cancellation of a whole subtree. -/
private theorem half_zero (d : ℕ) (v j : Node d) (hle : level d v ≤ level d j) (hne : v ≠ j) :
    ∑ p, half d v p * path d p j = 0 := by
  induction d with
  | zero => exact nomatch v
  | succ d ih =>
    rcases v with _ | (v | v) <;> rcases j with _ | (j | j) <;>
      simp_all [level, sum_succ, path, half, path_sum]
    · exact (hne rfl).elim
    all_goals exact ih v j hle (by rintro rfl; exact hne rfl)

private def mask (d : ℕ) : Option (Node d) → Leaf d → ℤ
  | none => fun _ => 1
  | some v => half d v

private def diag {d : ℕ} (w : Leaf d → ℤ) : Option (Node d) → ℤ
  | none => ∑ p, w p
  | some v => width d v

private theorem flow_diag {d : ℕ} (w : Leaf d → ℤ) (i : Option (Node d)) :
    flow w (mask d i) i = diag w i := by
  cases i <;> simp [flow, mask, row, diag, half_diag]

private theorem flow_zero {d : ℕ} (w : Leaf d → ℤ) (i j : Option (Node d))
    (hle : key d i ≤ key d j) (hne : i ≠ j) : flow w (mask d i) j = 0 := by
  cases i with
  | none =>
    cases j with
    | none => exact (hne rfl).elim
    | some j => simpa [flow, mask, row] using path_sum d j
  | some v =>
    cases j with
    | none => simp [key] at hle
    | some j =>
      simpa [flow, mask, row] using half_zero d v j (by simpa [key] using hle) (by simpa using hne)

private theorem diag_pos {d : ℕ} (w : Leaf d → ℤ) (hw : ∀ p, 1 ≤ w p)
    (i : Option (Node d)) : 1 ≤ diag w i := by
  cases i with
  | none =>
    calc
      1 ≤ (2 : ℤ) ^ d := one_le_pow₀ (by norm_num)
      _ = ∑ _ : Leaf d, (1 : ℤ) := by simp [card_leaf]
      _ ≤ ∑ p, w p := Finset.sum_le_sum fun p _ => hw p
  | some v => exact width_pos d v

private def matrix {d : ℕ} (w : Leaf d → ℤ) (e : Fin (2^d) ≃ Option (Node d)) :
    Matrix (Fin (2^d)) (Fin (2^d)) ℤ := fun i j => flow w (mask d (e i)) (e j)

private theorem lower {d : ℕ} (w : Leaf d → ℤ) (e : Fin (2^d) ≃ Option (Node d))
    (he : Monotone (fun i => key d (e i))) : (matrix w e).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  exact flow_zero w _ _ (he hij.le) (fun h => hij.ne (e.injective h))

private def nodeProd (d : ℕ) : ℤ := ∏ v : Node d, width d v

private theorem nodeProd_succ (d : ℕ) :
    nodeProd (d + 1) = 2 ^ d * (nodeProd d) ^ 2 := by
  let f : Option (Node d ⊕ Node d) → ℤ := width (d + 1)
  calc
    nodeProd (d + 1) = f none * ∏ j, f (some j) := Fintype.prod_option f
    _ = _ := by rw [Fintype.prod_sum_type, pow_two]; rfl

/-- The root contributes `2^d` and each child tree contributes the same
product. After scaling, the product therefore squares at each step. -/
private theorem nodeProd_scaled (d : ℕ) :
    nodeProd d * (2 : ℤ) ^ (d + 1) = (2 : ℤ) ^ (2 ^ d) := by
  induction d with
  | zero =>
    have h : nodeProd 0 = 1 := Fintype.prod_empty (show Empty → ℤ from width 0)
    simp [h]
  | succ d ih =>
    calc
      nodeProd (d + 1) * (2 : ℤ) ^ (d + 1 + 1) = (nodeProd d * 2 ^ (d + 1)) ^ 2 := by
        rw [nodeProd_succ, pow_succ (2 : ℤ) (d + 1), pow_succ (2 : ℤ) d]
        ring
      _ = (2 : ℤ) ^ (2 ^ (d + 1)) := by rw [ih, pow_succ (2 : ℕ) d, pow_mul]

private theorem det_scaled {d : ℕ} (w : Leaf d → ℤ) (e : Fin (2^d) ≃ Option (Node d))
    (hl : (matrix w e).IsLowerTriangular) :
    (matrix w e).det * (2 : ℤ) ^ (d + 1) = (∑ p, w p) * (2 : ℤ) ^ (2 ^ d) := by
  have hd : (matrix w e).det = (∑ p, w p) * nodeProd d := calc
    (matrix w e).det = ∏ i, matrix w e i i := Matrix.det_of_isLowerTriangular _ hl
    _ = ∏ t, diag w t := Fintype.prod_equiv e _ _ (fun i => flow_diag w (e i))
    _ = _ := Fintype.prod_option _
  rw [hd, mul_assoc, nodeProd_scaled]

private theorem row_span {d : ℕ} (w : Leaf d → ℤ) (e : Fin (2^d) ≃ Option (Node d))
    (z : Fin (2^d) → ℤ) :
    ∃ u : Leaf d → ℤ, ∀ i, Matrix.vecMul z (matrix w e) i = flow w u (e i) := by
  refine ⟨fun p => ∑ j, z j * mask d (e j) p, ?_⟩
  intro i
  simp only [Matrix.vecMul_apply_eq_sum, matrix, flow, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

end HaarMatrix

open HaarMatrix in
/-- A positive-diagonal triangular matrix of integer leaf flows, with an
exact determinant formula for arbitrary positive integral leaf prices. -/
theorem tree_matrix (d : ℕ) (w : Leaf d → ℤ) (hw : ∀ p, 1 ≤ w p) :
    ∃ (M : Matrix (Fin (2^d)) (Fin (2^d)) ℤ) (e : Fin (2^d) ≃ Option (Node d)),
      M.IsLowerTriangular ∧ (∀ i, 1 ≤ M i i) ∧
      (M.det * (2 : ℤ) ^ (d + 1) = (∑ p, w p) * (2 : ℤ) ^ (2 ^ d)) ∧
      ∀ z : Fin (2^d) → ℤ, ∃ u : Leaf d → ℤ, ∀ i, Matrix.vecMul z M i = flow w u (e i) := by
  obtain ⟨e, he⟩ := ordered_coords d
  have hl := lower w e he
  refine ⟨matrix w e, e, hl, fun i => ?_, det_scaled w e hl, row_span w e⟩
  change 1 ≤ flow w (mask d (e i)) (e i)
  rw [flow_diag]
  exact diag_pos w hw _

end Erdos1Construction
