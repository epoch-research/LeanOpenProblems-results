import Submission.EightCorePatterns

/-!
# From matrix certificates to graph-theoretic properties

The numbers counted in `EightCoreFinite` are the actual graph degrees and
copies of C4 and K3,3.  This bridge is proved for every 4-by-4 matrix, not
just for the tabulated exceptional patterns.
-/

open SimpleGraph Filter Asymptotics
open scoped BigOperators
namespace Erdos713EightCore

private theorem indicator_bool (b : Bool) : (if b = true then 1 else 0 : ℕ) = b.toNat := by
  cases b <;> rfl

open scoped Classical in
@[simp] theorem degree_left (q : Quad) (i : Fin 4) :
    (matrixGraph q).degree (.inl i) = pop4 (rows q i).val := by
  classical
  have hd := (matrixGraph q).degree_eq_sum_if_adj (R := ℕ) (.inl i)
  simp only [Nat.cast_id] at hd
  rw [hd]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_four]
  simp only [matrixGraph]
  simp only [ite_false, zero_add, add_zero, indicator_bool]
  rfl

open scoped Classical in
@[simp] theorem degree_right (q : Quad) (j : Fin 4) :
    (matrixGraph q).degree (.inr j) = colDeg q j.val := by
  classical
  have hd := (matrixGraph q).degree_eq_sum_if_adj (R := ℕ) (.inr j)
  simp only [Nat.cast_id] at hd
  rw [hd]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_four]
  fin_cases j <;> simp only [matrixGraph]
  all_goals
    simp only [ite_false, add_zero, indicator_bool]
    simp [rows, colDeg, bit]


open scoped Classical in
/-- Minimum degree at least two is the finite certificate's degree condition. -/
theorem minTwo_of_graph (q : Quad) (h : ∀ v, 2 ≤ (matrixGraph q).degree v) : minTwo q := by
  have h0 := h (.inl 0)
  have h1 := h (.inl 1)
  have h2 := h (.inl 2)
  have h3 := h (.inl 3)
  have h4 := h (.inr 0)
  have h5 := h (.inr 1)
  have h6 := h (.inr 2)
  have h7 := h (.inr 3)
  simpa [minTwo, rows] using And.intro h0 (And.intro h1 (And.intro h2 (And.intro h3
    (And.intro h4 (And.intro h5 (And.intro h6 h7))))))

/-- A pair of bit rows with at least two common ones has two distinct
common column indices. -/
theorem two_common_bits (a b : Fin 16)
    (h : 2 ≤ pop4 (Nat.land a.val b.val)) :
    ∃ j k : Fin 4, j ≠ k ∧ bit a j = true ∧ bit b j = true ∧
      bit a k = true ∧ bit b k = true := by
  revert a b
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Three rows with at least three common ones have three distinct
common column indices. -/
theorem three_common_bits (a b c : Fin 16)
    (h : 3 ≤ pop4 (Nat.land (Nat.land a.val b.val) c.val)) :
    ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      bit a i = true ∧ bit b i = true ∧ bit c i = true ∧
      bit a j = true ∧ bit b j = true ∧ bit c j = true ∧
      bit a k = true ∧ bit b k = true ∧ bit c k = true := by
  revert h a b c
  decide


/-- Two suitable matrix rows give a genuine non-induced four-cycle. -/
theorem contains_C4_of_two_rows (q : Quad) (i i' : Fin 4) (hii : i ≠ i')
    (h : 2 ≤ pop4 (Nat.land (rows q i).val (rows q i').val)) :
    cycleGraph 4 ⊑ matrixGraph q := by
  obtain ⟨j, j', hjj, h₁, h₂, h₃, h₄⟩ := two_common_bits (rows q i) (rows q i') h
  apply Erdos713SixVertex.cycle4_contained_of_quad (matrixGraph q)
    (a := Sum.inl i) (b := Sum.inr j) (c := Sum.inl i') (d := Sum.inr j')
  · exact fun he => hii (Sum.inl.inj he)
  · exact fun he => hjj (Sum.inr.inj he)
  · exact h₁
  · exact h₂
  · exact h₄
  · exact h₃

/-- The finite rectangle test is sound for ordinary graph containment. -/
theorem contains_C4_of_test (q : Quad) (h : c4 q) : cycleGraph 4 ⊑ matrixGraph q := by
  rcases h with h | h | h | h | h | h
  · exact contains_C4_of_two_rows q 0 1 (by decide) h
  · exact contains_C4_of_two_rows q 0 2 (by decide) h
  · exact contains_C4_of_two_rows q 0 3 (by decide) h
  · exact contains_C4_of_two_rows q 1 2 (by decide) h
  · exact contains_C4_of_two_rows q 1 3 (by decide) h
  · exact contains_C4_of_two_rows q 2 3 (by decide) h

/-- Three rows with three common columns give `K₃,₃`. -/
theorem contains_K33_of_three_rows (q : Quad) (a b c : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : 3 ≤ pop4 (Nat.land (Nat.land (rows q a).val (rows q b).val) (rows q c).val)) :
    completeBipartiteGraph (Fin 3) (Fin 3) ⊑ matrixGraph q := by
  obtain ⟨i, j, k, hij, hik, hjk, hai, hbi, hci, haj, hbj, hcj, hak, hbk, hck⟩ :=
    three_common_bits (rows q a) (rows q b) (rows q c) h
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨{Sum.inl a, Sum.inl b, Sum.inl c}, {Sum.inr i, Sum.inr j, Sum.inr k}, ?_, ?_, ?_⟩
  · simp [hab, hac, hbc]
  · simp [hij, hik, hjk]
  · intro x hx y hy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact hai | exact hbi | exact hci | exact haj | exact hbj | exact hcj |
        exact hak | exact hbk | exact hck

/-- The finite triple-intersection test is sound for `K₃,₃` containment. -/
theorem contains_K33_of_test (q : Quad) (h : k33 q) :
    completeBipartiteGraph (Fin 3) (Fin 3) ⊑ matrixGraph q := by
  rcases h with h | h | h | h
  · exact contains_K33_of_three_rows q 0 1 2 (by decide) (by decide) (by decide) h
  · exact contains_K33_of_three_rows q 0 1 3 (by decide) (by decide) (by decide) h
  · exact contains_K33_of_three_rows q 0 2 3 (by decide) (by decide) (by decide) h
  · exact contains_K33_of_three_rows q 1 2 3 (by decide) (by decide) (by decide) h

/-- The left class of the labeled graph. -/
def left : Set (Fin 4 ⊕ Fin 4) := Set.range Sum.inl

theorem matrixGraph_bipartition (q : Quad) : (matrixGraph q).IsBipartiteWith left leftᶜ := by
  refine ⟨disjoint_compl_right, ?_⟩
  intro v w hvw
  cases v <;> cases w <;> simp_all [matrixGraph, left]

def rightEquiv : Fin 4 ≃ (leftᶜ : Set (Fin 4 ⊕ Fin 4)) where
  toFun j := ⟨Sum.inr j, by simp [left]⟩
  invFun x := match h : x.val with
    | .inl i => False.elim (x.property ⟨i, h.symm⟩)
    | .inr j => j
  left_inv := by intro j; rfl
  right_inv := by
    rintro ⟨v, hv⟩
    cases v with
    | inl i => exact (hv ⟨i, rfl⟩).elim
    | inr j => rfl

def leftEquiv : Fin 4 ≃ ((leftᶜ)ᶜ : Set (Fin 4 ⊕ Fin 4)) where
  toFun i := ⟨Sum.inl i, by simp [left]⟩
  invFun x := match h : x.val with
    | .inl i => i
    | .inr j => False.elim (x.property (by simp [left, h]))
  left_inv := by intro i; rfl
  right_inv := by
    rintro ⟨v, hv⟩
    cases v with
    | inl i => rfl
    | inr j => exact (hv (by simp [left])).elim

@[simp] theorem rightEquiv_val (j : Fin 4) : (rightEquiv j).val = Sum.inr j := rfl

@[simp] theorem leftEquiv_val (j : Fin 4) : (leftEquiv j).val = Sum.inl j := rfl

private theorem indicator_decide (p : Prop) [Decidable p] :
    (if p then (1 : ℕ) else 0) = (decide p).toNat := by
  by_cases h : p <;> simp [h]

open scoped Classical in
theorem card_highCols (q : Quad) (k : ℕ) :
    Nat.card {v : (leftᶜ : Set (Fin 4 ⊕ Fin 4)) // k < (matrixGraph q).degree v.val} =
      highCol q k := by
  classical
  let e : {j : Fin 4 // k < colDeg q j.val} ≃
      {v : (leftᶜ : Set (Fin 4 ⊕ Fin 4)) // k < (matrixGraph q).degree v.val} :=
    Equiv.subtypeEquiv rightEquiv (by intro j; rw [rightEquiv_val, degree_right])
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp only [Fin.sum_univ_four, indicator_decide]
  rfl

open scoped Classical in
theorem card_highRows (q : Quad) (k : ℕ) :
    Nat.card {v : ((leftᶜ)ᶜ : Set (Fin 4 ⊕ Fin 4)) // k < (matrixGraph q).degree v.val} =
      highRow q k := by
  classical
  let e : {i : Fin 4 // k < pop4 (rows q i).val} ≃
      {v : ((leftᶜ)ᶜ : Set (Fin 4 ⊕ Fin 4)) // k < (matrixGraph q).degree v.val} :=
    Equiv.subtypeEquiv leftEquiv (by intro i; rw [leftEquiv_val, degree_left])
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp only [Fin.sum_univ_four, indicator_decide]
  simp only [highRow, rows, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  rfl

#print axioms contains_C4_of_test
#print axioms contains_K33_of_test
#print axioms card_highCols
#print axioms card_highRows
end Erdos713EightCore
