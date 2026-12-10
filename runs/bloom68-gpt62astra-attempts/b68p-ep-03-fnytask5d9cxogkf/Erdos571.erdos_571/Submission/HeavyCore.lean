import Submission.Framework

/-! # Two-sided weighted peeling

A last edge can be charged to either end, with a different cost at each.
The potential is the total surviving path multiplicity minus the budget
for all remaining vertices. Deleting a thin vertex preserves positivity. -/

namespace E571.Heavy

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]

structure Core (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (M : ℕ) where
  part : Bool → Finset V
  terminal : part false ⊆ Y
  ne : ∀ b, (part b).Nonempty
  thick : ∀ b v, v ∈ part b → M ≤ ((part (!b)).filter (G.Adj v)).card

private theorem row_le (a : V → ℕ) (Z : Finset V) (v : V) (b : ℕ)
    (ha : ∀ z, a z ≤ b) (h0 : ∀ z, ¬ G.Adj v z → a z = 0) :
    ∑ z ∈ Z, a z ≤ (Z.filter (G.Adj v)).card * b := by
  calc ∑ z ∈ Z, a z ≤ ∑ z ∈ Z, if G.Adj v z then b else 0 := Finset.sum_le_sum fun z _ => by
          split_ifs with h
          · exact ha z
          · simp [h0 z h]
       _ = _ := by rw [← Finset.sum_filter]; simp

private theorem peel (a : V → V → ℕ) (cy cz : V → ℕ) (M : ℕ)
    (hy : ∀ y z, a y z ≤ cy y) (hz : ∀ y z, a y z ≤ cz z)
    (h0 : ∀ y z, ¬G.Adj y z → a y z = 0) (U Z : Finset V)
    (hpos : M*((∑ y ∈ U, cy y)+(∑ z ∈ Z, cz z)) < ∑ y ∈ U, ∑ z ∈ Z, a y z) :
    ∃ U' ⊆ U, ∃ Z' ⊆ Z, U'.Nonempty ∧ Z'.Nonempty ∧
      (∀ y ∈ U', M ≤ (Z'.filter (G.Adj y)).card) ∧ (∀ z ∈ Z', M ≤ (U'.filter (G.Adj z)).card) := by
  classical
  by_cases thin : ∃ y ∈ U, (Z.filter (G.Adj y)).card < M
  · obtain ⟨y,hU,hthin⟩ := thin
    have hcharge := (row_le (a y) Z y (cy y) (hy y) (h0 y)).trans (Nat.mul_le_mul_right _ hthin.le)
    have hrow := U.sum_erase_add (fun y => ∑ z ∈ Z, a y z) hU
    rw [← U.sum_erase_add cy hU, ← hrow] at hpos
    simp only [Nat.mul_add] at hpos ⊢
    obtain ⟨U',hU',Z',hZ',hr⟩ := peel a cy cz M hy hz h0 (U.erase y) Z (by rw [Nat.mul_add]; omega)
    exact ⟨U',hU'.trans (Finset.erase_subset ..), Z',hZ',hr⟩
  by_cases thin' : ∃ z ∈ Z, (U.filter (G.Adj z)).card < M
  · obtain ⟨z,hZ,hthin⟩ := thin'
    have he (y) (h : ¬G.Adj z y) := h0 y z (fun ha => h ha.symm)
    have hcharge := (row_le (fun y => a y z) U z (cz z) (fun y => hz y z) he).trans (Nat.mul_le_mul_right _ hthin.le)
    have hrow := Z.sum_erase_add (fun z => ∑ y ∈ U, a y z) hZ
    rw [Finset.sum_comm, ← Z.sum_erase_add cz hZ, ← hrow] at hpos
    simp only [Nat.mul_add] at hpos
    obtain ⟨U',hU',Z',hZ',hr⟩ := peel a cy cz M hy hz h0 U (Z.erase z) (by rw [Finset.sum_comm, Nat.mul_add]; omega)
    exact ⟨U',hU',Z',hZ'.trans (Finset.erase_subset ..),hr⟩
  refine ⟨U,Finset.Subset.rfl,Z,Finset.Subset.rfl, ?_, ?_, ?_, ?_⟩
  · by_contra hn
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hpos
  · by_contra hn
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hpos
  · exact fun y hy => le_of_not_gt fun h => thin ⟨y,hy,h⟩
  · exact fun z hz => le_of_not_gt fun h => thin' ⟨z,hz,h⟩
termination_by U.card + Z.card
decreasing_by
  all_goals classical
  all_goals first | exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem (by assumption)) _ | exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem (by assumption)) _

/-- The two parts may be viewed as separately tagged copies of host vertices.
The planting step will enforce injectivity even across these tags. -/
theorem core_of_weight (a : V → V → ℕ) (cy cz : V → ℕ) (M : ℕ)
    (hy : ∀ y z, a y z ≤ cy y) (hz : ∀ y z, a y z ≤ cz z)
    (h0 : ∀ y z, ¬G.Adj y z → a y z = 0) (Y Z : Finset V)
    (hpos : M*((∑ y ∈ Y, cy y)+(∑ z ∈ Z, cz z)) < ∑ y ∈ Y, ∑ z ∈ Z, a y z) :
    Nonempty (Core G Y M) := by
  obtain ⟨U,hU,W,_,hne,hwne,hdeg,hwdeg⟩ := peel a cy cz M hy hz h0 Y Z hpos
  let part (b : Bool) := if b then W else U
  refine ⟨⟨part,hU, ?_, ?_⟩⟩
  · intro b; cases b <;> assumption
  · intro b; cases b <;> assumption

end E571.Heavy
