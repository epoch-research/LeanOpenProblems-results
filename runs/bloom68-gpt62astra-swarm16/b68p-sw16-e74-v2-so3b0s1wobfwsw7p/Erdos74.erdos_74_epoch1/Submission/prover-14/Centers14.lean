import FormalConjecturesUtil
/-! Adding the cumulative endpoints of bounded edge sets on successive scales. -/

namespace Erdos74

variable {V : Type*}

/-- The endpoint union over all sets of exceptional edges through scale `i`. -/
theorem exists_centers (E : ℕ → Finset (Sym2 V)) (hE : ∀ i, (E i).card ≤ i) :
    ∃ S : ℕ → Finset V, S 0 = ∅ ∧ (∀ i, S i ⊆ S (i+1)) ∧
      (∀ i {x y : V}, s(x,y) ∈ E i → x ∈ S i) ∧
      ∀ i, (S i).card ≤ 2 * (i+1)^2 := by
  classical
  let T (i : ℕ) : Finset V := (E i).biUnion Sym2.toFinset
  have htcard i : (T i).card ≤ i * 2 := by
    refine (Finset.card_biUnion_le_card_mul (E i) Sym2.toFinset 2 ?_).trans
      (Nat.mul_le_mul_right 2 (hE i))
    intro e _
    rw [Sym2.card_toFinset]
    split <;> decide
  let S i := (Finset.range (i+1)).biUnion T
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · have h0 := htcard 0
    simpa [S, Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using h0 : (T 0).card ≤ 0))]
  · intro i v hv
    obtain ⟨j,hj,hvj⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), hvj⟩
  · intro i x y he
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self _), Finset.mem_biUnion.mpr
      ⟨s(x,y), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩⟩
  · intro i
    calc
      (S i).card ≤ (Finset.range (i+1)).card * (i*2) := by
        refine Finset.card_biUnion_le_card_mul _ _ _ ?_
        intro j hj
        have hj := Finset.mem_range.mp hj
        exact (htcard j).trans (by omega)
      _ ≤ 2 * (i+1)^2 := by rw [Finset.card_range]; nlinarith

end Erdos74
