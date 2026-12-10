import FormalConjecturesUtil

/-! # Cumulative endpoints of exceptional edge sets -/

namespace Erdos74

/-- Collect endpoints through stage `i`. The resulting increasing family of centers has
quadratic size because the `i`th exceptional edge set has cost at most `i`. -/
theorem exists_edgeCenters {V : Type*} (E : ℕ → Finset (Sym2 V)) (hE : ∀ i, (E i).card ≤ i) :
    ∃ S : ℕ → Finset V, S 0 = ∅ ∧ (∀ i, S i ⊆ S (i+1)) ∧
      (∀ i {x y : V}, s(x, y) ∈ E i → x ∈ S i) ∧ ∀ i, (S i).card ≤ 2 * (i + 1)^2 := by
  classical
  let C (i : ℕ) := (E i).biUnion Sym2.toFinset
  let S (i : ℕ) := (Finset.range (i+1)).biUnion C
  have h0 : E 0 = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (hE 0))
  have hC (i : ℕ) : (C i).card ≤ 2 * i := by
    refine (Finset.card_biUnion_le_card_mul (E i) Sym2.toFinset 2 ?_).trans ?_
    · intro e _
      rw [Sym2.card_toFinset]
      split <;> decide
    · rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (hE i)
  refine ⟨S, by simp [S,C,h0], ?_, ?_, ?_⟩
  · intro i
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.le_succ _))
  · intro i x y hxy
    exact Finset.mem_biUnion.mpr ⟨i, by simp, Finset.mem_biUnion.mpr
      ⟨s(x,y), hxy, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)⟩⟩
  · intro i
    have h := Finset.card_biUnion_le_card_mul (Finset.range (i + 1)) C (2*i) (by
      intro j hj
      exact (hC j).trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
    exact h.trans (by rw [Finset.card_range]; nlinarith)

/-- An explicit odd walk length through which all stages are protected. -/
def protectionLength (i : ℕ) : ℕ := (2*(i+1)+1) * 3 ^ (2*(i+2)^2)

lemma protectionLength_unbounded (m : ℕ) : m ≤ protectionLength m := by
  have h : 0 < 3 ^ (2*(m+2)^2) := by positivity
  unfold protectionLength
  have hmul := Nat.mul_le_mul_left (2*(m+1)+1) h
  omega

lemma protectionLength_covers {i c : ℕ} (h : c ≤ 2*(i+2)^2) :
    (2*(i+1)+1) * 3^c ≤ protectionLength i := by
  unfold protectionLength
  gcongr; decide

end Erdos74
