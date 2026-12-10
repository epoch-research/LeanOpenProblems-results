import Submission.E713.PortUpperDefs

/-! # Removing edges of large codegree

The decision whether to retain an edge is made in the *original* graph. Each
lost dart at `a` has its head in `nearF G a T`, since a dart is never a loop.
-/

open SimpleGraph Finset
open scoped Classical BigOperators

noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V]

/-- Keep precisely the edges having codegree less than `T` in `G`. -/
def adjTrimAt (G : SimpleGraph V) (T : ℕ) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ C G a b < T
  symm := ⟨fun a b h => ⟨h.1.symm, by simpa only [C, inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem adjTrimAt_le (G : SimpleGraph V) (T : ℕ) : adjTrimAt G T ≤ G :=
  fun _ _ h => h.1

/-- Monotonicity of ordered common-neighbor counts under edge deletion. -/
theorem adjTrim_C_le {K H : SimpleGraph V} (h : K ≤ H) (a b : V) : C K a b ≤ C H a b := by
  have hs (v : V) : K.neighborFinset v ⊆ H.neighborFinset v := fun x hx =>
    (H.mem_neighborFinset v x).2 (h ((K.mem_neighborFinset v x).1 hx))
  exact card_le_card (inter_subset_inter (hs a) (hs b))

theorem adjTrim_near_subset {K H : SimpleGraph V} (h : K ≤ H) (a : V) (T : ℕ) :
    nearF K a T ⊆ nearF H a T := by
  intro b hb
  obtain ⟨_, hab, hc⟩ := mem_filter.1 hb
  exact mem_filter.2 ⟨mem_univ _, hab, hc.trans (adjTrim_C_le h a b)⟩

theorem adjTrim_darts_le {K H : SimpleGraph V} (h : K ≤ H) : Darts K ≤ Darts H :=
  sum_le_sum (fun _ _ => degree_le_of_le h)

/-- The codegree guarantee survives any further edge deletions. -/
theorem adjTrimAt_edge_lt {G K : SimpleGraph V} {T : ℕ} (h : K ≤ adjTrimAt G T)
    {a b : V} (hab : K.Adj a b) : C K a b < T :=
  (adjTrim_C_le (h.trans (adjTrimAt_le G T)) a b).trans_lt (h hab).2

/-- A row of the original adjacency matrix is covered by the retained row and
its near vertices. This counts lost outgoing darts, not unoriented edges. -/
theorem adjTrimAt_degree_le (G : SimpleGraph V) (T : ℕ) (a : V) :
    G.degree a ≤ (adjTrimAt G T).degree a + (nearF G a T).card := by
  have hs : G.neighborFinset a ⊆ (adjTrimAt G T).neighborFinset a ∪ nearF G a T := by
    intro b hb
    have hab := (G.mem_neighborFinset a b).1 hb
    apply mem_union.2
    by_cases ht : C G a b < T
    · exact Or.inl (((adjTrimAt G T).mem_neighborFinset a b).2 ⟨hab, ht⟩)
    · exact Or.inr (mem_filter.2 ⟨mem_univ _, hab.ne, le_of_not_gt ht⟩)
  exact (card_le_card hs).trans (card_union_le _ _)

/-- Real dart loss for a uniform (possibly real) bound on row near-counts. -/
theorem adjTrimAt_darts_loss_le (G : SimpleGraph V) (T : ℕ) {B : ℝ}
    (hB : ∀ a, ((nearF G a T).card : ℝ) ≤ B) :
    (Darts G : ℝ) - Darts (adjTrimAt G T) ≤ Fintype.card V * B := by
  calc
    _ = ∑ a, ((G.degree a : ℝ) - (adjTrimAt G T).degree a) := by simp [Darts, sum_sub_distrib]
    _ ≤ ∑ _a : V, B := by
      apply sum_le_sum
      intro a _
      have hd : (G.degree a : ℝ) ≤ (adjTrimAt G T).degree a + ((nearF G a T).card : ℝ) := by
        exact_mod_cast adjTrimAt_degree_le G T a
      linarith only [hd, hB a]
    _ = _ := by simp

end E713.Port
