import Submission.CFSLayerBasic

/-!
# Cut counting and fixed-threshold layer growth

The graph's actual ordered `interedges` are counted by their first endpoints. This
turns edge expansion into a quantitative increase of a set by vertices having at
least `q` neighbors in that set. No growth hypothesis is assumed.
-/

namespace CFS

open scoped Classical BigOperators
open SimpleGraph

variable {V : Type*} [Fintype V]

/-- Neighbors of `v` in the current grown set. -/
noncomputable def growthNeighbors (G : SimpleGraph V) (N : Finset V) (v : V) : Finset V :=
  N.filter (G.Adj v)

omit [Fintype V] in
@[simp] theorem mem_growthNeighbors (G : SimpleGraph V) (N : Finset V) (v w : V) :
    w ∈ growthNeighbors G N v ↔ w ∈ N ∧ G.Adj v w := by
  simp [growthNeighbors]

/-- Outside vertices with at least `q` neighbors in `N`. -/
noncomputable def growthGood (G : SimpleGraph V) (q : ℕ) (N : Finset V) : Finset V :=
  Nᶜ.filter (fun v ↦ q ≤ (growthNeighbors G N v).card)

@[simp] theorem mem_growthGood (G : SimpleGraph V) (q : ℕ) (N : Finset V) (v : V) :
    v ∈ growthGood G q N ↔ v ∉ N ∧ q ≤ (growthNeighbors G N v).card := by
  simp [growthGood]

/-- One simultaneous fixed-threshold growth step. -/
noncomputable def growthStep (G : SimpleGraph V) (q : ℕ) (N : Finset V) : Finset V :=
  N ∪ growthGood G q N

@[simp] theorem mem_growthStep (G : SimpleGraph V) (q : ℕ) (N : Finset V) (v : V) :
    v ∈ growthStep G q N ↔ v ∈ N ∨ q ≤ (growthNeighbors G N v).card := by
  simp only [growthStep, Finset.mem_union, mem_growthGood]
  tauto

theorem subset_growthStep (G : SimpleGraph V) (q : ℕ) (N : Finset V) :
    N ⊆ growthStep G q N := Finset.subset_union_left

@[simp] theorem growthStep_univ (G : SimpleGraph V) (q : ℕ) :
    growthStep G q Finset.univ = Finset.univ := by
  simp [growthStep]

theorem growthStep_card (G : SimpleGraph V) (q : ℕ) (N : Finset V) :
    (growthStep G q N).card = N.card + (growthGood G q N).card := by
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro v hv hg
  exact (mem_growthGood G q N v).mp hg |>.1 hv

omit [Fintype V] in
/-- Count the actual cut edges by their first endpoints. -/
theorem interedges_card_eq_sum_growthNeighbors (G : SimpleGraph V) (A B : Finset V) :
    (G.interedges A B).card = ∑ v ∈ A, (growthNeighbors G B v).card := by
  simp only [SimpleGraph.interedges_def, growthNeighbors, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_product]

omit [Fintype V] in
theorem interedges_card_comm (G : SimpleGraph V) (A B : Finset V) :
    (G.interedges A B).card = (G.interedges B A).card := by
  have := G.symm
  exact Rel.card_interedges_comm A B

/-- The singleton cut gives minimum degree at least `s`. -/
theorem CutExpansion.growthNeighbors_univ_card_ge {G : SimpleGraph V} {s : ℕ}
    (hexp : CutExpansion G s) (hn : 2 ≤ Fintype.card V) (v : V) :
    s ≤ (growthNeighbors G Finset.univ v).card := by
  have h := hexp {v} (by simpa using hn)
  rw [interedges_card_eq_sum_growthNeighbors] at h
  simp only [Finset.card_singleton, Nat.mul_one, Finset.sum_singleton] at h
  apply h.trans
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.subset_univ _)

/-- Deleting the complement of `N` can remove at most its cardinality of neighbors. -/
theorem growthNeighbors_univ_card_le (G : SimpleGraph V) (N : Finset V) (v : V) :
    (growthNeighbors G Finset.univ v).card ≤ (growthNeighbors G N v).card + Nᶜ.card := by
  calc
    (growthNeighbors G Finset.univ v).card ≤ (growthNeighbors G N v ∪ Nᶜ).card := by
      apply Finset.card_le_card
      intro w hw
      by_cases h : w ∈ N
      · exact Finset.mem_union_left _ ((mem_growthNeighbors G N v w).mpr
          ⟨h, ((mem_growthNeighbors G Finset.univ v w).mp hw).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_compl.mpr h)
    _ ≤ _ := Finset.card_union_le _ _

/-- If the complement is small, minimum degree makes every outside vertex good. -/
theorem CutExpansion.growthStep_eq_univ_of_small_compl {G : SimpleGraph V} {s q : ℕ}
    (hexp : CutExpansion G s) (hn : 2 ≤ Fintype.card V) (hqs : 2 * q ≤ s)
    (N : Finset V) (hsmall : 2 * Nᶜ.card < s) :
    growthStep G q N = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro v
  apply (mem_growthStep G q N v).mpr
  right
  have hdeg := hexp.growthNeighbors_univ_card_ge hn v
  have hsplit := growthNeighbors_univ_card_le G N v
  omega

/-- Expansion on the smaller side, with no division or rounding in the statement. -/
theorem CutExpansion.two_mul_cut_card_ge {G : SimpleGraph V} {s : ℕ}
    (hexp : CutExpansion G s) (N : Finset V)
    (hleft : s ≤ 2 * N.card) (hright : s ≤ 2 * Nᶜ.card) :
    s * s ≤ 2 * (G.interedges Nᶜ N).card := by
  have hcards := Finset.card_add_card_compl N
  by_cases hhalf : 2 * N.card ≤ Fintype.card V
  · have hcut := hexp N hhalf
    rw [interedges_card_comm] at hcut
    have hmul := Nat.mul_le_mul_left s hleft
    nlinarith
  · have hhalf' : 2 * Nᶜ.card ≤ Fintype.card V := by omega
    have hcut := hexp Nᶜ hhalf'
    simp only [compl_compl] at hcut
    have hmul := Nat.mul_le_mul_left s hright
    nlinarith

/-- Bad outside vertices contribute at most `n*q` edges in total, and each good
vertex contributes at most `n`. This is an upper bound on actual `interedges`. -/
theorem interedges_card_le_growthGood (G : SimpleGraph V) (q : ℕ) (N : Finset V) :
    (G.interedges Nᶜ N).card ≤
      Fintype.card V * q + (growthGood G q N).card * Fintype.card V := by
  rw [interedges_card_eq_sum_growthNeighbors]
  calc
    ∑ v ∈ Nᶜ, (growthNeighbors G N v).card ≤
        ∑ v ∈ Nᶜ, (q + if q ≤ (growthNeighbors G N v).card then Fintype.card V else 0) := by
      apply Finset.sum_le_sum
      intro v _
      split_ifs with h
      · have hb := Finset.card_le_univ (growthNeighbors G N v)
        omega
      · omega
    _ = Nᶜ.card * q + (growthGood G q N).card * Fintype.card V := by
      simp [Finset.sum_add_distrib, Finset.sum_ite, growthGood]
    _ ≤ _ := Nat.add_le_add_right
      (Nat.mul_le_mul_right q (Finset.card_le_univ Nᶜ)) _

/-- Unless the complement is small enough to finish immediately, a step adds at
least `q` vertices. The quadratic hypothesis is used only in this counting lemma. -/
theorem CutExpansion.growthGood_card_ge {G : SimpleGraph V} {s q : ℕ}
    (hexp : CutExpansion G s) (hn : 0 < Fintype.card V)
    (hquad : 4 * Fintype.card V * q ≤ s * s)
    (N : Finset V) (hN : s ≤ N.card) (hcompl : s ≤ 2 * Nᶜ.card) :
    q ≤ (growthGood G q N).card := by
  have hcut := hexp.two_mul_cut_card_ge N (by omega) hcompl
  have hupper := interedges_card_le_growthGood G q N
  have hprod : Fintype.card V * q ≤
      Fintype.card V * (growthGood G q N).card := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left hprod hn

/-- A step either finishes or increases cardinality by at least `q`. -/
theorem CutExpansion.growthStep_eq_univ_or_card_ge {G : SimpleGraph V} {s q : ℕ}
    (hexp : CutExpansion G s) (hn : 2 ≤ Fintype.card V)
    (hquad : 4 * Fintype.card V * q ≤ s * s) (hqs : 2 * q ≤ s)
    (N : Finset V) (hN : s ≤ N.card) :
    growthStep G q N = Finset.univ ∨ N.card + q ≤ (growthStep G q N).card := by
  by_cases hcompl : s ≤ 2 * Nᶜ.card
  · right
    rw [growthStep_card]
    exact Nat.add_le_add_left (hexp.growthGood_card_ge (by omega) hquad N hN hcompl) _
  · left
    exact hexp.growthStep_eq_univ_of_small_compl hn hqs N (by omega)

end CFS
