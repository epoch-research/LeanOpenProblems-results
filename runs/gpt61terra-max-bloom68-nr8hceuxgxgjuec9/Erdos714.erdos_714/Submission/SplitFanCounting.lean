import Submission.SplitFanConfig

/-!
# Split fans: finite common-neighbour counting

A row `s`-set with more than `s` common columns and any `s` of these columns
cannot have `2s` common rows in a weak-`F_s`-free graph.  Double counting
then bounds the number of complete `s` by `s` subgraphs by
`choose(|A|,s) + choose(2s-1,s) * choose(|B|,s)`.
For `s=3` and shores of size at most `n` this is `11 * choose(n,3)`.
-/

open Finset

namespace Erdos714SplitFan

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The common column-neighbourhood of a set of rows. -/
noncomputable def commonCols (E : A → B → Prop) (R : Finset A) : Finset B := by
  classical
  exact univ.filter fun b ↦ ∀ a ∈ R, E a b

/-- The common row-neighbourhood of a set of columns. -/
noncomputable def commonRows (E : A → B → Prop) (J : Finset B) : Finset A := by
  classical
  exact univ.filter fun a ↦ ∀ b ∈ J, E a b

/-- The common degree of a row set, counting distinct columns. -/
noncomputable def commonDegree (E : A → B → Prop) (R : Finset A) : ℕ :=
  (commonCols E R).card

/-- All `s`-element row sets. -/
noncomputable def rowSets (s : ℕ) : Finset (Finset A) := by
  classical
  exact (univ : Finset A).powersetCard s

/-- All `s`-element column sets. -/
noncomputable def colSets (s : ℕ) : Finset (Finset B) := by
  classical
  exact (univ : Finset B).powersetCard s

@[simp] theorem mem_commonCols (E : A → B → Prop) (R : Finset A) (b : B) :
    b ∈ commonCols E R ↔ ∀ a ∈ R, E a b := by
  classical
  simp [commonCols]

@[simp] theorem mem_commonRows (E : A → B → Prop) (J : Finset B) (a : A) :
    a ∈ commonRows E J ↔ ∀ b ∈ J, E a b := by
  classical
  simp [commonRows]

@[simp] theorem mem_rowSets {s : ℕ} {R : Finset A} :
    R ∈ (rowSets s : Finset (Finset A)) ↔ R.card = s := by
  classical
  simp [rowSets]

@[simp] theorem mem_colSets {s : ℕ} {J : Finset B} :
    J ∈ (colSets s : Finset (Finset B)) ↔ J.card = s := by
  classical
  simp [colSets]

@[simp] theorem card_rowSets (s : ℕ) :
    (rowSets s : Finset (Finset A)).card = (Fintype.card A).choose s := by
  classical
  simp [rowSets, card_powersetCard]

@[simp] theorem card_colSets (s : ℕ) :
    (colSets s : Finset (Finset B)).card = (Fintype.card B).choose s := by
  classical
  simp [colSets, card_powersetCard]

/-- If a triple `(R,J,z)` has the first three fan incidences, fan freeness
limits the common rows of `J` to at most `2s-1`. -/
theorem commonRows_card_le_of_high {s : ℕ} {E : A → B → Prop}
    (hfree : ¬ HasFan s E) {R : Finset A} {J : Finset B}
    (hR : R.card = s) (hJ : J.card = s)
    (hRJ : ∀ a ∈ R, ∀ b ∈ J, E a b)
    (hhigh : s < commonDegree E R) :
    (commonRows E J).card ≤ 2*s-1 := by
  classical
  have hRsub : R ⊆ commonRows E J := by
    intro a ha
    exact (mem_commonRows E J a).2 (hRJ a ha)
  have hJsub : J ⊆ commonCols E R := by
    intro b hb
    exact (mem_commonCols E R b).2 (by intro a ha; exact hRJ a ha b hb)
  have hzcard : 0 < (commonCols E R \ J).card := by
    rw [card_sdiff_of_subset hJsub, hJ]
    dsimp [commonDegree] at hhigh
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hzcard
  have hzcol := (mem_sdiff.mp hz).1
  have hzJ := (mem_sdiff.mp hz).2
  by_contra hn
  have hsS : s ≤ (commonRows E J \ R).card := by
    rw [card_sdiff_of_subset hRsub, hR]
    omega
  obtain ⟨S, hSsub, hS⟩ := exists_subset_card_eq hsS
  apply hfree
  refine ⟨R, S, J, z, hR, hS, ?_, hJ, hzJ, hRJ, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro a haR haS
    exact (mem_sdiff.mp (hSsub haS)).2 haR
  · intro a ha b hb
    exact (mem_commonRows E J a).1 (mem_sdiff.mp (hSsub ha)).1 b hb
  · exact (mem_commonCols E R z).1 hzcol

/-- The exact incidence relation between row and column sets. -/
def Complete (E : A → B → Prop) (R : Finset A) (J : Finset B) : Prop :=
  ∀ a ∈ R, ∀ b ∈ J, E a b

/-- The number of column `s`-sets complete to `R`. -/
theorem above_complete_eq (s : ℕ) (E : A → B → Prop) (R : Finset A) :
    (by classical exact (colSets s).bipartiteAbove (Complete E) R) =
      (commonCols E R).powersetCard s := by
  classical
  ext J
  simp [Complete, subset_iff, and_comm]
  aesop

/-- The exact number of `s`-by-`s` complete bipartite subgraphs, counted
by their row set, in an arbitrary finite bipartite graph. -/
theorem sum_choose_commonDegree_eq (s : ℕ) (E : A → B → Prop) :
    (∑ R ∈ (rowSets s : Finset (Finset A)), (commonDegree E R).choose s) =
      ∑ J ∈ (colSets s : Finset (Finset B)), (commonRows E J).card.choose s := by
  classical
  have hbelow (J : Finset B) :
      (rowSets s).bipartiteBelow (Complete E) J = (commonRows E J).powersetCard s := by
    ext R
    simp [Complete, subset_iff, and_comm]
  have hc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (rowSets s : Finset (Finset A)))
    (t := (colSets s : Finset (Finset B))) (Complete E)
  simp_rw [above_complete_eq, hbelow, card_powersetCard] at hc
  exact hc

/-- Main finite double count, in the stronger form requiring no biclique
hypothesis and allowing unequal shore sizes. -/
theorem sum_choose_commonDegree_le_general (s : ℕ) (E : A → B → Prop)
    (hfree : ¬ HasFan s E) :
    (∑ R ∈ (rowSets s : Finset (Finset A)), (commonDegree E R).choose s) ≤
      (Fintype.card A).choose s + (2*s-1).choose s * (Fintype.card B).choose s := by
  classical
  let H : Finset (Finset A) := (rowSets s).filter fun R ↦ s < commonDegree E R
  have hrowbound :
      (∑ R ∈ (rowSets s : Finset (Finset A)), (commonDegree E R).choose s) ≤
        (rowSets s : Finset (Finset A)).card +
          ∑ R ∈ H, (commonDegree E R).choose s := by
    calc
      _ ≤ ∑ R ∈ (rowSets s : Finset (Finset A)),
          (1 + if s < commonDegree E R then (commonDegree E R).choose s else 0) := by
            apply sum_le_sum
            intro R hR
            split_ifs with hh
            · omega
            · have hlow : commonDegree E R ≤ s := by omega
              have hchoose := Nat.choose_le_choose s hlow
              rw [Nat.choose_self] at hchoose
              omega
      _ = (rowSets s : Finset (Finset A)).card +
          ∑ R ∈ H, (commonDegree E R).choose s := by
            simp [sum_add_distrib, H, sum_filter]
  have hswap :
      (∑ R ∈ H, (commonDegree E R).choose s) =
        ∑ J ∈ (colSets s : Finset (Finset B)), (H.bipartiteBelow (Complete E) J).card := by
    have hc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := H) (t := (colSets s : Finset (Finset B))) (Complete E)
    simp_rw [above_complete_eq, card_powersetCard] at hc
    exact hc
  have hcolbound (J : Finset B) (hJ : J ∈ (colSets s : Finset (Finset B))) :
      (H.bipartiteBelow (Complete E) J).card ≤ (2*s-1).choose s := by
    have hsub : H.bipartiteBelow (Complete E) J ⊆ (commonRows E J).powersetCard s := by
      intro R hR
      have hR' := (mem_bipartiteBelow (Complete E)).mp hR
      have hHR := (mem_filter.mp hR'.1).1
      apply mem_powersetCard.mpr
      refine ⟨?_, mem_rowSets.mp hHR⟩
      intro a ha
      exact (mem_commonRows E J a).2 (hR'.2 a ha)
    by_cases hn : (H.bipartiteBelow (Complete E) J).Nonempty
    · obtain ⟨R, hR⟩ := hn
      have hR' := (mem_bipartiteBelow (Complete E)).mp hR
      have hHR := mem_filter.mp hR'.1
      have hsmall := commonRows_card_le_of_high hfree (mem_rowSets.mp hHR.1)
        (mem_colSets.mp hJ) hR'.2 hHR.2
      calc
        _ ≤ ((commonRows E J).powersetCard s).card := card_le_card hsub
        _ = (commonRows E J).card.choose s := card_powersetCard _ _
        _ ≤ (2*s-1).choose s := Nat.choose_le_choose s hsmall
    · have he : H.bipartiteBelow (Complete E) J = ∅ := not_nonempty_iff_eq_empty.mp hn
      simp [he]
  calc
    _ ≤ (rowSets s : Finset (Finset A)).card +
          ∑ R ∈ H, (commonDegree E R).choose s := hrowbound
    _ = (rowSets s : Finset (Finset A)).card +
          ∑ J ∈ (colSets s : Finset (Finset B)),
            (H.bipartiteBelow (Complete E) J).card := by rw [hswap]
    _ ≤ (rowSets s : Finset (Finset A)).card +
          ∑ _J ∈ (colSets s : Finset (Finset B)), (2*s-1).choose s := by
          exact Nat.add_le_add_left (sum_le_sum hcolbound) _
    _ = _ := by simp [Nat.mul_comm]

/-- The requested `11*choose(n,3)` bound, for shores of size at most `n`.
The graph is `K₄,₄`-free and contains no induced `F₃`. -/
theorem sum_choose_commonDegree_le_eleven (n : ℕ) (E : A → B → Prop)
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n)
    (hK : NoBiclique 4 E) (hF : ¬ HasInducedF3 E) :
    (∑ R ∈ (rowSets 3 : Finset (Finset A)), (commonDegree E R).choose 3) ≤
      11 * n.choose 3 := by
  have hweak : ¬ HasFan 3 E := by
    intro h
    apply hF
    classical
    exact (fan_iff_induced (s := 3) hK).1 h
  have h := sum_choose_commonDegree_le_general 3 E hweak
  have ha := Nat.choose_le_choose 3 hA
  have hb := Nat.choose_le_choose 3 hB
  change (∑ R ∈ (rowSets 3 : Finset (Finset A)), (commonDegree E R).choose 3) ≤
    (Fintype.card A).choose 3 + 10 * (Fintype.card B).choose 3 at h
  omega

#print axioms commonRows_card_le_of_high
#print axioms sum_choose_commonDegree_eq
#print axioms sum_choose_commonDegree_le_general
#print axioms sum_choose_commonDegree_le_eleven

end Erdos714SplitFan
