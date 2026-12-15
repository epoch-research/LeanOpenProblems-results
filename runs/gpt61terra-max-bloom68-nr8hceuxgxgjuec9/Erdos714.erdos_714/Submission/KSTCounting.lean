import FormalConjecturesUtil

/-!
# Kővári–Sós–Turán: counting stars

The common neighbourhood of an `s`-set in a `K_{s,t}`-free graph has
fewer than `t` vertices.  Double counting stars then yields the exact
finite inequality `∑ v, (deg v).choose s ≤ (t-1) * n.choose s`.
No statement or proof from `Submission.Spec` is imported.
-/

open Finset SimpleGraph

namespace Erdos714KST

variable {V : Type*} [Fintype V]

/-- The vertices adjacent to every vertex of a finite set. -/
noncomputable def commonFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset V := by
  classical
  exact univ.filter fun v ↦ S ⊆ G.neighborFinset v

lemma mem_commonFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    v ∈ commonFinset G S ↔ S ⊆ G.neighborFinset v := by
  classical
  simp [commonFinset]

/-- If there are `t` common neighbours of an `s`-set, these two sets
    give a non-induced copy of the complete bipartite graph. -/
theorem commonFinset_card_lt {s t : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G)
    {S : Finset V} (hS : S.card = s) : (commonFinset G S).card < t := by
  classical
  by_contra h
  have hbig : t ≤ (commonFinset G S).card := Nat.le_of_not_gt h
  obtain ⟨a, ha⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin s) (s := S) (by simp [hS])
  obtain ⟨b, hb⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin t) (s := commonFinset G S) (by simpa using hbig)
  have ha' (i : Fin s) : a i ∈ S := ha ⟨i, rfl⟩
  have hb' (j : Fin t) : b j ∈ commonFinset G S := hb ⟨j, rfl⟩
  have hadj (i : Fin s) (j : Fin t) : G.Adj (a i) (b j) := by
    have hj := (mem_commonFinset G S (b j)).mp (hb' j)
    exact ((G.mem_neighborFinset (b j) (a i)).mp (hj (ha' i))).symm
  have hinj : Function.Injective (Sum.elim a b) := by
    intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl i' => exact congrArg Sum.inl (a.injective hxy)
      | inr j => exact False.elim ((hadj i j).ne hxy)
    | inr j =>
      cases y with
      | inl i => exact False.elim ((hadj i j).ne hxy.symm)
      | inr j' => exact congrArg Sum.inr (b.injective hxy)
  apply hfree
  refine ⟨⟨⟨Sum.elim a b, ?_⟩, hinj⟩⟩
  intro x y hxy
  cases x with
  | inl i =>
    cases y with
    | inl i' => simp at hxy
    | inr j => exact hadj i j
  | inr j =>
    cases y with
    | inl i => exact (hadj i j).symm
    | inr j' => simp at hxy

/-- Double count pairs consisting of a vertex and an `r`-subset of its
    neighbourhood, by the centre and by the set of leaves. -/
theorem sum_choose_degree_eq_sum_common (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    (∑ v : V, (G.degree v).choose r) =
      ∑ S ∈ (univ : Finset V).powersetCard r, (commonFinset G S).card := by
  classical
  let R (v : V) (S : Finset V) : Prop := S ⊆ G.neighborFinset v
  have habove (v : V) :
      ((univ : Finset V).powersetCard r).bipartiteAbove R v =
        (G.neighborFinset v).powersetCard r := by
    ext S
    simp [R, and_comm]
  have hbelow (S : Finset V) :
      (univ : Finset V).bipartiteBelow R S = commonFinset G S := by
    simp [bipartiteBelow, R, commonFinset]
  have hc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset V)) (t := (univ : Finset V).powersetCard r) R
  simp_rw [habove, hbelow, card_powersetCard, card_neighborFinset_eq_degree] at hc
  simpa using hc

/-- The finite Kővári–Sós–Turán star-counting inequality, also for
    unbalanced complete bipartite forbidden graphs. -/
theorem sum_choose_degree_le {s t : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    (∑ v : V, (G.degree v).choose s) ≤
      (t - 1) * (Fintype.card V).choose s := by
  classical
  rw [sum_choose_degree_eq_sum_common G s]
  calc
    (∑ S ∈ (univ : Finset V).powersetCard s, (commonFinset G S).card)
        ≤ ∑ _S ∈ (univ : Finset V).powersetCard s, (t - 1) := by
          apply sum_le_sum
          intro S hS
          have hcard := (mem_powersetCard.mp hS).2
          have hlt := commonFinset_card_lt G hfree hcard
          omega
    _ = (t - 1) * (Fintype.card V).choose s := by
      simp [card_powersetCard, Nat.mul_comm]

#print axioms commonFinset_card_lt
#print axioms sum_choose_degree_eq_sum_common
#print axioms sum_choose_degree_le

end Erdos714KST
