import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

/-! # Actual tuple fibers and the injection into unordered cliques -/
set_option maxHeartbeats 0

open Finset Fintype
namespace SimpleGraph

variable {α : Type*} [Fintype α] (G : SimpleGraph α)

/-- Ordered choices from specified clusters that form a clique. -/
noncomputable def cliqueTuples {n : ℕ} (W : Fin n → Finset α) : Finset (Fin n → α) := by
  classical
  exact univ.filter fun f => (∀ i, f i ∈ W i) ∧ Pairwise (fun i j => G.Adj (f i) (f j))

@[simp] lemma mem_cliqueTuples {n : ℕ} {W : Fin n → Finset α} {f : Fin n → α} :
    f ∈ G.cliqueTuples W ↔
      (∀ i, f i ∈ W i) ∧ Pairwise (fun i j => G.Adj (f i) (f j)) := by
  classical
  simp [cliqueTuples]

@[simp] lemma card_cliqueTuples_zero (W : Fin 0 → Finset α) :
    #(G.cliqueTuples W) = 1 := by
  classical
  simp [cliqueTuples, Pairwise]

namespace CliqueCounting

/-- An actual sigma-fiber construction: prefix each smaller tuple by its root.
Injectivity is proved by evaluating at zero and at successor coordinates. -/
lemma sum_card_cliqueTuples_le [DecidableRel G.Adj] {n : ℕ} (W : Fin (n + 1) → Finset α)
    (A : Finset α) (hA : A ⊆ W 0) :
    ∑ x ∈ A, #(G.cliqueTuples (fun i : Fin n => (W i.succ).filter (G.Adj x))) ≤
      #(G.cliqueTuples W) := by
  classical
  rw [← Finset.card_sigma]
  refine card_le_card_of_injOn
    (fun p : Σ _ : α, (Fin n → α) => Fin.cons p.1 p.2) ?_ ?_
  · rintro ⟨x, f⟩ hp
    obtain ⟨hx, hf⟩ := mem_sigma.1 hp
    obtain ⟨hmem, hadj⟩ := (mem_cliqueTuples G).1 hf
    apply (mem_cliqueTuples G).2
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hA hx
      · simpa using (mem_filter.1 (hmem j)).1
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij
          exact (hij rfl).elim
        · intro _
          simpa using (mem_filter.1 (hmem j')).2
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _
          simpa using ((mem_filter.1 (hmem i')).2).symm
        · intro hij
          simpa using hadj (show i' ≠ j' from fun h => hij (congrArg Fin.succ h))
  · rintro ⟨x, f⟩ _ ⟨y, g⟩ _ h
    obtain ⟨rfl, rfl⟩ := Fin.cons_inj.1 h
    rfl

/-- A clique tuple is an injective vertex map, as loops are forbidden. -/
lemma tuple_injective {n : ℕ} {W : Fin n → Finset α} {f : Fin n → α}
    (hf : f ∈ G.cliqueTuples W) : Function.Injective f := by
  intro i j h
  by_contra hij
  exact (G.ne_of_adj (((mem_cliqueTuples G).1 hf).2 hij)) h

/-- Forgetting the ordering gives an actual `n`-element clique. -/
lemma tuple_isNClique [DecidableEq α] {n : ℕ} {W : Fin n → Finset α}
    {f : Fin n → α} (hf : f ∈ G.cliqueTuples W) :
    G.IsNClique n (univ.image f) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := mem_image.1 hy
    exact ((mem_cliqueTuples G).1 hf).2 (ne_of_apply_ne f hxy)
  · rw [card_image_of_injective _ (tuple_injective G hf), card_univ, Fintype.card_fin]

/-- Pairwise DISJOINT clusters let us recover every coordinate from the
unordered image. Without disjointness this map need not be injective. -/
lemma tuple_image_injOn [DecidableEq α] {n : ℕ} {W : Fin n → Finset α}
    (hW : Pairwise (fun i j => Disjoint (W i) (W j))) :
    Set.InjOn (fun f : Fin n → α => univ.image f) (G.cliqueTuples W) := by
  intro f hf g hg heq
  change univ.image f = univ.image g at heq
  funext i
  have hfi : f i ∈ univ.image g := by
    rw [← heq]
    exact mem_image_of_mem f (mem_univ i)
  obtain ⟨j, -, hji⟩ := mem_image.1 hfi
  have hij : i = j := by
    by_contra hij
    exact Finset.disjoint_left.1 (hW hij) (((mem_cliqueTuples G).1 hf).1 i)
      (hji ▸ ((mem_cliqueTuples G).1 hg).1 j)
  simpa [← hij] using hji.symm

/-- A cardinality inequality from the preceding, explicit injection. -/
lemma card_cliqueTuples_le [DecidableEq α] [DecidableRel G.Adj] {n : ℕ}
    {W : Fin n → Finset α} (hW : Pairwise (fun i j => Disjoint (W i) (W j))) :
    #(G.cliqueTuples W) ≤ #(G.cliqueFinset n) := by
  refine card_le_card_of_injOn (fun f => univ.image f) ?_ (tuple_image_injOn G hW)
  intro f hf
  exact mem_cliqueFinset_iff.2 (tuple_isNClique G hf)

end CliqueCounting
end SimpleGraph
