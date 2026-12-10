import FormalConjecturesUtil
import Submission.CyclicCase
import Submission.ClebschCase
import Submission.FiveCutScope

/-!
# Erdős Problem 23

*References:*
* [erdosproblems.com/23](https://www.erdosproblems.com/23)
* [OEIS A389646](https://oeis.org/A389646)
* [Balogh-Clemen-Lidicky, Max Cuts in Triangle-free Graphs](https://arxiv.org/abs/2103.14179)
* [McKay, Extremal graphs for bipartization of triangle-free graphs](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)
-/

open SimpleGraph BigOperators

namespace Erdos23

/--
The blow-up of the 5-cycle $C_5$: replace each vertex of $C_5$ with an independent set of $n$
vertices, and connect two vertices iff their corresponding vertices in $C_5$ are adjacent.
The vertex set is $\mathbb{Z}/5\mathbb{Z} \times \{0, \ldots, n-1\}$, where $(i, a)$ and $(j, b)$
are adjacent iff $j = i + 1$ or $i = j + 1$ in $\mathbb{Z}/5\mathbb{Z}$.
-/
def blowupC5 (n : ℕ) : SimpleGraph (ZMod 5 × Fin n) :=
  SimpleGraph.fromRel fun (i, _) (j, _) => i + 1 = j ∨ j + 1 = i

open scoped Classical in
/-- The conjectured bound holds for the specified pentagon blow-up. -/
theorem blowupC5_bipartization (n : ℕ) :
    ∃ H : SimpleGraph (ZMod 5 × Fin n), H ≤ blowupC5 n ∧ H.IsBipartite ∧
      ((blowupC5 n).edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  have hmap : ∀ u v, (blowupC5 n).Adj u v →
      Erdos23CutCriterion.cyclicAdj u.1 v.1 := by
    intro u v huv
    rcases huv.2 with h | h
    · exact h
    · exact h.symm
  obtain ⟨H, hHG, hb, hk⟩ := Erdos23CutCriterion.bipartization_of_cyclic_map n
    (blowupC5 n) (by simp) Prod.fst hmap
  refine ⟨H, hHG, hb, ?_⟩
  convert hk using 1
  congr 1
  ext e
  simp

section PentagonPacking
open scoped Classical

/- The `n²` edge-disjoint pentagons below prove sharpness of the construction. -/

private def nextIndex : Fin 5 → Fin 5 := ![1, 2, 3, 4, 0]
private def packedVertex {n : ℕ} (ab : Fin n × Fin n) : Fin 5 → ZMod 5 × Fin n :=
  ![(0, ab.1), (1, ab.2), (2, ab.1), (3, ab.2), (4, ab.1 + ab.2)]
private def packedEdge {n : ℕ} (ab : Fin n × Fin n) (i : Fin 5) :
    Sym2 (ZMod 5 × Fin n) := s(packedVertex ab i, packedVertex ab (nextIndex i))
private theorem packedEdge_injective {n : ℕ} [NeZero n] :
    Function.Injective (fun p : (Fin n × Fin n) × Fin 5 => packedEdge p.1 p.2) := by
  rintro ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩ h
  fin_cases i <;> fin_cases j <;>
    dsimp [packedEdge, packedVertex, nextIndex] at h ⊢
  all_goals simp +decide [Prod.mk.injEq] at h ⊢
  all_goals rcases h with ⟨h₁, h₂⟩
  all_goals first
    | exact ⟨h₁, h₂⟩
    | exact ⟨h₂, h₁⟩
    | (subst d; exact ⟨add_right_cancel h₂, rfl⟩)
    | (subst c; exact ⟨rfl, add_left_cancel h₁⟩)

private theorem packedEdge_mem {n : ℕ} (ab : Fin n × Fin n) (i : Fin 5) :
    packedEdge ab i ∈ (blowupC5 n).edgeFinset := by
  rw [packedEdge, SimpleGraph.mem_edgeFinset]
  fin_cases i <;>
    dsimp [packedVertex, nextIndex, blowupC5, SimpleGraph.fromRel_adj]
  all_goals simp +decide [Prod.mk.injEq]

private theorem mono_on_pentagon : ∀ f : Fin 5 → Fin 2, ∃ i, f i = f (nextIndex i) := by
  decide

private theorem packedEdge_missing {n : ℕ} (ab : Fin n × Fin n)
    (H : SimpleGraph (ZMod 5 × Fin n)) (hH : H.IsBipartite) :
    ∃ i, packedEdge ab i ∉ H.edgeFinset := by
  obtain ⟨f⟩ := hH
  obtain ⟨i, hi⟩ := mono_on_pentagon (fun i => f (packedVertex ab i))
  refine ⟨i, ?_⟩
  intro he
  exact f.valid (SimpleGraph.mem_edgeFinset.mp he) hi

/-- The supplied pentagon blow-up requires at least `n²` edge deletions. -/
theorem blowupC5_bipartization_lower (n : ℕ)
    (H : SimpleGraph (ZMod 5 × Fin n)) (hH : H.IsBipartite) :
    n ^ 2 ≤ ((blowupC5 n).edgeFinset \ H.edgeFinset).card := by
  by_cases hn : n = 0
  · simp [hn]
  have : NeZero n := ⟨hn⟩
  choose i hi using fun ab : Fin n × Fin n => packedEdge_missing ab H hH
  have hinj : Function.Injective (fun ab : Fin n × Fin n => packedEdge ab (i ab)) := by
    intro ab cd h
    exact congrArg Prod.fst (packedEdge_injective (a₁ := (ab, i ab)) (a₂ := (cd, i cd)) h)
  have hsub : (Finset.univ.image fun ab : Fin n × Fin n => packedEdge ab (i ab)) ⊆
      (blowupC5 n).edgeFinset \ H.edgeFinset := by
    intro e he
    obtain ⟨ab, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_sdiff.mpr ⟨packedEdge_mem ab (i ab), hi ab⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hcard
  simpa [pow_two] using hcard

open scoped Classical in
/-- The exact minimum number of deletions in the pentagon blow-up is `n²`. -/
theorem blowupC5_bipartization_exact (n : ℕ) :
    ∃ H : SimpleGraph (ZMod 5 × Fin n), H ≤ blowupC5 n ∧ H.IsBipartite ∧
      ((blowupC5 n).edgeFinset \ H.edgeFinset).card = n ^ 2 := by
  obtain ⟨H, hHG, hb, hk⟩ := blowupC5_bipartization n
  exact ⟨H, hHG, hb, Nat.le_antisymm hk (blowupC5_bipartization_lower n H hb)⟩

end PentagonPacking

open scoped Classical in
/--
Can every triangle-free graph on $5n$ vertices be made bipartite by deleting at most $n^2$ edges?
-/
theorem erdos_23 : 
    ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 →
        ∃ (H : SimpleGraph V),
          H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n^2 := by
  sorry

-- TODO: add the remaining variants/statements/comments

end Erdos23

theorem Erdos23.erdos_23.disproof : ¬ (type_of% @Erdos23.erdos_23) := sorry
