import Submission.Balls
import Submission.Layers

/-!
# From short-even tests at every scale to a four-coloring

At scale `k`, take the radius-`k` neighborhood of the endpoints of all edges
marked for deletion through scale `k`. In the next neighborhood, a walk to a
center can stop just before its first deleted edge: that endpoint is itself a
center. This lets us apply the ball coloring in the graph with those edges
deleted, then use it on the layer in the original graph.
-/

open SimpleGraph

namespace Erdos74.Aux

/-- A cutoff large enough for the next union of balls and at least `k`, so that
the cutoffs also test arbitrarily long walks in the exterior. -/
def scaleLen (k : ℕ) : ℕ :=
  max k (ballBound ((k + 2) * (2 * (k + 1))) (k + 1))

variable {V : Type*}

/-- All endpoints of edges in `D 0, …, D k`. -/
private def centers [DecidableEq V] (D : ℕ → Finset (Sym2 V)) (k : ℕ) : Finset V :=
  (Finset.range (k + 1)).biUnion fun i => (D i).biUnion Sym2.toFinset

private theorem card_centers_le [DecidableEq V] (D : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (D i).card ≤ i) (k : ℕ) :
    (centers D k).card ≤ (k + 1) * (2 * k) := by
  calc
    (centers D k).card ≤ (Finset.range (k + 1)).card * (2 * k) := by
      apply Finset.card_biUnion_le_card_mul
      intro i hi
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      calc
        ((D i).biUnion Sym2.toFinset).card ≤ (D i).card * 2 :=
          Finset.card_biUnion_le_card_mul _ _ _ fun e _ => by
            rw [Sym2.card_toFinset]; split <;> decide
        _ ≤ k * 2 := Nat.mul_le_mul_right 2 ((hcard i).trans hik)
        _ = 2 * k := Nat.mul_comm _ _
    _ = (k + 1) * (2 * k) := by rw [Finset.card_range]

private theorem centers_mono [DecidableEq V] (D : ℕ → Finset (Sym2 V)) (k : ℕ) :
    centers D k ⊆ centers D (k + 1) :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.le_succ _))

private theorem endpoint_mem_centers [DecidableEq V] {D : ℕ → Finset (Sym2 V)}
    {k : ℕ} {x y : V} (he : s(x, y) ∈ D k) : x ∈ centers D k :=
  Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self _),
    Finset.mem_biUnion.mpr ⟨_, he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩⟩

/-- If the centers contain the endpoints of every deleted edge, truncating a
walk at the first such edge gives a walk to a center no longer than before. -/
private theorem near_deleteEdges {G : SimpleGraph V} {D : Finset (Sym2 V)} {S : Finset V}
    (hD : ∀ {x y : V}, s(x, y) ∈ D → x ∈ S) {r : ℕ} {x : V} (hx : Near G S r x) :
    Near (G.deleteEdges (↑D : Set _)) S r x := by
  classical
  obtain ⟨z, hz, p, hp⟩ := hx
  induction p generalizing r with
  | nil => exact ⟨_, hz, .nil, Nat.zero_le _⟩
  | @cons x y z hxy p ih =>
    by_cases he : s(x, y) ∈ D
    · exact ⟨x, hD he, .nil, Nat.zero_le _⟩
    · obtain ⟨w, hw, q, hq⟩ := ih (r := p.length) hz le_rfl
      exact ⟨w, hw, .cons (deleteEdges_adj.mpr ⟨hxy, he⟩) q, (Nat.succ_le_succ hq).trans hp⟩

/-- If at every scale `k` at most `k` deletions eliminate odd closed walks up
to `scaleLen k`, then the original graph has a four-coloring. -/
theorem colorable_of_scales {V : Type*} (G : SimpleGraph V) (D : ℕ → Finset (Sym2 V))
    (hcard : ∀ k, (D k).card ≤ k)
    (h : ∀ k, ShortEven (G.deleteEdges (↑(D k) : Set _)) (scaleLen k)) : G.Colorable 4 := by
  classical
  let U (k : ℕ) := Near G (centers D k) k
  have endpoint_near {k : ℕ} {x y : V} (he : s(x, y) ∈ D k) : U k x :=
    ⟨x, endpoint_mem_centers he, .nil, Nat.zero_le _⟩
  refine colorable_layers G U ?_ ?_ ?_ ?_ D scaleLen (fun n => ⟨n, le_max_left _ _⟩) h ?_
  · intro x
    have hD0 : D 0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard 0))
    simp [U, Near, centers, hD0]
  · intro k x hx
    obtain ⟨z, hz, p, hp⟩ := hx
    exact ⟨z, centers_mono D k hz, p, hp.trans (Nat.le_succ _)⟩
  · intro k x y hx hxy
    obtain ⟨z, hz, p, hp⟩ := hx
    exact ⟨z, centers_mono D k hz, .cons hxy.symm p, Nat.succ_le_succ hp⟩
  · intro k
    obtain ⟨c, hc⟩ := goodOn_near (G.deleteEdges (↑(D k) : Set _)) (centers D (k + 1))
      ((k + 2) * (2 * (k + 1))) (k + 1) (card_centers_le D hcard (k + 1))
      (fun x p hp => h k x p (hp.trans (le_max_right _ _)))
    have incl {x : V} (hx : U (k + 1) x) :
        Near (G.deleteEdges (↑(D k) : Set _)) (centers D (k + 1)) (k + 1) x :=
      near_deleteEdges (fun he => centers_mono D k (endpoint_mem_centers he)) hx
    refine ⟨c, ?_⟩
    intro x y hx hy hxy
    exact hc (incl hx.1) (incl hy.1)
      (deleteEdges_adj.mpr ⟨hxy, fun he => hx.2 (endpoint_near he)⟩)
  · intro k x y hx he
    exact hx k (endpoint_near he)

end Erdos74.Aux
