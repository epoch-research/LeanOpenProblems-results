import Submission.Common

/-!
# Bounded distance and neighborhoods under edge deletion

A natural-valued distance capped at a fixed level also handles vertices in
components disjoint from the centers. Removing edges whose endpoints are
centers does not change a bounded neighborhood of the centers.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

/-- Neighborhoods are monotone in the graph, centers, and radius. -/
lemma near_mono {G H : SimpleGraph V} {D E : Set V} {R T : ℕ}
    (hGH : G ≤ H) (hDE : D ⊆ E) (hRT : R ≤ T) :
    Near G D R ⊆ Near H E T := by
  rintro v ⟨a, ha, p, hp⟩
  refine ⟨a, hDE ha, p.mapLe hGH, ?_⟩
  simpa only [Walk.length_mapLe] using hp.trans hRT

/-- A center belongs to every closed neighborhood. -/
lemma mem_near_of_mem {G : SimpleGraph V} {D : Set V} {v : V}
    (hv : v ∈ D) (R : ℕ) : v ∈ Near G D R :=
  ⟨v, hv, Walk.nil, Nat.zero_le R⟩

/-- Traversing one edge increases the neighborhood radius by at most one. -/
lemma near_step {G : SimpleGraph V} {D : Set V} {R : ℕ} {v w : V}
    (hv : v ∈ Near G D R) (hvw : G.Adj v w) : w ∈ Near G D (R + 1) := by
  obtain ⟨a, ha, p, hp⟩ := hv
  refine ⟨a, ha, p.concat hvw, ?_⟩
  simpa only [Walk.length_concat] using Nat.add_le_add_right hp 1

/-- The least neighborhood radius, with `cap` also allowed as a candidate.
In particular, vertices disconnected from the centers receive level `cap`. -/
noncomputable def cappedDistance (G : SimpleGraph V) (D : Set V) (cap : ℕ)
    (v : V) : ℕ := by
  classical
  exact Nat.find (show ∃ n : ℕ, n = cap ∨ v ∈ Near G D n from ⟨cap, Or.inl rfl⟩)

lemma cappedDistance_spec (G : SimpleGraph V) (D : Set V) (cap : ℕ) (v : V) :
    cappedDistance G D cap v = cap ∨
      v ∈ Near G D (cappedDistance G D cap v) := by
  classical
  exact Nat.find_spec (show ∃ n : ℕ, n = cap ∨ v ∈ Near G D n from ⟨cap, Or.inl rfl⟩)

lemma cappedDistance_le_cap (G : SimpleGraph V) (D : Set V) (cap : ℕ) (v : V) :
    cappedDistance G D cap v ≤ cap := by
  classical
  exact Nat.find_min' _ (Or.inl rfl)

lemma cappedDistance_le_of_mem_near {G : SimpleGraph V} {D : Set V}
    {cap R : ℕ} {v : V} (hv : v ∈ Near G D R) :
    cappedDistance G D cap v ≤ R := by
  classical
  exact Nat.find_min' _ (Or.inr hv)

lemma cappedDistance_le_iff {G : SimpleGraph V} {D : Set V}
    {cap R : ℕ} {v : V} (hR : R < cap) :
    cappedDistance G D cap v ≤ R ↔ v ∈ Near G D R := by
  constructor
  · intro h
    rcases cappedDistance_spec G D cap v with heq | hnear
    · omega
    · exact near_mono le_rfl Set.Subset.rfl h hnear
  · exact cappedDistance_le_of_mem_near

lemma cappedDistance_eq_zero_of_mem {G : SimpleGraph V} {D : Set V}
    {cap : ℕ} {v : V} (hv : v ∈ D) : cappedDistance G D cap v = 0 := by
  exact Nat.eq_zero_of_le_zero (cappedDistance_le_of_mem_near (mem_near_of_mem hv 0))

lemma cappedDistance_le_add_one {G : SimpleGraph V} {D : Set V}
    {cap : ℕ} {v w : V} (hvw : G.Adj v w) :
    cappedDistance G D cap v ≤ cappedDistance G D cap w + 1 := by
  rcases cappedDistance_spec G D cap w with heq | hw
  · rw [heq]
    exact (cappedDistance_le_cap G D cap v).trans (Nat.le_succ cap)
  · exact cappedDistance_le_of_mem_near (near_step hw hvw.symm)

/-- Capped distance is globally one-Lipschitz along edges, even in components
that do not meet the centers. -/
lemma cappedDistance_adj {G : SimpleGraph V} {D : Set V}
    {cap : ℕ} {v w : V} (hvw : G.Adj v w) :
    cappedDistance G D cap v ≤ cappedDistance G D cap w + 1 ∧
      cappedDistance G D cap w ≤ cappedDistance G D cap v + 1 :=
  ⟨cappedDistance_le_add_one hvw, cappedDistance_le_add_one hvw.symm⟩

/-- A walk either survives deletion, or its terminal segment starts at a
center and survives deletion. The terminal segment is no longer than the
original walk. -/
private lemma walk_deleteEdges_or_near (G : SimpleGraph V)
    (T : Set (Sym2 V)) (D : Set V)
    (hend : ∀ ⦃v w⦄, s(v, w) ∈ T → v ∈ D ∧ w ∈ D)
    {a b : V} (p : G.Walk a b) :
    (∃ q : (G.deleteEdges T).Walk a b, q.length ≤ p.length) ∨
      b ∈ Near (G.deleteEdges T) D p.length := by
  classical
  induction p with
  | nil =>
      exact Or.inl ⟨Walk.nil, le_rfl⟩
  | @cons a b z hab p ih =>
      rcases ih with ⟨q, hq⟩ | ⟨d, hd, q, hq⟩
      · by_cases he : s(a, b) ∈ T
        · right
          refine ⟨b, (hend he).2, q, ?_⟩
          simp only [Walk.length_cons]
          omega
        · left
          refine ⟨Walk.cons (deleteEdges_adj.mpr ⟨hab, he⟩) q, ?_⟩
          simpa only [Walk.length_cons] using Nat.add_le_add_right hq 1
      · right
        refine ⟨d, hd, q, ?_⟩
        simp only [Walk.length_cons]
        omega

/-- Deleting edges internal to the centers preserves every bounded
neighborhood of those centers. -/
lemma near_deleteEdges_eq (G : SimpleGraph V) (T : Set (Sym2 V))
    (D : Set V) (R : ℕ)
    (hend : ∀ ⦃v w⦄, s(v, w) ∈ T → v ∈ D ∧ w ∈ D) :
    Near G D R = Near (G.deleteEdges T) D R := by
  apply Set.Subset.antisymm
  · rintro v ⟨a, ha, p, hp⟩
    rcases walk_deleteEdges_or_near G T D hend p with ⟨q, hq⟩ | hnear
    · exact ⟨a, ha, q, hq.trans hp⟩
    · exact near_mono le_rfl Set.Subset.rfl hp hnear
  · exact near_mono (G.deleteEdges_le T) Set.Subset.rfl le_rfl

end Erdos74Proof
