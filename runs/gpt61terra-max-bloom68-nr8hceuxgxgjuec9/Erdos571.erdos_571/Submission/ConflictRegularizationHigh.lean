import Submission.ConflictRegularizationPatch

/-!
# Controlling the exceptional high-degree set

At most a `1/K` fraction of support vertices can have degree exceeding
`2*K` times the average edge density.  This elementary consequence of
the degree sum will be combined with the dense-patch lemma.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571ConflictRegularization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical degree, independent of the chosen neighborhood enumeration. -/
noncomputable def vertexDegree (G : SimpleGraph V) (v : V) : ℕ := G.degree v

theorem vertexDegree_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexDegree G v = G.degree v := by
  unfold vertexDegree
  apply E571TreeCount.degree_fintype_irrel

/-- The degree sum in canonical cardinality notation. -/
theorem sum_vertexDegree (G : SimpleGraph V) :
    (∑ v : V, vertexDegree G v) = 2*edgeCount G := by
  classical
  have h := G.sum_degrees_eq_twice_card_edges
  simpa only [← vertexDegree_eq_degree, ← edgeCount_eq_card] using h

/-- A graph with an edge has nonempty support. -/
theorem supportCount_pos (G : SimpleGraph V) (he : 0 < edgeCount G) : 0 < supportCount G := by
  classical
  have hne : G ≠ ⊥ := by
    intro hG
    subst G
    simp [edgeCount] at he
  have hs : G.support.Nonempty := by
    by_contra h
    exact hne (G.support_eq_bot_iff.mp (Set.not_nonempty_iff_eq_empty.mp h))
  obtain ⟨v,hv⟩ := hs
  have h := Fintype.card_pos_iff.mpr (show Nonempty G.support from ⟨⟨v,hv⟩⟩)
  rw [supportCount_eq_card]
  exact h

/-- Exceptional vertices with degree strictly above the prescribed
multiple of the average degree. -/
noncomputable def highVertices (G : SimpleGraph V) (K : ℕ) : Finset V :=
  G.support.toFinset.filter fun v =>
    2*K*edgeCount G < supportCount G * vertexDegree G v

theorem highVertices_subset (G : SimpleGraph V) (K : ℕ) :
    highVertices G K ⊆ G.support.toFinset := Finset.filter_subset _ _

theorem not_high_degree_bound (G : SimpleGraph V) (K : ℕ) {v : V}
    (hv : v ∈ G.support.toFinset) (hnot : v ∉ highVertices G K) :
    supportCount G * vertexDegree G v ≤ 2*K*edgeCount G := by
  have h : ¬ 2*K*edgeCount G < supportCount G * vertexDegree G v := by
    intro hgt
    exact hnot (Finset.mem_filter.mpr ⟨hv,hgt⟩)
  omega

/-- The high-degree set has size at most `m/K`, in a form avoiding
integer division and valid for `K=0`. -/
theorem highVertices_card_mul_le (G : SimpleGraph V) (K : ℕ) (he : 0 < edgeCount G) :
    K * (highVertices G K).card ≤ supportCount G := by
  classical
  let A := highVertices G K
  let m := supportCount G
  let e := edgeCount G
  have hlocal : ∀ v ∈ A, 2*K*e ≤ m*vertexDegree G v := by
    intro v hv
    have hgt := (Finset.mem_filter.mp hv).2
    exact Nat.le_of_lt hgt
  have hsum : A.card*(2*K*e) ≤ m*(2*e) := by
    calc
      A.card*(2*K*e) = ∑ _v ∈ A, 2*K*e := by simp [nsmul_eq_mul]
      _ ≤ ∑ v ∈ A, m*vertexDegree G v := Finset.sum_le_sum hlocal
      _ = m * ∑ v ∈ A, vertexDegree G v := (Finset.mul_sum A _ m).symm
      _ ≤ m * ∑ v : V, vertexDegree G v :=
        Nat.mul_le_mul_left m (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
      _ = m*(2*e) := by rw [sum_vertexDegree]
  have hmul : (K*A.card)*(2*e) ≤ m*(2*e) := by
    calc
      (K*A.card)*(2*e) = A.card*(2*K*e) := by ring
      _ ≤ m*(2*e) := hsum
  exact Nat.le_of_mul_le_mul_right hmul (by dsimp [e]; omega)

end E571ConflictRegularization
