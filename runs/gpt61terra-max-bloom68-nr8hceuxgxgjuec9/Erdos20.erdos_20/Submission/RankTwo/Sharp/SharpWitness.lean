import Submission.RankTwo.Sharp.ExactRankTwo

/-!
# The graph bound is attained

This packages the previously verified two-clique and near-regular
constructions into a single extremal witness for every positive degree.
-/

namespace Erdos20SharpRankTwo

open Finset Set Erdos20FiniteLemma Erdos20RankTwoAll

/-- A finite simple graph meeting the Chvátal–Hanson bound at degree `d`. -/
structure ExtremalGraphWitness (d : ℕ) where
  Vertex : Type
  finiteVertex : Fintype Vertex
  vertexDec : DecidableEq Vertex
  edges : Finset (Finset Vertex)
  uniform : ∀ A ∈ edges, A.card = 2
  degree : letI := vertexDec
    ∀ x : Vertex, (edges.filter (fun A => x ∈ A)).card ≤ d
  matching : letI := vertexDec
    ∀ P ⊆ edges, DisjointPacking P → P.card ≤ d
  card : edges.card = chvatalHansonExpr d

/-- Every positive `d` admits a finite graph attaining the sharp bound. -/
theorem graph_chvatal_bound_is_attained (d : ℕ) (hd : 1 ≤ d) :
    Nonempty (ExtremalGraphWitness d) := by
  classical
  let t := d / 2
  rcases Nat.mod_two_eq_zero_or_one d with heven | hodd
  · have hdt : d = 2 * t := by dsimp [t]; omega
    have ht : 1 ≤ t := by omega
    refine ⟨{ Vertex := Fin 2 × Fin (2 * t + 1)
              finiteVertex := inferInstance
              vertexDec := inferInstance
              edges := twoCliques (2 * t + 1)
              uniform := twoCliques_uniform _
              degree := ?_
              matching := ?_
              card := ?_ }⟩
    · intro x
      have h := twoCliques_degree_le (2 * t + 1) x
      omega
    · intro P hPF hP
      have h := twoCliques_odd_matching_le t P hPF hP
      omega
    · rw [hdt, chvatalHansonExpr_even t ht]
      exact twoCliques_odd_card t
  · have hdt : d = 2 * t + 1 := by dsimp [t]; omega
    refine ⟨{ Vertex := Fin (2 * t + 1) ⊕ OddVertices t
              finiteVertex := inferInstance
              vertexDec := inferInstance
              edges := oddDegreeFamily t
              uniform := oddDegreeFamily_uniform t
              degree := ?_
              matching := ?_
              card := ?_ }⟩
    · intro x
      have h := oddDegreeFamily_degree_le t x
      omega
    · intro P hPF hP
      have h := oddDegreeFamily_matching_le t P hPF hP
      omega
    · rw [hdt, chvatalHansonExpr_odd t]
      exact oddDegreeFamily_card t

end Erdos20SharpRankTwo
