import Submission.EG.DenseDefs
import Submission.EG.Router

namespace EG
/-- The reservoir, local work, bounded-degree boundary, and literal exterior. -/
structure Staged (N n0 : ℕ) (S : Finset ℕ) (E : Edges ℕ)
    (U H Z : Finset ℕ) (col : ℕ → Fin 3) (R I G O : Edges ℕ) : Prop where
  Usub : U ⊆ S
  large : pw N 998 ≤ (U.card : ℝ)
  Hsub : H ⊆ S \ U
  Hsmall : H.card ≤ U.card
  Zsub : Z ⊆ S \ U
  reservoir : On R U
  router : ColoredRouter N U R col
  sparse : HerSparse R U n0
  inside : On I (U ∪ H)
  nocross : NoCross I H H
  high : ∀ z ∈ H, pw N 400 ≤ ((adjIn I z U).card : ℝ)
  balanced : ∀ z ∈ H, ColorBalanced col (adjIn I z U)
  boundary : Between G U Z
  bounded : MaxDeg G (U ∪ Z) (2 * pw N 995)
  outside : On O (S \ U)
  union_eq : R ∪ I ∪ G ∪ O = E
  dj1 : Disjoint R I
  dj2 : Disjoint (R ∪ I) G
  dj3 : Disjoint (R ∪ I ∪ G) O

structure FringeJobs (N : ℕ) (S U : Finset ℕ) (G O : Edges ℕ) (col : ℕ → Fin 3)
    (B : Finset Batch) (Q : Finset ℕ) (M : Edges ℕ) : Prop where
  good : Batches B U col
  union_eq : batchEdges B ∪ M = G
  dj : Disjoint (batchEdges B) M
  comp : Compressible S U Q col (M ∪ O) N
  pinBound : (Q.card : ℝ) ≤ pw N 740
  cost : (B.card : ℝ) ≤ 6 * pw N 997
  count : (batchCalls B : ℝ) ≤ 6 * pw N 1560
  width : ∀ b ∈ B, (b.paths.length : ℝ) ≤ pw N 700
  load : ∀ x, (batchLoad B x : ℝ) ≤ 6 * pw N 844

end EG
