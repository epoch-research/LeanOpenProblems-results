import Submission.Erdos86FourCubeFinite
import Submission.Erdos86TwoThirds

/-!
# The four-cube degree-moment inequality

For every C4-free subgraph of Q4, the sum of `choose (degree v) 2` and
`choose (degree v) 4` is at most the sum of degrees.  A certified Boolean
lemma is bridged to arbitrary graphs by explicitly enumerating vertices, edges
and faces.  This file makes no assertion about the original conjecture.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Erdos86FourCube

open SimpleGraph Finset Erdos86Partial
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def vertex (v : Fin 16) : Fin 4 → Bool := fun i => v.val.testBit i.val

theorem vertex_bij : Function.Bijective vertex := by decide

def findex (v : Fin 16) (i : Fin 4) : Fin 16 :=
  ⟨(Nat.xor v.val (2^i.val)) % 16, Nat.mod_lt _ (by decide)⟩

theorem flip_vertex : ∀ (v : Fin 16) (i : Fin 4),
    flip (vertex v) i = vertex (findex v i) := by decide

def endpoints : Fin 32 → (Fin 16 × Fin 16) := ![(0,1), (0,2), (0,4), (0,8), (1,3), (1,5), (1,9), (2,3), (2,6), (2,10), (3,7), (3,11), (4,5), (4,6), (4,12), (5,7), (5,13), (6,7), (6,14), (7,15), (8,9), (8,10), (8,12), (9,11), (9,13), (10,11), (10,14), (11,15), (12,13), (12,14), (13,15), (14,15)]

def edgeOf (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj] (i : Fin 32) : Bool :=
  decide (H.Adj (vertex (endpoints i).1) (vertex (endpoints i).2))

theorem degree_dir (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj] (hle : H ≤ hypercube 4)
  (v : Fin 16) : H.degree (vertex v) =
  ∑ i : Fin 4, if H.Adj (vertex v) (vertex (findex v i)) then 1 else 0 := by
  classical
  rw [← card_directions_eq_degree H hle]
  simp only [directions, Finset.card_filter, mem_univ, sum_const_zero, ite_true, flip_vertex]

lemma bv_of_ite (P : Prop) [Decidable P] :
    BitVec.ofNat 3 (if P then 1 else 0) = (if P then 1 else 0) := by
  by_cases h : P <;> simp [h]

theorem bdeg_degree (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj]
    (hle : H ≤ hypercube 4) (v : Fin 16) :
    bdeg (edgeOf H) v = BitVec.ofNat 3 (H.degree (vertex v)) := by
  classical
  fin_cases v
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 0) (vertex 1)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 0) (vertex 2)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 0) (vertex 4)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 0) (vertex 8)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 0) (vertex (findex 0 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 0) (vertex 1)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 1) (vertex 3)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 1) (vertex 5)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 1) (vertex 9)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 1) (vertex (findex 1 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 0) (vertex 2)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 2) (vertex 3)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 2) (vertex 6)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 2) (vertex 10)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 2) (vertex (findex 2 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 1) (vertex 3)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 2) (vertex 3)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 3) (vertex 7)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 3) (vertex 11)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 3) (vertex (findex 3 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 0) (vertex 4)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 4) (vertex 5)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 4) (vertex 6)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 4) (vertex 12)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 4) (vertex (findex 4 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 1) (vertex 5)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 4) (vertex 5)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 5) (vertex 7)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 5) (vertex 13)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 5) (vertex (findex 5 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 2) (vertex 6)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 4) (vertex 6)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 6) (vertex 7)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 6) (vertex 14)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 6) (vertex (findex 6 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 3) (vertex 7)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 5) (vertex 7)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 6) (vertex 7)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 7) (vertex 15)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 7) (vertex (findex 7 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 0) (vertex 8)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 8) (vertex 9)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 8) (vertex 10)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 8) (vertex 12)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 8) (vertex (findex 8 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 1) (vertex 9)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 8) (vertex 9)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 9) (vertex 11)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 9) (vertex 13)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 9) (vertex (findex 9 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 2) (vertex 10)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 8) (vertex 10)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 10) (vertex 11)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 10) (vertex 14)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 10) (vertex (findex 10 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 3) (vertex 11)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 9) (vertex 11)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 10) (vertex 11)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 11) (vertex 15)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 11) (vertex (findex 11 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 4) (vertex 12)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 8) (vertex 12)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 12) (vertex 13)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 12) (vertex 14)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 12) (vertex (findex 12 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 5) (vertex 13)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 9) (vertex 13)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 12) (vertex 13)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 13) (vertex 15)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 13) (vertex (findex 13 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 6) (vertex 14)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 10) (vertex 14)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 12) (vertex 14)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 14) (vertex 15)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 14) (vertex (findex 14 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)
  · rw [degree_dir H hle]
    change (if decide (H.Adj (vertex 7) (vertex 15)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 11) (vertex 15)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 13) (vertex 15)) then (1 : BitVec 3) else 0) +
      (if decide (H.Adj (vertex 14) (vertex 15)) then (1 : BitVec 3) else 0) =
      BitVec.ofNat 3 (∑ i : Fin 4, if H.Adj (vertex 15) (vertex (findex 15 i)) then 1 else 0)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [findex, BitVec.ofNat_add, bv_of_ite, H.adj_comm, add_comm, add_left_comm, add_assoc]
    all_goals first
      | exact (bv_of_ite _).symm
      | (congr 1; apply propext; exact H.adj_comm _ _)

lemma face_free (H : SimpleGraph (Fin 4 → Bool)) (hf : ¬cycleGraph 4 ⊑ H)
    (a b c d : Fin 16) (hac : a ≠ c) (hbd : b ≠ d) :
    ¬ (H.Adj (vertex a) (vertex b) ∧ H.Adj (vertex b) (vertex c) ∧
       H.Adj (vertex d) (vertex c) ∧ H.Adj (vertex a) (vertex d)) := by
  rintro ⟨hab, hbc, hdc, had⟩
  apply hf
  exact square_of_four H hab hbc hdc.symm had.symm
    (vertex_bij.1.ne hac) (vertex_bij.1.ne hbd)

lemma bool_square (P Q R q4Moment : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable q4Moment] :
    Bool.not ((decide P) && (decide Q) && (decide R) && (decide q4Moment)) = true ↔
      ¬ (P ∧ Q ∧ R ∧ q4Moment) := by
  simp
  tauto

theorem graph_squarefree (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj]
    (hf : ¬cycleGraph 4 ⊑ H) : Q4Atoms.squarefree (edgeOf H) = true := by
  classical
  have hs0 : Bool.not (edgeOf H 0 && edgeOf H 4 && edgeOf H 7 && edgeOf H 1) = true := by
    change Bool.not ((decide (H.Adj (vertex 0) (vertex 1))) && (decide (H.Adj (vertex 1) (vertex 3))) && (decide (H.Adj (vertex 2) (vertex 3))) && (decide (H.Adj (vertex 0) (vertex 2)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 0 1 3 2 (by decide) (by decide))
  have hs1 : Bool.not (edgeOf H 0 && edgeOf H 5 && edgeOf H 12 && edgeOf H 2) = true := by
    change Bool.not ((decide (H.Adj (vertex 0) (vertex 1))) && (decide (H.Adj (vertex 1) (vertex 5))) && (decide (H.Adj (vertex 4) (vertex 5))) && (decide (H.Adj (vertex 0) (vertex 4)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 0 1 5 4 (by decide) (by decide))
  have hs2 : Bool.not (edgeOf H 0 && edgeOf H 6 && edgeOf H 20 && edgeOf H 3) = true := by
    change Bool.not ((decide (H.Adj (vertex 0) (vertex 1))) && (decide (H.Adj (vertex 1) (vertex 9))) && (decide (H.Adj (vertex 8) (vertex 9))) && (decide (H.Adj (vertex 0) (vertex 8)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 0 1 9 8 (by decide) (by decide))
  have hs3 : Bool.not (edgeOf H 1 && edgeOf H 8 && edgeOf H 13 && edgeOf H 2) = true := by
    change Bool.not ((decide (H.Adj (vertex 0) (vertex 2))) && (decide (H.Adj (vertex 2) (vertex 6))) && (decide (H.Adj (vertex 4) (vertex 6))) && (decide (H.Adj (vertex 0) (vertex 4)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 0 2 6 4 (by decide) (by decide))
  have hs4 : Bool.not (edgeOf H 1 && edgeOf H 9 && edgeOf H 21 && edgeOf H 3) = true := by
    change Bool.not ((decide (H.Adj (vertex 0) (vertex 2))) && (decide (H.Adj (vertex 2) (vertex 10))) && (decide (H.Adj (vertex 8) (vertex 10))) && (decide (H.Adj (vertex 0) (vertex 8)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 0 2 10 8 (by decide) (by decide))
  have hs5 : Bool.not (edgeOf H 2 && edgeOf H 14 && edgeOf H 22 && edgeOf H 3) = true := by
    change Bool.not ((decide (H.Adj (vertex 0) (vertex 4))) && (decide (H.Adj (vertex 4) (vertex 12))) && (decide (H.Adj (vertex 8) (vertex 12))) && (decide (H.Adj (vertex 0) (vertex 8)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 0 4 12 8 (by decide) (by decide))
  have hs6 : Bool.not (edgeOf H 4 && edgeOf H 10 && edgeOf H 15 && edgeOf H 5) = true := by
    change Bool.not ((decide (H.Adj (vertex 1) (vertex 3))) && (decide (H.Adj (vertex 3) (vertex 7))) && (decide (H.Adj (vertex 5) (vertex 7))) && (decide (H.Adj (vertex 1) (vertex 5)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 1 3 7 5 (by decide) (by decide))
  have hs7 : Bool.not (edgeOf H 4 && edgeOf H 11 && edgeOf H 23 && edgeOf H 6) = true := by
    change Bool.not ((decide (H.Adj (vertex 1) (vertex 3))) && (decide (H.Adj (vertex 3) (vertex 11))) && (decide (H.Adj (vertex 9) (vertex 11))) && (decide (H.Adj (vertex 1) (vertex 9)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 1 3 11 9 (by decide) (by decide))
  have hs8 : Bool.not (edgeOf H 5 && edgeOf H 16 && edgeOf H 24 && edgeOf H 6) = true := by
    change Bool.not ((decide (H.Adj (vertex 1) (vertex 5))) && (decide (H.Adj (vertex 5) (vertex 13))) && (decide (H.Adj (vertex 9) (vertex 13))) && (decide (H.Adj (vertex 1) (vertex 9)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 1 5 13 9 (by decide) (by decide))
  have hs9 : Bool.not (edgeOf H 7 && edgeOf H 10 && edgeOf H 17 && edgeOf H 8) = true := by
    change Bool.not ((decide (H.Adj (vertex 2) (vertex 3))) && (decide (H.Adj (vertex 3) (vertex 7))) && (decide (H.Adj (vertex 6) (vertex 7))) && (decide (H.Adj (vertex 2) (vertex 6)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 2 3 7 6 (by decide) (by decide))
  have hs10 : Bool.not (edgeOf H 7 && edgeOf H 11 && edgeOf H 25 && edgeOf H 9) = true := by
    change Bool.not ((decide (H.Adj (vertex 2) (vertex 3))) && (decide (H.Adj (vertex 3) (vertex 11))) && (decide (H.Adj (vertex 10) (vertex 11))) && (decide (H.Adj (vertex 2) (vertex 10)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 2 3 11 10 (by decide) (by decide))
  have hs11 : Bool.not (edgeOf H 8 && edgeOf H 18 && edgeOf H 26 && edgeOf H 9) = true := by
    change Bool.not ((decide (H.Adj (vertex 2) (vertex 6))) && (decide (H.Adj (vertex 6) (vertex 14))) && (decide (H.Adj (vertex 10) (vertex 14))) && (decide (H.Adj (vertex 2) (vertex 10)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 2 6 14 10 (by decide) (by decide))
  have hs12 : Bool.not (edgeOf H 10 && edgeOf H 19 && edgeOf H 27 && edgeOf H 11) = true := by
    change Bool.not ((decide (H.Adj (vertex 3) (vertex 7))) && (decide (H.Adj (vertex 7) (vertex 15))) && (decide (H.Adj (vertex 11) (vertex 15))) && (decide (H.Adj (vertex 3) (vertex 11)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 3 7 15 11 (by decide) (by decide))
  have hs13 : Bool.not (edgeOf H 12 && edgeOf H 15 && edgeOf H 17 && edgeOf H 13) = true := by
    change Bool.not ((decide (H.Adj (vertex 4) (vertex 5))) && (decide (H.Adj (vertex 5) (vertex 7))) && (decide (H.Adj (vertex 6) (vertex 7))) && (decide (H.Adj (vertex 4) (vertex 6)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 4 5 7 6 (by decide) (by decide))
  have hs14 : Bool.not (edgeOf H 12 && edgeOf H 16 && edgeOf H 28 && edgeOf H 14) = true := by
    change Bool.not ((decide (H.Adj (vertex 4) (vertex 5))) && (decide (H.Adj (vertex 5) (vertex 13))) && (decide (H.Adj (vertex 12) (vertex 13))) && (decide (H.Adj (vertex 4) (vertex 12)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 4 5 13 12 (by decide) (by decide))
  have hs15 : Bool.not (edgeOf H 13 && edgeOf H 18 && edgeOf H 29 && edgeOf H 14) = true := by
    change Bool.not ((decide (H.Adj (vertex 4) (vertex 6))) && (decide (H.Adj (vertex 6) (vertex 14))) && (decide (H.Adj (vertex 12) (vertex 14))) && (decide (H.Adj (vertex 4) (vertex 12)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 4 6 14 12 (by decide) (by decide))
  have hs16 : Bool.not (edgeOf H 15 && edgeOf H 19 && edgeOf H 30 && edgeOf H 16) = true := by
    change Bool.not ((decide (H.Adj (vertex 5) (vertex 7))) && (decide (H.Adj (vertex 7) (vertex 15))) && (decide (H.Adj (vertex 13) (vertex 15))) && (decide (H.Adj (vertex 5) (vertex 13)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 5 7 15 13 (by decide) (by decide))
  have hs17 : Bool.not (edgeOf H 17 && edgeOf H 19 && edgeOf H 31 && edgeOf H 18) = true := by
    change Bool.not ((decide (H.Adj (vertex 6) (vertex 7))) && (decide (H.Adj (vertex 7) (vertex 15))) && (decide (H.Adj (vertex 14) (vertex 15))) && (decide (H.Adj (vertex 6) (vertex 14)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 6 7 15 14 (by decide) (by decide))
  have hs18 : Bool.not (edgeOf H 20 && edgeOf H 23 && edgeOf H 25 && edgeOf H 21) = true := by
    change Bool.not ((decide (H.Adj (vertex 8) (vertex 9))) && (decide (H.Adj (vertex 9) (vertex 11))) && (decide (H.Adj (vertex 10) (vertex 11))) && (decide (H.Adj (vertex 8) (vertex 10)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 8 9 11 10 (by decide) (by decide))
  have hs19 : Bool.not (edgeOf H 20 && edgeOf H 24 && edgeOf H 28 && edgeOf H 22) = true := by
    change Bool.not ((decide (H.Adj (vertex 8) (vertex 9))) && (decide (H.Adj (vertex 9) (vertex 13))) && (decide (H.Adj (vertex 12) (vertex 13))) && (decide (H.Adj (vertex 8) (vertex 12)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 8 9 13 12 (by decide) (by decide))
  have hs20 : Bool.not (edgeOf H 21 && edgeOf H 26 && edgeOf H 29 && edgeOf H 22) = true := by
    change Bool.not ((decide (H.Adj (vertex 8) (vertex 10))) && (decide (H.Adj (vertex 10) (vertex 14))) && (decide (H.Adj (vertex 12) (vertex 14))) && (decide (H.Adj (vertex 8) (vertex 12)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 8 10 14 12 (by decide) (by decide))
  have hs21 : Bool.not (edgeOf H 23 && edgeOf H 27 && edgeOf H 30 && edgeOf H 24) = true := by
    change Bool.not ((decide (H.Adj (vertex 9) (vertex 11))) && (decide (H.Adj (vertex 11) (vertex 15))) && (decide (H.Adj (vertex 13) (vertex 15))) && (decide (H.Adj (vertex 9) (vertex 13)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 9 11 15 13 (by decide) (by decide))
  have hs22 : Bool.not (edgeOf H 25 && edgeOf H 27 && edgeOf H 31 && edgeOf H 26) = true := by
    change Bool.not ((decide (H.Adj (vertex 10) (vertex 11))) && (decide (H.Adj (vertex 11) (vertex 15))) && (decide (H.Adj (vertex 14) (vertex 15))) && (decide (H.Adj (vertex 10) (vertex 14)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 10 11 15 14 (by decide) (by decide))
  have hs23 : Bool.not (edgeOf H 28 && edgeOf H 30 && edgeOf H 31 && edgeOf H 29) = true := by
    change Bool.not ((decide (H.Adj (vertex 12) (vertex 13))) && (decide (H.Adj (vertex 13) (vertex 15))) && (decide (H.Adj (vertex 14) (vertex 15))) && (decide (H.Adj (vertex 12) (vertex 14)))) = true
    exact (bool_square _ _ _ _).mpr (face_free H hf 12 13 15 14 (by decide) (by decide))
  simp only [Q4Atoms.squarefree, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, Bool.true_and]

theorem graph_bv_counts (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj]
    (hf : ¬cycleGraph 4 ⊑ H) : 3 * centerNat (edgeOf H) ≤ lowNat (edgeOf H) := by
  exact q4_finite_count (edgeOf H) (graph_squarefree H hf)


def N (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj] (k : ℕ) : ℕ :=
  (univ.filter fun v => H.degree v = k).card

lemma degree_bound (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj]
    (hle : H ≤ hypercube 4) (v : Fin 4 → Bool) : H.degree v ≤ 4 := by
  classical
  rw [← card_directions_eq_degree H hle]
  calc
    _ ≤ (univ : Finset (Fin 4)).card := Finset.card_le_univ _
    _ = 4 := by simp

lemma ofNat3_eq (d k : ℕ) (hd : d ≤ 4) (hk : k ≤ 4) :
    BitVec.ofNat 3 d = BitVec.ofNat 3 k ↔ d = k := by
  rw [BitVec.toNat_eq]
  simp only [BitVec.toNat_ofNat]
  norm_num
  rw [Nat.mod_eq_of_lt (by omega : d < 8), Nat.mod_eq_of_lt (by omega : k < 8)]

lemma lowNat_degree (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj]
    (hle : H ≤ hypercube 4) : lowNat (edgeOf H) =
      ∑ v : Fin 16, if H.degree (vertex v) = 1 ∨ H.degree (vertex v) = 2 then 1 else 0 := by
  classical
  unfold lowNat
  apply Finset.sum_congr rfl
  intro v _
  rw [bdeg_degree H hle v]
  have hd := degree_bound H hle (vertex v)
  have e1 : (BitVec.ofNat 3 (H.degree (vertex v)) = (1 : BitVec 3)) ↔ H.degree (vertex v) = 1 :=
    ofNat3_eq _ 1 hd (by decide)
  have e2 : (BitVec.ofNat 3 (H.degree (vertex v)) = (2 : BitVec 3)) ↔ H.degree (vertex v) = 2 :=
    ofNat3_eq _ 2 hd (by decide)
  simp only [beq_iff_eq, Bool.or_eq_true]
  change (if BitVec.ofNat 3 (H.degree (vertex v)) = 1 ∨ BitVec.ofNat 3 (H.degree (vertex v)) = 2
    then (1 : ℕ) else 0) = (if H.degree (vertex v) = 1 ∨ H.degree (vertex v) = 2 then 1 else 0)
  exact ite_congr (propext (or_congr e1 e2)) (fun _ => rfl) (fun _ => rfl)

lemma centerNat_degree (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj]
    (hle : H ≤ hypercube 4) : centerNat (edgeOf H) =
      ∑ v : Fin 16, if H.degree (vertex v) = 4 then 1 else 0 := by
  classical
  unfold centerNat
  apply Finset.sum_congr rfl
  intro v _
  rw [bdeg_degree H hle v]
  have hd := degree_bound H hle (vertex v)
  have e4 : (BitVec.ofNat 3 (H.degree (vertex v)) = (4 : BitVec 3)) ↔ H.degree (vertex v) = 4 :=
    ofNat3_eq _ 4 hd (by decide)
  simp only [beq_iff_eq]
  change (if BitVec.ofNat 3 (H.degree (vertex v)) = 4 then (1 : ℕ) else 0) =
    (if H.degree (vertex v) = 4 then 1 else 0)
  exact ite_congr (propext e4) (fun _ => rfl) (fun _ => rfl)

lemma lowNat_graph (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj]
    (hle : H ≤ hypercube 4) : lowNat (edgeOf H) = N H 1 + N H 2 := by
  classical
  rw [lowNat_degree H hle]
  have hsum : (∑ v : Fin 16, if H.degree (vertex v) = 1 ∨ H.degree (vertex v) = 2 then (1 : ℕ) else 0) =
      ∑ v : Fin 4 → Bool, if H.degree v = 1 ∨ H.degree v = 2 then (1 : ℕ) else 0 := by
    exact Fintype.sum_bijective vertex vertex_bij _ _ (fun _ => rfl)
  rw [hsum]
  unfold N
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h1 : H.degree v = 1 <;> by_cases h2 : H.degree v = 2 <;> simp_all

lemma centerNat_graph (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj]
    (hle : H ≤ hypercube 4) : centerNat (edgeOf H) = N H 4 := by
  classical
  rw [centerNat_degree H hle]
  have hsum : (∑ v : Fin 16, if H.degree (vertex v) = 4 then (1 : ℕ) else 0) =
      ∑ v : Fin 4 → Bool, if H.degree v = 4 then (1 : ℕ) else 0 := by
    exact Fintype.sum_bijective vertex vertex_bij _ _ (fun _ => rfl)
  rw [hsum]
  unfold N
  rw [Finset.card_filter]

/-- Every C4-free subgraph of Q4 has at least three low vertices per degree-4 vertex. -/
theorem q4_degree_inequality (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj]
    (hle : H ≤ hypercube 4) (hf : ¬cycleGraph 4 ⊑ H) : 3 * N H 4 ≤ N H 1 + N H 2 := by
  have h := graph_bv_counts H hf
  rw [lowNat_graph H hle, centerNat_graph H hle] at h
  exact h


def q4Moment (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj] (k : ℕ) : ℕ :=
  ∑ v : Fin 4 → Bool, Nat.choose (H.degree v) k

lemma vertex_balance (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj]
    (hle : H ≤ hypercube 4) (v : Fin 4 → Bool) :
    Nat.choose (H.degree v) 2 + Nat.choose (H.degree v) 4 +
      (if H.degree v = 1 then 1 else 0) + (if H.degree v = 2 then 1 else 0) =
    H.degree v + 3 * (if H.degree v = 4 then 1 else 0) := by
  classical
  have hd := degree_bound H hle v
  have hs : H.degree v = 0 ∨ H.degree v = 1 ∨ H.degree v = 2 ∨
      H.degree v = 3 ∨ H.degree v = 4 := by omega
  rcases hs with h | h | h | h | h <;> simp [h, Nat.choose]

/-- The equivalent finite moment inequality, S₂ + S₄ ≤ S₁. -/
theorem q4_moment_inequality (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj]
    (hle : H ≤ hypercube 4) (hf : ¬cycleGraph 4 ⊑ H) : q4Moment H 2 + q4Moment H 4 ≤ q4Moment H 1 := by
  classical
  have hid :
      (∑ v : Fin 4 → Bool, (Nat.choose (H.degree v) 2 + Nat.choose (H.degree v) 4 +
        (if H.degree v = 1 then 1 else 0) + (if H.degree v = 2 then 1 else 0))) =
      ∑ v : Fin 4 → Bool, (H.degree v + 3 * (if H.degree v = 4 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro v _
    exact vertex_balance H hle v
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hid
  have hn1 : N H 1 = ∑ v : Fin 4 → Bool, if H.degree v = 1 then 1 else 0 := by
    unfold N
    exact Finset.card_filter _ _
  have hn2 : N H 2 = ∑ v : Fin 4 → Bool, if H.degree v = 2 then 1 else 0 := by
    unfold N
    exact Finset.card_filter _ _
  have hn4 : N H 4 = ∑ v : Fin 4 → Bool, if H.degree v = 4 then 1 else 0 := by
    unfold N
    exact Finset.card_filter _ _
  rw [← hn1, ← hn2, ← hn4] at hid
  have hineq := q4_degree_inequality H hle hf
  unfold q4Moment
  simp only [Nat.choose_one_right]
  omega

/-- The Q4 moment inequality with the degree sums displayed explicitly. -/
theorem q4_moment_inequality_explicit
    (H : SimpleGraph (Fin 4 → Bool)) [DecidableRel H.Adj]
    (hle : H ≤ hypercube 4) (hf : ¬ cycleGraph 4 ⊑ H) :
    (∑ v : Fin 4 → Bool, ((H.degree v).choose 2 + (H.degree v).choose 4)) ≤
      ∑ v : Fin 4 → Bool, H.degree v := by
  simpa only [q4Moment, Nat.choose_one_right, Finset.sum_add_distrib] using
    q4_moment_inequality H hle hf

#print axioms q4_moment_inequality
#print axioms q4_moment_inequality_explicit

#print axioms q4_degree_inequality




end Erdos86FourCube
