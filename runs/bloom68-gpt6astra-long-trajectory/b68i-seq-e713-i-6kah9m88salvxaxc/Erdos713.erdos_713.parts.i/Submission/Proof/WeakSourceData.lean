import Submission.Proof.WeakAssembly

/-! Literal 48/71 seed plus sixteen 7/11 ears. Every one of the 247 source
edges is checked against this exact assembly relation by the Lean kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace WeakSector.SourcePlan
open Finset
abbrev Tag := Fin 48 ⊕ (Fin 16 × Fin 7)
def tag : Fin 160 → Tag := fun i => (if i.val < 80 then (if i.val < 40 then (if i.val < 20 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then .inl 0 else .inl 1) else (if i.val < 3 then .inl 2 else (if i.val < 4 then .inl 3 else .inl 4))) else (if i.val < 7 then (if i.val < 6 then .inl 5 else .inl 6) else (if i.val < 8 then .inl 7 else (if i.val < 9 then .inl 8 else .inl 24)))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then .inl 9 else .inl 32) else (if i.val < 13 then .inr (0,0) else (if i.val < 14 then .inr (0,1) else .inr (0,2)))) else (if i.val < 17 then (if i.val < 16 then .inr (0,3) else .inr (0,4)) else (if i.val < 18 then .inr (0,5) else (if i.val < 19 then .inr (0,6) else .inl 33))))) else (if i.val < 30 then (if i.val < 25 then (if i.val < 22 then (if i.val < 21 then .inr (1,0) else .inr (1,1)) else (if i.val < 23 then .inr (1,2) else (if i.val < 24 then .inr (1,3) else .inr (1,4)))) else (if i.val < 27 then (if i.val < 26 then .inr (1,5) else .inr (1,6)) else (if i.val < 28 then .inl 10 else (if i.val < 29 then .inl 25 else .inl 11)))) else (if i.val < 35 then (if i.val < 32 then (if i.val < 31 then .inl 34 else .inr (2,0)) else (if i.val < 33 then .inr (2,1) else (if i.val < 34 then .inr (2,2) else .inr (2,3)))) else (if i.val < 37 then (if i.val < 36 then .inr (2,4) else .inr (2,5)) else (if i.val < 38 then .inr (2,6) else (if i.val < 39 then .inl 35 else .inr (3,0))))))) else (if i.val < 60 then (if i.val < 50 then (if i.val < 45 then (if i.val < 42 then (if i.val < 41 then .inr (3,1) else .inr (3,2)) else (if i.val < 43 then .inr (3,3) else (if i.val < 44 then .inr (3,4) else .inr (3,5)))) else (if i.val < 47 then (if i.val < 46 then .inr (3,6) else .inl 12) else (if i.val < 48 then .inl 26 else (if i.val < 49 then .inl 13 else .inl 36)))) else (if i.val < 55 then (if i.val < 52 then (if i.val < 51 then .inr (4,0) else .inr (4,1)) else (if i.val < 53 then .inr (4,2) else (if i.val < 54 then .inr (4,3) else .inr (4,4)))) else (if i.val < 57 then (if i.val < 56 then .inr (4,5) else .inr (4,6)) else (if i.val < 58 then .inl 37 else (if i.val < 59 then .inr (5,0) else .inr (5,1)))))) else (if i.val < 70 then (if i.val < 65 then (if i.val < 62 then (if i.val < 61 then .inr (5,2) else .inr (5,3)) else (if i.val < 63 then .inr (5,4) else (if i.val < 64 then .inr (5,5) else .inr (5,6)))) else (if i.val < 67 then (if i.val < 66 then .inl 14 else .inl 27) else (if i.val < 68 then .inl 15 else (if i.val < 69 then .inl 38 else .inr (6,0))))) else (if i.val < 75 then (if i.val < 72 then (if i.val < 71 then .inr (6,1) else .inr (6,2)) else (if i.val < 73 then .inr (6,3) else (if i.val < 74 then .inr (6,4) else .inr (6,5)))) else (if i.val < 77 then (if i.val < 76 then .inr (6,6) else .inl 39) else (if i.val < 78 then .inr (7,0) else (if i.val < 79 then .inr (7,1) else .inr (7,2)))))))) else (if i.val < 120 then (if i.val < 100 then (if i.val < 90 then (if i.val < 85 then (if i.val < 82 then (if i.val < 81 then .inr (7,3) else .inr (7,4)) else (if i.val < 83 then .inr (7,5) else (if i.val < 84 then .inr (7,6) else .inl 16))) else (if i.val < 87 then (if i.val < 86 then .inl 28 else .inl 17) else (if i.val < 88 then .inl 40 else (if i.val < 89 then .inr (8,0) else .inr (8,1))))) else (if i.val < 95 then (if i.val < 92 then (if i.val < 91 then .inr (8,2) else .inr (8,3)) else (if i.val < 93 then .inr (8,4) else (if i.val < 94 then .inr (8,5) else .inr (8,6)))) else (if i.val < 97 then (if i.val < 96 then .inl 41 else .inr (9,0)) else (if i.val < 98 then .inr (9,1) else (if i.val < 99 then .inr (9,2) else .inr (9,3)))))) else (if i.val < 110 then (if i.val < 105 then (if i.val < 102 then (if i.val < 101 then .inr (9,4) else .inr (9,5)) else (if i.val < 103 then .inr (9,6) else (if i.val < 104 then .inl 18 else .inl 29))) else (if i.val < 107 then (if i.val < 106 then .inl 19 else .inl 42) else (if i.val < 108 then .inr (10,0) else (if i.val < 109 then .inr (10,1) else .inr (10,2))))) else (if i.val < 115 then (if i.val < 112 then (if i.val < 111 then .inr (10,3) else .inr (10,4)) else (if i.val < 113 then .inr (10,5) else (if i.val < 114 then .inr (10,6) else .inl 43))) else (if i.val < 117 then (if i.val < 116 then .inr (11,0) else .inr (11,1)) else (if i.val < 118 then .inr (11,2) else (if i.val < 119 then .inr (11,3) else .inr (11,4))))))) else (if i.val < 140 then (if i.val < 130 then (if i.val < 125 then (if i.val < 122 then (if i.val < 121 then .inr (11,5) else .inr (11,6)) else (if i.val < 123 then .inl 20 else (if i.val < 124 then .inl 30 else .inl 21))) else (if i.val < 127 then (if i.val < 126 then .inl 44 else .inr (12,0)) else (if i.val < 128 then .inr (12,1) else (if i.val < 129 then .inr (12,2) else .inr (12,3))))) else (if i.val < 135 then (if i.val < 132 then (if i.val < 131 then .inr (12,4) else .inr (12,5)) else (if i.val < 133 then .inr (12,6) else (if i.val < 134 then .inl 45 else .inr (13,0)))) else (if i.val < 137 then (if i.val < 136 then .inr (13,1) else .inr (13,2)) else (if i.val < 138 then .inr (13,3) else (if i.val < 139 then .inr (13,4) else .inr (13,5)))))) else (if i.val < 150 then (if i.val < 145 then (if i.val < 142 then (if i.val < 141 then .inr (13,6) else .inl 22) else (if i.val < 143 then .inl 31 else (if i.val < 144 then .inl 23 else .inl 46))) else (if i.val < 147 then (if i.val < 146 then .inr (14,0) else .inr (14,1)) else (if i.val < 148 then .inr (14,2) else (if i.val < 149 then .inr (14,3) else .inr (14,4))))) else (if i.val < 155 then (if i.val < 152 then (if i.val < 151 then .inr (14,5) else .inr (14,6)) else (if i.val < 153 then .inl 47 else (if i.val < 154 then .inr (15,0) else .inr (15,1)))) else (if i.val < 157 then (if i.val < 156 then .inr (15,2) else .inr (15,3)) else (if i.val < 158 then .inr (15,4) else (if i.val < 159 then .inr (15,5) else .inr (15,6)))))))))
def untag : Tag → Fin 160
  | .inl i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 1 else 2)) else (if i.val < 4 then 3 else (if i.val < 5 then 4 else 5))) else (if i.val < 9 then (if i.val < 7 then 6 else (if i.val < 8 then 7 else 8)) else (if i.val < 10 then 10 else (if i.val < 11 then 27 else 29)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 46 else (if i.val < 14 then 48 else 65)) else (if i.val < 16 then 67 else (if i.val < 17 then 84 else 86))) else (if i.val < 21 then (if i.val < 19 then 103 else (if i.val < 20 then 105 else 122)) else (if i.val < 22 then 124 else (if i.val < 23 then 141 else 143))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 9 else (if i.val < 26 then 28 else 47)) else (if i.val < 28 then 66 else (if i.val < 29 then 85 else 104))) else (if i.val < 33 then (if i.val < 31 then 123 else (if i.val < 32 then 142 else 11)) else (if i.val < 34 then 19 else (if i.val < 35 then 30 else 38)))) else (if i.val < 42 then (if i.val < 39 then (if i.val < 37 then 49 else (if i.val < 38 then 57 else 68)) else (if i.val < 40 then 76 else (if i.val < 41 then 87 else 95))) else (if i.val < 45 then (if i.val < 43 then 106 else (if i.val < 44 then 114 else 125)) else (if i.val < 46 then 133 else (if i.val < 47 then 144 else 152))))))
  | .inr (i,j) => (![![12, 13, 14, 15, 16, 17, 18], ![20, 21, 22, 23, 24, 25, 26], ![31, 32, 33, 34, 35, 36, 37], ![39, 40, 41, 42, 43, 44, 45], ![50, 51, 52, 53, 54, 55, 56], ![58, 59, 60, 61, 62, 63, 64], ![69, 70, 71, 72, 73, 74, 75], ![77, 78, 79, 80, 81, 82, 83], ![88, 89, 90, 91, 92, 93, 94], ![96, 97, 98, 99, 100, 101, 102], ![107, 108, 109, 110, 111, 112, 113], ![115, 116, 117, 118, 119, 120, 121], ![126, 127, 128, 129, 130, 131, 132], ![134, 135, 136, 137, 138, 139, 140], ![145, 146, 147, 148, 149, 150, 151], ![153, 154, 155, 156, 157, 158, 159]] i) j

theorem untag_tag : ∀ v, untag (tag v) = v := by decide +kernel
theorem tag_untag : ∀ v, tag (untag v) = v := by decide +kernel
theorem tag_injective : Function.Injective tag := Function.LeftInverse.injective untag_tag

def seedSource (i : Fin 48) : Fin 160 := untag (.inl i)
def seedEdges : List (Fin 48 × Fin 48) := [(0,8), (0,24), (0,9), (0,10), (0,14), (1,8), (1,12), (1,26), (1,13), (1,17), (2,10), (2,25), (2,11), (2,12), (2,18), (3,9), (3,19), (3,20), (3,30), (3,21), (3,22), (4,11), (4,16), (4,28), (4,17), (4,20), (5,13), (5,14), (5,27), (5,15), (5,23), (6,15), (6,16), (6,18), (6,29), (6,19), (7,22), (7,31), (7,23), (8,32), (24,32), (24,33), (9,33), (10,34), (25,34), (25,35), (11,35), (12,36), (26,36), (26,37), (13,37), (14,38), (27,38), (27,39), (15,39), (16,40), (28,40), (28,41), (17,41), (18,42), (29,42), (29,43), (19,43), (20,44), (30,44), (30,45), (21,45), (22,46), (31,46), (31,47), (23,47)]
def seedGraph : SimpleGraph (Fin 48) := Finite713.edgeGraph seedEdges
instance : DecidableRel seedGraph.Adj := inferInstanceAs (DecidableRel (Finite713.edgeGraph seedEdges).Adj)
theorem seed_edges_length : seedEdges.length = 71 := rfl
theorem seed_edgecard : seedGraph.edgeFinset.card = 71 := by
  exact Finite713.edgeGraph_edgecard seedEdges (by decide +kernel) (by decide +kernel)

def outerIndex (i : Fin 16) : Fin 48 := ⟨8+i.val,by omega⟩
def centerIndex (i : Fin 16) : Fin 48 := ⟨32+i.val,by omega⟩
def earIndex (j : Fin 7) : Fin 9 := ⟨j.val+2,by omega⟩
theorem earIndex_injective : Function.Injective earIndex := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [earIndex] at this; omega

def lockEdges : List (Fin 9 × Fin 9) :=
  [(0,1),(1,2),(3,4),(4,5),(6,7),(7,8),(0,3),(1,4),(2,5),(0,6),(1,7),(2,8)]
def lockGraph : SimpleGraph (Fin 9) := Finite713.edgeGraph lockEdges
instance : DecidableRel lockGraph.Adj := inferInstanceAs (DecidableRel (Finite713.edgeGraph lockEdges).Adj)

def Required : Tag → Tag → Prop
  | .inl a, .inl b => seedGraph.Adj a b
  | .inl a, .inr (i,j) =>
      (a = outerIndex i ∧ lockGraph.Adj 0 (earIndex j)) ∨
      (a = centerIndex i ∧ lockGraph.Adj 1 (earIndex j))
  | .inr (i,j), .inl a =>
      (a = outerIndex i ∧ lockGraph.Adj (earIndex j) 0) ∨
      (a = centerIndex i ∧ lockGraph.Adj (earIndex j) 1)
  | .inr (i,j), .inr (i',j') => i = i' ∧ lockGraph.Adj (earIndex j) (earIndex j')
instance : DecidableRel Required := by
  intro a b; cases a <;> cases b <;> dsimp [Required] <;> infer_instance

theorem source_edges_checked : ∀ e ∈ F160.sourceEdges, Required (tag e.1) (tag e.2) :=
  F160.of_all _ _ (by decide +kernel)
theorem fixed_lock_edges : ∀ i, seedGraph.Adj (outerIndex i) (centerIndex i) := by decide +kernel

abbrev SeedTag := (Fin 8 ⊕ Fin 16) ⊕ (Fin 8 ⊕ Fin 16)
def seedTag : Fin 48 → SeedTag := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then .inl (.inl 0) else (if i.val < 2 then .inl (.inl 1) else .inl (.inl 2))) else (if i.val < 4 then .inl (.inl 3) else (if i.val < 5 then .inl (.inl 4) else .inl (.inl 5)))) else (if i.val < 9 then (if i.val < 7 then .inl (.inl 6) else (if i.val < 8 then .inl (.inl 7) else .inl (.inr 0))) else (if i.val < 10 then .inl (.inr 1) else (if i.val < 11 then .inl (.inr 2) else .inl (.inr 3))))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then .inl (.inr 4) else (if i.val < 14 then .inl (.inr 5) else .inl (.inr 6))) else (if i.val < 16 then .inl (.inr 7) else (if i.val < 17 then .inl (.inr 8) else .inl (.inr 9)))) else (if i.val < 21 then (if i.val < 19 then .inl (.inr 10) else (if i.val < 20 then .inl (.inr 11) else .inl (.inr 12))) else (if i.val < 22 then .inl (.inr 13) else (if i.val < 23 then .inl (.inr 14) else .inl (.inr 15)))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then .inr (.inl 0) else (if i.val < 26 then .inr (.inl 1) else .inr (.inl 2))) else (if i.val < 28 then .inr (.inl 3) else (if i.val < 29 then .inr (.inl 4) else .inr (.inl 5)))) else (if i.val < 33 then (if i.val < 31 then .inr (.inl 6) else (if i.val < 32 then .inr (.inl 7) else .inr (.inr 0))) else (if i.val < 34 then .inr (.inr 1) else (if i.val < 35 then .inr (.inr 2) else .inr (.inr 3))))) else (if i.val < 42 then (if i.val < 39 then (if i.val < 37 then .inr (.inr 4) else (if i.val < 38 then .inr (.inr 5) else .inr (.inr 6))) else (if i.val < 40 then .inr (.inr 7) else (if i.val < 41 then .inr (.inr 8) else .inr (.inr 9)))) else (if i.val < 45 then (if i.val < 43 then .inr (.inr 10) else (if i.val < 44 then .inr (.inr 11) else .inr (.inr 12))) else (if i.val < 46 then .inr (.inr 13) else (if i.val < 47 then .inr (.inr 14) else .inr (.inr 15)))))))
def seedUntag : SeedTag → Fin 48
  | .inl (.inl i) => ⟨i.val,by omega⟩
  | .inl (.inr i) => outerIndex i
  | .inr (.inl i) => ⟨24+i.val,by omega⟩
  | .inr (.inr i) => centerIndex i
theorem seedUntag_seedTag : ∀ i, seedUntag (seedTag i) = i := by decide +kernel
theorem seedTag_injective : Function.Injective seedTag := Function.LeftInverse.injective seedUntag_seedTag

def anchorBlock : Fin 8 → Fin 8 := ![0, 2, 1, 5, 4, 6, 3, 7]
def blockSlot (i : Fin 16) : Fin 8 := ⟨i.val/2,by omega⟩
def anchorSlot (i : Fin 16) : Fin 8 := anchorBlock (blockSlot i)
def otherSlot : Fin 16 → Fin 8 := ![1, 3, 0, 4, 2, 5, 0, 6, 6, 1, 2, 3, 4, 1, 3, 5]
theorem anchorBlock_injective : Function.Injective anchorBlock := by decide +kernel
theorem anchorSlot_surjective : Function.Surjective anchorSlot := by decide +kernel
theorem slot_endpoints_distinct : ∀ i, anchorSlot i ≠ otherSlot i := by decide +kernel
theorem slot_pairs_distinct : Function.Injective (fun i => s(anchorSlot i,otherSlot i)) := by decide +kernel

def SeedRequired : SeedTag → SeedTag → Prop
  | .inl (.inl p), .inl (.inr i) => p = anchorSlot i ∨ p = otherSlot i
  | .inl (.inr i), .inl (.inl p) => p = anchorSlot i ∨ p = otherSlot i
  | .inl (.inl p), .inr (.inl b) => p = anchorBlock b
  | .inr (.inl b), .inl (.inl p) => p = anchorBlock b
  | .inl (.inr i), .inr (.inr j) => i = j
  | .inr (.inr j), .inl (.inr i) => i = j
  | .inr (.inl b), .inr (.inr i) => b = blockSlot i
  | .inr (.inr i), .inr (.inl b) => b = blockSlot i
  | _,_ => False
instance : DecidableRel SeedRequired := by
  intro a b
  rcases a with (a|a)|(a|a) <;> rcases b with (b|b)|(b|b) <;>
    dsimp [SeedRequired] <;> infer_instance

theorem seed_edges_checked : ∀ e ∈ seedEdges, SeedRequired (seedTag e.1) (seedTag e.2) :=
  F160.of_all _ _ (by decide +kernel)

end WeakSector.SourcePlan
