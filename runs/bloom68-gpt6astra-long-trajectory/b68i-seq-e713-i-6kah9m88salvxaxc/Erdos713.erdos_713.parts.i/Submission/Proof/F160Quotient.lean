import Submission.Proof.F160Data
import Submission.Proof.F160FiniteTools

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
open Finite713
namespace F160.Q80
def edges : List (Fin 80 × Fin 80) :=
  [(0, 5), (0, 10), (0, 15), (1, 49), (2, 49), (3, 63), (4, 63), (5, 16), (5, 33), (5, 48), (5, 62), (6, 65), (7, 65), (8, 67), (9, 67), (10, 27), (10, 44), (10, 64), (10, 66), (11, 73), (12, 73), (13, 75), (14, 75), (15, 45), (15, 46), (15, 72), (15, 74), (16, 21), (16, 26), (17, 69), (18, 69), (19, 71), (20, 71), (21, 27), (21, 45), (21, 68), (21, 70), (22, 77), (23, 77), (24, 79), (25, 79), (26, 44), (26, 46), (26, 76), (26, 78), (27, 32), (28, 51), (29, 51), (30, 53), (31, 53), (32, 33), (32, 46), (32, 50), (32, 52), (33, 38), (33, 43), (34, 55), (35, 55), (36, 57), (37, 57), (38, 44), (38, 54), (38, 56), (39, 59), (40, 59), (41, 61), (42, 61), (43, 45), (43, 47), (43, 58), (43, 60), (48, 49), (50, 51), (52, 53), (54, 55), (56, 57), (58, 59), (60, 61), (62, 63), (64, 65), (66, 67), (68, 69), (70, 71), (72, 73), (74, 75), (76, 77), (78, 79)]
def upper : Fin 80 → List (Fin 80) :=
  fun i => (if i.val < 40 then (if i.val < 20 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then [5, 10, 15] else [49]) else (if i.val < 3 then [49] else [63])) else (if i.val < 7 then (if i.val < 6 then [16, 33, 48, 62] else [65]) else (if i.val < 8 then [65] else [67]))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then [27, 44, 64, 66] else [73]) else (if i.val < 13 then [73] else [75])) else (if i.val < 17 then (if i.val < 16 then [45, 46, 72, 74] else [21, 26]) else (if i.val < 18 then [69] else (if i.val < 19 then [69] else [71]))))) else (if i.val < 30 then (if i.val < 25 then (if i.val < 22 then (if i.val < 21 then [71] else [27, 45, 68, 70]) else (if i.val < 23 then [77] else (if i.val < 24 then [77] else [79]))) else (if i.val < 27 then (if i.val < 26 then [79] else [44, 46, 76, 78]) else (if i.val < 28 then [32] else [51]))) else (if i.val < 35 then (if i.val < 32 then [53] else (if i.val < 33 then [33, 46, 50, 52] else (if i.val < 34 then [38, 43] else [55]))) else (if i.val < 37 then (if i.val < 36 then [55] else [57]) else (if i.val < 38 then [57] else (if i.val < 39 then [44, 54, 56] else [59])))))) else (if i.val < 60 then (if i.val < 50 then (if i.val < 45 then (if i.val < 42 then (if i.val < 41 then [59] else [61]) else (if i.val < 43 then [61] else (if i.val < 44 then [45, 47, 58, 60] else []))) else (if i.val < 47 then [] else (if i.val < 48 then [] else (if i.val < 49 then [49] else [])))) else (if i.val < 55 then (if i.val < 52 then (if i.val < 51 then [51] else []) else (if i.val < 53 then [53] else (if i.val < 54 then [] else [55]))) else (if i.val < 57 then (if i.val < 56 then [] else [57]) else (if i.val < 58 then [] else (if i.val < 59 then [59] else []))))) else (if i.val < 70 then (if i.val < 65 then (if i.val < 62 then (if i.val < 61 then [61] else []) else (if i.val < 63 then [63] else (if i.val < 64 then [] else [65]))) else (if i.val < 67 then (if i.val < 66 then [] else [67]) else (if i.val < 68 then [] else (if i.val < 69 then [69] else [])))) else (if i.val < 75 then (if i.val < 72 then (if i.val < 71 then [71] else []) else (if i.val < 73 then [73] else (if i.val < 74 then [] else [75]))) else (if i.val < 77 then (if i.val < 76 then [] else [77]) else (if i.val < 78 then [] else (if i.val < 79 then [79] else [])))))))
theorem edges_table : edges = enumerateEdges upper := by decide +kernel

def graph : SimpleGraph (Fin 80) := edgeGraph edges
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel (edgeGraph edges).Adj)
theorem adj_table (a b : Fin 80) : graph.Adj a b ↔ a ≠ b ∧ (b ∈ upper a ∨ a ∈ upper b) :=
  edgeGraph_adj_table edges upper edges_table a b
theorem edges_loopless : ∀ e ∈ edges, e.1 ≠ e.2 := F160.of_all _ _ (by decide +kernel)
theorem edges_nodup : (edges.map (fun e => s(e.1,e.2))).Nodup :=
  edge_nodup_of_chain edges (by decide +kernel)
theorem order : Fintype.card (Fin 80) = 80 := rfl
theorem edgecard : graph.edgeFinset.card = 87 := edgeGraph_edgecard edges edges_loopless edges_nodup
local instance fastQAdj : DecidableRel graph.Adj := fun a b => decidable_of_iff _ (adj_table a b).symm
local instance fastSourceAdj : DecidableRel F160.graph.Adj := fun a b => decidable_of_iff _ (F160.adj_table a b).symm
def projection : Fin 160 → Fin 80 :=
  fun i => (if i.val < 80 then (if i.val < 40 then (if i.val < 20 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then 0 else 16) else (if i.val < 3 then 27 else (if i.val < 4 then 33 else 44))) else (if i.val < 7 then (if i.val < 6 then 45 else 46) else (if i.val < 8 then 47 else 5))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then 5 else 48) else (if i.val < 13 then 49 else (if i.val < 14 then 48 else 49))) else (if i.val < 17 then (if i.val < 16 then 1 else 48) else (if i.val < 18 then 49 else (if i.val < 19 then 2 else 62))))) else (if i.val < 30 then (if i.val < 25 then (if i.val < 22 then (if i.val < 21 then 63 else 62) else (if i.val < 23 then 63 else (if i.val < 24 then 3 else 62))) else (if i.val < 27 then (if i.val < 26 then 63 else 4) else 10)) else (if i.val < 35 then (if i.val < 32 then (if i.val < 31 then 64 else 65) else (if i.val < 33 then 64 else (if i.val < 34 then 65 else 6))) else (if i.val < 37 then (if i.val < 36 then 64 else 65) else (if i.val < 38 then 7 else (if i.val < 39 then 66 else 67)))))) else (if i.val < 60 then (if i.val < 50 then (if i.val < 45 then (if i.val < 42 then (if i.val < 41 then 66 else 67) else (if i.val < 43 then 8 else (if i.val < 44 then 66 else 67))) else (if i.val < 47 then (if i.val < 46 then 9 else 21) else (if i.val < 48 then 21 else (if i.val < 49 then 21 else 68)))) else (if i.val < 55 then (if i.val < 52 then (if i.val < 51 then 69 else 68) else (if i.val < 53 then 69 else (if i.val < 54 then 17 else 68))) else (if i.val < 57 then (if i.val < 56 then 69 else 18) else (if i.val < 58 then 70 else (if i.val < 59 then 71 else 70))))) else (if i.val < 70 then (if i.val < 65 then (if i.val < 62 then (if i.val < 61 then 71 else 19) else (if i.val < 63 then 70 else (if i.val < 64 then 71 else 20))) else (if i.val < 67 then 15 else (if i.val < 68 then 15 else (if i.val < 69 then 72 else 73)))) else (if i.val < 75 then (if i.val < 72 then (if i.val < 71 then 72 else 73) else (if i.val < 73 then 11 else (if i.val < 74 then 72 else 73))) else (if i.val < 77 then (if i.val < 76 then 12 else 74) else (if i.val < 78 then 75 else (if i.val < 79 then 74 else 75))))))) else (if i.val < 120 then (if i.val < 100 then (if i.val < 90 then (if i.val < 85 then (if i.val < 82 then (if i.val < 81 then 13 else 74) else (if i.val < 83 then 75 else (if i.val < 84 then 14 else 26))) else (if i.val < 87 then 26 else (if i.val < 88 then 76 else (if i.val < 89 then 77 else 76)))) else (if i.val < 95 then (if i.val < 92 then (if i.val < 91 then 77 else 22) else (if i.val < 93 then 76 else (if i.val < 94 then 77 else 23))) else (if i.val < 97 then (if i.val < 96 then 78 else 79) else (if i.val < 98 then 78 else (if i.val < 99 then 79 else 24))))) else (if i.val < 110 then (if i.val < 105 then (if i.val < 102 then (if i.val < 101 then 78 else 79) else (if i.val < 103 then 25 else 32)) else (if i.val < 107 then (if i.val < 106 then 32 else 50) else (if i.val < 108 then 51 else (if i.val < 109 then 50 else 51)))) else (if i.val < 115 then (if i.val < 112 then (if i.val < 111 then 28 else 50) else (if i.val < 113 then 51 else (if i.val < 114 then 29 else 52))) else (if i.val < 117 then (if i.val < 116 then 53 else 52) else (if i.val < 118 then 53 else (if i.val < 119 then 30 else 52)))))) else (if i.val < 140 then (if i.val < 130 then (if i.val < 125 then (if i.val < 122 then (if i.val < 121 then 53 else 31) else 38) else (if i.val < 127 then (if i.val < 126 then 54 else 55) else (if i.val < 128 then 54 else (if i.val < 129 then 55 else 34)))) else (if i.val < 135 then (if i.val < 132 then (if i.val < 131 then 54 else 55) else (if i.val < 133 then 35 else (if i.val < 134 then 56 else 57))) else (if i.val < 137 then (if i.val < 136 then 56 else 57) else (if i.val < 138 then 36 else (if i.val < 139 then 56 else 57))))) else (if i.val < 150 then (if i.val < 145 then (if i.val < 142 then (if i.val < 141 then 37 else 43) else (if i.val < 143 then 43 else (if i.val < 144 then 43 else 58))) else (if i.val < 147 then (if i.val < 146 then 59 else 58) else (if i.val < 148 then 59 else (if i.val < 149 then 39 else 58)))) else (if i.val < 155 then (if i.val < 152 then (if i.val < 151 then 59 else 40) else (if i.val < 153 then 60 else (if i.val < 154 then 61 else 60))) else (if i.val < 157 then (if i.val < 156 then 61 else 41) else (if i.val < 158 then 60 else (if i.val < 159 then 61 else 42))))))))
def clone : Fin 160 → Fin 3 :=
  fun i => (if i.val < 80 then (if i.val < 40 then (if i.val < 20 then (if i.val < 10 then (if i.val < 5 then 0 else (if i.val < 7 then 0 else (if i.val < 8 then 0 else (if i.val < 9 then 0 else 1)))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then 2 else 0) else (if i.val < 13 then 0 else 1)) else (if i.val < 17 then (if i.val < 16 then 0 else 2) else (if i.val < 18 then 2 else 0)))) else (if i.val < 30 then (if i.val < 25 then (if i.val < 22 then (if i.val < 21 then 0 else 1) else (if i.val < 23 then 1 else (if i.val < 24 then 0 else 2))) else (if i.val < 27 then (if i.val < 26 then 2 else 0) else (if i.val < 28 then 0 else (if i.val < 29 then 1 else 2)))) else (if i.val < 35 then (if i.val < 32 then 0 else (if i.val < 33 then 1 else (if i.val < 34 then 1 else 0))) else (if i.val < 37 then 2 else 0)))) else (if i.val < 60 then (if i.val < 50 then (if i.val < 45 then (if i.val < 42 then 1 else (if i.val < 43 then 0 else 2)) else (if i.val < 47 then 0 else (if i.val < 48 then 1 else (if i.val < 49 then 2 else 0)))) else (if i.val < 55 then (if i.val < 52 then (if i.val < 51 then 0 else 1) else (if i.val < 53 then 1 else (if i.val < 54 then 0 else 2))) else (if i.val < 57 then (if i.val < 56 then 2 else 0) else (if i.val < 58 then 0 else (if i.val < 59 then 0 else 1))))) else (if i.val < 70 then (if i.val < 65 then (if i.val < 62 then (if i.val < 61 then 1 else 0) else (if i.val < 63 then 2 else (if i.val < 64 then 2 else 0))) else (if i.val < 67 then (if i.val < 66 then 0 else 1) else (if i.val < 68 then 2 else 0))) else (if i.val < 75 then (if i.val < 72 then 1 else (if i.val < 73 then 0 else 2)) else (if i.val < 77 then 0 else (if i.val < 78 then 0 else 1)))))) else (if i.val < 120 then (if i.val < 100 then (if i.val < 90 then (if i.val < 85 then (if i.val < 82 then (if i.val < 81 then 0 else 2) else (if i.val < 83 then 2 else 0)) else (if i.val < 87 then (if i.val < 86 then 1 else 2) else (if i.val < 88 then 0 else (if i.val < 89 then 0 else 1)))) else (if i.val < 95 then (if i.val < 92 then (if i.val < 91 then 1 else 0) else (if i.val < 93 then 2 else (if i.val < 94 then 2 else 0))) else (if i.val < 97 then 0 else (if i.val < 98 then 1 else (if i.val < 99 then 1 else 0))))) else (if i.val < 110 then (if i.val < 105 then (if i.val < 102 then 2 else (if i.val < 103 then 0 else (if i.val < 104 then 0 else 1))) else (if i.val < 107 then (if i.val < 106 then 2 else 0) else (if i.val < 108 then 0 else 1))) else (if i.val < 115 then (if i.val < 112 then (if i.val < 111 then 0 else 2) else (if i.val < 113 then 2 else 0)) else (if i.val < 117 then (if i.val < 116 then 0 else 1) else (if i.val < 118 then 1 else (if i.val < 119 then 0 else 2)))))) else (if i.val < 140 then (if i.val < 130 then (if i.val < 125 then (if i.val < 122 then (if i.val < 121 then 2 else 0) else (if i.val < 123 then 0 else (if i.val < 124 then 1 else 2))) else (if i.val < 127 then 0 else (if i.val < 128 then 1 else (if i.val < 129 then 1 else 0)))) else (if i.val < 135 then (if i.val < 132 then 2 else 0) else (if i.val < 137 then 1 else (if i.val < 138 then 0 else 2)))) else (if i.val < 150 then (if i.val < 145 then (if i.val < 142 then 0 else (if i.val < 143 then 1 else (if i.val < 144 then 2 else 0))) else (if i.val < 147 then (if i.val < 146 then 0 else 1) else (if i.val < 148 then 1 else (if i.val < 149 then 0 else 2)))) else (if i.val < 155 then (if i.val < 152 then (if i.val < 151 then 2 else 0) else (if i.val < 153 then 0 else (if i.val < 154 then 0 else 1))) else (if i.val < 157 then (if i.val < 156 then 1 else 0) else (if i.val < 158 then 2 else (if i.val < 159 then 2 else 0))))))))
def representative : Fin 80 → Fin 160 :=
  fun i => (if i.val < 40 then (if i.val < 20 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then 0 else 15) else (if i.val < 3 then 18 else (if i.val < 4 then 23 else 26))) else (if i.val < 7 then (if i.val < 6 then 8 else 34) else (if i.val < 8 then 37 else (if i.val < 9 then 42 else 45)))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then 27 else 72) else (if i.val < 13 then 75 else (if i.val < 14 then 80 else 83))) else (if i.val < 17 then (if i.val < 16 then 65 else 1) else (if i.val < 18 then 53 else (if i.val < 19 then 56 else 61))))) else (if i.val < 30 then (if i.val < 25 then (if i.val < 22 then (if i.val < 21 then 64 else 46) else (if i.val < 23 then 91 else (if i.val < 24 then 94 else 99))) else (if i.val < 27 then (if i.val < 26 then 102 else 84) else (if i.val < 28 then 2 else (if i.val < 29 then 110 else 113)))) else (if i.val < 35 then (if i.val < 32 then (if i.val < 31 then 118 else 121) else (if i.val < 33 then 103 else (if i.val < 34 then 3 else 129))) else (if i.val < 37 then (if i.val < 36 then 132 else 137) else (if i.val < 38 then 140 else (if i.val < 39 then 122 else 148)))))) else (if i.val < 60 then (if i.val < 50 then (if i.val < 45 then (if i.val < 42 then (if i.val < 41 then 151 else 156) else (if i.val < 43 then 159 else (if i.val < 44 then 141 else 4))) else (if i.val < 47 then (if i.val < 46 then 5 else 6) else (if i.val < 48 then 7 else (if i.val < 49 then 11 else 12)))) else (if i.val < 55 then (if i.val < 52 then (if i.val < 51 then 106 else 107) else (if i.val < 53 then 114 else (if i.val < 54 then 115 else 125))) else (if i.val < 57 then (if i.val < 56 then 126 else 133) else (if i.val < 58 then 134 else (if i.val < 59 then 144 else 145))))) else (if i.val < 70 then (if i.val < 65 then (if i.val < 62 then (if i.val < 61 then 152 else 153) else (if i.val < 63 then 19 else (if i.val < 64 then 20 else 30))) else (if i.val < 67 then (if i.val < 66 then 31 else 38) else (if i.val < 68 then 39 else (if i.val < 69 then 49 else 50)))) else (if i.val < 75 then (if i.val < 72 then (if i.val < 71 then 57 else 58) else (if i.val < 73 then 68 else (if i.val < 74 then 69 else 76))) else (if i.val < 77 then (if i.val < 76 then 77 else 87) else (if i.val < 78 then 88 else (if i.val < 79 then 95 else 96)))))))
def fibers : Fin 80 → List (Fin 160) :=
  fun i => (if i.val < 40 then (if i.val < 20 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then [0] else [15]) else (if i.val < 3 then [18] else (if i.val < 4 then [23] else [26]))) else (if i.val < 7 then (if i.val < 6 then [8, 9, 10] else [34]) else (if i.val < 8 then [37] else (if i.val < 9 then [42] else [45])))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then [27, 28, 29] else [72]) else (if i.val < 13 then [75] else (if i.val < 14 then [80] else [83]))) else (if i.val < 17 then (if i.val < 16 then [65, 66, 67] else [1]) else (if i.val < 18 then [53] else (if i.val < 19 then [56] else [61]))))) else (if i.val < 30 then (if i.val < 25 then (if i.val < 22 then (if i.val < 21 then [64] else [46, 47, 48]) else (if i.val < 23 then [91] else (if i.val < 24 then [94] else [99]))) else (if i.val < 27 then (if i.val < 26 then [102] else [84, 85, 86]) else (if i.val < 28 then [2] else (if i.val < 29 then [110] else [113])))) else (if i.val < 35 then (if i.val < 32 then (if i.val < 31 then [118] else [121]) else (if i.val < 33 then [103, 104, 105] else (if i.val < 34 then [3] else [129]))) else (if i.val < 37 then (if i.val < 36 then [132] else [137]) else (if i.val < 38 then [140] else (if i.val < 39 then [122, 123, 124] else [148])))))) else (if i.val < 60 then (if i.val < 50 then (if i.val < 45 then (if i.val < 42 then (if i.val < 41 then [151] else [156]) else (if i.val < 43 then [159] else (if i.val < 44 then [141, 142, 143] else [4]))) else (if i.val < 47 then (if i.val < 46 then [5] else [6]) else (if i.val < 48 then [7] else (if i.val < 49 then [11, 13, 16] else [12, 14, 17])))) else (if i.val < 55 then (if i.val < 52 then (if i.val < 51 then [106, 108, 111] else [107, 109, 112]) else (if i.val < 53 then [114, 116, 119] else (if i.val < 54 then [115, 117, 120] else [125, 127, 130]))) else (if i.val < 57 then (if i.val < 56 then [126, 128, 131] else [133, 135, 138]) else (if i.val < 58 then [134, 136, 139] else (if i.val < 59 then [144, 146, 149] else [145, 147, 150]))))) else (if i.val < 70 then (if i.val < 65 then (if i.val < 62 then (if i.val < 61 then [152, 154, 157] else [153, 155, 158]) else (if i.val < 63 then [19, 21, 24] else (if i.val < 64 then [20, 22, 25] else [30, 32, 35]))) else (if i.val < 67 then (if i.val < 66 then [31, 33, 36] else [38, 40, 43]) else (if i.val < 68 then [39, 41, 44] else (if i.val < 69 then [49, 51, 54] else [50, 52, 55])))) else (if i.val < 75 then (if i.val < 72 then (if i.val < 71 then [57, 59, 62] else [58, 60, 63]) else (if i.val < 73 then [68, 70, 73] else (if i.val < 74 then [69, 71, 74] else [76, 78, 81]))) else (if i.val < 77 then (if i.val < 76 then [77, 79, 82] else [87, 89, 92]) else (if i.val < 78 then [88, 90, 93] else (if i.val < 79 then [95, 97, 100] else [96, 98, 101])))))))
def side : Fin 80 → Bool :=
  fun i => (if i.val < 40 then (if i.val < 20 then (if i.val < 10 then (if i.val < 5 then true else (if i.val < 7 then (if i.val < 6 then false else true) else true)) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then false else true) else true) else (if i.val < 17 then (if i.val < 16 then false else true) else true))) else (if i.val < 30 then (if i.val < 25 then (if i.val < 22 then (if i.val < 21 then true else false) else true) else (if i.val < 27 then (if i.val < 26 then true else false) else true)) else (if i.val < 35 then (if i.val < 32 then true else (if i.val < 33 then false else true)) else (if i.val < 37 then true else (if i.val < 38 then true else (if i.val < 39 then false else true)))))) else (if i.val < 60 then (if i.val < 50 then (if i.val < 45 then (if i.val < 42 then true else (if i.val < 43 then true else (if i.val < 44 then false else true))) else (if i.val < 47 then true else (if i.val < 48 then true else (if i.val < 49 then true else false)))) else (if i.val < 55 then (if i.val < 52 then (if i.val < 51 then true else false) else (if i.val < 53 then true else (if i.val < 54 then false else true))) else (if i.val < 57 then (if i.val < 56 then false else true) else (if i.val < 58 then false else (if i.val < 59 then true else false))))) else (if i.val < 70 then (if i.val < 65 then (if i.val < 62 then (if i.val < 61 then true else false) else (if i.val < 63 then true else (if i.val < 64 then false else true))) else (if i.val < 67 then (if i.val < 66 then false else true) else (if i.val < 68 then false else (if i.val < 69 then true else false)))) else (if i.val < 75 then (if i.val < 72 then (if i.val < 71 then true else false) else (if i.val < 73 then true else (if i.val < 74 then false else true))) else (if i.val < 77 then (if i.val < 76 then false else true) else (if i.val < 78 then false else (if i.val < 79 then true else false)))))))
theorem projection_representative : ∀ q, projection (representative q) = q := by decide +kernel
theorem projection_surjective : Function.Surjective projection := fun q => ⟨representative q,projection_representative q⟩
theorem projection_edges : ∀ e ∈ sourceEdges, graph.Adj (projection e.1) (projection e.2) :=
  F160.of_all _ _ (by decide +kernel)
def projectionHom : F160.graph →g graph where
  toFun := projection
  map_rel' := edgeGraph_hom projection_edges
def edgePreimage (e : Fin 80 × Fin 80) : Fin 160 × Fin 160 :=
  if e = (0,5) then (0,8) else
  if e = (0,10) then (0,27) else
  if e = (0,15) then (0,65) else
  if e = (1,49) then (15,12) else
  if e = (2,49) then (18,12) else
  if e = (3,63) then (23,20) else
  if e = (4,63) then (26,20) else
  if e = (5,16) then (8,1) else
  if e = (5,33) then (10,3) else
  if e = (5,48) then (8,11) else
  if e = (5,62) then (9,19) else
  if e = (6,65) then (34,31) else
  if e = (7,65) then (37,31) else
  if e = (8,67) then (42,39) else
  if e = (9,67) then (45,39) else
  if e = (10,27) then (27,2) else
  if e = (10,44) then (29,4) else
  if e = (10,64) then (27,30) else
  if e = (10,66) then (28,38) else
  if e = (11,73) then (72,69) else
  if e = (12,73) then (75,69) else
  if e = (13,75) then (80,77) else
  if e = (14,75) then (83,77) else
  if e = (15,45) then (65,5) else
  if e = (15,46) then (67,6) else
  if e = (15,72) then (65,68) else
  if e = (15,74) then (66,76) else
  if e = (16,21) then (1,46) else
  if e = (16,26) then (1,86) else
  if e = (17,69) then (53,50) else
  if e = (18,69) then (56,50) else
  if e = (19,71) then (61,58) else
  if e = (20,71) then (64,58) else
  if e = (21,27) then (46,2) else
  if e = (21,45) then (48,5) else
  if e = (21,68) then (46,49) else
  if e = (21,70) then (47,57) else
  if e = (22,77) then (91,88) else
  if e = (23,77) then (94,88) else
  if e = (24,79) then (99,96) else
  if e = (25,79) then (102,96) else
  if e = (26,44) then (84,4) else
  if e = (26,46) then (84,6) else
  if e = (26,76) then (84,87) else
  if e = (26,78) then (85,95) else
  if e = (27,32) then (2,103) else
  if e = (28,51) then (110,107) else
  if e = (29,51) then (113,107) else
  if e = (30,53) then (118,115) else
  if e = (31,53) then (121,115) else
  if e = (32,33) then (105,3) else
  if e = (32,46) then (103,6) else
  if e = (32,50) then (103,106) else
  if e = (32,52) then (104,114) else
  if e = (33,38) then (3,122) else
  if e = (33,43) then (3,141) else
  if e = (34,55) then (129,126) else
  if e = (35,55) then (132,126) else
  if e = (36,57) then (137,134) else
  if e = (37,57) then (140,134) else
  if e = (38,44) then (122,4) else
  if e = (38,54) then (122,125) else
  if e = (38,56) then (123,133) else
  if e = (39,59) then (148,145) else
  if e = (40,59) then (151,145) else
  if e = (41,61) then (156,153) else
  if e = (42,61) then (159,153) else
  if e = (43,45) then (143,5) else
  if e = (43,47) then (141,7) else
  if e = (43,58) then (141,144) else
  if e = (43,60) then (142,152) else
  if e = (48,49) then (11,12) else
  if e = (50,51) then (106,107) else
  if e = (52,53) then (114,115) else
  if e = (54,55) then (125,126) else
  if e = (56,57) then (133,134) else
  if e = (58,59) then (144,145) else
  if e = (60,61) then (152,153) else
  if e = (62,63) then (19,20) else
  if e = (64,65) then (30,31) else
  if e = (66,67) then (38,39) else
  if e = (68,69) then (49,50) else
  if e = (70,71) then (57,58) else
  if e = (72,73) then (68,69) else
  if e = (74,75) then (76,77) else
  if e = (76,77) then (87,88) else
  if e = (78,79) then (95,96) else
  (0,0)
theorem edgePreimage_checked : ∀ e ∈ edges,
    F160.graph.Adj (edgePreimage e).1 (edgePreimage e).2 ∧
    projection (edgePreimage e).1 = e.1 ∧ projection (edgePreimage e).2 = e.2 :=
  F160.of_all _ _ (by decide +kernel)
/-- Literal graph identity: Q is exactly the image edge graph of all F160 edges. -/
theorem adj_iff_projection (a b : Fin 80) : graph.Adj a b ↔
    ∃ v w, F160.graph.Adj v w ∧ projection v = a ∧ projection w = b := by
  constructor
  · intro h
    rcases h.2 with he | he
    · exact ⟨(edgePreimage (a,b)).1, (edgePreimage (a,b)).2, edgePreimage_checked (a,b) he⟩
    · obtain ⟨hvw,hv,hw⟩ := edgePreimage_checked (b,a) he
      exact ⟨_,_,hvw.symm,hw,hv⟩
  · rintro ⟨v,w,h,rfl,rfl⟩; exact projectionHom.map_adj h

theorem fiber_checked : ∀ q, (fibers q).Nodup ∧ ∀ v, v ∈ fibers q ↔ projection v = q := by decide +kernel
theorem whole_fiber_exact (q : Fin 80) : Nat.card {v // projection v = q} = (fibers q).length :=
  fiber_card_eq_list_length projection q (fibers q) (fiber_checked q).1 (fiber_checked q).2
theorem fiber_sizes : ∀ q, (fibers q).length = 1 ∨ (fibers q).length = 3 := by decide +kernel
theorem whole_fiber_bound (q : Fin 80) : Nat.card {v // projection v = q} ≤ 3 := by
  rw [whole_fiber_exact]; rcases fiber_sizes q with h | h <;> omega
theorem whole_fiber_histogram :
    (Finset.univ.filter (fun q => Nat.card {v // projection v = q} = 1)).card = 40 ∧
    (Finset.univ.filter (fun q => Nat.card {v // projection v = q} = 3)).card = 40 := by
  simp only [whole_fiber_exact]; decide +kernel
theorem projection_capacity3 : Capacity3 projection := capacity3_of_fiber_card projection whole_fiber_bound
def cloneBack : Fin 80 → Fin 3 → Fin 160 :=
  ![![0, 0, 0], ![15, 0, 0], ![18, 0, 0], ![23, 0, 0], ![26, 0, 0], ![8, 9, 10], ![34, 0, 0], ![37, 0, 0], ![42, 0, 0], ![45, 0, 0], ![27, 28, 29], ![72, 0, 0], ![75, 0, 0], ![80, 0, 0], ![83, 0, 0], ![65, 66, 67], ![1, 0, 0], ![53, 0, 0], ![56, 0, 0], ![61, 0, 0], ![64, 0, 0], ![46, 47, 48], ![91, 0, 0], ![94, 0, 0], ![99, 0, 0], ![102, 0, 0], ![84, 85, 86], ![2, 0, 0], ![110, 0, 0], ![113, 0, 0], ![118, 0, 0], ![121, 0, 0], ![103, 104, 105], ![3, 0, 0], ![129, 0, 0], ![132, 0, 0], ![137, 0, 0], ![140, 0, 0], ![122, 123, 124], ![148, 0, 0], ![151, 0, 0], ![156, 0, 0], ![159, 0, 0], ![141, 142, 143], ![4, 0, 0], ![5, 0, 0], ![6, 0, 0], ![7, 0, 0], ![11, 13, 16], ![12, 14, 17], ![106, 108, 111], ![107, 109, 112], ![114, 116, 119], ![115, 117, 120], ![125, 127, 130], ![126, 128, 131], ![133, 135, 138], ![134, 136, 139], ![144, 146, 149], ![145, 147, 150], ![152, 154, 157], ![153, 155, 158], ![19, 21, 24], ![20, 22, 25], ![30, 32, 35], ![31, 33, 36], ![38, 40, 43], ![39, 41, 44], ![49, 51, 54], ![50, 52, 55], ![57, 59, 62], ![58, 60, 63], ![68, 70, 73], ![69, 71, 74], ![76, 78, 81], ![77, 79, 82], ![87, 89, 92], ![88, 90, 93], ![95, 97, 100], ![96, 98, 101]]
theorem clone_left_inverse : ∀ v, cloneBack (projection v) (clone v) = v := by decide +kernel
theorem clone_injective : Function.Injective (fun v => (projection v,clone v)) :=
  (show Function.LeftInverse (fun p : Fin 80 × Fin 3 => cloneBack p.1 p.2)
    (fun v => (projection v,clone v)) from clone_left_inverse).injective
/-- A genuine ordinary 160-vertex copy, not merely shorewise clone injections. -/
def sourceCopy : F160.graph.Copy (blowup graph 3) where
  toHom := { toFun := fun v => (projection v,clone v), map_rel' := projectionHom.map_adj }
  injective' := clone_injective

theorem bipartite : graph.IsBipartite := edgeGraph_bipartite side (F160.of_all _ _ (by decide +kernel))
theorem shore_sizes :
    (Finset.univ.filter (fun v => side v = true)).card = 56 ∧
    (Finset.univ.filter (fun v => side v = false)).card = 24 := by decide +kernel
def neighbors : Fin 80 → List (Fin 80) :=
  fun i => (if i.val < 40 then (if i.val < 20 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then [5, 10, 15] else [49]) else (if i.val < 3 then [49] else [63])) else (if i.val < 7 then (if i.val < 6 then [0, 16, 33, 48, 62] else [65]) else (if i.val < 8 then [65] else [67]))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then [0, 27, 44, 64, 66] else [73]) else (if i.val < 13 then [73] else [75])) else (if i.val < 17 then (if i.val < 16 then [0, 45, 46, 72, 74] else [5, 21, 26]) else (if i.val < 18 then [69] else (if i.val < 19 then [69] else [71]))))) else (if i.val < 30 then (if i.val < 25 then (if i.val < 22 then (if i.val < 21 then [71] else [16, 27, 45, 68, 70]) else (if i.val < 23 then [77] else (if i.val < 24 then [77] else [79]))) else (if i.val < 27 then (if i.val < 26 then [79] else [16, 44, 46, 76, 78]) else (if i.val < 28 then [10, 21, 32] else [51]))) else (if i.val < 35 then (if i.val < 32 then [53] else (if i.val < 33 then [27, 33, 46, 50, 52] else (if i.val < 34 then [5, 32, 38, 43] else [55]))) else (if i.val < 37 then (if i.val < 36 then [55] else [57]) else (if i.val < 38 then [57] else (if i.val < 39 then [33, 44, 54, 56] else [59])))))) else (if i.val < 60 then (if i.val < 50 then (if i.val < 45 then (if i.val < 42 then (if i.val < 41 then [59] else [61]) else (if i.val < 43 then [61] else (if i.val < 44 then [33, 45, 47, 58, 60] else [10, 26, 38]))) else (if i.val < 47 then (if i.val < 46 then [15, 21, 43] else [15, 26, 32]) else (if i.val < 48 then [43] else (if i.val < 49 then [5, 49] else [1, 2, 48])))) else (if i.val < 55 then (if i.val < 52 then (if i.val < 51 then [32, 51] else [28, 29, 50]) else (if i.val < 53 then [32, 53] else (if i.val < 54 then [30, 31, 52] else [38, 55]))) else (if i.val < 57 then (if i.val < 56 then [34, 35, 54] else [38, 57]) else (if i.val < 58 then [36, 37, 56] else (if i.val < 59 then [43, 59] else [39, 40, 58]))))) else (if i.val < 70 then (if i.val < 65 then (if i.val < 62 then (if i.val < 61 then [43, 61] else [41, 42, 60]) else (if i.val < 63 then [5, 63] else (if i.val < 64 then [3, 4, 62] else [10, 65]))) else (if i.val < 67 then (if i.val < 66 then [6, 7, 64] else [10, 67]) else (if i.val < 68 then [8, 9, 66] else (if i.val < 69 then [21, 69] else [17, 18, 68])))) else (if i.val < 75 then (if i.val < 72 then (if i.val < 71 then [21, 71] else [19, 20, 70]) else (if i.val < 73 then [15, 73] else (if i.val < 74 then [11, 12, 72] else [15, 75]))) else (if i.val < 77 then (if i.val < 76 then [13, 14, 74] else [26, 77]) else (if i.val < 78 then [22, 23, 76] else (if i.val < 79 then [26, 79] else [24, 25, 78])))))))
theorem adj_neighbors : ∀ a b, graph.Adj a b ↔ b ∈ neighbors a := by decide +kernel
def common (a c : Fin 80) : Fin 80 :=
  ((neighbors a).filter (fun b => decide (b ∈ neighbors c))).headD 0
theorem common_checked : ∀ a c, a ≠ c →
    (neighbors a).all (fun b => decide (b ∈ neighbors c → b = common a c)) = true := by decide +kernel
theorem opposite_diagonal : OppositeDiagonal graph := by
  apply oppositeDiagonal_of_common_neighbor graph common
  intro a c hac b hab hcb
  exact F160.of_all _ _ (common_checked a c hac) b
    ((adj_neighbors a b).mp hab) ((adj_neighbors c b).mp hcb)
theorem C4_free : (SimpleGraph.cycleGraph 4).Free graph :=
  c4_free_of_oppositeDiagonal opposite_diagonal
def connectRank : Fin 80 → ℕ :=
  fun i => (if i.val < 40 then (if i.val < 20 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then 0 else 4) else 4) else (if i.val < 7 then (if i.val < 6 then 1 else 4) else 4)) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then 1 else 4) else 4) else (if i.val < 17 then (if i.val < 16 then 1 else 2) else 6))) else (if i.val < 30 then (if i.val < 25 then (if i.val < 22 then (if i.val < 21 then 6 else 3) else 6) else (if i.val < 27 then (if i.val < 26 then 6 else 3) else (if i.val < 28 then 2 else 6))) else (if i.val < 35 then (if i.val < 32 then 6 else (if i.val < 33 then 3 else (if i.val < 34 then 2 else 6))) else (if i.val < 37 then 6 else (if i.val < 38 then 6 else (if i.val < 39 then 3 else 6)))))) else (if i.val < 60 then (if i.val < 50 then (if i.val < 45 then (if i.val < 42 then 6 else (if i.val < 43 then 6 else (if i.val < 44 then 3 else 2))) else (if i.val < 47 then 2 else (if i.val < 48 then 4 else (if i.val < 49 then 2 else 3)))) else (if i.val < 55 then (if i.val < 52 then (if i.val < 51 then 4 else 5) else (if i.val < 53 then 4 else (if i.val < 54 then 5 else 4))) else (if i.val < 57 then (if i.val < 56 then 5 else 4) else (if i.val < 58 then 5 else (if i.val < 59 then 4 else 5))))) else (if i.val < 70 then (if i.val < 65 then (if i.val < 62 then (if i.val < 61 then 4 else 5) else (if i.val < 63 then 2 else (if i.val < 64 then 3 else 2))) else (if i.val < 67 then (if i.val < 66 then 3 else 2) else (if i.val < 68 then 3 else (if i.val < 69 then 4 else 5)))) else (if i.val < 75 then (if i.val < 72 then (if i.val < 71 then 4 else 5) else (if i.val < 73 then 2 else (if i.val < 74 then 3 else 2))) else (if i.val < 77 then (if i.val < 76 then 3 else 4) else (if i.val < 78 then 5 else (if i.val < 79 then 4 else 5)))))))
def connectParent : Fin 80 → Fin 80 :=
  fun i => (if i.val < 40 then (if i.val < 20 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then 0 else 49) else (if i.val < 3 then 49 else 63)) else (if i.val < 7 then (if i.val < 6 then 0 else 65) else (if i.val < 8 then 65 else 67))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then 0 else 73) else (if i.val < 13 then 73 else 75)) else (if i.val < 17 then (if i.val < 16 then 0 else 5) else (if i.val < 18 then 69 else (if i.val < 19 then 69 else 71))))) else (if i.val < 30 then (if i.val < 25 then (if i.val < 22 then (if i.val < 21 then 71 else 16) else (if i.val < 23 then 77 else (if i.val < 24 then 77 else 79))) else (if i.val < 27 then (if i.val < 26 then 79 else 16) else (if i.val < 28 then 10 else 51))) else (if i.val < 35 then (if i.val < 32 then 53 else (if i.val < 33 then 33 else (if i.val < 34 then 5 else 55))) else (if i.val < 37 then (if i.val < 36 then 55 else 57) else (if i.val < 38 then 57 else (if i.val < 39 then 33 else 59)))))) else (if i.val < 60 then (if i.val < 50 then (if i.val < 45 then (if i.val < 42 then (if i.val < 41 then 59 else 61) else (if i.val < 43 then 61 else (if i.val < 44 then 33 else 10))) else (if i.val < 47 then 15 else (if i.val < 48 then 43 else (if i.val < 49 then 5 else 48)))) else (if i.val < 55 then (if i.val < 52 then (if i.val < 51 then 32 else 50) else (if i.val < 53 then 32 else (if i.val < 54 then 52 else 38))) else (if i.val < 57 then (if i.val < 56 then 54 else 38) else (if i.val < 58 then 56 else (if i.val < 59 then 43 else 58))))) else (if i.val < 70 then (if i.val < 65 then (if i.val < 62 then (if i.val < 61 then 43 else 60) else (if i.val < 63 then 5 else (if i.val < 64 then 62 else 10))) else (if i.val < 67 then (if i.val < 66 then 64 else 10) else (if i.val < 68 then 66 else (if i.val < 69 then 21 else 68)))) else (if i.val < 75 then (if i.val < 72 then (if i.val < 71 then 21 else 70) else (if i.val < 73 then 15 else (if i.val < 74 then 72 else 15))) else (if i.val < 77 then (if i.val < 76 then 74 else 26) else (if i.val < 78 then 76 else (if i.val < 79 then 26 else 78)))))))
theorem connected : graph.Connected :=
  connected_of_parent_rank graph 0 connectRank connectParent
    (by decide +kernel) (by decide +kernel)
end F160.Q80
