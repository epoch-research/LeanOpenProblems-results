import Submission.EightCoreFinite

/-!
# Explicit certificates for the exceptional balanced cores

Each table entry records a row-sorted matrix, a pattern and a permutation of
its columns. `certificates_valid` checks every entry in the Lean kernel.
The extra tenth pattern is only the transpose of `F12`.
-/

open SimpleGraph
namespace Erdos713EightCore

/-- Read the bit corresponding to a column. -/
def bit (r : Fin 16) (j : Fin 4) : Bool := r.val.testBit j.val

/-- Encode an arbitrary Boolean 4-vector as a row. -/
def encodeRow (f : Fin 4 → Bool) : Fin 16 :=
  ⟨((f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat + 8 * (f 3).toNat) % 16,
    Nat.mod_lt _ (by decide)⟩

@[simp] theorem bit_encodeRow (f : Fin 4 → Bool) (j : Fin 4) :
    bit (encodeRow f) j = f j := by
  fin_cases j <;> cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;>
    simp [bit, encodeRow, h0, h1, h2, h3] <;> decide

/-- View a four-row record as a function. -/
def rows (r : Quad) : Fin 4 → Fin 16 := ![r.a,r.b,r.c,r.d]

/-- Column permutations in lexicographic order; the injectivity certificate
is checked below. -/
def columnPerm : Fin 24 → Fin 4 → Fin 4 := ![
  ![0, 1, 2, 3],
  ![0, 1, 3, 2],
  ![0, 2, 1, 3],
  ![0, 2, 3, 1],
  ![0, 3, 1, 2],
  ![0, 3, 2, 1],
  ![1, 0, 2, 3],
  ![1, 0, 3, 2],
  ![1, 2, 0, 3],
  ![1, 2, 3, 0],
  ![1, 3, 0, 2],
  ![1, 3, 2, 0],
  ![2, 0, 1, 3],
  ![2, 0, 3, 1],
  ![2, 1, 0, 3],
  ![2, 1, 3, 0],
  ![2, 3, 0, 1],
  ![2, 3, 1, 0],
  ![3, 0, 1, 2],
  ![3, 0, 2, 1],
  ![3, 1, 0, 2],
  ![3, 1, 2, 0],
  ![3, 2, 0, 1],
  ![3, 2, 1, 0]
]

theorem columnPerm_injective (p : Fin 24) : Function.Injective (columnPerm p) := by
  revert p
  decide

/-- Relabel columns by a prescribed permutation. -/
def permuteRow (r : Fin 16) (p : Fin 4 → Fin 4) : Fin 16 :=
  encodeRow (fun j => bit r (p j))

def permuteCols (r : Quad) (p : Fin 4 → Fin 4) : Quad :=
  ⟨permuteRow r.a p, permuteRow r.b p, permuteRow r.c p, permuteRow r.d p⟩

/-- The nine exceptional patterns, plus a transposed copy of `F12`.  Rows
are in the documented order C8, theta, J, cube, F12, F11, tree-join,
cube-minus-edge, K44, transpose-F12. -/
def patternRows : Fin 10 → Quad := ![
  ⟨3, 6, 12, 9⟩, -- C8
  ⟨3, 5, 9, 14⟩, -- theta
  ⟨15, 13, 11, 7⟩, -- J
  ⟨14, 13, 11, 7⟩, -- cube
  ⟨13, 13, 11, 7⟩, -- F12
  ⟨13, 13, 10, 7⟩, -- F11
  ⟨15, 9, 11, 7⟩, -- treeJ
  ⟨14, 9, 11, 7⟩, -- cubeM
  ⟨15, 15, 15, 15⟩, -- K44
  ⟨15, 12, 11, 7⟩ -- F12T
]

structure Certificate where
  key : Quad
  pattern : Fin 10
  column : Fin 24
  deriving DecidableEq, Repr

/-- For each distinct sorted matrix, a pattern and a column permutation. -/
def certificates : List Certificate := [
  ⟨⟨3, 5, 9, 14⟩, 1, 5⟩, -- theta (0, 3, 2, 1)
  ⟨⟨3, 5, 10, 12⟩, 0, 22⟩, -- C8 (3, 2, 0, 1)
  ⟨⟨3, 6, 9, 12⟩, 0, 23⟩, -- C8 (3, 2, 1, 0)
  ⟨⟨3, 6, 10, 13⟩, 1, 19⟩, -- theta (3, 0, 2, 1)
  ⟨⟨3, 7, 13, 14⟩, 7, 18⟩, -- cubeM (3, 0, 1, 2)
  ⟨⟨3, 7, 13, 15⟩, 6, 4⟩, -- treeJ (0, 3, 1, 2)
  ⟨⟨3, 7, 14, 15⟩, 6, 18⟩, -- treeJ (3, 0, 1, 2)
  ⟨⟨3, 11, 13, 14⟩, 7, 19⟩, -- cubeM (3, 0, 2, 1)
  ⟨⟨3, 11, 13, 15⟩, 6, 5⟩, -- treeJ (0, 3, 2, 1)
  ⟨⟨3, 11, 14, 15⟩, 6, 19⟩, -- treeJ (3, 0, 2, 1)
  ⟨⟨3, 13, 13, 14⟩, 5, 21⟩, -- F11 (3, 1, 2, 0)
  ⟨⟨3, 13, 14, 14⟩, 5, 11⟩, -- F11 (1, 3, 2, 0)
  ⟨⟨3, 13, 14, 15⟩, 9, 23⟩, -- F12T (3, 2, 1, 0)
  ⟨⟨5, 6, 9, 10⟩, 0, 21⟩, -- C8 (3, 1, 2, 0)
  ⟨⟨5, 6, 11, 12⟩, 1, 22⟩, -- theta (3, 2, 0, 1)
  ⟨⟨5, 7, 11, 14⟩, 7, 20⟩, -- cubeM (3, 1, 0, 2)
  ⟨⟨5, 7, 11, 15⟩, 6, 1⟩, -- treeJ (0, 1, 3, 2)
  ⟨⟨5, 7, 14, 15⟩, 6, 20⟩, -- treeJ (3, 1, 0, 2)
  ⟨⟨5, 11, 11, 14⟩, 5, 23⟩, -- F11 (3, 2, 1, 0)
  ⟨⟨5, 11, 13, 14⟩, 7, 22⟩, -- cubeM (3, 2, 0, 1)
  ⟨⟨5, 11, 13, 15⟩, 6, 3⟩, -- treeJ (0, 2, 3, 1)
  ⟨⟨5, 11, 14, 14⟩, 5, 9⟩, -- F11 (1, 2, 3, 0)
  ⟨⟨5, 11, 14, 15⟩, 9, 21⟩, -- F12T (3, 1, 2, 0)
  ⟨⟨5, 13, 14, 15⟩, 6, 22⟩, -- treeJ (3, 2, 0, 1)
  ⟨⟨6, 7, 11, 13⟩, 7, 10⟩, -- cubeM (1, 3, 0, 2)
  ⟨⟨6, 7, 11, 15⟩, 6, 7⟩, -- treeJ (1, 0, 3, 2)
  ⟨⟨6, 7, 13, 15⟩, 6, 10⟩, -- treeJ (1, 3, 0, 2)
  ⟨⟨6, 11, 11, 13⟩, 5, 17⟩, -- F11 (2, 3, 1, 0)
  ⟨⟨6, 11, 13, 13⟩, 5, 15⟩, -- F11 (2, 1, 3, 0)
  ⟨⟨6, 11, 13, 14⟩, 7, 16⟩, -- cubeM (2, 3, 0, 1)
  ⟨⟨6, 11, 13, 15⟩, 9, 11⟩, -- F12T (1, 3, 2, 0)
  ⟨⟨6, 11, 14, 15⟩, 6, 13⟩, -- treeJ (2, 0, 3, 1)
  ⟨⟨6, 13, 14, 15⟩, 6, 16⟩, -- treeJ (2, 3, 0, 1)
  ⟨⟨7, 7, 9, 14⟩, 5, 22⟩, -- F11 (3, 2, 0, 1)
  ⟨⟨7, 7, 10, 13⟩, 5, 16⟩, -- F11 (2, 3, 0, 1)
  ⟨⟨7, 7, 11, 12⟩, 5, 13⟩, -- F11 (2, 0, 3, 1)
  ⟨⟨7, 7, 11, 13⟩, 4, 5⟩, -- F12 (0, 3, 2, 1)
  ⟨⟨7, 7, 11, 14⟩, 4, 19⟩, -- F12 (3, 0, 2, 1)
  ⟨⟨7, 7, 13, 14⟩, 4, 22⟩, -- F12 (3, 2, 0, 1)
  ⟨⟨7, 9, 10, 12⟩, 1, 23⟩, -- theta (3, 2, 1, 0)
  ⟨⟨7, 9, 11, 14⟩, 7, 21⟩, -- cubeM (3, 1, 2, 0)
  ⟨⟨7, 9, 11, 15⟩, 6, 0⟩, -- treeJ (0, 1, 2, 3)
  ⟨⟨7, 9, 13, 14⟩, 7, 23⟩, -- cubeM (3, 2, 1, 0)
  ⟨⟨7, 9, 13, 15⟩, 6, 2⟩, -- treeJ (0, 2, 1, 3)
  ⟨⟨7, 9, 14, 14⟩, 5, 8⟩, -- F11 (1, 2, 0, 3)
  ⟨⟨7, 9, 14, 15⟩, 9, 20⟩, -- F12T (3, 1, 0, 2)
  ⟨⟨7, 10, 11, 13⟩, 7, 11⟩, -- cubeM (1, 3, 2, 0)
  ⟨⟨7, 10, 11, 15⟩, 6, 6⟩, -- treeJ (1, 0, 2, 3)
  ⟨⟨7, 10, 13, 13⟩, 5, 14⟩, -- F11 (2, 1, 0, 3)
  ⟨⟨7, 10, 13, 14⟩, 7, 17⟩, -- cubeM (2, 3, 1, 0)
  ⟨⟨7, 10, 13, 15⟩, 9, 10⟩, -- F12T (1, 3, 0, 2)
  ⟨⟨7, 10, 14, 15⟩, 6, 12⟩, -- treeJ (2, 0, 1, 3)
  ⟨⟨7, 11, 11, 12⟩, 5, 12⟩, -- F11 (2, 0, 1, 3)
  ⟨⟨7, 11, 11, 13⟩, 4, 4⟩, -- F12 (0, 3, 1, 2)
  ⟨⟨7, 11, 11, 14⟩, 4, 18⟩, -- F12 (3, 0, 1, 2)
  ⟨⟨7, 11, 12, 13⟩, 7, 9⟩, -- cubeM (1, 2, 3, 0)
  ⟨⟨7, 11, 12, 14⟩, 7, 15⟩, -- cubeM (2, 1, 3, 0)
  ⟨⟨7, 11, 12, 15⟩, 9, 7⟩, -- F12T (1, 0, 3, 2)
  ⟨⟨7, 11, 13, 13⟩, 4, 1⟩, -- F12 (0, 1, 3, 2)
  ⟨⟨7, 11, 13, 14⟩, 3, 23⟩, -- cube (3, 2, 1, 0)
  ⟨⟨7, 11, 13, 15⟩, 2, 5⟩, -- J (0, 3, 2, 1)
  ⟨⟨7, 11, 14, 14⟩, 4, 7⟩, -- F12 (1, 0, 3, 2)
  ⟨⟨7, 11, 14, 15⟩, 2, 19⟩, -- J (3, 0, 2, 1)
  ⟨⟨7, 12, 13, 15⟩, 6, 8⟩, -- treeJ (1, 2, 0, 3)
  ⟨⟨7, 12, 14, 15⟩, 6, 14⟩, -- treeJ (2, 1, 0, 3)
  ⟨⟨7, 13, 13, 14⟩, 4, 20⟩, -- F12 (3, 1, 0, 2)
  ⟨⟨7, 13, 14, 14⟩, 4, 10⟩, -- F12 (1, 3, 0, 2)
  ⟨⟨7, 13, 14, 15⟩, 2, 22⟩, -- J (3, 2, 0, 1)
  ⟨⟨9, 11, 14, 15⟩, 6, 21⟩, -- treeJ (3, 1, 2, 0)
  ⟨⟨9, 13, 14, 15⟩, 6, 23⟩, -- treeJ (3, 2, 1, 0)
  ⟨⟨10, 11, 13, 15⟩, 6, 11⟩, -- treeJ (1, 3, 2, 0)
  ⟨⟨10, 13, 14, 15⟩, 6, 17⟩, -- treeJ (2, 3, 1, 0)
  ⟨⟨11, 11, 13, 14⟩, 4, 23⟩, -- F12 (3, 2, 1, 0)
  ⟨⟨11, 12, 13, 15⟩, 6, 9⟩, -- treeJ (1, 2, 3, 0)
  ⟨⟨11, 12, 14, 15⟩, 6, 15⟩, -- treeJ (2, 1, 3, 0)
  ⟨⟨11, 13, 13, 14⟩, 4, 21⟩, -- F12 (3, 1, 2, 0)
  ⟨⟨11, 13, 14, 14⟩, 4, 11⟩, -- F12 (1, 3, 2, 0)
  ⟨⟨11, 13, 14, 15⟩, 2, 23⟩, -- J (3, 2, 1, 0)
  ⟨⟨15, 15, 15, 15⟩, 8, 23⟩, -- K44 (3, 2, 1, 0)
]

def certificateValid (c : Certificate) : Bool :=
  decide (c.key = sortRows (permuteCols (patternRows c.pattern) (columnPerm c.column)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificates_valid : certificates.all certificateValid = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem keys_eq_certificate_keys : keys = certificates.map Certificate.key := by decide

/-- Every table key comes with a kernel-verified pattern and column relabeling. -/
theorem key_has_certificate (q : Quad) (hq : q ∈ keys) :
    ∃ k : Fin 10, ∃ p : Fin 24,
      q = sortRows (permuteCols (patternRows k) (columnPerm p)) := by
  rw [keys_eq_certificate_keys] at hq
  obtain ⟨c, hc, hkey⟩ := List.mem_map.mp hq
  have hv := (List.all_eq_true.mp certificates_valid) c hc
  have hvalid : c.key = sortRows (permuteCols (patternRows c.pattern) (columnPerm c.column)) :=
    of_decide_eq_true hv
  exact ⟨c.pattern, c.column, hkey.symm.trans hvalid⟩

/-- A row permutation witnesses that one record differs from another only by
renaming the four left vertices. -/
def RowPermutation (r s : Quad) : Prop :=
  ∃ p : Equiv.Perm (Fin 4), ∀ i, rows s i = rows r (p i)

theorem RowPermutation.trans {r s t : Quad}
    (hrs : RowPermutation r s) (hst : RowPermutation s t) : RowPermutation r t := by
  obtain ⟨p, hp⟩ := hrs
  obtain ⟨q, hq⟩ := hst
  refine ⟨q.trans p, ?_⟩
  intro i
  simpa only [Equiv.trans_apply] using (hq i).trans (hp (q i))

theorem swap01_permutation (r : Quad) : RowPermutation r (swap01 r) := by
  by_cases h : r.a ≤ r.b
  · refine ⟨Equiv.refl _, ?_⟩
    simp [swap01, h]
  · refine ⟨Equiv.swap 0 1, ?_⟩
    intro i
    fin_cases i <;> simp [swap01, h, rows, Equiv.swap_apply_def]

theorem swap23_permutation (r : Quad) : RowPermutation r (swap23 r) := by
  by_cases h : r.c ≤ r.d
  · refine ⟨Equiv.refl _, ?_⟩
    simp [swap23, h]
  · refine ⟨Equiv.swap 2 3, ?_⟩
    intro i
    fin_cases i <;> simp [swap23, h, rows, Equiv.swap_apply_def]

theorem swap02_permutation (r : Quad) : RowPermutation r (swap02 r) := by
  by_cases h : r.a ≤ r.c
  · refine ⟨Equiv.refl _, ?_⟩
    simp [swap02, h]
  · refine ⟨Equiv.swap 0 2, ?_⟩
    intro i
    fin_cases i <;> simp [swap02, h, rows, Equiv.swap_apply_def]

theorem swap13_permutation (r : Quad) : RowPermutation r (swap13 r) := by
  by_cases h : r.b ≤ r.d
  · refine ⟨Equiv.refl _, ?_⟩
    simp [swap13, h]
  · refine ⟨Equiv.swap 1 3, ?_⟩
    intro i
    fin_cases i <;> simp [swap13, h, rows, Equiv.swap_apply_def]

theorem swap12_permutation (r : Quad) : RowPermutation r (swap12 r) := by
  by_cases h : r.b ≤ r.c
  · refine ⟨Equiv.refl _, ?_⟩
    simp [swap12, h]
  · refine ⟨Equiv.swap 1 2, ?_⟩
    intro i
    fin_cases i <;> simp [swap12, h, rows, Equiv.swap_apply_def]

/-- The sorting network is an actual relabeling, not a graph transformation. -/
theorem sortRows_permutation (r : Quad) : RowPermutation r (sortRows r) := by
  exact ((((swap01_permutation r).trans (swap23_permutation _)).trans
    (swap02_permutation _)).trans (swap13_permutation _)).trans (swap12_permutation _)

/-- The bipartite graph associated with a 4-by-4 Boolean matrix. -/
def matrixGraph (r : Quad) : SimpleGraph (Fin 4 ⊕ Fin 4) where
  Adj v w := match v, w with
    | .inl i, .inr j => bit (rows r i) j = true
    | .inr j, .inl i => bit (rows r i) j = true
    | _, _ => False
  symm.symm := by
    intro v w h
    cases v <;> cases w <;> simp_all
  loopless.irrefl := by
    intro v
    cases v <;> simp

instance (r : Quad) : DecidableRel (matrixGraph r).Adj := by
  intro v w
  cases v <;> cases w <;> dsimp [matrixGraph] <;> infer_instance

/-- Row permutations yield genuine graph isomorphisms. -/
def isoOfRowPermutation (r s : Quad) (p : Equiv.Perm (Fin 4))
    (h : ∀ i, rows s i = rows r (p i)) : matrixGraph s ≃g matrixGraph r where
  toEquiv := p.sumCongr (Equiv.refl _)
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [matrixGraph, h]

/-- Column permutations yield genuine graph isomorphisms. -/
noncomputable def isoOfColumnPermutation (r : Quad) (p : Fin 24) :
    matrixGraph (permuteCols r (columnPerm p)) ≃g matrixGraph r := by
  let f := columnPerm p
  have hf : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨columnPerm_injective p, rfl⟩
  let e := Equiv.ofBijective f hf
  refine ⟨(Equiv.refl _).sumCongr e, ?_⟩
  intro x y
  cases x with
  | inl i =>
    cases y with
    | inl j => simp [matrixGraph]
    | inr j =>
      fin_cases i <;> simp [matrixGraph, rows, permuteCols, permuteRow, bit_encodeRow, e, f]
  | inr j =>
    cases y with
    | inl i =>
      fin_cases i <;> simp [matrixGraph, rows, permuteCols, permuteRow, bit_encodeRow, e, f]
    | inr i => simp [matrixGraph]

/-- A key identifies a pattern up to honest graph isomorphism. -/
theorem key_iso_pattern (q : Quad) (hq : q ∈ keys) :
    ∃ k : Fin 10, Nonempty (matrixGraph (patternRows k) ≃g matrixGraph q) := by
  obtain ⟨k, p, hq⟩ := key_has_certificate q hq
  have hs := sortRows_permutation (permuteCols (patternRows k) (columnPerm p))
  obtain ⟨e, he⟩ := hs
  have hiso : matrixGraph (sortRows (permuteCols (patternRows k) (columnPerm p))) ≃g
      matrixGraph (permuteCols (patternRows k) (columnPerm p)) :=
    isoOfRowPermutation _ _ e he
  rw [← hq] at hiso
  exact ⟨k, ⟨(hiso.trans (isoOfColumnPermutation _ p)).symm⟩⟩

#print axioms certificates_valid
#print axioms keys_eq_certificate_keys
#print axioms key_iso_pattern
end Erdos713EightCore
