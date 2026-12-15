import Submission.FlagAlgebra

set_option Elab.async false

/-!
# Rooted flags for the seven-point certificate

The root types and extension profiles are computed from the graph. Root pairs
use lexicographic order `(0,1),(0,2),...`; extension masks use bit `i` for
adjacency to root `i`. The two-extension flags sort the two masks and record
their mutual edge. Catalogs are generated inside Lean from the triangle-free
compatibility rules, in the same order as the stored basis rows.
-/

namespace FiniteFlagAlgebra.Flag7Flags

open Finset
open scoped BigOperators

/-- The unordered pairs of `Fin n` in lexicographic order. -/
def rootPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun j => i < j)).map (fun j => (i, j))

/-- Bits of a fixed labeled root graph, with lexicographic edge positions. -/
def rootMask {t k : ℕ} (D : Configuration (Fin t ⊕ Fin k) Unit) : ℕ :=
  ((rootPairs t).zipIdx.map (fun (p, bit) =>
    if D.edge (Sum.inl p.1) (Sum.inl p.2) then 2^bit else 0)).sum

/-- Adjacencies of one extension vertex to the ordered roots. -/
def extensionMask {t k : ℕ} (D : Configuration (Fin t ⊕ Fin k) Unit)
    (a : Fin k) : ℕ :=
  ∑ i : Fin t, if D.edge (Sum.inl i) (Sum.inr a) then 2^i.val else 0

/-- A mask is compatible with a triangle-free root type iff its support is
an independent set of that root graph. -/
def compatible (t typ m : ℕ) : Bool :=
  (rootPairs t).zipIdx.all (fun (p, bit) =>
    !(typ.testBit bit) || !(m.testBit p.1.val) || !(m.testBit p.2.val))

/-- The single-extension catalog, in increasing mask order. -/
def singleCatalog (t typ : ℕ) : List ℕ :=
  (List.range (2^t)).filter (compatible t typ)

/-- A two-extension profile: two sorted masks and the edge between them. -/
abbrev DoubleProfile := ℕ × ℕ × Bool

/-- The ordered two-extension catalog, excluding any edge whose endpoints
have a common root neighbor (which would create a triangle). -/
def doubleCatalog (typ : ℕ) : List DoubleProfile :=
  (singleCatalog 3 typ).flatMap fun x =>
    (singleCatalog 3 typ).flatMap fun y =>
      if x ≤ y then
        [false, true].filterMap fun e =>
          if !e || (Nat.land x y == 0) then some (x, y, e) else none
      else []

/-- The catalog index is a row index of `N`. Out-of-range behavior is fixed,
but the certificate also proves the list has exactly the declared length. -/
def catalogItem {α : Type*} (catalog : List α) (default : α) {n : ℕ} (i : Fin n) : α :=
  (catalog[i.val]?).getD default

/-- The extension's pair profile, independent of the order of the two
extension positions in a simple graph. -/
def doubleProfile (D : Configuration (Fin 3 ⊕ Fin 2) Unit) : DoubleProfile :=
  let x := extensionMask D 0
  let y := extensionMask D 1
  (min x y, max x y, D.edge (Sum.inr 0) (Sum.inr 1))

/-- A one-hot five-root/one-extension flag with a fixed labeled root type. -/
def singleFlag (typ : ℕ) {dimension : ℕ} (i : Fin dimension)
    (D : Configuration (Fin 5 ⊕ Fin 1) Unit) : ℚ :=
  if rootMask D = typ ∧ extensionMask D 0 = catalogItem (singleCatalog 5 typ) 0 i
    then 1 else 0

/-- A one-hot three-root/two-extension flag with a fixed labeled root type. -/
def doubleFlag (typ : ℕ) {dimension : ℕ} (i : Fin dimension)
    (D : Configuration (Fin 3 ⊕ Fin 2) Unit) : ℚ :=
  if rootMask D = typ ∧ doubleProfile D = catalogItem (doubleCatalog typ) (0, 0, false) i
    then 1 else 0

/-- Checks the three root-edge orderings used by the certificate. -/
theorem root_pairs3 : rootPairs 3 = [(0,1), (0,2), (1,2)] := by decide +kernel

/-- Checks the ten five-root edge positions, including their order. -/
theorem root_pairs5 : rootPairs 5 =
    [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)] := by
  decide +kernel

/-- The list of root pairs has no omissions. -/
theorem mem_rootPairs {t : ℕ} (i j : Fin t) : (i, j) ∈ rootPairs t ↔ i < j := by
  simp [rootPairs]

/-- A zero bit sum says exactly that every unordered root edge is absent. -/
theorem rootMask_zero_iff_pairs {t k : ℕ} (D : Configuration (Fin t ⊕ Fin k) Unit) :
    rootMask D = 0 ↔ ∀ p ∈ rootPairs t, D.edge (Sum.inl p.1) (Sum.inl p.2) = false := by
  unfold rootMask
  rw [List.sum_eq_zero_iff]
  constructor
  · intro h p hp
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hp
    have hzip : (p, i) ∈ (rootPairs t).zipIdx := by
      rw [List.mk_mem_zipIdx_iff_getElem?]
      simp only [List.getElem?_eq_getElem hi, hget]
    have hz := h (if D.edge (Sum.inl p.1) (Sum.inl p.2) then 2^i else 0)
      (List.mem_map.mpr ⟨(p, i), hzip, rfl⟩)
    cases he : D.edge (Sum.inl p.1) (Sum.inl p.2) with
    | false => rfl
    | true => simp [he] at hz
  · intro h x hx
    obtain ⟨⟨p, bit⟩, hp, heq⟩ := List.mem_map.mp hx
    rw [← heq]
    have hp' : p ∈ rootPairs t := List.fst_mem_of_mem_zipIdx hp
    simp only [h p hp', Bool.false_eq_true, ↓reduceIte]

/-- The zero root type really is the edgeless root graph. This proof works
for arbitrary numbers of roots and for repeated host vertices. -/
theorem zero_rootMask_iff {t k : ℕ} (D : Configuration (Fin t ⊕ Fin k) Unit)
    (hs : D.Simple) :
    rootMask D = 0 ↔ ∀ i j : Fin t, D.edge (Sum.inl i) (Sum.inl j) = false := by
  rw [rootMask_zero_iff_pairs]
  constructor
  · intro h i j
    rcases lt_trichotomy i j with hij | heq | hji
    · exact h (i, j) ((mem_rootPairs i j).mpr hij)
    · subst j
      exact hs.1 _
    · rw [hs.2]
      exact h (j, i) ((mem_rootPairs j i).mpr hji)
  · intro h p hp
    exact h p.1 p.2

end FiniteFlagAlgebra.Flag7Flags
