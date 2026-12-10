import Mathlib

/-! Data for extracting a bipartite graph from paths between two anchors. We use `l` for the number of internal vertices on a subdivided edge. -/

namespace Erdos571.Sparse
open Function SimpleGraph Finset

abbrev Word (V : Type*) (l : ℕ) := Fin (l+4) → V
abbrev ixU (l : ℕ) : Fin (l+4) := 0
abbrev ixA (l : ℕ) : Fin (l+4) := ⟨1, by omega⟩
abbrev ixB (l : ℕ) : Fin (l+4) := ⟨l+2, by omega⟩
abbrev ixV (l : ℕ) : Fin (l+4) := Fin.last (l+3)
abbrev ixI {l : ℕ} (j : Fin l) : Fin (l+4) := ⟨j.val+2, by omega⟩

structure Fiber {V : Type*} (G : SimpleGraph V) (l : ℕ) where
  u : V
  v : V
  paths : Finset (Word V l)
  simple : ∀ p ∈ paths, Injective p
  steps : ∀ p ∈ paths, ∀ i : Fin (l+3), G.Adj (p i.castSucc) (p i.succ)
  src : ∀ p ∈ paths, p (ixU l) = u
  dst : ∀ p ∈ paths, p (ixV l) = v

open scoped Classical in
structure Private {V : Type*} (G : SimpleGraph V) (l : ℕ) extends Fiber G l where
  role : ∀ p ∈ paths, ∀ q ∈ paths, ∀ i j, p i = q j → i = j
  middle : ∀ p ∈ paths, ∀ q ∈ paths, ∀ i : Fin l, p (ixI i) = q (ixI i) → p = q
  pairs : ∀ p ∈ paths, ∀ q ∈ paths, p (ixA l) = q (ixA l) → p (ixB l) = q (ixB l) → p = q

end Erdos571.Sparse
