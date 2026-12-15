import Submission.ConflictMarkedCycle

/-!
# Rotating marked conflicts around an even cycle

Cycle rotation is a graph homomorphism and acts injectively on host
homomorphisms.  The numerical lemmas below express any two distinct cyclic
edge positions in one of the two short directed orders.  Together they
allow one marked-edge estimate to control all positions without ever
bounding a conflict class globally.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictWalkAverage

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Rotating labels of a cycle preserves adjacency. -/
def cycleRotate {n : ℕ} (a : Fin n) : cycleGraph n →g cycleGraph n := by
  refine ⟨fun u => a+u, ?_⟩
  intro u v huv
  letI : NeZero n := ⟨by have := a.isLt; omega⟩
  rw [cycleGraph_adj'] at huv ⊢
  have h1 : a+u-(a+v) = u-v := by abel
  have h2 : a+v-(a+u) = v-u := by abel
  rw [h1, h2]
  exact huv

@[simp] theorem cycleRotate_apply {n : ℕ} (a u : Fin n) : cycleRotate a u = a+u := rfl

/-- A graph homomorphism with its cyclic starting label shifted by `a`. -/
def rotatedCycleHom (k : ℕ) (a : Fin (2*k)) (h : (cycleGraph (2*k)) →g G) :
    (cycleGraph (2*k)) →g G := h.comp (cycleRotate a)

@[simp] theorem rotatedCycleHom_apply (k : ℕ) (a : Fin (2*k))
    (h : (cycleGraph (2*k)) →g G) (u : Fin (2*k)) :
    rotatedCycleHom G k a h u = h (a+u) := rfl

/-- A fixed rotation does not identify two distinct cycle homomorphisms. -/
theorem rotatedCycleHom_injective (k : ℕ) (a : Fin (2*k)) :
    Function.Injective (rotatedCycleHom G k a) := by
  letI : NeZero (2*k) := ⟨by have := a.isLt; omega⟩
  intro f g hfg
  apply RelHom.ext
  intro v
  have h := congrArg (fun t : (cycleGraph (2*k)) →g G => t (v-a)) hfg
  change f (a+(v-a)) = g (a+(v-a)) at h
  have he : a+(v-a) = v := by abel
  simpa only [he] using h

/-- The physical host edge corresponding to a cyclic position. -/
def cyclicWalkEdge (k : ℕ) (hk : 2 ≤ k) (h : (cycleGraph (2*k)) →g G)
    (i : Fin (2*k)) : Sym2 V :=
  s(h i, h (i + ⟨1, by omega⟩))

/-- A step on the forward labelled walk advances one cyclic position. -/
theorem longCycleLabel_succ (k : ℕ) (hk : 2 ≤ k) (j : Fin k) :
    longCycleLabel k hk ⟨j.val+1, by have := j.isLt; omega⟩ =
      longCycleLabel k hk ⟨j.val, by have := j.isLt; omega⟩ + ⟨1, by omega⟩ := by
  apply Fin.ext
  simp only [longCycleLabel, Fin.add_def, Fin.val_mk]
  rw [Nat.mod_eq_of_lt (by have := j.isLt; omega : j.val+1+1 < 2*k)]

/-- The marked edge of a rotated homomorphism is the edge at its rotation
index. -/
theorem rotated_marked_edge (k : ℕ) (hk : 2 ≤ k) (a : Fin (2*k))
    (h : (cycleGraph (2*k)) →g G) :
    s(rotatedCycleHom G k a h ⟨0, by omega⟩,
      rotatedCycleHom G k a h ⟨1, by omega⟩) = cyclicWalkEdge G k hk h a := by
  letI : NeZero (2*k) := ⟨by omega⟩
  simp only [rotatedCycleHom_apply, cyclicWalkEdge]
  congr 1
  congr 1
  have hzero : (⟨0, by omega⟩ : Fin (2*k)) = 0 := rfl
  rw [hzero, add_zero]

/-- A step of the forward walk after rotation is a corresponding cyclic
edge of the original homomorphism. -/
theorem rotated_long_walkEdge (k : ℕ) (hk : 2 ≤ k) (a : Fin (2*k))
    (h : (cycleGraph (2*k)) →g G) (j : Fin k) :
    walkEdge G k (cycleLongWalk G k hk (rotatedCycleHom G k a h)) j =
      cyclicWalkEdge G k hk h
        (a + longCycleLabel k hk ⟨j.val, by have := j.isLt; omega⟩) := by
  letI : NeZero (2*k) := ⟨by omega⟩
  unfold walkEdge cycleLongWalk cyclicWalkEdge
  simp only [rotatedCycleHom_apply]
  rw [longCycleLabel_succ]
  simp only [add_assoc]

/-- On an even cycle, one of the two directed distances between distinct
positions is at most half the cycle length. -/
theorem cyclic_short_order (k : ℕ) (hk : 2 ≤ k) (i j : Fin (2*k)) (hne : i ≠ j) :
    (0 < (i-j).val ∧ (i-j).val ≤ k) ∨ (0 < (j-i).val ∧ (j-i).val ≤ k) := by
  letI : NeZero (2*k) := ⟨by omega⟩
  have hdpos : 0 < (i-j).val := by
    by_contra h
    have hz : i-j = 0 := by
      apply Fin.ext
      have : (i-j).val = 0 := by omega
      simpa only [Fin.val_zero] using this
    exact hne (sub_eq_zero.mp hz)
  by_cases hsmall : (i-j).val ≤ k
  · exact Or.inl ⟨hdpos, hsmall⟩
  · right
    have hneg : j-i = -(i-j) := by abel
    rw [hneg]
    simp only [Fin.neg_def, Fin.val_mk]
    have hlt : 2*k - (i-j).val < 2*k := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have := (i-j).isLt
    omega

/-- If the directed distance from `j` to `i` is in `1,...,k`, then `i`
is the index of a forward-walk edge after marking `j`. -/
theorem exists_long_edge_offset (k : ℕ) (hk : 2 ≤ k) (i j : Fin (2*k))
    (hpos : 0 < (i-j).val) (hle : (i-j).val ≤ k) :
    ∃ t : Fin k, j + longCycleLabel k hk ⟨t.val, by have := t.isLt; omega⟩ = i := by
  letI : NeZero (2*k) := ⟨by omega⟩
  refine ⟨⟨(i-j).val-1, by omega⟩, ?_⟩
  have hl : longCycleLabel k hk ⟨(i-j).val-1, by omega⟩ = i-j := by
    apply Fin.ext
    simp only [longCycleLabel, Fin.val_mk]
    omega
  rw [hl]
  abel

end E571ConflictWalkAverage
