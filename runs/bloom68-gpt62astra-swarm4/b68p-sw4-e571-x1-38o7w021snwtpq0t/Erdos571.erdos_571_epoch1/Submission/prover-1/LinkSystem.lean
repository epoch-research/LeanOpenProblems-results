import Submission.ShortPath

namespace Erdos571.SP
open Finset SimpleGraph
variable {V W E : Type*} {G : SimpleGraph V}
open scoped Classical in
def Path.inside {k : ℕ} (p : Path G k) : Finset V :=
  (univ.filter (fun i : Fin (k+1) => 0 < i.val ∧ i.val < k)).map p.val

@[simp] theorem Path.mem_inside {k : ℕ} (p : Path G k) (v : V) : v ∈ p.inside ↔
    ∃ i : Fin (k+1), 0 < i.val ∧ i.val < k ∧ p.val i = v := by
  classical
  simp only [Path.inside, mem_map, mem_filter, mem_univ, true_and]
  simp_rw [and_assoc]

/-- A simultaneous choice of disjoint internally fresh `k`-links, with the two ends among
a previously fixed collection `g` of labelled scaffold vertices. Endpoints of different
links may agree exactly as specified by `src` and `dst`. -/
structure LinkSystem (G : SimpleGraph V) (g : W ↪ V) (src dst : E → W) (k : ℕ) where
  path : E → Path G k
  start : ∀ e, (path e).start = g (src e)
  finish : ∀ e, (path e).finish = g (dst e)
  fresh : ∀ e w, g w ∉ (path e).inside
  sep : ∀ ⦃a b⦄, a ≠ b → Disjoint (path a).inside (path b).inside
end Erdos571.SP
