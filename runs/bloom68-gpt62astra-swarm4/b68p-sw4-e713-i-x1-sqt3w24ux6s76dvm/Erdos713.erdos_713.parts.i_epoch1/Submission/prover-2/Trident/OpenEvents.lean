import Submission.Trident.OpenBase

/-! Forbidden events in the independent block sample. -/
namespace Trident.OpenTriple
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V]
abbrev Avail (G : SimpleGraph V) (k : ℕ) := ↥(blocks G k)

/-- The point at index `i` of a potential sample. -/
abbrev loc {G : SimpleGraph V} {k : ℕ} (e : Avail G k) (i : Fin 3) : V := e.val.2 i

lemma good_avail {G : SimpleGraph V} {k : ℕ} (e : Avail G k) : IsBlock G k e.val :=
  (mem_filter.mp e.property).2

noncomputable def event1 (G : SimpleGraph V) (k : ℕ) : Finset (Avail G k) :=
  univ.filter (fun e => ∃ i j, G.Adj (loc e i) (loc e j))

/-- Events at two distinct block indices (ordered). The first two leaves in a common-line
witness are in the first block. The opposite orientation is checked by a different pair of indices. -/
noncomputable def event2 (G : SimpleGraph V) (k : ℕ) : Finset (Avail G k × Avail G k) :=
  univ.filter fun q => (∃ i j, loc q.1 i = loc q.2 j ∨ G.Adj (loc q.1 i) (loc q.2 j) ∨
    (loc q.1 i,loc q.2 j) ∈ badPairs G k) ∨ (∃ i j h, i ≠ j ∧
      ∃ l : V, G.Adj (loc q.1 i) l ∧ G.Adj (loc q.1 j) l ∧ G.Adj (loc q.2 h) l)

/-- A common line at three different block indices. Requiring the first pair to be good
costs nothing upon avoiding `event2`, and bounds the number of possible line labels. -/
noncomputable def event3 (G : SimpleGraph V) (k : ℕ) : Finset (Avail G k × Avail G k × Avail G k) :=
  univ.filter fun q => ∃ i j h, w G (loc q.1 i) (loc q.2.1 j) = k ∧
      ∃ l : V, G.Adj (loc q.1 i) l ∧ G.Adj (loc q.2.1 j) l ∧ G.Adj (loc q.2.2 h) l
end Trident.OpenTriple
