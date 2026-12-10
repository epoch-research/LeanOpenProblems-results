import Submission.UniformPathOrientation

/-!
# Concrete length-three and length-four path tokens

These templates expose their exact source-edge and fresh-spoke footprints, their
internal label sets, and the local simplicity/adjacency conditions used by the
owned-spoke absorption routines. They do not choose spokes or assume any global
terminal/internal role separation.
-/

namespace ShortTokenPaths

open SimpleGraph UniformCycleLift

variable {V : Type*} {G : SimpleGraph V}

/-- Two fresh spokes enclosing one original source edge. -/
def three (a u v b : V) : Fin (3 + 1) → V := ![a, u, v, b]

/-- Two fresh spokes enclosing one paired original source star. -/
def four (a u c v b : V) : Fin (4 + 1) → V := ![a, u, c, v, b]

@[simp] theorem three_zero (a u v b : V) : three a u v b 0 = a := rfl
@[simp] theorem three_last (a u v b : V) : three a u v b (Fin.last 3) = b := rfl
@[simp] theorem four_zero (a u c v b : V) : four a u c v b 0 = a := rfl
@[simp] theorem four_last (a u c v b : V) : four a u c v b (Fin.last 4) = b := rfl

open scoped Classical in
@[simp] theorem three_edges (a u v b : V) :
    tokenEdgeFinset (three a u v b) = {s(a, u), s(u, v), s(v, b)} := by
  simp [tokenEdgeFinset, Fin.univ_succ, three]

open scoped Classical in
@[simp] theorem four_edges (a u c v b : V) :
    tokenEdgeFinset (four a u c v b) = {s(a, u), s(u, c), s(c, v), s(v, b)} := by
  simp [tokenEdgeFinset, Fin.univ_succ, four]

open scoped Classical in
@[simp] theorem three_interior (a u v b : V) :
    tokenInteriorFinset (three a u v b) = {u, v} := by
  rw [tokenInteriorFinset, show Finset.Ioo (0 : Fin 4) (Fin.last 3) = {1, 2} by decide]
  simp [three]

open scoped Classical in
@[simp] theorem four_interior (a u c v b : V) :
    tokenInteriorFinset (four a u c v b) = {u, c, v} := by
  rw [tokenInteriorFinset, show Finset.Ioo (0 : Fin 5) (Fin.last 4) = {1, 2, 3} by decide]
  simp [four]

open scoped Classical in
/-- The two chosen terminals avoid the new internal vertices and each other. -/
theorem three_injective {a u v b : V} (huv : u ≠ v) (hab : a ≠ b)
    (ha : a ∉ ({u, v} : Finset V)) (hb : b ∉ ({u, v} : Finset V)) :
    Function.Injective (three a u v b) := by
  intro i j hij
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  fin_cases i <;> fin_cases j <;> simp_all [three]

open scoped Classical in
/-- A paired star has distinct heads and a distinct center; the fresh terminals
avoid all three internal vertices and each other. -/
theorem four_injective {a u c v b : V} (huc : u ≠ c) (hcv : c ≠ v) (huv : u ≠ v)
    (hab : a ≠ b) (ha : a ∉ ({u, c, v} : Finset V))
    (hb : b ∉ ({u, c, v} : Finset V)) :
    Function.Injective (four a u c v b) := by
  intro i j hij
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  fin_cases i <;> fin_cases j <;> simp_all [four]

theorem three_adj {a u v b : V} (hau : G.Adj a u) (huv : G.Adj u v)
    (hvb : G.Adj v b) :
    ∀ j : Fin 3, G.Adj (three a u v b j.castSucc) (three a u v b j.succ) := by
  intro j
  fin_cases j <;> simpa [three]

theorem four_adj {a u c v b : V} (hau : G.Adj a u) (huc : G.Adj u c)
    (hcv : G.Adj c v) (hvb : G.Adj v b) :
    ∀ j : Fin 4, G.Adj (four a u c v b j.castSucc) (four a u c v b j.succ) := by
  intro j
  fin_cases j <;> simpa [four]

open scoped Classical in
/-- Source and fresh-bank edges together are exactly the length-three token. -/
theorem three_source_spokes (a u v b : V) :
    tokenEdgeFinset (three a u v b) = {s(u, v)} ∪ {s(a, u), s(v, b)} := by
  ext e
  simp only [three_edges, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
  tauto

open scoped Classical in
/-- Source and fresh-bank edges together are exactly the length-four token. -/
theorem four_source_spokes (a u c v b : V) :
    tokenEdgeFinset (four a u c v b) = {s(u, c), s(c, v)} ∪ {s(a, u), s(v, b)} := by
  ext e
  simp only [four_edges, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
  tauto

open scoped Classical in
/-- In a simple token the middle source cannot coincide with either spoke. -/
theorem three_source_disjoint_spokes {a u v b : V}
    (hp : Function.Injective (three a u v b)) :
    Disjoint ({s(u, v)} : Finset (Sym2 V)) {s(a, u), s(v, b)} := by
  let f : Fin 3 → Sym2 V := fun j => s(three a u v b j.castSucc, three a u v b j.succ)
  have h := (Finset.disjoint_image (f := f) (token_edges_injective hp)).mpr
    (show Disjoint ({1} : Finset (Fin 3)) {0, 2} by decide)
  simpa [f, three] using h

open scoped Classical in
/-- Both source-star edges are distinct from both fresh spokes. -/
theorem four_source_disjoint_spokes {a u c v b : V}
    (hp : Function.Injective (four a u c v b)) :
    Disjoint ({s(u, c), s(c, v)} : Finset (Sym2 V)) {s(a, u), s(v, b)} := by
  let f : Fin 4 → Sym2 V := fun j => s(four a u c v b j.castSucc, four a u c v b j.succ)
  have h := (Finset.disjoint_image (f := f) (token_edges_injective hp)).mpr
    (show Disjoint ({1, 2} : Finset (Fin 4)) {0, 3} by decide)
  simpa [f, four] using h

open scoped Classical in
/-- Every token edge is new when its source edge and both spokes are new. -/
theorem three_fresh {a u v b : V} {used : Finset (Sym2 V)}
    (hau : s(a, u) ∉ used) (huv : s(u, v) ∉ used) (hvb : s(v, b) ∉ used) :
    Disjoint (tokenEdgeFinset (three a u v b)) used := by
  rw [three_edges]
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
  exact ⟨hau, huv, hvb⟩

open scoped Classical in
/-- Every token edge is new when both source-star edges and both spokes are new. -/
theorem four_fresh {a u c v b : V} {used : Finset (Sym2 V)}
    (hau : s(a, u) ∉ used) (huc : s(u, c) ∉ used)
    (hcv : s(c, v) ∉ used) (hvb : s(v, b) ∉ used) :
    Disjoint (tokenEdgeFinset (four a u c v b)) used := by
  rw [four_edges]
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
  exact ⟨hau, huc, hcv, hvb⟩

open scoped Classical in
/-- Complete local validity certificate for one source-edge token. -/
theorem three_valid {a u v b : V} (hau : G.Adj a u) (huv : G.Adj u v)
    (hvb : G.Adj v b) (hab : a ≠ b)
    (ha : a ∉ ({u, v} : Finset V)) (hb : b ∉ ({u, v} : Finset V)) :
    Function.Injective (three a u v b) ∧
    (∀ j : Fin 3, G.Adj (three a u v b j.castSucc) (three a u v b j.succ)) ∧
    tokenEdgeFinset (three a u v b) = {s(u, v)} ∪ {s(a, u), s(v, b)} ∧
    tokenInteriorFinset (three a u v b) = {u, v} ∧
    (tokenEdgeFinset (three a u v b)).card = 3 := by
  have hp := three_injective huv.ne hab ha hb
  exact ⟨hp, three_adj hau huv hvb, three_source_spokes _ _ _ _,
    three_interior _ _ _ _, tokenEdgeFinset_card hp⟩

open scoped Classical in
/-- Complete local validity certificate for one paired-star token. -/
theorem four_valid {a u c v b : V} (hau : G.Adj a u) (huc : G.Adj u c)
    (hcv : G.Adj c v) (hvb : G.Adj v b) (huv : u ≠ v) (hab : a ≠ b)
    (ha : a ∉ ({u, c, v} : Finset V)) (hb : b ∉ ({u, c, v} : Finset V)) :
    Function.Injective (four a u c v b) ∧
    (∀ j : Fin 4, G.Adj (four a u c v b j.castSucc) (four a u c v b j.succ)) ∧
    tokenEdgeFinset (four a u c v b) = {s(u, c), s(c, v)} ∪ {s(a, u), s(v, b)} ∧
    tokenInteriorFinset (four a u c v b) = {u, c, v} ∧
    (tokenEdgeFinset (four a u c v b)).card = 4 := by
  have hp := four_injective huc.ne hcv.ne huv hab ha hb
  exact ⟨hp, four_adj hau huc hcv hvb, four_source_spokes _ _ _ _ _,
    four_interior _ _ _ _ _, tokenEdgeFinset_card hp⟩

end ShortTokenPaths
