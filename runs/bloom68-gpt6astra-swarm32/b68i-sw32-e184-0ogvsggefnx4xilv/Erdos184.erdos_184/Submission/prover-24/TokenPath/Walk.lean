import Submission.TokenPath.Basic
import Mathlib.Data.List.ChainOfFn

/-!
# A stored indexed path as a Mathlib walk

The walk has exactly the stored sequence as its support and exactly the stored
consecutive edges as its edge list. This is an optional interface for terminal
cleanup; it introduces no assumption about how the tokens were produced.
-/

namespace TokenPath.PathData

variable {V : Type*} {T : Type*} {G : SimpleGraph V} {l : ℕ}
variable (D : TokenPath.PathData G T l)

private theorem support_ne_nil (t : T) : List.ofFn (D.path t) ≠ [] := by simp

private theorem support_isChain (t : T) : (List.ofFn (D.path t)).IsChain G.Adj := by
  apply List.isChain_ofFn.mpr
  intro i hi
  exact D.adjacent t ⟨i, by omega⟩

private theorem support_head (t : T) :
    (List.ofFn (D.path t)).head (D.support_ne_nil t) = D.path t 0 := by
  rw [List.head_ofFn]
  rfl

private theorem support_last (t : T) :
    (List.ofFn (D.path t)).getLast (D.support_ne_nil t) = D.path t (Fin.last l) :=
  List.getLast_ofFn_succ _

/-- The genuine walk represented by a stored token, with its original endpoints. -/
def walk (t : T) : G.Walk (D.path t 0) (D.path t (Fin.last l)) :=
  (SimpleGraph.Walk.ofSupport (List.ofFn (D.path t)) (D.support_ne_nil t)
    (D.support_isChain t)).copy (D.support_head t) (D.support_last t)

@[simp] theorem walk_support (t : T) : (D.walk t).support = List.ofFn (D.path t) := by
  unfold walk
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]

@[simp] theorem walk_length (t : T) : (D.walk t).length = l := by
  unfold walk
  rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_ofSupport, List.length_ofFn]
  omega

/-- Simplicity is inherited from the token's injective vertex sequence. -/
theorem walk_isPath (t : T) : (D.walk t).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, D.walk_support, List.nodup_ofFn]
  exact D.injective t

/-- Random access to the walk agrees with the original indexed metadata. -/
theorem walk_getVert (t : T) (j : Fin (l + 1)) : (D.walk t).getVert j.val = D.path t j := by
  rw [SimpleGraph.Walk.getVert_eq_support_getElem _ (by rw [D.walk_length]; omega)]
  simp only [D.walk_support, List.getElem_ofFn]

/-- Even the ordered edge list is the one specified by the stored path. -/
theorem walk_edges (t : T) : (D.walk t).edges = List.ofFn (D.edge t) := by
  apply List.ext_getElem
  · simp only [SimpleGraph.Walk.length_edges, D.walk_length, List.length_ofFn]
  · intro i hi hi'
    have hil : i < l := by simpa using hi
    rw [SimpleGraph.Walk.getElem_edges, List.getElem_ofFn]
    change s((D.walk t).getVert (⟨i, hil⟩ : Fin l).castSucc.val,
      (D.walk t).getVert (⟨i, hil⟩ : Fin l).succ.val) = _
    rw [D.walk_getVert, D.walk_getVert]
    rfl

open scoped Classical in
/-- Exact equality with the immutable finite resource footprint. -/
@[simp] theorem walk_edges_toFinset [DecidableEq V] (t : T) : (D.walk t).edges.toFinset = D.resources t := by
  ext e
  simp only [D.walk_edges, List.mem_toFinset, List.mem_ofFn, D.mem_resources]

/-- Deleting the first and last support positions leaves exactly the interior sequence. -/
theorem walk_internals (t : T) : (D.walk t).support.tail.dropLast =
    List.ofFn (fun j : Fin (l - 1) => D.path t (interiorIndex j)) := by
  apply List.ext_getElem
  · simp only [List.length_dropLast, List.length_tail, SimpleGraph.Walk.length_support,
      D.walk_length, List.length_ofFn, Nat.add_sub_cancel]
  · intro i hi hi'
    simp only [List.getElem_dropLast, List.getElem_tail, D.walk_support, List.getElem_ofFn]
    rfl

open scoped Classical in
/-- Exact finite-set identity for the walk's internal vertices. -/
@[simp] theorem walk_internals_toFinset [DecidableEq V] (t : T) :
    (D.walk t).support.tail.dropLast.toFinset = D.labels t := by
  ext x
  simp only [D.walk_internals, List.mem_toFinset, List.mem_ofFn, D.mem_labels_offset]

/-- Exact support membership, useful when identifying internal vertices. -/
theorem mem_walk_support (t : T) (x : V) :
    x ∈ (D.walk t).support ↔ ∃ j : Fin (l + 1), D.path t j = x := by
  rw [D.walk_support, List.mem_ofFn]

/-- Internal walk vertices, excluding its two original endpoints, are exactly its labels. -/
theorem mem_labels_iff_mem_walk_support (t : T) (x : V) :
    x ∈ D.labels t ↔ x ∈ (D.walk t).support ∧
      x ≠ D.path t 0 ∧ x ≠ D.path t (Fin.last l) := by
  constructor
  · intro hx
    obtain ⟨j, _, _, hj⟩ := (D.mem_labels t x).mp hx
    refine ⟨(D.mem_walk_support t x).mpr ⟨j, hj⟩, ?_, ?_⟩
    · rintro rfl
      exact D.first_notMem_labels t hx
    · rintro rfl
      exact D.last_notMem_labels t hx
  · rintro ⟨hx, hx0, hxl⟩
    obtain ⟨j, rfl⟩ := (D.mem_walk_support t x).mp hx
    refine (D.mem_labels t _).mpr ⟨j, ?_, ?_, rfl⟩
    · by_contra h
      have hj : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact hx0 (congrArg (D.path t) hj)
    · by_contra h
      have hj : j = Fin.last l := Fin.ext (by simp only [Fin.val_last]; omega)
      exact hxl (congrArg (D.path t) hj)

/-- Convenient one-directional form for terminal cleanup. -/
theorem walk_internal_mem_labels (t : T) {x : V} (hx : x ∈ (D.walk t).support)
    (hx0 : x ≠ D.path t 0) (hxl : x ≠ D.path t (Fin.last l)) : x ∈ D.labels t :=
  (D.mem_labels_iff_mem_walk_support t x).mpr ⟨hx, hx0, hxl⟩

end TokenPath.PathData
