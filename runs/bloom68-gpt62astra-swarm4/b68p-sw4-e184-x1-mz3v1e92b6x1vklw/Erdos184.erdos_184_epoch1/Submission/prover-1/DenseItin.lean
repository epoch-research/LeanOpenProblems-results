import Submission.DenseTypes

/-!
# Simple itineraries witnessed by client walks

A label adjacency remembers an actual crossing of the given walk. Contracting
same-label steps gives reachability in this graph; taking a path there removes
repeated labels without losing any of the crossing certificates.
-/

open SimpleGraph

namespace EGDense.TripAux

variable {V L : Type*}

section Crossings

variable [Fintype V] {J : SimpleGraph V} {x y : V}

/-- The walk uses an edge of the oriented interface `a,b`, in either direction. -/
def Uses (lab : V → L) (w : J.Walk x y) (a b : L) : Prop :=
  ∃ e ∈ between J lab a b, s(e.1, e.2) ∈ w.edgeSet

theorem Uses.symm {lab : V → L} {w : J.Walk x y} {a b : L} (h : Uses lab w a b) :
    Uses lab w b a := by
  obtain ⟨e, he, hw⟩ := h
  obtain ⟨ha, hb, hadj⟩ := mem_between.mp he
  refine ⟨e.swap, mem_between.mpr ⟨hb, ha, hadj.symm⟩, ?_⟩
  rwa [show s(e.swap.1, e.swap.2) = s(e.1, e.2) from Sym2.eq_swap]

/-- The graph of distinct labels joined by edges of this particular walk. -/
def labelGraph (lab : V → L) (w : J.Walk x y) : SimpleGraph L where
  Adj a b := a ≠ b ∧ Uses lab w a b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

omit [Fintype V] in
private theorem reachable_of_crossings (lab : V → L) (K : SimpleGraph L) (w : J.Walk x y)
    (h : ∀ {u v}, J.Adj u v → s(u,v) ∈ w.edgeSet → lab u ≠ lab v → K.Adj (lab u) (lab v)) :
    K.Reachable (lab x) (lab y) := by
  induction w with
  | nil => exact .rfl
  | @cons u v _ huv w ih =>
    have tail := ih fun adj he ne ↦ h adj (Walk.edgeSet_cons huv w ▸ Set.mem_insert_of_mem _ he) ne
    by_cases heq : lab u = lab v
    · rwa [heq]
    · exact (h huv (by simp) heq).reachable.trans tail

/-- There is a simple label path even if the two endpoint labels coincide. -/
theorem exists_itinerary (lab : V → L) (w : J.Walk x y) :
    ∃ q : (labelGraph lab w).Walk (lab x) (lab y), q.IsPath := by
  apply Reachable.exists_isPath
  apply reachable_of_crossings
  intro u v adj he ne
  exact ⟨ne, (u,v), mem_between.mpr ⟨rfl,rfl,adj⟩, he⟩

end Crossings

/-- Realize the darts by physical port pairs with the specified labels. The
section labels are exactly the support of the itinerary (including both ends). -/
theorem realize_sections {K : SimpleGraph L} (lab : V → L) (port : K.Dart → V × V)
    (hport : ∀ d, lab (port d).1 = d.fst ∧ lab (port d).2 = d.snd)
    {a b : L} (q : K.Walk a b) {x y : V} (hx : lab x = a) (hy : lab y = b) :
    (∀ e ∈ sections x y (q.darts.map port), lab e.1 = lab e.2) ∧
    (sections x y (q.darts.map port)).map (fun e ↦ lab e.1) = q.support := by
  induction q generalizing x y with
  | nil => simp [sections, hx, hy]
  | @cons a c b h q ih =>
    let d : K.Dart := ⟨(a,c),h⟩
    have hl : lab (port d).1 = a := (hport d).1
    have hr : lab (port d).2 = c := (hport d).2
    have H := ih hr hy
    constructor
    · intro e he
      change e ∈ (x,(port d).1) :: sections (port d).2 y (q.darts.map port) at he
      rcases List.mem_cons.mp he with rfl | hmem
      · exact hx.trans hl.symm
      · exact H.1 e hmem
    · change lab x :: (sections (port d).2 y (q.darts.map port)).map _ = a :: q.support
      rw [hx, H.2]

end EGDense.TripAux
