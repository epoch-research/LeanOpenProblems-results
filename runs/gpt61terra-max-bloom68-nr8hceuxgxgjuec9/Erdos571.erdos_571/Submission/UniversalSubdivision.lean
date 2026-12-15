import Submission.DensificationGraph
import Submission.UniversalOrbitArithmetic

/-!
# Private-path subdivision with side apices

The length is written as `d+1`, so `d` is the number of private interior
vertices per original edge.  `U` is the set of old nonroots.  Edges are
oriented from the false to the true side of the supplied two-colouring; for
a proper colouring this labels each old undirected edge exactly once.

The generic construction permits an arbitrary apex type; `Q` specializes it
to exactly the occupied nonroot sides, while `J` has both apices.  All graph
copies below are non-induced.  No extremal upper-transfer theorem is assumed.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571UniversalSubdivision

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- An old undirected edge, oriented from false to true. -/
abbrev Edge (F : SimpleGraph W) (c : W → Bool) :=
  {xy : W × W // F.Adj xy.1 xy.2 ∧ c xy.1 = false ∧ c xy.2 = true}

def left {F : SimpleGraph W} {c : W → Bool} (e : Edge F c) : W := e.val.1
def right {F : SimpleGraph W} {c : W → Bool} (e : Edge F c) : W := e.val.2

@[simp] theorem edge_adj {F : SimpleGraph W} {c : W → Bool} (e : Edge F c) :
    F.Adj (left e) (right e) := e.property.1
@[simp] theorem edge_left_color {F : SimpleGraph W} {c : W → Bool} (e : Edge F c) :
    c (left e) = false := e.property.2.1
@[simp] theorem edge_right_color {F : SimpleGraph W} {c : W → Bool} (e : Edge F c) :
    c (right e) = true := e.property.2.2

def oldEdge {F : SimpleGraph W} {c : W → Bool} (e : Edge F c) : Sym2 W :=
  s(left e, right e)

theorem oldEdge_injective (F : SimpleGraph W) (c : W → Bool) :
    Function.Injective (oldEdge (F := F) (c := c)) := by
  intro e f h
  simp only [oldEdge, Sym2.eq_iff] at h
  rcases h with h | h
  · apply Subtype.ext
    exact Prod.ext h.1 h.2
  · have hc : c (left e) = c (right f) := congrArg c h.1
    simp at hc

/-- Every old edge is labelled once if the given colouring is proper. -/
theorem edgeFinset_eq_labels (F : SimpleGraph W) (c : W → Bool)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    F.edgeFinset = (univ : Finset (Edge F c)).image oldEdge := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_image, mem_univ,
      true_and]
    constructor
    · intro h
      have hh := hc h
      cases hx : c x <;> cases hy : c y
      · simp_all
      · exact ⟨⟨(x,y), h, hx, hy⟩, rfl⟩
      · refine ⟨⟨(y,x), h.symm, hy, hx⟩, ?_⟩
        exact Sym2.eq_swap
      · simp_all
    · rintro ⟨z, hz⟩
      have h : F.Adj (left z) (right z) := edge_adj z
      have h' : s(left z, right z) = s(x,y) := hz
      rw [Sym2.eq_iff] at h'
      rcases h' with h' | h'
      · simpa [h'.1, h'.2] using h
      · simpa [h'.1, h'.2] using h.symm

@[simp] theorem card_edge (F : SimpleGraph W) (c : W → Bool)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    Fintype.card (Edge F c) = F.edgeFinset.card := by
  rw [edgeFinset_eq_labels F c hc, Finset.card_image_of_injective _ (oldEdge_injective F c)]
  simp

/-- Vertices: old vertices, a private chain for each oriented old edge, and
an arbitrary apex type. -/
abbrev Vertex (F : SimpleGraph W) (c : W → Bool) (d : ℕ) (A : Type*) :=
  W ⊕ ((Edge F c × Fin d) ⊕ A)

def old {F : SimpleGraph W} {c : W → Bool} {d : ℕ} {A : Type*} (w : W) :
    Vertex F c d A := .inl w

def mid {F : SimpleGraph W} {c : W → Bool} {d : ℕ} {A : Type*}
    (e : Edge F c) (j : Fin d) : Vertex F c d A := .inr (.inl (e,j))

def apex {F : SimpleGraph W} {c : W → Bool} {d : ℕ} {A : Type*} (a : A) :
    Vertex F c d A := .inr (.inr a)

/-- Position `0` is the false endpoint, position `d+1` the true endpoint,
and positions `1,...,d` are the private subdivision vertices. -/
noncomputable def pathAt {F : SimpleGraph W} {c : W → Bool} {d : ℕ} {A : Type*}
    (e : Edge F c) (i : Fin (d+2)) : Vertex F c d A :=
  if h0 : i.val = 0 then old (left e)
  else if hlast : i.val = d+1 then old (right e)
  else mid e ⟨i.val-1, by have := i.isLt; omega⟩

@[simp] theorem pathAt_zero {F : SimpleGraph W} {c : W → Bool} {d : ℕ} {A : Type*}
    (e : Edge F c) : pathAt (d := d) (A := A) e ⟨0, by omega⟩ = old (left e) := by
  simp [pathAt]

@[simp] theorem pathAt_last {F : SimpleGraph W} {c : W → Bool} {d : ℕ} {A : Type*}
    (e : Edge F c) : pathAt (d := d) (A := A) e ⟨d+1, by omega⟩ = old (right e) := by
  simp [pathAt]

@[simp] theorem pathAt_mid {F : SimpleGraph W} {c : W → Bool} {d : ℕ} {A : Type*}
    (e : Edge F c) (j : Fin d) :
    pathAt (d := d) (A := A) e ⟨j.val+1, by have := j.isLt; omega⟩ = mid e j := by
  simp only [pathAt, Fin.val_mk]
  have h0 : j.val+1 ≠ 0 := by omega
  have hl : j.val+1 ≠ d+1 := by have := j.isLt; omega
  have hj : j.val ≠ d := by have := j.isLt; omega
  simp [h0, hl, hj]

/-- Each individual subdividing path has distinct vertices. -/
theorem pathAt_injective {F : SimpleGraph W} {c : W → Bool} {d : ℕ} {A : Type*}
    (e : Edge F c) : Function.Injective (pathAt (d := d) (A := A) e) := by
  intro i j hij
  have hne : left e ≠ right e := (edge_adj e).ne
  unfold pathAt at hij
  split_ifs at hij with hi0 hil hj0 hjl <;>
    simp only [old, mid, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      Prod.mk.injEq, true_and, Fin.ext_iff, Fin.val_mk, hne, Ne.symm hne] at hij
  all_goals apply Fin.ext <;> omega

/-- Path segment labelled by its original edge and its initial position. -/
noncomputable def segment {F : SimpleGraph W} {c : W → Bool} {d : ℕ} {A : Type*}
    (z : Edge F c × Fin (d+1)) : Sym2 (Vertex F c d A) :=
  s(pathAt z.1 (Fin.castSucc z.2), pathAt z.1 (Fin.succ z.2))

/-- Each nonroot has exactly one apex edge, independently of its side. -/
noncomputable def apexEdge {F : SimpleGraph W} {c : W → Bool} {d : ℕ} {A : Type*}
    {U : Finset W} (af : ↥U → A) (u : ↥U) : Sym2 (Vertex F c d A) :=
  s(old u.val, apex (af u))

/-- The full set of edge labels, including one apex edge for every old nonroot. -/
abbrev Label (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ) :=
  (Edge F c × Fin (d+1)) ⊕ ↥U

noncomputable def edgeOf {F : SimpleGraph W} {c : W → Bool} {d : ℕ} {A : Type*}
    {U : Finset W} (af : ↥U → A) : Label F c U d → Sym2 (Vertex F c d A)
  | .inl z => segment z
  | .inr u => apexEdge af u

/-- The simple graph whose edges are precisely these path and apex edges. -/
noncomputable def graph (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (A : Type*) (af : ↥U → A) : SimpleGraph (Vertex F c d A) :=
  SimpleGraph.fromEdgeSet (Set.range (edgeOf af))

/-- The nonroots are exactly the old nonroots and all private interiors. -/
noncomputable def nonroots (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (A : Type*) [Fintype A] [DecidableEq A] : Finset (Vertex F c d A) :=
  U.disjSum ((univ : Finset (Edge F c × Fin d)).disjSum ∅)

@[simp] theorem old_mem_nonroots (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (A : Type*) [Fintype A] [DecidableEq A] (w : W) :
    old (F := F) (c := c) (d := d) (A := A) w ∈ nonroots F c U d A ↔ w ∈ U := by
  simp [old, nonroots]

@[simp] theorem mid_mem_nonroots (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (A : Type*) [Fintype A] [DecidableEq A] (e : Edge F c) (j : Fin d) :
    mid (A := A) e j ∈ nonroots F c U d A := by
  simp [mid, nonroots]

@[simp] theorem apex_not_mem_nonroots (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (A : Type*) [Fintype A] [DecidableEq A] (a : A) :
    apex (F := F) (c := c) (d := d) a ∉ nonroots F c U d A := by
  simp [apex, nonroots]

/-- Exact nonroot count: `a + d*b`, where `d=k-1`. -/
theorem nonroots_card (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (A : Type*) [Fintype A] [DecidableEq A]
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    (nonroots F c U d A).card = U.card + d * F.edgeFinset.card := by
  simp [nonroots, Fintype.card_prod, card_edge F c hc, Nat.mul_comm]

/-- A side is represented by a fresh root iff an old nonroot has that side. -/
abbrev Occupied (c : W → Bool) (U : Finset W) := {b : Bool // ∃ w ∈ U, c w = b}

noncomputable def occupiedApex (c : W → Bool) (U : Finset W) (u : ↥U) : Occupied c U :=
  ⟨c u.val, u.val, u.property, rfl⟩

/-- The rooted operation from the note, with `d+1` edges per private path. -/
noncomputable def Q (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ) :
    SimpleGraph (Vertex F c d (Occupied c U)) :=
  graph F c U d (Occupied c U) (occupiedApex c U)

/-- Ordinary two-apex subdivision: both apices are present and all old
vertices are attached to their own side's apex. -/
noncomputable def J (F : SimpleGraph W) (c : W → Bool) (d : ℕ) :
    SimpleGraph (Vertex F c d Bool) :=
  graph F c univ d Bool (fun u => c u.val)


section Edges

variable {F : SimpleGraph W} {c : W → Bool} {U : Finset W} {d : ℕ} {A : Type*}

/-- Interior vertices carry their old-edge label, with no ambiguity. -/
theorem pathAt_eq_mid_edge (e f : Edge F c) (i : Fin (d+2)) (j : Fin d)
    (h : pathAt (A := A) e i = mid f j) : e = f := by
  unfold pathAt at h
  split_ifs at h <;> simp_all [old, mid]

/-- Paths never meet the apex vertices. -/
theorem pathAt_ne_apex (e : Edge F c) (i : Fin (d+2)) (a : A) :
    pathAt e i ≠ apex a := by
  unfold pathAt
  split_ifs <;> simp [old, mid, apex]

/-- Every segment contains one of its own private interior vertices if the
path has positive subdivision depth. -/
theorem segment_has_mid (e : Edge F c) (i : Fin (d+1)) (hd : 0 < d) :
    ∃ j : Fin d, mid (A := A) e j ∈ segment (e,i) := by
  by_cases hi : i.val = 0
  · let j : Fin d := ⟨0, hd⟩
    refine ⟨j, ?_⟩
    have hpos : (Fin.succ i : Fin (d+2)) = ⟨j.val+1, by have := j.isLt; omega⟩ := by
      apply Fin.ext
      simp [j, hi]
    rw [segment, Sym2.mem_iff]
    right
    rw [hpos, pathAt_mid]
  · let j : Fin d := ⟨i.val-1, by have := i.isLt; omega⟩
    refine ⟨j, ?_⟩
    have hpos : (Fin.castSucc i : Fin (d+2)) = ⟨j.val+1, by have := j.isLt; omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_castSucc, Fin.val_mk, j]
      omega
    rw [segment, Sym2.mem_iff]
    left
    rw [hpos, pathAt_mid]

/-- If an interior vertex lies on a segment, its label is that segment's
old edge. -/
theorem mid_mem_segment_edge (e f : Edge F c) (j : Fin d) (i : Fin (d+1))
    (h : mid (A := A) e j ∈ segment (f,i)) : e = f := by
  rw [segment, Sym2.mem_iff] at h
  rcases h with h | h
  · exact (pathAt_eq_mid_edge f e _ j h.symm).symm
  · exact (pathAt_eq_mid_edge f e _ j h.symm).symm

/-- In the unsubdivided case the single segment is the original edge. -/
theorem segment_zero (e : Edge F c) (i : Fin 1) :
    segment (A := A) (d := 0) (e,i) = Sym2.map (old (F := F) (c := c) (d := 0) (A := A)) (oldEdge e) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [segment, oldEdge, pathAt, Fin.succ, Fin.castSucc]

/-- No two labels describe the same path segment, including length one. -/
theorem segment_injective :
    Function.Injective (segment (F := F) (c := c) (d := d) (A := A)) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  have hef : e = f := by
    cases d with
    | zero =>
      rw [segment_zero, segment_zero] at h
      have h' := (Sym2.map.injective (show Function.Injective
        (old (F := F) (c := c) (d := 0) (A := A)) from Sum.inl_injective)) h
      exact oldEdge_injective F c h'
    | succ d =>
      obtain ⟨z, hz⟩ := segment_has_mid (A := A) e i (by omega)
      rw [h] at hz
      exact mid_mem_segment_edge e f z j hz
  subst f
  have hs : Sym2.map (pathAt (d := d) (A := A) e)
      s(Fin.castSucc i, Fin.succ i) =
      Sym2.map (pathAt (d := d) (A := A) e)
      s(Fin.castSucc j, Fin.succ j) := h
  have hs' := (Sym2.map.injective (pathAt_injective (A := A) e)) hs
  rw [Sym2.eq_iff] at hs'
  have hij : i = j := by
    rcases hs' with hh | hh
    · apply Fin.ext
      have := congrArg Fin.val hh.1
      simpa using this
    · have h1 := congrArg Fin.val hh.1
      have h2 := congrArg Fin.val hh.2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
  exact Prod.ext rfl hij

/-- An apex edge is determined by its old endpoint, even when apices are
shared by many nonroots. -/
theorem apexEdge_injective (af : ↥U → A) :
    Function.Injective (apexEdge (F := F) (c := c) (d := d) af) := by
  intro u v h
  simp only [apexEdge, Sym2.eq_iff, old, apex, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl, and_false, false_and, or_false] at h
  exact Subtype.ext h.1

theorem segment_ne_apexEdge (af : ↥U → A) (z : Edge F c × Fin (d+1)) (u : ↥U) :
    segment (A := A) z ≠ apexEdge (d := d) af u := by
  intro h
  have hm : apex (F := F) (c := c) (d := d) (af u) ∈ segment z := by
    rw [h]
    simp [apexEdge]
  rcases z with ⟨e,i⟩
  rw [segment, Sym2.mem_iff] at hm
  rcases hm with h | h
  · exact pathAt_ne_apex e _ (af u) h.symm
  · exact pathAt_ne_apex e _ (af u) h.symm

theorem edgeOf_injective (af : ↥U → A) : Function.Injective
    (edgeOf (F := F) (c := c) (d := d) af) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (segment_injective h)
    | inr y => exact (segment_ne_apexEdge af x y h).elim
  | inr x =>
    cases y with
    | inl y => exact (segment_ne_apexEdge af y x h.symm).elim
    | inr y => exact congrArg Sum.inr (apexEdge_injective af h)

theorem edgeOf_not_diag (af : ↥U → A) (z : Label F c U d) :
    edgeOf (d := d) af z ∉ Sym2.diagSet := by
  cases z with
  | inl z =>
    rcases z with ⟨e,i⟩
    simp only [edgeOf, segment, Sym2.diagSet, Set.mem_setOf_eq, Sym2.mk_isDiag_iff]
    intro h
    have hh := pathAt_injective (A := A) e h
    have hv := congrArg Fin.val hh
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  | inr u => simp [edgeOf, apexEdge, Sym2.diagSet, old, apex]

theorem edgeOf_mem (af : ↥U → A) (z : Label F c U d) :
    edgeOf (d := d) af z ∈ (graph F c U d A af).edgeSet := by
  rw [graph, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨⟨z, rfl⟩, edgeOf_not_diag af z⟩

/-- Every displayed path segment is an actual edge. -/
theorem adjacent_segment (af : ↥U → A) (e : Edge F c) (i : Fin (d+1)) :
    (graph F c U d A af).Adj (pathAt e (Fin.castSucc i)) (pathAt e (Fin.succ i)) := by
  apply (graph F c U d A af).mem_edgeSet.mp
  exact edgeOf_mem af (.inl (e,i))

/-- Every old nonroot is adjacent to its designated apex. -/
theorem adjacent_apex (af : ↥U → A) (u : ↥U) :
    (graph F c U d A af).Adj (old u.val) (apex (af u)) := by
  apply (graph F c U d A af).mem_edgeSet.mp
  exact edgeOf_mem af (.inr u)

/-- There are no hidden edges in the construction. -/
theorem edgeFinset_eq (af : ↥U → A) [Fintype A] [DecidableEq A] :
    (graph F c U d A af).edgeFinset =
      (univ : Finset (Label F c U d)).image (edgeOf (d := d) af) := by
  classical
  ext e
  rw [SimpleGraph.mem_edgeFinset, graph, SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Set.mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, rfl⟩, _⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, rfl⟩, edgeOf_not_diag af i⟩

/-- Exact edge count `a+(d+1)b`, without any assumption on the roots. -/
theorem edge_card (af : ↥U → A) [Fintype A] [DecidableEq A]
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    (graph F c U d A af).edgeFinset.card = U.card + (d+1)*F.edgeFinset.card := by
  rw [edgeFinset_eq af, Finset.card_image_of_injective _ (edgeOf_injective af)]
  simp [Label, Fintype.card_sum, Fintype.card_prod, card_edge F c hc, Nat.mul_comm, Nat.add_comm]

end Edges


section Structural

variable {F : SimpleGraph W} {c : W → Bool} {U : Finset W} {d : ℕ} {A : Type*}

/-- Adjacency consists of, and only of, the explicitly labelled edges. -/
theorem graph_adj_iff (af : ↥U → A) (x y : Vertex F c d A) :
    (graph F c U d A af).Adj x y ↔ ∃ z, edgeOf (d := d) af z = s(x,y) := by
  rw [← SimpleGraph.mem_edgeSet, graph, SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · rintro ⟨⟨z,hz⟩, _⟩
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    refine ⟨⟨z,hz⟩, ?_⟩
    rw [← hz]
    exact edgeOf_not_diag af z

/-- The parity of a natural number as a Boolean. -/
def parity (n : ℕ) : Bool := decide (n % 2 = 1)

@[simp] theorem parity_zero : parity 0 = false := by simp [parity]

theorem parity_succ_ne (n : ℕ) : parity n ≠ parity (n+1) := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h
  · have hn : n % 2 ≠ 1 := by omega
    have hs : (n+1) % 2 = 1 := by omega
    simp [parity, hn, hs]
  · have hs : (n+1) % 2 ≠ 1 := by omega
    simp [parity, h, hs]

/-- For even path length, all old vertices have side false; for odd length,
they retain their old side.  Apices have the opposite side to their old
neighbours. -/
def side (ac : A → Bool) : Vertex F c d A → Bool
  | .inl w => parity (d+1) && c w
  | .inr (.inl (_,j)) => parity (j.val+1)
  | .inr (.inr a) => !(parity (d+1) && ac a)

@[simp] theorem side_old (ac : A → Bool) (w : W) :
    side (F := F) (c := c) (d := d) ac (old w) = (parity (d+1) && c w) := rfl
@[simp] theorem side_mid (ac : A → Bool) (e : Edge F c) (j : Fin d) :
    side (F := F) (c := c) (d := d) ac (mid e j) = parity (j.val+1) := rfl
@[simp] theorem side_apex (ac : A → Bool) (a : A) :
    side (F := F) (c := c) (d := d) ac (apex a) = !(parity (d+1) && ac a) := rfl

/-- Along every private path the colour is exactly position parity. -/
theorem side_pathAt (ac : A → Bool) (e : Edge F c) (i : Fin (d+2)) :
    side ac (pathAt e i) = parity i.val := by
  by_cases h0 : i.val = 0
  · simp [pathAt, h0, side, old, edge_left_color, parity]
  · by_cases hl : i.val = d+1
    · simp [pathAt, h0, hl, side, old, edge_right_color]
    · have hpos : 1 ≤ i.val := by omega
      simp [pathAt, h0, hl, side, mid, Nat.sub_add_cancel hpos]

/-- Explicit proper colouring of the generic construction. -/
theorem side_ne_of_adj (af : ↥U → A) (ac : A → Bool)
    (haf : ∀ u, ac (af u) = c u.val) {x y : Vertex F c d A}
    (hxy : (graph F c U d A af).Adj x y) : side ac x ≠ side ac y := by
  obtain ⟨z,hz⟩ := (graph_adj_iff af x y).mp hxy
  have hlabel : ∀ z : Label F c U d, ∃ a b : Vertex F c d A,
      edgeOf (d := d) af z = s(a,b) ∧ side ac a ≠ side ac b := by
    intro z
    cases z with
    | inl z =>
      rcases z with ⟨e,i⟩
      refine ⟨pathAt e (Fin.castSucc i), pathAt e (Fin.succ i), rfl, ?_⟩
      simp only [side_pathAt, Fin.val_castSucc, Fin.val_succ]
      exact parity_succ_ne i.val
    | inr u =>
      refine ⟨old u.val, apex (af u), rfl, ?_⟩
      simp only [side_old, side_apex, haf]
      cases (parity (d+1) && c u.val) <;> decide
  obtain ⟨a,b,hab,hne⟩ := hlabel z
  rw [hab, Sym2.eq_iff] at hz
  rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hne
  · exact hne.symm

/-- Both `Q` and `J` are bipartite, for every subdivision length, with the
explicit parity colouring. -/
theorem graph_bipartite (af : ↥U → A) (ac : A → Bool)
    (haf : ∀ u, ac (af u) = c u.val) : (graph F c U d A af).IsBipartite := by
  have hb : (graph F c U d A af).IsBipartiteWith
      {x | side ac x = false} {x | side ac x = true} := by
    constructor
    · apply Set.disjoint_left.mpr
      intro x hx hy
      change side ac x = false at hx
      change side ac x = true at hy
      rw [hx] at hy
      contradiction
    · intro x y hxy
      have h := side_ne_of_adj af ac haf hxy
      cases hx : side ac x <;> cases hy : side ac y <;> simp_all
  exact hb.isBipartite

theorem Q_bipartite (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ) :
    (Q F c U d).IsBipartite := by
  exact graph_bipartite (occupiedApex c U) Subtype.val (by intro u; rfl)

theorem J_bipartite (F : SimpleGraph W) (c : W → Bool) (d : ℕ) :
    (J F c d).IsBipartite := by
  exact graph_bipartite (fun u : ↥(univ : Finset W) => c u.val) id (by intro u; rfl)

/-- Every edge of the old graph meets its nonroot set. -/
def RootCover (F : SimpleGraph W) (U : Finset W) : Prop :=
  ∀ ⦃x y⦄, F.Adj x y → x ∈ U ∨ y ∈ U

/-- Each labelled edge meets the new nonroot set.  For positive subdivision
depth this is automatic even without old root-independence. -/
theorem edgeOf_meets_nonroots (af : ↥U → A) [Fintype A] [DecidableEq A]
    (hcover : 0 < d ∨ RootCover F U) (z : Label F c U d) :
    ∃ v ∈ nonroots F c U d A, v ∈ edgeOf (d := d) af z := by
  cases z with
  | inr u =>
    refine ⟨old u.val, (old_mem_nonroots F c U d A u.val).mpr u.property, ?_⟩
    simp [edgeOf, apexEdge]
  | inl z =>
    rcases z with ⟨e,i⟩
    by_cases hd : 0 < d
    · obtain ⟨j,hj⟩ := segment_has_mid (A := A) e i hd
      exact ⟨mid e j, mid_mem_nonroots F c U d A e j, hj⟩
    · have hd0 : d = 0 := by omega
      subst d
      have hcov := hcover.resolve_left (by omega)
      have he := hcov (edge_adj e)
      rw [edgeOf, segment_zero]
      cases he with
      | inl he =>
        refine ⟨old (left e), (old_mem_nonroots F c U 0 A _).mpr he, ?_⟩
        simp [oldEdge]
      | inr he =>
        refine ⟨old (right e), (old_mem_nonroots F c U 0 A _).mpr he, ?_⟩
        simp [oldEdge]

/-- The new roots are independent.  At length one this uses the old
root-independence hypothesis; at larger lengths it is automatic. -/
theorem rootCover_graph (af : ↥U → A) [Fintype A] [DecidableEq A]
    (hcover : 0 < d ∨ RootCover F U) : RootCover (graph F c U d A af)
      (nonroots F c U d A) := by
  intro x y hxy
  obtain ⟨z,hz⟩ := (graph_adj_iff af x y).mp hxy
  obtain ⟨v,hv,he⟩ := edgeOf_meets_nonroots af hcover z
  rw [hz, Sym2.mem_iff] at he
  rcases he with rfl | rfl
  · exact Or.inl hv
  · exact Or.inr hv

theorem Q_rootCover (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (hcover : RootCover F U) : RootCover (Q F c U d)
      (nonroots F c U d (Occupied c U)) :=
  rootCover_graph (occupiedApex c U) (Or.inr hcover)

/-- Full vertex count, including exactly the occupied-side new roots. -/
theorem vertex_card (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    Fintype.card (Vertex F c d (Occupied c U)) =
      Fintype.card W + d*F.edgeFinset.card + Fintype.card (Occupied c U) := by
  simp [Vertex, Fintype.card_sum, Fintype.card_prod, card_edge F c hc,
    Nat.mul_comm, Nat.add_assoc]

/-- The cardinality of new roots is at most two. -/
theorem occupied_card_le_two (c : W → Bool) (U : Finset W) :
    Fintype.card (Occupied c U) ≤ 2 := by
  have h := Fintype.card_le_of_injective (Subtype.val : Occupied c U → Bool) Subtype.val_injective
  simpa using h

/-- The exact pair of numerical counts in the note. -/
theorem Q_counts (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    (nonroots F c U d (Occupied c U)).card = U.card + d*F.edgeFinset.card ∧
    (Q F c U d).edgeFinset.card = U.card + (d+1)*F.edgeFinset.card := by
  exact ⟨nonroots_card F c U d (Occupied c U) hc, edge_card (occupiedApex c U) hc⟩

end Structural


section Connected

variable {F : SimpleGraph W} {c : W → Bool} {U : Finset W} {d : ℕ} {A : Type*}

/-- Each private path, with its two old endpoints, is a graph copy of a
standard path on `d+2` vertices. -/
noncomputable def pathCopy (af : ↥U → A) (e : Edge F c) :
    (SimpleGraph.pathGraph (d+2)).Copy (graph F c U d A af) := by
  refine ⟨⟨pathAt (A := A) e, ?_⟩, pathAt_injective (A := A) e⟩
  intro x y hxy
  rcases SimpleGraph.pathGraph_adj.mp hxy with hxy | hyx
  · let i : Fin (d+1) := ⟨x.val, by have := y.isLt; omega⟩
    have hx : Fin.castSucc i = x := Fin.ext rfl
    have hy : Fin.succ i = y := Fin.ext hxy
    simpa only [hx,hy] using adjacent_segment af e i
  · let i : Fin (d+1) := ⟨y.val, by have := x.isLt; omega⟩
    have hy : Fin.castSucc i = y := Fin.ext rfl
    have hx : Fin.succ i = x := Fin.ext hyx
    simpa only [hy,hx] using (adjacent_segment af e i).symm

theorem path_reachable (af : ↥U → A) (e : Edge F c) (i j : Fin (d+2)) :
    (graph F c U d A af).Reachable (pathAt e i) (pathAt e j) := by
  exact (SimpleGraph.pathGraph_preconnected (d+2) i j).map (pathCopy af e).toHom

/-- Every original edge is replaced by a connecting path. -/
theorem old_adj_reachable (af : ↥U → A)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) {x y : W} (hxy : F.Adj x y) :
    (graph F c U d A af).Reachable (old x) (old y) := by
  have hcol := hc hxy
  cases hx : c x <;> cases hy : c y
  · simp_all
  · let e : Edge F c := ⟨(x,y), hxy, hx, hy⟩
    have h := path_reachable (d := d) af e ⟨0, by omega⟩ ⟨d+1, by omega⟩
    rw [pathAt_zero, pathAt_last] at h
    simpa [left, right, e] using h
  · let e : Edge F c := ⟨(y,x), hxy.symm, hy, hx⟩
    have h := path_reachable (d := d) af e ⟨0, by omega⟩ ⟨d+1, by omega⟩
    rw [pathAt_zero, pathAt_last] at h
    have h' := h.symm
    simpa [left, right, e] using h'
  · simp_all

theorem old_reachable (af : ↥U → A)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) {x y : W} (hxy : F.Reachable x y) :
    (graph F c U d A af).Reachable (old x) (old y) := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h p ih => exact (old_adj_reachable af hc h).trans ih

/-- If every listed apex is attached and the old graph is connected, the
subdivision plus apices is connected. -/
theorem graph_connected (af : ↥U → A)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hconn : F.Connected) (haf : Function.Surjective af) :
    (graph F c U d A af).Connected := by
  obtain ⟨w₀⟩ := hconn.nonempty
  have hreach (v : Vertex F c d A) : (graph F c U d A af).Reachable v (old w₀) := by
    cases v with
    | inl w => exact old_reachable af hc (hconn w w₀)
    | inr z =>
      cases z with
      | inl z =>
        rcases z with ⟨e,j⟩
        have hm := path_reachable (d := d) af e ⟨j.val+1, by have := j.isLt; omega⟩
          ⟨0, by omega⟩
        have hm' : (graph F c U d A af).Reachable (mid e j) (old (left e)) := by
          rw [pathAt_mid, pathAt_zero] at hm
          exact hm
        exact hm'.trans (old_reachable af hc (hconn (left e) w₀))
      | inr a =>
        obtain ⟨u, rfl⟩ := haf a
        have ha := (adjacent_apex (F := F) (c := c) (d := d) af u).symm.reachable
        exact ha.trans (old_reachable af hc (hconn u.val w₀))
  letI : Nonempty (Vertex F c d A) := ⟨old w₀⟩
  exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩

/-- `Q` never adds an isolated apex: only occupied sides are introduced. -/
theorem Q_connected (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) (hconn : F.Connected) :
    (Q F c U d).Connected := by
  apply graph_connected (occupiedApex c U) hc hconn
  rintro ⟨b, ⟨w,hw,hc⟩⟩
  refine ⟨⟨w,hw⟩, ?_⟩
  apply Subtype.ext
  exact hc

end Connected

end E571UniversalSubdivision
