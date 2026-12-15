import Mathlib

/-!
# Finite certificates for the 2-factorization investigation

This file checks two finite ingredients of `TwoFactor184Research.md`: an
actual 21-vertex affine triangle factorization and its Hamilton escape, with
its two-color incidence obstruction and an improving six-edge switch; and
the `K₅` two-path completion obstruction.  These are finite certificates
only.  They neither assume nor prove the Erdős–Gallai conjecture, and this
file does not import Spec.lean.
-/

set_option linter.style.openClassical false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
open scoped Classical

namespace TwoFactor184

abbrev Sheet := ZMod 7
abbrev Vertex := Fin 21
abbrev Edge := Vertex × Vertex

def mkEdge (u v : Vertex) : Edge := if u ≤ v then (u, v) else (v, u)

def cycleEdges (xs : List Vertex) : Finset Edge :=
  ((xs.zip (xs.drop 1 ++ xs.take 1)).map fun p => mkEdge p.1 p.2).toFinset

def vertex (j : Fin 3) (x : Sheet) : Vertex :=
  ⟨7*j.val + x.val, by have h := ZMod.val_lt x; omega⟩

def triangle (a x : Sheet) : List Vertex :=
  [vertex 0 x, vertex 1 (x+a), vertex 2 (x+3*a)]

def completeTripartite : Finset Edge := Finset.univ.filter fun e =>
  e.1.val < e.2.val ∧ e.1.val / 7 ≠ e.2.val / 7

def triangleUnion : Finset Edge :=
  (Finset.univ : Finset (Sheet × Sheet)).biUnion fun p => cycleEdges (triangle p.1 p.2)

theorem tripartite_card : completeTripartite.card = 147 := by decide

theorem triangles_simple : ∀ a x : Sheet,
    (triangle a x).Nodup ∧ (triangle a x).length = 3 := by decide

theorem triangles_pairwise_edge_disjoint : ∀ a x b y : Sheet,
    (a ≠ b ∨ x ≠ y) → Disjoint (cycleEdges (triangle a x)) (cycleEdges (triangle b y)) := by
  decide

theorem triangles_partition : triangleUnion = completeTripartite := by decide

theorem triangle_factor_vertex_disjoint : ∀ a x y : Sheet,
    x ≠ y → Disjoint (triangle a x).toFinset (triangle a y).toFinset := by decide

theorem triangle_factor_spanning : ∀ a : Sheet,
    (Finset.univ : Finset Sheet).biUnion (fun x => (triangle a x).toFinset) =
      Finset.univ := by decide

/-- In the incidence graph of two distinct triangle factors, after translating
one red index to zero, a blue index `y` is adjacent to red index `x` exactly
when their difference is one of `0,d,3d`. -/
def incident (d x y : Sheet) : Prop := y = x ∨ y = x+d ∨ y = x+3*d

/-- The incidence formula really describes intersection of the two triangles. -/
theorem incident_iff_triangles_meet : ∀ a b x y : Sheet,
    ((triangle a x).toFinset ∩ (triangle b y).toFinset).Nonempty ↔
      incident (a-b) x y := by
  unfold incident
  decide


/-- The incidence graph has no `K₂,₂`; equivalently the corresponding
factors have no alternating 4-cycle.  This checks all nonzero differences. -/
theorem no_two_color_rectangle : ∀ d x y z : Sheet,
    d ≠ 0 → x ≠ 0 → y ≠ z →
    incident d 0 y → incident d 0 z → incident d x y → incident d x z → False := by
  unfold incident
  decide

/-- Translating both sheet indices does not affect incidence. -/
theorem incident_translate (d x y w : Sheet) :
    incident d x y ↔ incident d (x-w) (y-w) := by
  unfold incident
  constructor
  · rintro (h | h | h)
    · left; linear_combination h
    · right; left; linear_combination h
    · right; right; linear_combination h
  · rintro (h | h | h)
    · left; linear_combination h
    · right; left; linear_combination h
    · right; right; linear_combination h

/-- The no-rectangle certificate without any normalization of the indices. -/
theorem no_rectangle_any_translation (d x₁ x₂ y₁ y₂ : Sheet)
    (hd : d ≠ 0) (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (h₁₁ : incident d x₁ y₁) (h₁₂ : incident d x₁ y₂)
    (h₂₁ : incident d x₂ y₁) (h₂₂ : incident d x₂ y₂) : False := by
  have hx' : x₂-x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hy' : y₁-x₁ ≠ y₂-x₁ := by
    intro h
    apply hy
    linear_combination h
  have h₁₁' : incident d 0 (y₁-x₁) := by
    simpa using (incident_translate d x₁ y₁ x₁).mp h₁₁
  have h₁₂' : incident d 0 (y₂-x₁) := by
    simpa using (incident_translate d x₁ y₂ x₁).mp h₁₂
  exact no_two_color_rectangle d (x₂-x₁) (y₁-x₁) (y₂-x₁)
    hd hx' hy' h₁₁' h₁₂' ((incident_translate d x₂ y₁ x₁).mp h₂₁)
      ((incident_translate d x₂ y₂ x₁).mp h₂₂)

/-- No two triangles of each of two distinct factors form an incidence
rectangle.  This connects the normalized finite computation to actual
triangle intersections. -/
theorem triangle_intersection_no_rectangle (a b x₁ x₂ y₁ y₂ : Sheet)
    (hab : a ≠ b) (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (h₁₁ : ((triangle a x₁).toFinset ∩ (triangle b y₁).toFinset).Nonempty)
    (h₁₂ : ((triangle a x₁).toFinset ∩ (triangle b y₂).toFinset).Nonempty)
    (h₂₁ : ((triangle a x₂).toFinset ∩ (triangle b y₁).toFinset).Nonempty)
    (h₂₂ : ((triangle a x₂).toFinset ∩ (triangle b y₂).toFinset).Nonempty) : False := by
  exact no_rectangle_any_translation (a-b) x₁ x₂ y₁ y₂ (sub_ne_zero.mpr hab) hx hy
    ((incident_iff_triangles_meet a b x₁ y₁).mp h₁₁)
    ((incident_iff_triangles_meet a b x₁ y₂).mp h₁₂)
    ((incident_iff_triangles_meet a b x₂ y₁).mp h₂₁)
    ((incident_iff_triangles_meet a b x₂ y₂).mp h₂₂)

/-- The six ordered nonzero differences of `{0,d,3d}` are distinct. -/
theorem six_differences_distinct : ∀ d : Sheet, d ≠ 0 →
    ([d, 2*d, 3*d, -d, -2*d, -3*d] : List Sheet).Nodup := by decide

/-- The global successor exchange uses monodromy `-3`; each factor is one
21-cycle. -/
def hamilton (a : Sheet) : List Vertex :=
  (List.range 7).flatMap fun j =>
    let x : Sheet := -3 * (j : Sheet)
    [vertex 0 x, vertex 1 (x+a), vertex 2 (x+3*a)]

def hamiltonUnion : Finset Edge :=
  (Finset.univ : Finset Sheet).biUnion fun a => cycleEdges (hamilton a)

theorem hamilton_simple : ∀ a : Sheet,
    (hamilton a).Nodup ∧ (hamilton a).length = 21 := by decide

theorem hamilton_pairwise_edge_disjoint : ∀ a b : Sheet,
    a ≠ b → Disjoint (cycleEdges (hamilton a)) (cycleEdges (hamilton b)) := by decide

theorem hamilton_partition : hamiltonUnion = completeTripartite := by decide

/-- Every simple cycle on 21 vertices has at most 21 edges. -/
theorem cycleEdges_card_le (xs : List Vertex) (h : xs.Nodup) :
    (cycleEdges xs).card ≤ 21 := by
  calc
    (cycleEdges xs).card ≤
        ((xs.zip (xs.drop 1 ++ xs.take 1)).map fun p => mkEdge p.1 p.2).length :=
      List.toFinset_card_le _
    _ ≤ xs.length := by simp only [List.length_map, List.length_zip]; exact Nat.min_le_left _ _
    _ ≤ 21 := by simpa using h.length_le_card

def CycleOrSingleton (p : Finset Edge) : Prop :=
  p.card = 1 ∨ ∃ xs : List Vertex, 3 ≤ xs.length ∧ xs.Nodup ∧ p = cycleEdges xs

theorem piece_card_le (p : Finset Edge) (h : CycleOrSingleton p) : p.card ≤ 21 := by
  rcases h with h | ⟨xs, _, hn, hp⟩
  · omega
  · rw [hp]
    exact cycleEdges_card_le xs hn

/-- The seven actual Hamilton factors are optimal even against overlapping
cycle/single-edge covers. -/
theorem tripartite_cover_lower (D : Finset (Finset Edge))
    (hc : D.biUnion id = completeTripartite)
    (hp : ∀ p ∈ D, CycleOrSingleton p) : 7 ≤ D.card := by
  have hs : ∀ p ∈ D, p.card ≤ 21 := by
    intro p h
    exact piece_card_le p (hp p h)
  have h := Finset.card_biUnion_le_card_mul D id 21 hs
  rw [hc, tripartite_card] at h
  omega

/-! ## A six-edge improving switch between two triangle factors -/

def triangleFactor (a : Sheet) : Finset Edge :=
  (Finset.univ : Finset Sheet).biUnion fun x => cycleEdges (triangle a x)

def sixSwitch : List Vertex := [0,8,15,5,12,14]

def switchRed : Finset Edge :=
  (triangleFactor 0 \ cycleEdges sixSwitch) ∪ (triangleFactor 1 ∩ cycleEdges sixSwitch)

def switchBlue : Finset Edge :=
  (triangleFactor 1 \ cycleEdges sixSwitch) ∪ (triangleFactor 0 ∩ cycleEdges sixSwitch)

def redCycles : List (List Vertex) :=
  [[0,7,14,12,19,5,15,1,8], [2,16,9], [3,10,17], [4,18,11], [6,13,20]]

def blueCycles : List (List Vertex) :=
  [[0,14,4,12,5,13,15,8,17], [1,9,18], [2,10,19], [3,11,20], [6,7,16]]

def cyclesUnion (xss : List (List Vertex)) : Finset Edge :=
  xss.foldl (fun E xs => E ∪ cycleEdges xs) ∅

theorem two_triangle_factors_disjoint :
    Disjoint (triangleFactor 0) (triangleFactor 1) := by decide

/-- The six-cycle is alternating between the two original factors. -/
theorem six_switch_alternating : sixSwitch.Nodup ∧ sixSwitch.length = 6 ∧
    (cycleEdges sixSwitch).card = 6 ∧
    mkEdge 0 8 ∈ triangleFactor 1 ∧ mkEdge 8 15 ∈ triangleFactor 0 ∧
    mkEdge 15 5 ∈ triangleFactor 1 ∧ mkEdge 5 12 ∈ triangleFactor 0 ∧
    mkEdge 12 14 ∈ triangleFactor 1 ∧ mkEdge 14 0 ∈ triangleFactor 0 := by decide

/-- The switched edge sets are the displayed five cycles per color. -/
theorem six_switch_partition : switchRed = cyclesUnion redCycles ∧
    switchBlue = cyclesUnion blueCycles ∧ redCycles.length = 5 ∧ blueCycles.length = 5 := by
  decide

/-- The ten output lists are simple cycles, vertex-disjoint within each color. -/
theorem six_switch_simple :
    (∀ xs ∈ redCycles ++ blueCycles, xs.Nodup ∧ 3 ≤ xs.length) ∧
    redCycles.Pairwise (fun xs ys => Disjoint xs.toFinset ys.toFinset) ∧
    blueCycles.Pairwise (fun xs ys => Disjoint xs.toFinset ys.toFinset) := by
  decide

/-! ## Two optimal spanning forests need not extend to 2-factors -/

abbrev V5 := Fin 5
abbrev E5 := V5 × V5

def edge5 (u v : V5) : E5 := if u ≤ v then (u,v) else (v,u)

def path5 (xs : List V5) : Finset E5 :=
  ((xs.zip (xs.drop 1)).map fun p => edge5 p.1 p.2).toFinset

def cycle5 (xs : List V5) : Finset E5 :=
  ((xs.zip (xs.drop 1 ++ xs.take 1)).map fun p => edge5 p.1 p.2).toFinset

def complete5 : Finset E5 := Finset.univ.filter fun e => e.1 < e.2

def redPath : Finset E5 := path5 [0,1,2,3,4]
def bluePath : Finset E5 := path5 [1,3,0,4,2]
def remaining : Finset E5 := {edge5 0 2, edge5 1 4}

def degree5 (E : Finset E5) (v : V5) : ℕ :=
  (E.filter fun e => e.1 = v ∨ e.2 = v).card

theorem forest_packing_certificate :
    redPath.card = 4 ∧ bluePath.card = 4 ∧ Disjoint redPath bluePath ∧
    Disjoint (redPath ∪ bluePath) remaining ∧
    redPath ∪ bluePath ∪ remaining = complete5 := by decide

def completedRed (a b : Bool) : Finset E5 :=
  redPath ∪ (if a then {edge5 0 2} else ∅) ∪ (if b then {edge5 1 4} else ∅)

def completedBlue (a b : Bool) : Finset E5 :=
  bluePath ∪ (if a then ∅ else {edge5 0 2}) ∪ (if b then ∅ else {edge5 1 4})

/-- No allocation of the two residual edges can extend the prescribed
Hamilton paths to two degree-at-most-two factors. -/
theorem no_fixed_path_completion : ∀ a b : Bool,
    (∃ v : V5, 2 < degree5 (completedRed a b) v) ∨
    (∃ v : V5, 2 < degree5 (completedBlue a b) v) := by decide

def h5a : Finset E5 := cycle5 [0,1,2,3,4]
def h5b : Finset E5 := cycle5 [0,2,4,1,3]

theorem k5_hamilton_escape : Disjoint h5a h5b ∧ h5a ∪ h5b = complete5 ∧
    (∀ v : V5, degree5 h5a v = 2 ∧ degree5 h5b v = 2) := by decide

#print axioms triangles_pairwise_edge_disjoint
#print axioms triangles_partition
#print axioms no_two_color_rectangle
#print axioms incident_translate
#print axioms no_rectangle_any_translation
#print axioms triangle_intersection_no_rectangle
#print axioms hamilton_simple
#print axioms hamilton_pairwise_edge_disjoint
#print axioms hamilton_partition
#print axioms tripartite_cover_lower
#print axioms two_triangle_factors_disjoint
#print axioms six_switch_alternating
#print axioms six_switch_partition
#print axioms six_switch_simple
#print axioms forest_packing_certificate
#print axioms no_fixed_path_completion
#print axioms k5_hamilton_escape

end TwoFactor184
