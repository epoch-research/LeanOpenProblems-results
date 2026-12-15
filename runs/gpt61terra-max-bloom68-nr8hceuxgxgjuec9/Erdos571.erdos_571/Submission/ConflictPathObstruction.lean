import Submission.ConflictThetaPathSelection
import Submission.ThetaTwoConflictExtremal

/-!
# Local edge conflicts can entangle all natural length-three paths

The host here is a complete graph.  A matching of `m` middle edges receives
one common color and every other edge has its own color.  This is a proper
edge coloring, yet the `m` individually rainbow paths through those middle
edges all mutually conflict.  This is a selection obstruction, not a
claim that the complete graph is theta-free.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictPathObstruction

open E571EdgeConflict E571ThetaTwoConflict E571ConflictThetaPaths E571ConflictSelectionAverage

/-- Two terminals and two private interior vertices for each arm. -/
abbrev Vertex (m : ℕ) := (Fin m × Bool) ⊕ Bool

def internal {m : ℕ} (i : Fin m) (b : Bool) : Vertex m := Sum.inl (i,b)

def armIndex {m : ℕ} : Vertex m → Option (Fin m)
  | Sum.inl (i,_) => some i
  | Sum.inr _ => none

def middle {m : ℕ} (i : Fin m) : Sym2 (Vertex m) :=
  s(internal i false, internal i true)

def IsMiddle {m : ℕ} (e : Sym2 (Vertex m)) : Prop := ∃ i, e = middle i

/-- A vertex incident with the `i`th middle edge has index `i`. -/
theorem armIndex_of_mem_middle {m : ℕ} (i : Fin m) (v : Vertex m)
    (h : v ∈ middle i) : armIndex v = some i := by
  change v ∈ s(internal i false, internal i true) at h
  rcases Sym2.mem_iff.mp h with h | h <;> simp [h, armIndex, internal]

/-- The marked middle edges form a matching, even in a complete host. -/
theorem middle_unique_at_vertex {m : ℕ} (v x y : Vertex m)
    (hx : IsMiddle s(v,x)) (hy : IsMiddle s(v,y)) : x = y := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have hvi : v ∈ middle i := by rw [← hi]; exact Sym2.mem_mk_left _ _
  have hvj : v ∈ middle j := by rw [← hj]; exact Sym2.mem_mk_left _ _
  have hij : i = j := Option.some.inj ((armIndex_of_mem_middle i v hvi).symm.trans
    (armIndex_of_mem_middle j v hvj))
  subst j
  exact Sym2.congr_right.mp (hi.trans hj.symm)

theorem middle_injective (m : ℕ) : Function.Injective (middle (m := m)) := by
  intro i j hij
  have hvi : internal i false ∈ middle i := Sym2.mem_mk_left _ _
  have hvj : internal i false ∈ middle j := hij ▸ hvi
  have h := armIndex_of_mem_middle j (internal i false) hvj
  exact Option.some.inj h

/-- The host is genuinely dense, in fact complete. -/
def host (m : ℕ) : SimpleGraph (Vertex m) := ⊤

theorem host_vertex_card (m : ℕ) : Fintype.card (Vertex m) = 2*m+2 := by
  simp [Vertex, Fintype.card_prod]
  omega

theorem host_edge_card (m : ℕ) : (host m).edgeFinset.card = (2*m+2).choose 2 := by
  have h := SimpleGraph.card_edgeFinset_completeGraph (Vertex m)
  rw [host_vertex_card] at h
  convert! h

/-- All distinct middle edges conflict, and no other pair conflicts. -/
def Conflict {m : ℕ} (e f : Sym2 (Vertex m)) : Prop :=
  e ≠ f ∧ IsMiddle e ∧ IsMiddle f

theorem conflict_symm (m : ℕ) : Std.Symm (Conflict (m := m)) :=
  ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩

/-- This globally large conflict class is locally bounded by one, because
its edges form a matching. -/
theorem conflict_locally_one (m : ℕ) : LocallyBounded (host m) (Conflict (m := m)) 1 := by
  classical
  intro e he v
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hxM : IsMiddle s(v,x) := (Finset.mem_filter.mp hx).2.2.2
  have hyM : IsMiddle s(v,y) := (Finset.mem_filter.mp hy).2.2.2
  exact middle_unique_at_vertex v x y hxM hyM

/-- Give the entire middle matching one color, and every other edge its
own physical-edge color. -/
noncomputable def color {m : ℕ} (e : Sym2 (Vertex m)) : Option (Sym2 (Vertex m)) :=
  if IsMiddle e then none else some e

theorem color_proper (m : ℕ) : ProperEdgeColoring (host m) (color (m := m)) := by
  classical
  intro v x y hx hy hxy hcol
  by_cases hxM : IsMiddle s(v,x)
  · by_cases hyM : IsMiddle s(v,y)
    · exact hxy (middle_unique_at_vertex v x y hxM hyM)
    · simp [color, hxM, hyM] at hcol
  · by_cases hyM : IsMiddle s(v,y)
    · simp [color, hxM, hyM] at hcol
    · have he : s(v,x) = s(v,y) := by simpa [color, hxM, hyM] using hcol
      exact hxy (Sym2.congr_right.mp he)

/-- The relation above is precisely same-color conflict on distinct edges. -/
theorem conflict_iff_same_color {m : ℕ} (e f : Sym2 (Vertex m)) :
    Conflict e f ↔ e ≠ f ∧ color e = color f := by
  classical
  by_cases he : IsMiddle e <;> by_cases hf : IsMiddle f <;>
    simp [Conflict, color, he, hf]

/-- The natural length-three path along the `i`th marked middle edge. -/
def path {m : ℕ} (i : Fin m) : Fin 4 → Vertex m :=
  ![Sum.inr false, internal i false, internal i true, Sum.inr true]

theorem path_injective {m : ℕ} (i : Fin m) : Function.Injective (path i) := by
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all [path, internal]

theorem path_is_path {m : ℕ} (i : Fin m) (u v : Fin 4)
    (huv : (pathGraph 4).Adj u v) : (host m).Adj (path i u) (path i v) := by
  change path i u ≠ path i v
  exact (path_injective i).ne huv.ne

theorem common_endpoints {m : ℕ} (i j : Fin m) (u : Fin 4)
    (hu : u.val = 0 ∨ u.val = 3) : path i u = path j u := by
  fin_cases u <;> simp_all [path]

/-- Distinct natural arms share exactly their corresponding terminals. -/
theorem paths_intersect_only_at_endpoints {m : ℕ} (i j : Fin m) (hij : i ≠ j)
    (u v : Fin 4) (h : path i u = path j v) :
    u = v ∧ (u.val = 0 ∨ u.val = 3) := by
  fin_cases u <;> fin_cases v <;> simp_all [path, internal]

/-- No marked edge is incident with either terminal. -/
theorem no_middle_at_terminal {m : ℕ} (b : Bool) (x : Vertex m) :
    ¬ IsMiddle s(Sum.inr b,x) := by
  rintro ⟨i, hi⟩
  have hmem : (Sum.inr b : Vertex m) ∈ middle i := by
    rw [← hi]
    exact Sym2.mem_mk_left _ _
  have h := armIndex_of_mem_middle i (Sum.inr b) hmem
  simp [armIndex] at h

theorem no_middle_at_terminal_right {m : ℕ} (b : Bool) (x : Vertex m) :
    ¬ IsMiddle s(x,Sum.inr b) := by
  rw [Sym2.eq_swap]
  exact no_middle_at_terminal b x

/-- The only marked edge in a natural arm is its own middle edge. -/
theorem path_middle_edge {m : ℕ} (i : Fin m) (u v : Fin 4)
    (huv : (pathGraph 4).Adj u v) (hm : IsMiddle s(path i u, path i v)) :
    s(path i u, path i v) = middle i := by
  fin_cases u <;> fin_cases v <;> norm_num [SimpleGraph.pathGraph_adj] at huv
  all_goals
    first
    | exact rfl
    | exact Sym2.eq_swap
    | exact False.elim ((no_middle_at_terminal false _) hm)
    | exact False.elim ((no_middle_at_terminal true _) hm)
    | exact False.elim ((no_middle_at_terminal_right false _) hm)
    | exact False.elim ((no_middle_at_terminal_right true _) hm)

/-- Every natural length-three path is individually rainbow. -/
theorem path_individually_clean {m : ℕ} (i : Fin m) (u v s t : Fin 4)
    (huv : (pathGraph 4).Adj u v) (hst : (pathGraph 4).Adj s t)
    (hne : s(path i u, path i v) ≠ s(path i s, path i t)) :
    ¬ Conflict s(path i u, path i v) s(path i s, path i t) := by
  intro hc
  have he := path_middle_edge i u v huv hc.2.1
  have hf := path_middle_edge i s t hst hc.2.2
  exact hne (he.trans hf.symm)

/-- Distinct natural paths have conflicting middle edges. -/
theorem middle_edges_conflict {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    Conflict s(path i 1, path i 2) s(path j 1, path j 2) := by
  change Conflict (middle i) (middle j)
  exact ⟨(middle_injective m).ne hij, ⟨i,rfl⟩, ⟨j,rfl⟩⟩

/-- Consequently every pair of distinct natural paths is incompatible in
the all-length path-selection interface. -/
theorem incompatible_paths {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    ¬ Compatible (Conflict (m := m)) 3 (path i) (path j) := by
  intro h
  have hc := middle_edges_conflict i j hij
  exact h.2 1 2 1 2 (by norm_num [SimpleGraph.pathGraph_adj])
    (by norm_num [SimpleGraph.pathGraph_adj]) hc.1 hc

/-- Every ordered pair is bad (the diagonal by definition). -/
theorem every_pair_bad (m : ℕ) (i j : Fin m) :
    pathBad (Conflict (m := m)) 3 path i j := by
  by_cases hij : i = j
  · exact Or.inl hij
  · exact Or.inr (incompatible_paths i j hij)

theorem bad_pairs_card (m : ℕ) :
    (badPairs (pathBad (Conflict (m := m)) 3 path)).card = m^2 := by
  have hfull : badPairs (pathBad (Conflict (m := m)) 3 path) = univ := by
    ext ⟨i,j⟩
    simp [badPairs, every_pair_bad]
  rw [hfull]
  simp [Fintype.card_prod, pow_two]

/-- Local 1-boundedness and individual path cleanliness do not imply the
few-bad-pairs hypothesis for this particular path family, even in a
complete host. -/
theorem bad_pair_condition_fails (m p : ℕ) (hp : 2 ≤ p) :
    ¬ ((p-1)*(badPairs (pathBad (Conflict (m := m)) 3 path)).card <
      (Fintype.card (Fin m))^2) := by
  rw [bad_pairs_card, Fintype.card_fin]
  have h := Nat.mul_le_mul_right (m^2) (show 1 ≤ p-1 by omega)
  simp only [one_mul] at h
  exact not_lt_of_ge h

/-- A flag identifying the second vertex of each marked middle edge. -/
def internalFlag {m : ℕ} : Vertex m → Bool
  | Sum.inl (_,b) => b
  | Sum.inr _ => false

/-- An edge with two unflagged endpoints cannot be one of the marked edges. -/
theorem not_middle_of_unflagged {m : ℕ} (v w : Vertex m)
    (hv : internalFlag v = false) (hw : internalFlag w = false) :
    ¬ IsMiddle s(v,w) := by
  rintro ⟨i, hi⟩
  have hmem : internal i true ∈ s(v,w) := by
    rw [hi]
    exact Sym2.mem_mk_right _ _
  rcases Sym2.mem_iff.mp hmem with h | h
  · have hf : internalFlag (internal i true) = false := by rw [h]; exact hv
    simp [internal, internalFlag] at hf
  · have hf : internalFlag (internal i true) = false := by rw [h]; exact hw
    simp [internal, internalFlag] at hf

def firstIndex {m p : ℕ} (h : 2*p ≤ m) (i : Fin p) : Fin m :=
  ⟨i.val, by have := i.isLt; omega⟩

def secondIndex {m p : ℕ} (h : 2*p ≤ m) (i : Fin p) : Fin m :=
  ⟨p+i.val, by have := i.isLt; omega⟩

/-- Different natural arms can be rerouted using only unflagged vertices. -/
def freshPath {m p : ℕ} (h : 2*p ≤ m) (i : Fin p) : Fin 4 → Vertex m :=
  ![Sum.inr false, internal (firstIndex h i) false,
    internal (secondIndex h i) false, Sum.inr true]

theorem freshPath_unflagged {m p : ℕ} (h : 2*p ≤ m) (i : Fin p) (u : Fin 4) :
    internalFlag (freshPath h i u) = false := by
  fin_cases u <;> simp [freshPath, internalFlag, internal]

theorem freshPath_collision {m p : ℕ} (h : 2*p ≤ m)
    (i j : Fin p) (u v : Fin 4) (huv : freshPath h i u = freshPath h j v) :
    u = v ∧ ((u.val = 0 ∨ u.val = 3) ∨ i = j) := by
  have hi := i.isLt
  have hj := j.isLt
  fin_cases u <;> fin_cases v <;>
    simp_all [freshPath, internal, firstIndex, secondIndex, Fin.ext_iff] <;> omega

/-- The example is not an extremal counterexample: once `m ≥ 2p`, the same
properly colored complete host contains a clean `θ_{3,p}` by rerouting. -/
theorem exists_clean_theta_three (m p : ℕ) (hp : 0 < p) (hm : 2*p ≤ m) :
    CleanCopy (E571ThetaFamily.theta 3 (by decide) p) (host m) (Conflict (m := m)) := by
  apply clean_theta_of_disjoint_paths (host m) (Conflict (m := m)) 3 (by decide) p hp
    (freshPath hm)
  · intro i u v huv
    change freshPath hm i u ≠ freshPath hm i v
    intro heq
    have h := freshPath_collision hm i i u v heq
    exact huv.ne h.1
  · intro i j u hu
    fin_cases u <;> simp_all [freshPath]
  · exact freshPath_collision hm
  · intro i j u v s t huv hst hne hc
    exact not_middle_of_unflagged _ _ (freshPath_unflagged hm i u)
      (freshPath_unflagged hm i v) hc.2.1

end E571ConflictPathObstruction
