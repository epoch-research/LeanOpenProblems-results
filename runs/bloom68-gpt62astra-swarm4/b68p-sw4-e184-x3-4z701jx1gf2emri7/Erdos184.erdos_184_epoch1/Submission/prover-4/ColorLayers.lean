import Submission.Base
import Submission.Chains

/-! # Path partitions in three absent-color layers

Each edge goes to the *least* color on neither end. A bounded path partition
of each layer then gives a list of `(path, absent color)` pairs. Both the path
count and the endpoint load count list occurrences, not distinct path values.
-/

namespace E184

/-- Number of ends of `p` at `x`, counting the head and last vertex separately. -/
abbrev PathEndsAt (p : List ℕ) (x : ℕ) : ℕ :=
  (if p.head? = some x then 1 else 0) + (if p.getLast? = some x then 1 else 0)

/-- The sum in the oracle agrees with separate list counts of heads and last vertices. -/
theorem sum_pathEndsAt_eq_counts (ls : List (List ℕ)) (x : ℕ) :
    (ls.map (fun p => PathEndsAt p x)).sum =
      (ls.map List.head?).count (some x) + (ls.map List.getLast?).count (some x) := by
  induction ls with
  | nil => simp
  | cons p ls ih =>
    simp only [List.map_cons, List.sum_cons, ih, PathEndsAt, List.count_cons, beq_iff_eq]
    omega

/-- Every vertex of a word of length at least two occurs on a traversed edge.
No simplicity assumption is needed. -/
theorem exists_incident_pedge {p : List ℕ} {x : ℕ} (hlen : 2 ≤ p.length) (hx : x ∈ p) :
    ∃ y : ℕ, s(x,y) ∈ pedges p := by
  induction p with
  | nil => simp at hx
  | cons a t ih =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, by simp⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a, by rw [Sym2.eq_swap]; simp⟩
      obtain ⟨y, hy⟩ := ih (Nat.succ_le_succ (List.length_pos_of_mem hx)) (List.mem_cons_of_mem b hx)
      exact ⟨y, by rw [pedges_cons_cons]; exact Finset.mem_insert_of_mem hy⟩

namespace ColorLayers

/-- The only path-decomposition oracle needed: all subproblems use the same vertex set. -/
abbrev PathOracle (v : Nodes) (e : Edges) : Prop :=
  ∀ f ⊆ e, ∃ ls : List (List ℕ), Tiles (ls.map pedges) f ∧
    (∀ p ∈ ls, p.Nodup ∧ 2 ≤ p.length ∧ p.toFinset ⊆ v) ∧ ls.length ≤ 2 * v.card ∧
    ∀ x : ℕ, (ls.map (fun p => PathEndsAt p x)).sum ≤ 5

private def firstMissing (q : Sym2 (Fin 3)) : Fin 3 :=
  if 0 ∉ q then 0 else if 1 ∉ q then 1 else 2

/-- Computable and independent of endpoint order, including on monochromatic edges. -/
def absentColor (χ : ℕ → Fin 3) (q : Edge) : Fin 3 := firstMissing (q.map χ)

theorem absentColor_avoids (χ : ℕ → Fin 3) (x y : ℕ) :
    χ x ≠ absentColor χ s(x,y) ∧ χ y ≠ absentColor χ s(x,y) := by
  have valid : ∀ a b : Fin 3, a ≠ firstMissing s(a,b) ∧ b ≠ firstMissing s(a,b) := by decide
  exact valid (χ x) (χ y)

/-- The fiber of the edge assignment over `c`. -/
def layer (χ : ℕ → Fin 3) (e : Edges) (c : Fin 3) : Edges :=
  e.filter fun q => absentColor χ q = c

@[simp] theorem mem_layer {χ : ℕ → Fin 3} {e : Edges} {c : Fin 3} {q : Edge} :
    q ∈ layer χ e c ↔ q ∈ e ∧ absentColor χ q = c := Finset.mem_filter

theorem existsUnique_layer (χ : ℕ → Fin 3) {e : Edges} {q : Edge} (hq : q ∈ e) :
    ∃! c : Fin 3, q ∈ layer χ e c :=
  ⟨absentColor χ q, mem_layer.mpr ⟨hq, rfl⟩, fun _ h => (mem_layer.mp h).2.symm⟩

theorem disjoint_layers (χ : ℕ → Fin 3) (e : Edges) {a b : Fin 3} (hab : a ≠ b) :
    Disjoint (layer χ e a) (layer χ e b) := Finset.disjoint_left.mpr fun _ ha hb =>
  hab ((mem_layer.mp ha).2.symm.trans (mem_layer.mp hb).2)

theorem layers_tile (χ : ℕ → Fin 3) (e : Edges) :
    Tiles ((List.finRange 3).map (layer χ e)) e := by
  refine ⟨List.pairwise_map.mpr ((List.nodup_finRange 3).imp (fun h => disjoint_layers χ e h)), ?_⟩
  ext q
  constructor
  · intro h
    obtain ⟨f, hf, hq⟩ := mem_union_iff.mp h
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hf
    exact (mem_layer.mp hq).1
  · intro hq
    exact mem_union_iff.mpr ⟨_, List.mem_map_of_mem (List.mem_finRange (absentColor χ q)),
      mem_layer.mpr ⟨hq, rfl⟩⟩

theorem isGraph_layer {v : Nodes} {e : Edges} (χ : ℕ → Fin 3) (hg : IsGraph v e) (c : Fin 3) :
    IsGraph (v.filter fun x => χ x ≠ c) (layer χ e c) := by
  intro x y h
  obtain ⟨he, rfl⟩ := mem_layer.mp h
  obtain ⟨hx, hy, hxy⟩ := hg he
  obtain ⟨hx', hy'⟩ := absentColor_avoids χ x y
  exact ⟨Finset.mem_filter.mpr ⟨hx, hx'⟩, Finset.mem_filter.mpr ⟨hy, hy'⟩, hxy⟩

/-- Tag each oracle list with its own color, in order `0`, `1`, `2`. -/
def tagPaths (ls : Fin 3 → List (List ℕ)) : List (List ℕ × Fin 3) :=
  (List.finRange 3).flatMap fun c => (ls c).map fun p => (p, c)

end ColorLayers

open ColorLayers in
/-- Refining the three disjoint layers multiplies both oracle budgets by three. -/
theorem exists_color_layer_paths {v : Nodes} {e : Edges} (χ : ℕ → Fin 3) (hg : IsGraph v e)
    (oracle : ColorLayers.PathOracle v e) :
    ∃ ps : List (List ℕ × Fin 3), Tiles (ps.map (fun a => pedges a.1)) e ∧
      (∀ a ∈ ps, a.1.Nodup ∧ 2 ≤ a.1.length ∧ a.1.toFinset ⊆ v ∧ ∀ x ∈ a.1, χ x ≠ a.2) ∧
      ps.length ≤ 6 * v.card ∧ ∀ x : ℕ, (ps.map (fun a => PathEndsAt a.1 x)).sum ≤ 15 := by
  choose ls ht hp hlen hload using fun c : Fin 3 => oracle (layer χ e c) (Finset.filter_subset ..)
  have colors : List.finRange 3 = [0, 1, 2] := rfl
  refine ⟨tagPaths ls, ?_, ?_, ?_, ?_⟩
  · simpa only [tagPaths, List.map_flatMap, List.map_map, Function.comp_def] using
      (layers_tile χ e).flatMap (parts := fun c => (ls c).map pedges) (fun c _ => ht c)
  · intro a ha
    obtain ⟨c, _, htag⟩ := List.mem_flatMap.mp ha
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp htag
    obtain ⟨hn, hl, hv⟩ := hp c p hm
    refine ⟨hn, hl, hv, ?_⟩
    intro x hx
    obtain ⟨y, hy⟩ := exists_incident_pedge hl hx
    have hq : s(x,y) ∈ layer χ e c := (ht c).subset_of_mem (List.mem_map_of_mem hm) hy
    exact (Finset.mem_filter.mp (isGraph_layer χ hg c hq).1).2
  · have h := Nat.add_le_add (hlen 0) (Nat.add_le_add (hlen 1) (hlen 2))
    simp only [tagPaths, colors, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, List.length_map]
    omega
  · intro x
    simpa only [tagPaths, colors, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.map_map, Function.comp_def, List.sum_append] using
      Nat.add_le_add (hload 0 x) (Nat.add_le_add (hload 1 x) (hload 2 x))

end E184
