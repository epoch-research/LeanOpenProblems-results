import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
Actual contexts of two simple graphs on the same finite vertex type.
No hypotheses on global H-components, H-distance, or context multiplicity.
-/

open Finset
open scoped BigOperators

namespace ActualContext

variable {V : Type*}

/-- Adjacency with equality included. -/
def Related (H : SimpleGraph V) (u v : V) : Prop := u = v ∨ H.Adj u v

instance (H : SimpleGraph V) [DecidableEq V] [DecidableRel H.Adj] :
    DecidableRel (Related H) := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

@[refl] theorem related_refl (H : SimpleGraph V) (u : V) : Related H u u := Or.inl rfl

theorem related_symm {H : SimpleGraph V} {u v : V} (h : Related H u v) :
    Related H v u := h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)

/-- The actual local cluster condition, in its equality-plus-adjacency form. -/
def LocallyClustered (J H : SimpleGraph V) : Prop :=
  ∀ (x a b c : V), J.Adj x a → J.Adj x b → J.Adj x c →
    Related H a b → Related H b c → Related H a c

variable (J H : SimpleGraph V)

/-- The condition really identifies components of the induced Mathlib graph. -/
theorem reachable_induce_iff (h : LocallyClustered J H) (x : V)
    (a b : J.neighborSet x) :
    (H.induce (J.neighborSet x)).Reachable a b ↔ Related H a.val b.val := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact related_refl H _
    | @cons a b c hab p ih =>
      exact h x a.val b.val c.val a.property b.property c.property (Or.inr hab) ih
  · rintro (he | ha)
    · have : a = b := Subtype.ext he
      subst b
      exact SimpleGraph.Reachable.refl a
    · exact SimpleGraph.Adj.reachable (G := H.induce (J.neighborSet x)) ha

variable [Fintype V] [DecidableEq V] [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- The whole local cell of y at x (used only at actual neighbors y). -/
def cell (x y : V) : Finset V :=
  (J.neighborFinset x).filter (Related H y)

@[simp] theorem mem_cell (x y z : V) :
    z ∈ cell J H x y ↔ J.Adj x z ∧ Related H y z := by simp [cell]

/-- Distinct whole nonempty cells at an actual root. -/
def parts (x : V) : Finset (Finset V) :=
  (J.neighborFinset x).image (cell J H x)

@[simp] theorem mem_parts (x : V) (C : Finset V) :
    C ∈ parts J H x ↔ ∃ y, J.Adj x y ∧ cell J H x y = C := by
  simp [parts]

/-- Distinct occurring whole contexts, not a partition of V. -/
def contexts : Finset (Finset V) := univ.biUnion (parts J H)

@[simp] theorem mem_contexts (C : Finset V) :
    C ∈ contexts J H ↔ ∃ x, C ∈ parts J H x := by simp [contexts]

/-- Roots at which C occurs WHOLE; containment alone is not enough. -/
def rootPool (C : Finset V) : Finset V := univ.filter (fun x => C ∈ parts J H x)

@[simp] theorem mem_rootPool (C : Finset V) (x : V) :
    x ∈ rootPool J H C ↔ C ∈ parts J H x := by simp [rootPool]

/-- Actual root multiplicity. -/
def t (C : Finset V) : ℕ := (rootPool J H C).card

/-- Context rank. -/
def r (C : Finset V) : ℕ := C.card

/-- A cap on local component orders only. -/
def RankBound (R : ℕ) : Prop := ∀ x C, C ∈ parts J H x → C.card ≤ R

instance decidableLocallyClustered : Decidable (LocallyClustered J H) := by
  unfold LocallyClustered
  infer_instance

instance decidableRankBound (R : ℕ) : Decidable (RankBound J H R) := by
  unfold RankBound
  infer_instance

variable {J H}

theorem cell_self {x y : V} (hxy : J.Adj x y) : y ∈ cell J H x y :=
  (mem_cell _ _ _ _ _).mpr ⟨hxy, related_refl H y⟩

theorem cell_subset_neighbors (x y : V) : cell J H x y ⊆ J.neighborFinset x :=
  fun _z hz => (SimpleGraph.mem_neighborFinset _ _ _).mpr ((mem_cell _ _ _ _ _).mp hz).1

theorem parts_nonempty {x : V} {C : Finset V} (hC : C ∈ parts J H x) : C.Nonempty := by
  obtain ⟨y, hy, rfl⟩ := (mem_parts _ _ _ _).mp hC
  exact ⟨y, cell_self hy⟩

theorem parts_subset_neighbors {x : V} {C : Finset V} (hC : C ∈ parts J H x) :
    C ⊆ J.neighborFinset x := by
  obtain ⟨y, _, rfl⟩ := (mem_parts _ _ _ _).mp hC
  exact cell_subset_neighbors x y

theorem context_nonempty {C : Finset V} (hC : C ∈ contexts J H) : C.Nonempty := by
  obtain ⟨x, hx⟩ := (mem_contexts _ _ _).mp hC
  exact parts_nonempty hx

theorem t_pos {C : Finset V} (hC : C ∈ contexts J H) : 0 < t J H C := by
  obtain ⟨x, hx⟩ := (mem_contexts _ _ _).mp hC
  exact card_pos.mpr ⟨x, (mem_rootPool _ _ _ _).mpr hx⟩

theorem context_rank_le {R : ℕ} (hr : RankBound J H R) {C : Finset V}
    (hC : C ∈ contexts J H) : C.card ≤ R := by
  obtain ⟨x, hx⟩ := (mem_contexts _ _ _).mp hC
  exact hr x C hx

theorem cell_eq_of_mem (h : LocallyClustered J H) {x y z : V}
    (hy : J.Adj x y) (hz : z ∈ cell J H x y) : cell J H x y = cell J H x z := by
  obtain ⟨hzx, hyz⟩ := (mem_cell _ _ _ _ _).mp hz
  ext w
  simp only [mem_cell]
  constructor
  · rintro ⟨hw, hyw⟩
    exact ⟨hw, h x z y w hzx hy hw (related_symm hyz) hyw⟩
  · rintro ⟨hw, hzw⟩
    exact ⟨hw, h x y z w hy hzx hw hyz hzw⟩

theorem part_eq_cell (h : LocallyClustered J H) {x y : V} {C : Finset V}
    (hC : C ∈ parts J H x) (hy : y ∈ C) : C = cell J H x y := by
  obtain ⟨z, hz, rfl⟩ := (mem_parts _ _ _ _).mp hC
  exact cell_eq_of_mem h hz hy

theorem parts_pairwise_disjoint (h : LocallyClustered J H) (x : V) :
    (parts J H x : Set (Finset V)).PairwiseDisjoint id := by
  intro C hC D hD hne
  apply Finset.disjoint_left.mpr
  intro y hyC hyD
  exact hne ((part_eq_cell h hC hyC).trans (part_eq_cell h hD hyD).symm)

theorem parts_cover (x : V) : (parts J H x).biUnion id = J.neighborFinset x := by
  ext y
  simp only [mem_biUnion, id_eq, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨C, hC, hy⟩
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp (parts_subset_neighbors hC hy)
  · intro hy
    exact ⟨cell J H x y, (mem_parts _ _ _ _).mpr ⟨y, hy, rfl⟩, cell_self hy⟩

theorem part_unique (h : LocallyClustered J H) {x y : V} (hxy : J.Adj x y) :
    ∃! C, C ∈ parts J H x ∧ y ∈ C := by
  refine ⟨cell J H x y, ⟨(mem_parts _ _ _ _).mpr ⟨y, hxy, rfl⟩, cell_self hxy⟩, ?_⟩
  intro C hC
  exact part_eq_cell h hC.1 hC.2

/-- A cell is exactly the vertex set of an induced connected component. -/
theorem cell_reachable (h : LocallyClustered J H) {x y : V} (hy : J.Adj x y) (z : V) :
    z ∈ cell J H x y ↔ ∃ hz : J.Adj x z,
      (H.induce (J.neighborSet x)).Reachable ⟨y, hy⟩ ⟨z, hz⟩ := by
  simp only [mem_cell, reachable_induce_iff J H h]
  exact ⟨fun hz => ⟨hz.1, hz.2⟩, fun ⟨hz, hr⟩ => ⟨hz, hr⟩⟩

/-- Each local component is a clique in the actual auxiliary graph. -/
theorem part_isClique (h : LocallyClustered J H) {x : V} {C : Finset V}
    (hC : C ∈ parts J H x) : H.IsClique (C : Set V) := by
  intro a ha b hb hne
  have he := part_eq_cell h hC ha
  rw [he] at hb
  exact ((mem_cell _ _ _ _ _).mp hb).2.resolve_left hne

/-- Whole contexts through x index a disjoint partition of N_J(x) by root pools. -/
theorem rootPool_partition (h : LocallyClustered J H) (x y : V) :
    J.Adj x y ↔ ∃! C, C ∈ contexts J H ∧ x ∈ C ∧ y ∈ rootPool J H C := by
  constructor
  · intro hxy
    obtain ⟨C, hC, hu⟩ := part_unique h hxy.symm
    refine ⟨C, ⟨(mem_contexts _ _ _).mpr ⟨y, hC.1⟩, hC.2,
      (mem_rootPool _ _ _ _).mpr hC.1⟩, ?_⟩
    intro D hD
    exact hu D ⟨(mem_rootPool _ _ _ _).mp hD.2.2, hD.2.1⟩
  · rintro ⟨C, hC, _⟩
    exact ((SimpleGraph.mem_neighborFinset _ _ _).mp
      (parts_subset_neighbors ((mem_rootPool _ _ _ _).mp hC.2.2) hC.2.1)).symm

end ActualContext
