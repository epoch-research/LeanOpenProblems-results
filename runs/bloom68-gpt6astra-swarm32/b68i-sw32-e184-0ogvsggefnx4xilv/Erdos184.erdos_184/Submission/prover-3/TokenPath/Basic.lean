import FormalConjecturesUtil

/-!
# Immutable metadata for simple paths represented by tokens

Tokens need not form a finite type. Every token records an injective sequence of
actual graph vertices and consecutive adjacency. Its key is its unordered pair
of endpoints, its resources are precisely its original edges, and its labels
are precisely its strict interior vertices.
-/

namespace TokenPath

universe uV uT

/-- A family of simple length-`l` paths in the original graph. -/
structure PathData {V : Type uV} (G : SimpleGraph V) (T : Type uT) (l : ℕ) where
  path : T → Fin (l + 1) → V
  injective : ∀ t, Function.Injective (path t)
  adjacent : ∀ t (j : Fin l), G.Adj (path t j.castSucc) (path t j.succ)

variable {V : Type uV} {T : Type uT} {G : SimpleGraph V} {l : ℕ}

namespace PathData

variable (D : PathData G T l)

/-- The unordered auxiliary edge represented by a token. -/
def key (t : T) : Sym2 V := s(D.path t 0, D.path t (Fin.last l))

/-- The original edge at a specified position of a token. -/
def edge (t : T) (j : Fin l) : Sym2 V := s(D.path t j.castSucc, D.path t j.succ)

/-- The immutable exact edge footprint, independent of later storage decisions. -/
noncomputable def resources (t : T) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.image (D.edge t)

/-- Embed an interior offset as the corresponding full path position. -/
def interiorIndex (j : Fin (l - 1)) : Fin (l + 1) := ⟨j.val + 1, by omega⟩

@[simp] theorem interiorIndex_val (j : Fin (l - 1)) :
    (interiorIndex j).val = j.val + 1 := rfl

theorem interiorIndex_injective : Function.Injective (interiorIndex (l := l)) := by
  intro i j hij
  apply Fin.ext
  have := congrArg Fin.val hij
  simp only [interiorIndex_val] at this
  omega

/-- The actual strict interior vertices, not abstract labels or copies of vertices. -/
noncomputable def labels (t : T) : Finset V := by
  classical
  exact Finset.univ.image (fun j : Fin (l - 1) => D.path t (interiorIndex j))

@[simp] theorem mem_key (t : T) (v : V) :
    v ∈ D.key t ↔ v = D.path t 0 ∨ v = D.path t (Fin.last l) :=
  Sym2.mem_iff

/-- A positive-length simple path has distinct endpoints. -/
theorem endpoints_ne (hl : 0 < l) (t : T) :
    D.path t 0 ≠ D.path t (Fin.last l) := by
  intro h
  have he := congrArg Fin.val (D.injective t h)
  simp only [Fin.val_zero, Fin.val_last] at he
  omega

@[simp] theorem mem_resources (t : T) (e : Sym2 V) :
    e ∈ D.resources t ↔ ∃ j : Fin l, D.edge t j = e := by
  classical
  simp [resources]

/-- Membership with the consecutive edge displayed explicitly. -/
theorem mem_resources_iff (t : T) (e : Sym2 V) :
    e ∈ D.resources t ↔
      ∃ j : Fin l, s(D.path t j.castSucc, D.path t j.succ) = e :=
  D.mem_resources t e

@[simp] theorem edge_mem_resources (t : T) (j : Fin l) :
    D.edge t j ∈ D.resources t := (D.mem_resources t _).mpr ⟨j, rfl⟩

@[simp] theorem mem_labels_offset (t : T) (v : V) :
    v ∈ D.labels t ↔ ∃ j : Fin (l - 1), D.path t (interiorIndex j) = v := by
  classical
  simp [labels]

/-- Exact label membership in the full path coordinates. -/
theorem mem_labels (t : T) (v : V) :
    v ∈ D.labels t ↔ ∃ j : Fin (l + 1),
      0 < j.val ∧ j.val < l ∧ D.path t j = v := by
  rw [D.mem_labels_offset]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨interiorIndex j, by simp, by dsimp [interiorIndex]; omega, hj⟩
  · rintro ⟨j, hj0, hjl, hj⟩
    let k : Fin (l - 1) := ⟨j.val - 1, by omega⟩
    refine ⟨k, ?_⟩
    have hk : interiorIndex k = j := by
      apply Fin.ext
      dsimp [interiorIndex, k]
      omega
    rwa [hk]

/-- All consecutive original edges of one simple path are distinct. -/
theorem edge_injective (t : T) : Function.Injective (D.edge t) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with h | h
  · exact Fin.castSucc_injective l (D.injective t h.1)
  · have h₁ := congrArg Fin.val (D.injective t h.1)
    have h₂ := congrArg Fin.val (D.injective t h.2)
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega

@[simp] theorem resources_card (t : T) : (D.resources t).card = l := by
  classical
  rw [resources, Finset.card_image_of_injective _ (D.edge_injective t)]
  simp

theorem resources_card_le (t : T) : (D.resources t).card ≤ l := by
  rw [D.resources_card]

@[simp] theorem labels_card (t : T) : (D.labels t).card = l - 1 := by
  classical
  have hi : Function.Injective (fun j : Fin (l - 1) => D.path t (interiorIndex j)) :=
    (D.injective t).comp interiorIndex_injective
  rw [labels, Finset.card_image_of_injective _ hi]
  simp

theorem labels_card_le (t : T) : (D.labels t).card ≤ l - 1 := by
  rw [D.labels_card]

theorem labels_nonempty (hl : 2 ≤ l) (t : T) : (D.labels t).Nonempty := by
  rw [← Finset.card_pos, D.labels_card]
  omega

theorem resources_nonempty (hl : 0 < l) (t : T) : (D.resources t).Nonempty := by
  rw [← Finset.card_pos, D.resources_card]
  exact hl

@[simp] theorem first_notMem_labels (t : T) : D.path t 0 ∉ D.labels t := by
  intro h
  obtain ⟨j, hj0, _, hj⟩ := (D.mem_labels _ _).mp h
  have := congrArg Fin.val (D.injective t hj)
  simp only [Fin.val_zero] at this
  omega

@[simp] theorem last_notMem_labels (t : T) : D.path t (Fin.last l) ∉ D.labels t := by
  intro h
  obtain ⟨j, _, hjl, hj⟩ := (D.mem_labels _ _).mp h
  have := congrArg Fin.val (D.injective t hj)
  simp only [Fin.val_last] at this
  omega

/-- A token never labels its own auxiliary endpoints. -/
theorem notMem_labels_of_mem_key (t : T) {v : V} (hv : v ∈ D.key t) :
    v ∉ D.labels t := by
  rcases (D.mem_key t v).mp hv with rfl | rfl
  · exact D.first_notMem_labels t
  · exact D.last_notMem_labels t

/-- Every represented original edge belongs to the graph. -/
theorem resources_subset_edgeSet (t : T) : (D.resources t : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨j, rfl⟩ := (D.mem_resources _ _).mp he
  exact D.adjacent t j

/-- Finite-set form of the original-graph edge containment. -/
theorem resources_subset_edgeFinset [Fintype G.edgeSet] (t : T) : D.resources t ⊆ G.edgeFinset := by
  intro e he
  exact SimpleGraph.mem_edgeFinset.mpr (D.resources_subset_edgeSet t he)

end PathData

end TokenPath
