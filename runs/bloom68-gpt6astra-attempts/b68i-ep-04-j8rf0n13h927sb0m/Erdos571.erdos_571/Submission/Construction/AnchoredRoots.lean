import Submission.Construction.Anchored

/-! # Root sets and vertex counts in anchored subdivisions -/

open SimpleGraph

namespace Erdos571Proof

open Classical

variable {V A : Type*} {G : SimpleGraph V} {c : G.Coloring (Fin 2)} {k : ℕ}

/-- Retain all old roots, make every retained anchor a root, and no interior a root. -/
noncomputable def anchoredRoots [Fintype A] (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (k : ℕ) (R : Finset V) : Finset (AnchoredVertex G c k A) :=
  R.map ⟨oldVertex, Sum.inl_injective⟩ ∪
    Finset.univ.map ⟨anchorVertex, fun _ _ h => Sum.inr_injective (Sum.inr_injective h)⟩

@[simp] theorem oldVertex_mem_anchoredRoots [Fintype A] (R : Finset V) (v : V) :
    oldVertex v ∈ anchoredRoots (A := A) G c k R ↔ v ∈ R := by
  simp [anchoredRoots, Finset.mem_map]

@[simp] theorem innerVertex_not_mem_anchoredRoots [Fintype A] (R : Finset V)
    (e : OrientedEdge G c) (i : Fin k) :
    innerVertex e i ∉ anchoredRoots (A := A) G c k R := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨v, _, hv⟩ := Finset.mem_map.mp h
    cases hv
  · obtain ⟨v, _, hv⟩ := Finset.mem_map.mp h
    cases hv

@[simp] theorem anchorVertex_mem_anchoredRoots [Fintype A] (R : Finset V) (a : A) :
    anchorVertex a ∈ anchoredRoots G c k R := by
  exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)

/-- Exact root count, including precisely the retained anchors. -/
theorem anchoredRoots_card [Fintype A] (R : Finset V) :
    (anchoredRoots (A := A) G c k R).card = R.card + Fintype.card A := by
  rw [anchoredRoots, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    simp [Finset.mem_map] at hy

/-- Nonempty old roots stay nonempty. -/
theorem anchoredRoots_nonempty [Fintype A] {R : Finset V} (hR : R.Nonempty) :
    (anchoredRoots (A := A) G c k R).Nonempty := by
  obtain ⟨r, hr⟩ := hR
  exact ⟨oldVertex r, (oldVertex_mem_anchoredRoots R r).mpr hr⟩

/-- Exact total vertex count of an anchored subdivision. -/
theorem anchoredVertex_card [Fintype V] [Fintype A] :
    Fintype.card (AnchoredVertex G c k A) =
      Fintype.card V + k * G.edgeSet.ncard + Fintype.card A := by
  simp [AnchoredVertex, card_orientedEdge, Nat.mul_comm, Nat.add_assoc]

/-- Exact nonroot count; retaining or discarding unused anchors does not affect it. -/
theorem anchoredGraph_nonrootCount [Fintype V] [Fintype A] (R : Finset V) :
    Fintype.card (AnchoredVertex G c k A) - (anchoredRoots (A := A) G c k R).card =
      (Fintype.card V - R.card) + k * G.edgeSet.ncard := by
  rw [anchoredVertex_card, anchoredRoots_card]
  have hR := Finset.card_le_univ R
  omega

/-- On a replacement path only old endpoints can be roots. -/
theorem pathVertex_mem_anchoredRoots_iff [Fintype A] (R : Finset V)
    (e : OrientedEdge G c) (i : Fin (k + 2)) :
    pathVertex e i ∈ anchoredRoots (A := A) G c k R ↔
      (i.val = 0 ∧ e.1.1 ∈ R) ∨ (i.val = k + 1 ∧ e.1.2 ∈ R) := by
  unfold pathVertex
  split_ifs with h₀ h₁
  · simp [h₀]
  · simp [h₁]
  · simp [h₀, h₁]

/-- Independence is preserved when spokes meet only old nonroots. -/
theorem anchoredGraph_roots_independent [Fintype A] (T R : Finset V)
    (a : {v // v ∈ T} → A) (hR : G.IsIndepSet (R : Set V)) (hTR : Disjoint T R) :
    (anchoredGraph G c k T a).IsIndepSet (anchoredRoots (A := A) G c k R : Set _) := by
  intro x hx y hy hxy hadj
  obtain ⟨e, he⟩ := (presentedGraph_adj_iff _ _ (anchored_endpoints_ne T a) x y).mp hadj
  have hnot : ∀ e : AnchoredEdge G c k T,
      anchoredLeft T e ∈ anchoredRoots (A := A) G c k R →
      anchoredRight T a e ∈ anchoredRoots (A := A) G c k R → False := by
    rintro (⟨e, i⟩ | v) h₀ h₁
    · have ha := (pathVertex_mem_anchoredRoots_iff R e i.castSucc).mp h₀
      have hb := (pathVertex_mem_anchoredRoots_iff R e i.succ).mp h₁
      have hr₀ : e.1.1 ∈ R := by
        rcases ha with h | h
        · exact h.2
        · have hh := i.isLt
          simp only [Fin.val_castSucc] at h
          omega
      have hr₁ : e.1.2 ∈ R := by
        rcases hb with h | h
        · simp only [Fin.val_succ] at h
          omega
        · exact h.2
      exact hR hr₀ hr₁ e.2.1.ne e.2.1
    · have hv : v.val ∈ R := (oldVertex_mem_anchoredRoots R v).mp h₀
      exact Finset.disjoint_left.mp hTR v.property hv
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hnot e hx hy
  · exact hnot e hy hx

end Erdos571Proof
