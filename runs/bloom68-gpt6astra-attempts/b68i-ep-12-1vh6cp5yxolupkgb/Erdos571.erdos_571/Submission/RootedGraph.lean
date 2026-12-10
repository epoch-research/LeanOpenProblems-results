import Submission.ApexSubdivision

/-!
# Finite bipartite rooted graphs

Roots are independent. Powers identify exactly the labelled roots, and retain a
separate copy of every nonroot in each petal. All density inequalities use
natural-number products, so no positivity or division conventions are hidden.
-/

set_option maxHeartbeats 2000000
namespace Turan

open Finset SimpleGraph

/-- A finite graph with a specified proper Boolean colouring and independent roots. -/
structure RootedGraph where
  Vertex : Type
  fintype : Fintype Vertex
  graph : SimpleGraph Vertex
  roots : Finset Vertex
  color : Vertex → Bool
  proper : ProperBoolColor graph color
  independent : ∀ ⦃x y⦄, x ∈ roots → y ∈ roots → ¬ graph.Adj x y

attribute [instance] RootedGraph.fintype

namespace RootedGraph

noncomputable instance (F : RootedGraph) : DecidableEq F.Vertex := Classical.decEq _
noncomputable instance (F : RootedGraph) : DecidableRel F.graph.Adj := Classical.decRel _

variable (F : RootedGraph)

/-- Original vertices which are not roots. -/
noncomputable def nonroots : Finset F.Vertex := Finset.univ \ F.roots

@[simp] theorem mem_nonroots (x : F.Vertex) : x ∈ F.nonroots ↔ x ∉ F.roots := by
  classical
  simp [nonroots]

abbrev Roots := {x : F.Vertex // x ∈ F.roots}
abbrev Nonroots := {x : F.Vertex // x ∉ F.roots}
abbrev Edge := OrientedEdge F.graph F.color

/-- Number of nonroots. -/
noncomputable def a : ℕ := F.nonroots.card
/-- Number of edges, represented once each, from false to true. -/
noncomputable def b : ℕ := Fintype.card F.Edge

@[simp] theorem card_nonroots [Fintype F.Nonroots] : Fintype.card F.Nonroots = F.a :=
  Fintype.card_of_subtype F.nonroots F.mem_nonroots

@[simp] theorem natCard_nonroots : Nat.card F.Nonroots = F.a := by
  rw [Nat.card_eq_fintype_card, card_nonroots]

/-- Edges incident with at least one member of `S`. -/
noncomputable def incidentEdges (S : Finset F.Vertex) : Finset F.Edge :=
  Finset.univ.filter fun e => e.val.1 ∈ S ∨ e.val.2 ∈ S

@[simp] theorem mem_incidentEdges (S : Finset F.Vertex) (e : F.Edge) :
    e ∈ F.incidentEdges S ↔ e.val.1 ∈ S ∨ e.val.2 ∈ S := by
  classical
  simp [incidentEdges]

/-- The integral version of `e(S)/|S| ≥ b/a`, including the empty set. -/
def Balanced : Prop :=
  ∀ S : Finset F.Vertex, S ⊆ F.nonroots → F.b * S.card ≤ F.a * (F.incidentEdges S).card

/-- Structural hypotheses used by the recursion, apart from balance. -/
def Admissible : Prop := F.graph.Connected ∧ F.roots.Nonempty ∧ F.nonroots.Nonempty

/-- The common roots, together with the separately labelled nonroot petals. -/
abbrev PowerVertex (t : ℕ) := F.Roots ⊕ (Fin t × F.Nonroots)

def projection {t : ℕ} : F.PowerVertex t → F.Vertex
  | .inl r => r.val
  | .inr (_, v) => v.val

def Compatible {t : ℕ} : F.PowerVertex t → F.PowerVertex t → Prop
  | .inr (i, _), .inr (j, _) => i = j
  | _, _ => True

/-- The `t`-fold rooted power. -/
def power (t : ℕ) : SimpleGraph (F.PowerVertex t) where
  Adj x y := F.graph.Adj (F.projection x) (F.projection y) ∧ F.Compatible x y
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    cases x with
    | inl x => cases y <;> trivial
    | inr x =>
      cases y with
      | inl y => trivial
      | inr y => exact h.2.symm⟩
  loopless := ⟨fun x h => F.graph.loopless.irrefl _ h.1⟩

@[simp] theorem power_adj {t : ℕ} (x y : F.PowerVertex t) :
    (F.power t).Adj x y ↔ F.graph.Adj (F.projection x) (F.projection y) ∧ F.Compatible x y :=
  Iff.rfl

/-- The copy of an old vertex in petal `i`. Roots do not depend on `i`. -/
noncomputable def petal {t : ℕ} (i : Fin t) (v : F.Vertex) : F.PowerVertex t :=
  if hv : v ∈ F.roots then .inl ⟨v, hv⟩ else .inr (i, ⟨v, hv⟩)

@[simp] theorem projection_petal {t : ℕ} (i : Fin t) (v : F.Vertex) :
    F.projection (F.petal i v) = v := by
  classical
  unfold petal
  split <;> rfl

@[simp] theorem petal_root {t : ℕ} (i : Fin t) (r : F.Roots) :
    F.petal i r.val = .inl r := by
  simp [petal, r.property]

@[simp] theorem petal_nonroot {t : ℕ} (i : Fin t) (v : F.Nonroots) :
    F.petal i v.val = .inr (i, v) := by
  simp [petal, v.property]

theorem petal_injective {t : ℕ} (i : Fin t) : Function.Injective (F.petal i) := by
  intro x y h
  simpa using congrArg F.projection h

@[simp] theorem compatible_petal {t : ℕ} (i : Fin t) (x y : F.Vertex) :
    F.Compatible (F.petal i x) (F.petal i y) := by
  classical
  unfold petal
  split <;> split <;> simp [Compatible]

@[simp] theorem petal_adj {t : ℕ} (i : Fin t) (x y : F.Vertex) :
    (F.power t).Adj (F.petal i x) (F.petal i y) ↔ F.graph.Adj x y := by
  simp

/-- Each petal is an injective graph copy. -/
noncomputable def petalCopy {t : ℕ} (i : Fin t) : F.graph.Copy (F.power t) where
  toHom := { toFun := F.petal i, map_rel' := fun h => (F.petal_adj i _ _).2 h }
  injective' := F.petal_injective i

def powerColor (t : ℕ) : F.PowerVertex t → Bool := F.color ∘ F.projection

theorem powerColor_proper (t : ℕ) : ProperBoolColor (F.power t) (F.powerColor t) :=
  fun _ _ h => F.proper h.1

theorem power_isBipartite (t : ℕ) : (F.power t).IsBipartite :=
  (F.powerColor_proper t).isBipartite

theorem edge_has_nonroot (e : F.Edge) : e.val.1 ∉ F.roots ∨ e.val.2 ∉ F.roots := by
  by_contra h
  push Not at h
  exact F.independent h.1 h.2 e.property.1

@[simp] theorem incidentEdges_nonroots : F.incidentEdges F.nonroots = Finset.univ := by
  classical
  ext e
  simpa using F.edge_has_nonroot e

/-- An edge of a power comes from one and only one petal. -/
theorem power_adj_exists_petal {t : ℕ} {x y : F.PowerVertex t}
    (h : (F.power t).Adj x y) :
    ∃ i : Fin t, F.petal i (F.projection x) = x ∧ F.petal i (F.projection y) = y := by
  rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨j, y⟩
  · exact False.elim (F.independent x.property y.property h.1)
  · exact ⟨j, F.petal_root j x, F.petal_nonroot j y⟩
  · exact ⟨i, F.petal_nonroot i x, F.petal_root i y⟩
  · have hij : i = j := h.2
    subst j
    exact ⟨i, F.petal_nonroot i x, F.petal_nonroot i y⟩

/-- Connected powers, provided that there is at least one petal and a common root. -/
theorem power_connected {t : ℕ} (ht : 0 < t) (hconn : F.graph.Connected)
    (hroot : F.roots.Nonempty) : (F.power t).Connected := by
  classical
  obtain ⟨r, hr⟩ := hroot
  let root : F.PowerVertex t := .inl ⟨r, hr⟩
  have reach : ∀ x : F.PowerVertex t, (F.power t).Reachable root x := by
    intro x
    rcases x with x | ⟨i, x⟩
    · have h := (hconn r x.val).map (F.petalCopy ⟨0, ht⟩).toHom
      simpa [root, petalCopy, petal, hr, x.property] using h
    · have h := (hconn r x.val).map (F.petalCopy i).toHom
      simpa [root, petalCopy, petal, hr, x.property] using h
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨root, reach⟩

end RootedGraph

/-- Forgetting the orientation gives a bijection with the actual unordered edges. -/
theorem orientedEdge_to_edgeSet_bijective {V : Type*} (B : SimpleGraph V) (c : V → Bool)
    (hc : ProperBoolColor B c) :
    Function.Bijective (fun e : OrientedEdge B c =>
      (⟨s(e.val.1, e.val.2), e.property.1⟩ : B.edgeSet)) := by
  constructor
  · intro e f h
    have h' : s(e.val.1, e.val.2) = s(f.val.1, f.val.2) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp h' with h' | h'
    · exact Subtype.ext (Prod.ext h'.1 h'.2)
    · have := e.property.2.1
      rw [h'.1, f.property.2.2] at this
      contradiction
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : B.Adj x y := he
      have hne := hc hxy
      cases hx : c x <;> cases hy : c y
      · exact False.elim (hne (hx.trans hy.symm))
      · exact ⟨⟨(x, y), hxy, hx, hy⟩, rfl⟩
      · exact ⟨⟨(y, x), hxy.symm, hy, hx⟩, Subtype.ext (Sym2.eq_swap)⟩
      · exact False.elim (hne (hx.trans hy.symm))

theorem card_orientedEdge {V : Type*} [Fintype V] (B : SimpleGraph V)
    (c : V → Bool) (hc : ProperBoolColor B c) [DecidableRel B.Adj] :
    Fintype.card (OrientedEdge B c) = B.edgeFinset.card := by
  classical
  rw [SimpleGraph.edgeFinset_card]
  exact Fintype.card_of_bijective (orientedEdge_to_edgeSet_bijective B c hc)

namespace RootedGraph

variable (F : RootedGraph)

theorem b_eq_card_edgeFinset (F : RootedGraph) : F.b = F.graph.edgeFinset.card :=
  card_orientedEdge F.graph F.color F.proper

/-- Label an oriented power edge by its petal and its old oriented edge. -/
noncomputable def powerEdge {t : ℕ} (p : Fin t × F.Edge) :
    OrientedEdge (F.power t) (F.powerColor t) :=
  ⟨(F.petal p.1 p.2.val.1, F.petal p.1 p.2.val.2),
    (F.petal_adj _ _ _).2 p.2.property.1,
    by simpa [powerColor, Function.comp_def] using p.2.property.2.1,
    by simpa [powerColor, Function.comp_def] using p.2.property.2.2⟩

theorem powerEdge_bijective (F : RootedGraph) (t : ℕ) : Function.Bijective (@F.powerEdge t) := by
  constructor
  · rintro ⟨i, e⟩ ⟨j, f⟩ h
    have h1 := congrArg (fun z => F.projection z.val.1) h
    have h2 := congrArg (fun z => F.projection z.val.2) h
    simp only [powerEdge, projection_petal] at h1 h2
    have hef : e = f := Subtype.ext (Prod.ext h1 h2)
    subst f
    have hij : i = j := by
      rcases F.edge_has_nonroot e with he | he
      · have h' := congrArg (fun z => z.val.1) h
        simpa [powerEdge, petal, he] using h'
      · have h' := congrArg (fun z => z.val.2) h
        simpa [powerEdge, petal, he] using h'
    subst j
    rfl
  · intro e
    obtain ⟨i, hi, hj⟩ := F.power_adj_exists_petal e.property.1
    let f : F.Edge := ⟨(F.projection e.val.1, F.projection e.val.2),
      e.property.1.1, e.property.2⟩
    refine ⟨(i, f), Subtype.ext ?_⟩
    exact Prod.ext hi hj

/-- Independent roots ensure that no old edges are identified between petals. -/
@[simp] theorem card_power_edges (F : RootedGraph) (t : ℕ) :
    letI : DecidableRel (F.power t).Adj := Classical.decRel _
    (F.power t).edgeFinset.card = t * F.b := by
  classical
  rw [← card_orientedEdge (F.power t) (F.powerColor t) (F.powerColor_proper t),
    ← Fintype.card_of_bijective (F.powerEdge_bijective t)]
  simp [b]

@[simp] theorem card_powerVertex (F : RootedGraph) (t : ℕ) :
    Fintype.card (F.PowerVertex t) = F.roots.card + t * F.a := by
  classical
  simp only [PowerVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_nonroots, Roots, Fintype.card_coe]

/-- The initial witness: an edge with one endpoint rooted. -/
noncomputable abbrev rootedEdge : RootedGraph where
  Vertex := Bool
  fintype := inferInstance
  graph := ⊤
  roots := {false}
  color := id
  proper := fun _ _ h => h
  independent := by simp

@[simp] theorem rootedEdge_nonroots : rootedEdge.nonroots = {true} := by
  ext x
  cases x <;> simp [nonroots, rootedEdge]

@[simp] theorem rootedEdge_a : rootedEdge.a = 1 := by simp [a]

@[simp] theorem rootedEdge_b : rootedEdge.b = 1 := by
  change Fintype.card (OrientedEdge (⊤ : SimpleGraph Bool) id) = 1
  rw [card_orientedEdge _ _ (fun _ _ h => h),
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  decide

theorem rootedEdge_balanced : rootedEdge.Balanced := by
  intro S hS
  rw [rootedEdge_nonroots, Finset.subset_singleton_iff] at hS
  rcases hS with rfl | rfl
  · simp
  · have h : rootedEdge.incidentEdges {true} = Finset.univ := by
      rw [← rootedEdge_nonroots, incidentEdges_nonroots]
    rw [h, Finset.card_univ]
    change rootedEdge.b * _ ≤ rootedEdge.a * rootedEdge.b
    simp only [rootedEdge_b, rootedEdge_a, Finset.card_singleton, le_refl]

theorem rootedEdge_admissible : rootedEdge.Admissible := by
  refine ⟨?_, ?_, ?_⟩
  · exact (SimpleGraph.connected_iff_exists_forall_reachable _).2
      ⟨false, fun w => SimpleGraph.reachable_top⟩
  · exact ⟨false, by simp [rootedEdge]⟩
  · rw [rootedEdge_nonroots]
    exact Finset.singleton_nonempty _


/-- Oriented edges and unordered edges represent the same finite set. -/
noncomputable def edgeEquiv (F : RootedGraph) : F.Edge ≃ F.graph.edgeSet :=
  Equiv.ofBijective (fun e => ⟨s(e.val.1, e.val.2), e.property.1⟩)
    (orientedEdge_to_edgeSet_bijective F.graph F.color F.proper)

@[simp] theorem edgeEquiv_val (F : RootedGraph) (e : F.Edge) :
    (F.edgeEquiv e).val = s(e.val.1, e.val.2) := rfl

theorem exists_mem_sym2_iff {V : Type*} (S : Finset V) (x y : V) :
    (∃ v ∈ S, v ∈ s(x, y)) ↔ x ∈ S ∨ y ∈ S := by
  simp only [Sym2.mem_iff, and_or_left, exists_or, exists_eq_right]

/-- Count incident edges using any bijective labelling of the unordered edges. -/
theorem card_incidentEdges_via_equiv (F : RootedGraph) {ι : Type*} [Fintype ι]
    (E : ι ≃ F.graph.edgeSet) (S : Finset F.Vertex) :
    (F.incidentEdges S).card = ∑ i : ι, if ∃ v ∈ S, v ∈ (E i).val then 1 else 0 := by
  classical
  calc
    (F.incidentEdges S).card =
        ∑ e : F.Edge, if ∃ v ∈ S, v ∈ (F.edgeEquiv e).val then 1 else 0 := by
      simp only [incidentEdges, Finset.card_filter, edgeEquiv_val, exists_mem_sym2_iff]
    _ = ∑ e : F.graph.edgeSet, if ∃ v ∈ S, v ∈ e.val then 1 else 0 := F.edgeEquiv.sum_comp (fun e : F.graph.edgeSet => if ∃ v ∈ S, v ∈ e.val then 1 else 0)
    _ = _ := (E.sum_comp (fun e : F.graph.edgeSet => if ∃ v ∈ S, v ∈ e.val then 1 else 0)).symm


/-- Every rooted graph in this interface is bipartite. -/
theorem isBipartite (F : RootedGraph) : F.graph.IsBipartite := F.proper.isBipartite

theorem Admissible.a_pos {F : RootedGraph} (h : F.Admissible) : 0 < F.a :=
  Finset.card_pos.mpr h.2.2

theorem Admissible.b_pos {F : RootedGraph} (h : F.Admissible) : 0 < F.b := by
  obtain ⟨r, hr⟩ := h.2.1
  obtain ⟨v, hv⟩ := h.2.2
  have hrv : r ≠ v := fun heq => (F.mem_nonroots v).mp hv (heq ▸ hr)
  obtain ⟨w, hw⟩ := (h.1 r v).nonempty_neighborSet_left hrv
  rw [b_eq_card_edgeFinset, Finset.card_pos]
  exact ⟨s(r, w), SimpleGraph.mem_edgeFinset.mpr hw⟩

/-- An injective relabelling of the petals gives an injective graph copy. -/
def powerCopy {t u : ℕ} (e : Fin t ↪ Fin u) : (F.power t).Copy (F.power u) where
  toHom := {
    toFun := Sum.map id (Prod.map e id)
    map_rel' := by
      intro x y h
      rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨j, y⟩
      · exact ⟨h.1, trivial⟩
      · exact ⟨h.1, trivial⟩
      · exact ⟨h.1, trivial⟩
      · exact ⟨h.1, congrArg e h.2⟩ }
  injective' := by
    intro x y h
    change Sum.map id (Prod.map e id) x = Sum.map id (Prod.map e id) y at h
    rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨j, y⟩ <;>
      simp only [Sum.map_inl, Sum.map_inr, Prod.map_apply, id_eq, Sum.inl.injEq,
        Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, Prod.mk.injEq] at h
    · exact congrArg Sum.inl h
    · exact congrArg Sum.inr (Prod.ext (e.injective h.1) h.2)

theorem power_isContained {t u : ℕ} (h : t ≤ u) : F.power t ⊑ F.power u :=
  ⟨F.powerCopy ⟨Fin.castLE h, Fin.castLE_injective h⟩⟩

/-- A lower bound persists when the number of petals is increased. -/
theorem power_lowerBound_mono {t u : ℕ} (htu : t ≤ u) (α : ℝ)
    (h : LowerBound (F.power t) α) : LowerBound (F.power u) α := by
  obtain ⟨c, hc, N, h⟩ := h
  refine ⟨c, hc, N, fun n hn => le_trans (h n hn) ?_⟩
  exact_mod_cast (F.power_isContained htu).extremalNumber_le (n := n)


/-- Instance-independent edge count. -/
theorem b_eq_natCard_edgeSet (F : RootedGraph) : F.b = Nat.card F.graph.edgeSet := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_of_bijective (orientedEdge_to_edgeSet_bijective F.graph F.color F.proper)

/-- The roots/nonroots partition gives the total number of vertices. -/
theorem card_vertices (F : RootedGraph) : F.a + F.roots.card = Fintype.card F.Vertex := by
  simpa [a, nonroots] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F.roots)

/-- With at least one root, connectedness implies `a ≤ b`. -/
theorem a_le_b_of_connected (F : RootedGraph) (hc : F.graph.Connected)
    (hr : F.roots.Nonempty) : F.a ≤ F.b := by
  have h := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, ← F.b_eq_natCard_edgeSet] at h
  have hp := Finset.card_pos.mpr hr
  have hv := F.card_vertices
  omega

theorem Admissible.a_le_b {F : RootedGraph} (h : F.Admissible) : F.a ≤ F.b :=
  F.a_le_b_of_connected h.1 h.2.1

end RootedGraph
end Turan
