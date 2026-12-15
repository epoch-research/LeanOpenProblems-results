import Submission.HN.PairCutLift
import Submission.HN.PairCutConnectors

/-! # Removing one edge of the projected triangle -/

open Set ContinuousMap HN.PairCut
open scoped Sym2

namespace HN.Rim

/-- The graph underlying a triangle with one specified edge deleted. -/
def triangleWithoutEdge (a b : Fin 3) : SimpleGraph (Fin 3) :=
  (⊤ : SimpleGraph (Fin 3)).deleteEdges ({s(a,b)} : Finset (Sym2 (Fin 3)))

@[simp] theorem triangleWithoutEdge_adj (a b u v : Fin 3) :
    (triangleWithoutEdge a b).Adj u v ↔ u ≠ v ∧ s(u,v) ≠ s(a,b) := by
  rw [triangleWithoutEdge, SimpleGraph.deleteEdges_adj, Finset.coe_singleton, Set.mem_singleton_iff]
  rfl

theorem triangleWithoutEdge_isTree {a b : Fin 3} (hab : a ≠ b) : (triangleWithoutEdge a b).IsTree := by
  classical
  let G := triangleWithoutEdge a b
  have hcard : ((Finset.univ : Finset (Fin 3)) \ {a,b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hab]
    decide
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ : Finset (Fin 3)) \ {a,b}).card by
    rw [hcard]; decide)
  have hc' : c ≠ a ∧ c ≠ b := by simpa using (Finset.mem_sdiff.mp hc).2
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · refine (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨c,fun x ↦ ?_⟩
    by_cases hx : c = x
    · exact hx ▸ SimpleGraph.Reachable.rfl
    · have h : G.Adj c x := (triangleWithoutEdge_adj a b c x).mpr ⟨hx, fun he ↦ by
        rcases Sym2.eq_iff.mp he with h | h
        · exact hc'.1 h.1
        · exact hc'.2 h.1⟩
      exact h.reachable
  · let T := (⊤ : SimpleGraph (Fin 3))
    have he : s(a,b) ∈ T.edgeFinset := (SimpleGraph.mem_edgeFinset (G := T)).2 ((SimpleGraph.mem_edgeSet T).2 hab)
    have hT : T.edgeFinset.card = 3 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      decide
    change Nat.card (T.deleteEdges (↑({s(a,b)} : Finset (Sym2 (Fin 3))))).edgeSet + 1 = Nat.card (Fin 3)
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, SimpleGraph.edgeFinset_deleteEdges,
      Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem he, hT,
      Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A map into the triangle is nullhomotopic if one open edge is absent from its image. -/
theorem nullhomotopic_triangle_omits_edge {X : Type*} [TopologicalSpace X] (f : C(X, triangleSkeleton))
    {a b : Fin 3} (hab : a ≠ b) (hf : ∀ x, ¬ (0 < (f x).val a ∧ 0 < (f x).val b)) : f.Nullhomotopic := by
  let G := triangleWithoutEdge a b
  have hG (x : X) : (f x).val ∈ skeleton G := by
    have h := (mem_skeleton_iff (⊤ : SimpleGraph (Fin 3)) _).mp (f x).property
    refine (mem_skeleton_iff G _).mpr ⟨h.1,h.2.1,fun i j hij hi hj ↦ ?_⟩
    refine (triangleWithoutEdge_adj a b i j).mpr ⟨hij,?_⟩
    intro he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hf x ⟨hi,hj⟩
    · exact hf x ⟨hj,hi⟩
  let g : C(X, skeleton G) := ⟨fun x ↦ ⟨(f x).val,hG x⟩, (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  let inc := skeletonMap id (respects_top G (id : Fin 3 → Fin 3))
  have he : inc.comp g = f := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (push_id (f x).val)
  exact he ▸ (nullhomotopic_to_tree_skeleton (triangleWithoutEdge_isTree hab) g).comp_right inc

theorem TriangleReduction.missing_connector {P : Paint} {p : ℂ} (T : TriangleReduction P p) :
    ∃ a b : Fin 3, a ≠ b ∧ ¬ HasPairConnector P p (T.embed a) (T.embed b) := by
  rcases triangle_missing_pairConnector P (p := p)
    (T.embed.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (T.embed.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    (T.embed.injective.ne (by decide : (1 : Fin 3) ≠ 2)) with h | h | h
  · exact ⟨0,1,by decide,h⟩
  · exact ⟨0,2,by decide,h⟩
  · exact ⟨1,2,by decide,h⟩

/-- A local graph map omitting one open triangle edge is null, also in the full global graph. -/
theorem TriangleReduction.nullhomotopic_omits_edge {P : Paint} {p : ℂ} (T : TriangleReduction P p)
    {X : Type*} [TopologicalSpace X] (f : C(X, survivingSkeleton P p))
    {a b : Fin 3} (hab : a ≠ b)
    (hf : ∀ x, ¬ (0 < (includeSurviving P p (f x)).val (T.embed a) ∧
      0 < (includeSurviving P p (f x)).val (T.embed b))) : ((includeSurviving P p).comp f).Nullhomotopic :=
  (T.nullhomotopic_iff_projection f).mpr (nullhomotopic_triangle_omits_edge _ hab
    (fun x ↦ T.project_omits_edge hab (hf x)))

/-- Local data can be tested directly on a five-coordinate map. In addition to the
root cuts, omitting any one edge of its surviving triangle makes the map null. -/
theorem TriangleReduction.nullhomotopic_global_omits_edge {P : Paint} {p : ℂ} (T : TriangleReduction P p)
    {X : Type*} [TopologicalSpace X] (f : C(X, globalSkeleton))
    (hceil : ∀ x i, 0 < (f x).val i → i ∈ P.labels p)
    (hcut : ∀ x i j, ({i,j} : Finset Label) ∈ rootMenu P p → ¬ (0 < (f x).val i ∧ 0 < (f x).val j))
    {a b : Fin 3} (hab : a ≠ b)
    (hf : ∀ x, ¬ (0 < (f x).val (T.embed a) ∧ 0 < (f x).val (T.embed b))) : f.Nullhomotopic := by
  have hzero (x : X) := include_restrictSurviving P p (f x) (hceil x) (hcut x)
  have h := T.nullhomotopic_omits_edge (liftLocalMap P p f hceil hcut) hab (fun x ↦ by
    change ¬ (0 < (includeSurviving P p (restrictSurviving P p (f x) (hceil x) (hcut x))).val (T.embed a) ∧
      0 < (includeSurviving P p (restrictSurviving P p (f x) (hceil x) (hcut x))).val (T.embed b))
    rw [hzero x]
    exact hf x)
  rwa [include_liftLocalMap] at h

end HN.Rim
