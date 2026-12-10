import Submission.RtExpansion
import Submission.RtBalls

/-! Search on the induced residual graph, and lift the short path back to the ambient graph. -/
namespace EG.Rt
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

theorem find_path {G U : SimpleGraph V} {s d : ℝ} (hG : Expands G s) (hs : 0 < s)
    (hd : ∀ v, (U.degree v : ℝ) ≤ d) (Z : Finset V) (hZ : Z.card + d ≤ s/2)
    {a b : V} (hab : a ≠ b) (ha : a ∉ Z) (hb : b ∉ Z) :
    ∃ q : G.Walk a b, q.IsPath ∧ (q.length : ℝ) ≤ 6 * Fintype.card V / s ∧
      Disjoint q.support.toFinset Z ∧ ∀ e ∈ q.edges, e ∉ U.edgeSet := by
  classical
  let W := univ \ Z
  let H : SimpleGraph W := (G \ U).induce (↑W : Set V)
  have hH : Expands H (s/2) := expands_residual Z hG hd (by linarith only [hZ])
  let a' : W := ⟨a, by simpa [W] using ha⟩
  let b' : W := ⟨b, by simpa [W] using hb⟩
  have hcard : 2 ≤ Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨a', b', fun h => hab
    (congrArg Subtype.val h)⟩
  have conn : H.Connected := (connected_iff H).mpr ⟨preconnected_of_expands hH (by positivity), ⟨a'⟩⟩
  obtain ⟨p, hp, hdist⟩ := conn.exists_path_of_dist a' b'
  have bound := pack_balls p hdist (by positivity : 0 ≤ s/2) (degree_of_expands hH hcard)
  have hW : (Fintype.card W : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_subtype_le _
  let f : H ↪g G \ U := SimpleGraph.Embedding.induce _
  let r : (G \ U).Walk a b := p.map f.toHom
  refine ⟨r.mapLe (G' := G) sdiff_le, (Walk.IsPath.map f.injective hp).mapLe _, ?_, ?_, ?_⟩
  · rw [Walk.length_mapLe]
    change ((p.map f.toHom).length : ℝ) ≤ _
    rw [Walk.length_map, le_div_iff₀ hs]
    linarith only [bound, hW]
  · rw [Walk.support_mapLe_eq_support]
    apply Finset.disjoint_left.mpr
    intro v hv
    change v ∈ (p.map f.toHom).support.toFinset at hv
    rw [List.mem_toFinset, Walk.support_map, List.mem_map] at hv
    obtain ⟨z, _, rfl⟩ := hv
    exact (mem_sdiff.mp z.property).2
  · rw [Walk.edges_mapLe_eq_edges]
    intro e he
    have h := r.edges_subset_edgeSet he
    rw [edgeSet_sdiff] at h
    exact h.2

end
end EG.Rt
