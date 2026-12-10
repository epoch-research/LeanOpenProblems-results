import Submission.PathMass
import Submission.ApexCount
/-! Bridge from PathCount's lightness predicate to the independently counted shadow. -/
namespace Erdos571.PathCount
open SimpleGraph Finset
open Fintype (card)
variable {V : Type} {G : SimpleGraph V} {m : ℕ} {P : Finset (Tuple V (m+3))}

theorem Light.to_lightSlices {L : ℕ} (h : Light P (m+1) L) : ApexCount.LightSlices P L := by
  classical
  intro s l hs _ hk xy
  refine (card_le_card ?_).trans (h s l (by omega) hk xy)
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨hp,hxy⟩ := ApexCount.mem_fiber.mp hp
  exact mem_filter.mpr ⟨mem_image_of_mem _ hp, hxy⟩

theorem isPath_of_subset_paths [Fintype V] (h : P ⊆ paths G (m+3)) :
    ∀ p ∈ P, ApexCount.IsPath G p := fun _ hp ↦
  ⟨(mem_paths.mp (h hp)).2, (mem_paths.mp (h hp)).1⟩

/-- Convenient integral degree inequality, with the input planned for exists_light. -/
theorem exists_light_shadow [Fintype V] [Nonempty V] [DecidableRel G.Adj] {d C L : ℕ} (hd : 0 < d)
    (hp : P ⊆ paths G (m+3)) (hcount : card V * d^(m+3) ≤ C*P.card) (hl : Light P (m+1) L) :
    ∃ a b : V, ∃ X : ApexCount.Extraction G P a b,
      X.graph.IsBipartite ∧ card X.Vertex ≤ 2 * G.maxDegree ∧
      d^(m+3) ≤ card V * (C*ApexCount.loss m (max 1 L) (L*L)) * Nat.card X.graph.edgeSet := by
  have hn : P.Nonempty := by
    by_contra! he
    have hpos : 0 < card V * d^(m+3) := Nat.mul_pos Fintype.card_pos (pow_pos hd _)
    simp [he] at hcount
    omega
  obtain ⟨a,b,X,hb,hv,hs⟩ := ApexCount.exists_graph_of_lightSlices hn (isPath_of_subset_paths hp) hl.to_lightSlices
  refine ⟨a,b,X,hb,hv,Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := V))⟩
  exact hcount.trans ((Nat.mul_le_mul_left C hs).trans_eq (by ring))
end Erdos571.PathCount
