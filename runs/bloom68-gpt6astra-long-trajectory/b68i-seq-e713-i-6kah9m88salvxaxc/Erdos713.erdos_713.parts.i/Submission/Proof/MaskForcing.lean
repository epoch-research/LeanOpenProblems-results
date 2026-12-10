import Submission.Proof.MaskPositive

/-! Literal subdivision-with-pendants certificates, and their genuine
prescribed-shore forcing. There is no forcing oracle in any final API.
The support conclusion is important: auxiliary padding isolates cannot be used
as fictional labels, even if the supplied quotient has isolated vertices.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset Fintype Cleanup
namespace MaskCleanup
universe u v
noncomputable section
open scoped Classical

/-- Fixed, finite, actual quotient data. Reversing the named shores is allowed
but is specified once for the whole quotient, not edge by edge. -/
structure QuotientData {β : Type u} (Q : SimpleGraph β) (side : β → Bool) where
  t : ℕ
  ht : 3 ≤ t
  m : ℕ
  plan : ForestPlan (Fin t ⊕ Subdivision.ProperPair t) m
  embedding : Q.Copy (forestGraph (Subdivision.SubdivisionKt t) plan)
  reversed : Bool
  shore : ∀ b, side b = if reversed then !(forestSide branchSide plan (embedding b))
    else forestSide branchSide plan (embedding b)

/-- Genuine R119 qualitative forcing plus support of EVERY image. This is
proved from the full template; no nonisolation assumption on Q is needed. -/
theorem quotient_forcing {β : Type u} [Finite β] (Q : SimpleGraph β)
    (side : β → Bool) (q : QuotientData Q side)
    (c D : ℝ) (hc : 0 < c) (hD : 0 < D) :
    ∃ N : ℕ, ∀ (α : Type v) [Finite α] (G : SimpleGraph α) (U V : Set α),
      G.IsBipartiteWith U V → U ∪ V = Set.univ → N ≤ Nat.card α →
      c * (Nat.card α : ℝ) ^ (3/2 : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
      (∀ x, (Nat.card (G.neighborSet x) : ℝ) ≤ D * Real.sqrt (Nat.card α)) →
      ∃ f : Q.Copy G, Respects side U V f ∧ ∀ b, f b ∈ G.support := by
  obtain ⟨N,hN⟩ := prescribed_shore_forest_forcing.{v} q.t q.ht q.plan c D hc hD
  refine ⟨N, ?_⟩
  intro α _ G U V hUV hcover hn he hd
  have htemplate : ∀ x, ∃ y,
      (forestGraph (Subdivision.SubdivisionKt q.t) q.plan).Adj x y :=
    forestGraph_no_isolates _ (subdivision_no_isolates q.t (by have := q.ht; omega)) q.plan
  by_cases hr : q.reversed = true
  · obtain ⟨f,hf,_,_,_⟩ := hN α G V U hUV.symm (by simpa [Set.union_comm] using hcover) hn he hd
    refine ⟨f.comp q.embedding, ?_, ?_⟩
    · intro b
      have h := hf (q.embedding b)
      change f (q.embedding b) ∈ if side b then U else V
      rw [q.shore, hr]
      cases hs : forestSide branchSide q.plan (q.embedding b) <;> simpa [hs] using h
    · intro b
      obtain ⟨y,hy⟩ := htemplate (q.embedding b)
      exact (SimpleGraph.mem_support _).mpr ⟨f y,f.toHom.map_adj hy⟩
  · obtain ⟨f,hf,_,_,_⟩ := hN α G U V hUV hcover hn he hd
    refine ⟨f.comp q.embedding, ?_, ?_⟩
    · intro b
      have h := hf (q.embedding b)
      change f (q.embedding b) ∈ if side b then U else V
      simpa [q.shore b, hr] using h
    · intro b
      obtain ⟨y,hy⟩ := htemplate (q.embedding b)
      exact (SimpleGraph.mem_support _).mpr ⟨f y,f.toHom.map_adj hy⟩

end
end MaskCleanup
