import Submission.AlgGraph

/-! Size of the host and a deterministic lower bound on its number of edges.
No restriction on the coefficients is needed for either count. -/
namespace E571.Alg
open Function SimpleGraph
noncomputable section

theorem card_vertices (P : Rooted) (hab : P.a ≤ P.b) (K : Type*) [Fintype K] :
    Fintype.card (V P K) = Fintype.card K ^ P.b := by
  simp only [V, Head, Tail, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add,
    Nat.add_sub_of_le hab]

/-- All source/tail queries give distinct oriented pairs.  The exceptional loop
queries inject into the vertex set, the others into the darts of the host. -/
theorem graph_mass (P : Rooted) (hab : P.a ≤ P.b) (K : Type) [Fintype K] [CommSemiring K]
    (θ : I P → K) :
    Fintype.card K ^ (2 * P.b - P.a) ≤ Fintype.card K ^ P.b + 2 * edges (graph P θ) := by
  classical
  let G := graph P θ
  let T := Tail P → K
  let dst (p : V P K × T) : V P K := (phi P θ p.1 p.2,p.2)
  let enc (p : V P K × T) : V P K ⊕ G.Dart := if h : p.1 = dst p then .inl p.1 else
    .inr ⟨(p.1,dst p),h,Or.inl rfl⟩
  let dec : V P K ⊕ G.Dart → V P K × T := Sum.elim (fun x => (x,x.2)) (fun d => (d.fst,d.snd.2))
  have hl : LeftInverse dec enc := by
    intro p
    dsimp only [enc]; split
    · rename_i h
      exact Prod.ext rfl (congrArg (fun z : V P K => z.2) h)
    · rfl
  have hc := Fintype.card_le_of_injective _ hl.injective
  rw [Fintype.card_prod, Fintype.card_sum, card_vertices P hab, G.dart_card_eq_twice_card_edges] at hc
  have hT : Fintype.card T = Fintype.card K ^ (P.b - P.a) := by simp [T,Tail]
  rw [hT, ← pow_add, show P.b + (P.b - P.a) = 2 * P.b - P.a by omega] at hc
  exact hc

end
end E571.Alg
