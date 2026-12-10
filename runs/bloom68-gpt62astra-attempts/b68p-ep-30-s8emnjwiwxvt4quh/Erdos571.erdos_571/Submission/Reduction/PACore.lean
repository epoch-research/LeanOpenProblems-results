import Submission.Construction.PBase
import Submission.Extremal.F571Peeling

/-! A genuinely almost-regular bipartite graph, relabelled on a `Fin` type,
with its injective homomorphism into the original host. -/
namespace PP.PA
open SimpleGraph Finset
noncomputable section
open Classical

/-- Output of regularization. Neither `n` nor `d` is an input host parameter. -/
structure Core {V : Type} (G : SimpleGraph V) (K : ℕ) where
  n : ℕ
  d : ℕ
  pos : 0 < n
  graph : SimpleGraph (Fin n)
  incl : Copy graph G
  col : Fin n → Bool
  proper : Proper graph col
  lower : ∀ v, d ≤ graph.degree v
  upper : ∀ v, graph.degree v ≤ K*d

variable {V W : Type} {G : SimpleGraph V} {K : ℕ}

theorem Core.degree_lt_order (Q : Core G K) : Q.d < Q.n := by
  let v : Fin Q.n := ⟨0,Q.pos⟩
  exact (Q.lower v).trans_lt (by simpa using Q.graph.degree_lt_card_verts v)

/-- The average lower bound in `LightBound`, with `c=1/2`. -/
theorem Core.half_dense (Q : Core G K) : (1/2 : ℝ)*Q.n*Q.d ≤ Q.graph.edgeFinset.card := by
  have hn : Q.n*Q.d ≤ 2*Q.graph.edgeFinset.card := calc
    _ = ∑ _ : Fin Q.n, Q.d := by simp
    _ ≤ ∑ v, Q.graph.degree v := sum_le_sum (fun v _ => Q.lower v)
    _ = _ := Q.graph.sum_degrees_eq_twice_card_edges
  have h : (Q.n : ℝ)*Q.d ≤ 2*(Q.graph.edgeFinset.card : ℝ) := by exact_mod_cast hn
  linarith only [h]

/-- Contrapositive of the low-degree deletion count, keeping a nonempty
subgraph. This does not require any quantitative regularization input. -/
theorem peel [Fintype W] (H : SimpleGraph W) {d : ℕ} (he : Fintype.card W*d < H.edgeFinset.card) :
    ∃ (n : ℕ) (J : SimpleGraph (Fin n)), 0 < n ∧ J ⊑ H ∧ ∀ v, d < J.degree v := by
  by_contra no
  apply he.not_ge
  apply Family571.edges_le_of_low_vertex
  intro U _ _ B hB
  by_contra! hi
  let e := B.overFinIso (n := Fintype.card U) rfl
  apply no
  exact ⟨_,_,Fintype.card_pos,e.symm.toCopy.isContained.trans hB,fun v =>
    (hi (e.symm v)).trans_eq (e.symm.degree_eq v)⟩

/-- Peel inside an already bounded-degree bipartite piece. Upper degree,
bipartiteness and host containment are all transported along actual copies. -/
theorem peel_core [Fintype W] (H : SimpleGraph W) (incl : Copy H G) (hbi : H.IsBipartite)
    {d : ℕ} (hdeg : ∀ v, H.degree v ≤ K*d) (he : Fintype.card W*d < H.edgeFinset.card) :
    ∃ Q : Core G K, Q.d = d ∧ Q.n ≤ Fintype.card W := by
  obtain ⟨n,J,hn,⟨f⟩,hlo⟩ := peel H he
  obtain ⟨col⟩ := Colorable.of_hom f.toHom hbi
  refine ⟨⟨n,d,hn,J,incl.comp f,fun v => finTwoEquiv (col v),?_,fun v => (hlo v).le,
    fun v => (f.degree_le v).trans (hdeg _)⟩,rfl,?_⟩
  · intro v w hvw h; exact col.valid hvw (finTwoEquiv.injective h)
  · simpa using Fintype.card_le_of_embedding f.toEmbedding

end
end PP.PA
