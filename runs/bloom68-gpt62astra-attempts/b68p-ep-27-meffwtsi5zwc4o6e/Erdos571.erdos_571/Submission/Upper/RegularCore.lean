import Submission.Upper.RegularTrim

/-! # A nonempty almost-regular induced subgraph

The low-degree pruning invariant is the strict edge surplus `n * t < e`.
A vertex of degree at most `t` can be deleted without destroying the
surplus. Strictness ensures that the terminal graph is nonempty.
-/
namespace TuranLift.RegularProof
open SimpleGraph Finset
open scoped Classical

private theorem prune {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (he : Fintype.card V * t < G.edgeFinset.card) :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (J : SimpleGraph U) (_ : DecidableRel J.Adj),
      Nonempty (J ↪g G) ∧ ∀ v, t < J.degree v := by
  by_cases hd : ∀ v, t < G.degree v
  · have hU := Fintype.card_pos_iff.mp (vertex_pos_of_edge_pos G (by omega))
    exact ⟨V, inferInstance, hU, G, inferInstance, ⟨Embedding.refl⟩, hd⟩
  push Not at hd
  obtain ⟨v,hv⟩ := hd
  let S := ({v}ᶜ : Set V)
  let F := G.induce S
  have hc : Fintype.card S + 1 = Fintype.card V := by
    rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set V)]
    exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨v⟩)
  have hE : F.edgeFinset.card + G.degree v = G.edgeFinset.card := by
    rw [show F.edgeFinset.card = _ from G.card_edgeFinset_induce_compl_singleton v,
      G.card_edgeFinset_deleteIncidenceSet v, Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)]
  have hret : Fintype.card S * t < F.edgeFinset.card := by
    rw [← hc, Nat.add_one_mul, ← hE] at he
    omega
  obtain ⟨U, iU, hU, J, iJ, ⟨f⟩, hdeg⟩ := prune F t hret
  exact ⟨U, iU, hU, J, iJ, ⟨f.trans (Embedding.induce S)⟩, hdeg⟩
termination_by Fintype.card V
decreasing_by
  change Fintype.card S < Fintype.card V
  omega

/-- Almost-regularization inside a powered-density maximizer. Besides the
degree bounds, the witness retains a degree scale `d` with `e ≤ 4 n d`,
where `e,n` refer to the maximizer, not the (possibly much smaller) core. -/
theorem regular_core {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {γ : ℝ} (hγ : 0 < γ) {M : ℕ} (hM : 0 < M)
    (hscale : (M : ℝ) * (3 / (M : ℝ)) ^ (1 + γ) ≤ 1 / 2)
    (hmax : ∀ T : Finset V, score (G.induce (T : Set V)) γ ≤ score G γ)
    (he : 0 < G.edgeFinset.card) :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (J : SimpleGraph U) (_ : DecidableRel J.Adj) (d : ℕ),
      Nonempty (J ↪g G) ∧ 0 < d ∧ (∀ v, d ≤ J.degree v ∧ J.degree v ≤ (8*M)*d) ∧
      G.edgeFinset.card ≤ 4 * Fintype.card V * d := by
  let n := Fintype.card V
  let e := G.edgeFinset.card
  let t := e / (4*n)
  let d := t + 1
  have hn : 0 < n := vertex_pos_of_edge_pos G he
  have hd : 0 < d := Nat.succ_pos _
  have hupper : e ≤ 4*n*d := (Nat.lt_mul_div_succ e (show 0 < 4*n by positivity)).le
  have hlower : 4*(n*t) ≤ e := by rw [← Nat.mul_assoc]; exact Nat.mul_div_le ..
  obtain ⟨L, hhalf, hdegL⟩ := trim_high G hγ hM hscale hmax hd hupper
  let S := (L : Set V)
  let F := G.induce S
  have hsize : Fintype.card S ≤ n := Fintype.card_le_of_injective _ Subtype.val_injective
  have hsurplus : Fintype.card S * t < F.edgeFinset.card := by
    have hc := Nat.mul_le_mul_right t hsize
    change e ≤ 2 * F.edgeFinset.card at hhalf
    change 0 < e at he
    omega
  obtain ⟨U, iU, hU, J, iJ, ⟨f⟩, hmin⟩ := prune F t hsurplus
  refine ⟨U, iU, hU, J, iJ, d, ⟨f.trans (Embedding.induce S)⟩, hd, fun v => ?_, hupper⟩
  exact ⟨hmin v, (f.toCopy.degree_le v).trans (hdegL (f v))⟩

end TuranLift.RegularProof
