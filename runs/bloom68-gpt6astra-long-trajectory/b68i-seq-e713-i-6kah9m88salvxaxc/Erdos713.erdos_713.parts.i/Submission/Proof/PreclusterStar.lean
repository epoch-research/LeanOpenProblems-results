import Submission.Proof.F160StarMask
import Submission.Proof.MaskBalls

/-! Only the new finite precluster inference and its paid cleanup adapter.
No LocallyClustered/RankBound hypothesis. R135 rebuilds the entire required
R131 source closure locally; no predecessor compiled artifacts are imported. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset Cleanup MaskCleanup
namespace StarRetune134
noncomputable section
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

-- Fix the classical finite-set implementations before substituting deleteEdges.
def BallCap (J B : SimpleGraph V) : Prop :=
  ∀ x y, (J.neighborFinset x ∩ closedHBall B 2 y).card ≤ 10
def LocalDegreeCap (J B : SimpleGraph V) : Prop :=
  ∀ x y, J.Adj x y → (J.neighborFinset x ∩ B.neighborFinset y).card ≤ 9

 theorem star_of_eleven (J B : SimpleGraph V) (x y : V)
    (h11 : 11 ≤ (J.neighborFinset x ∩ closedHBall B 2 y).card) :
    Occurs J F160.Masks.Star.mask1 {x} (closedHBall B 2 y) := by
  obtain ⟨c⟩ : Nonempty (Fin 11 ↪ ↥(J.neighborFinset x ∩ closedHBall B 2 y)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact h11)
  let row : F160.Masks.Star.mask1.1 ↪ ({x} : Finset V) := {
    toFun := fun _ => ⟨x, mem_singleton_self _⟩
    inj' := by
      intro a b he
      apply Subtype.ext
      have ha : a.val = 0 := mem_singleton.mp a.property
      have hb : b.val = 0 := mem_singleton.mp b.property
      exact ha.trans hb.symm }
  let col : F160.Masks.Star.mask1.2.1 ↪ closedHBall B 2 y := {
    toFun := fun b => ⟨(c b.val).val, (mem_inter.mp (c b.val).property).2⟩
    inj' := by
      intro a b he
      apply Subtype.ext
      apply c.injective
      exact Subtype.ext (congrArg (fun t : closedHBall B 2 y => t.val) he) }
  refine ⟨row, col, ?_⟩
  intro a b hab
  exact (J.mem_neighborFinset x (c b.val).val).mp
    (mem_inter.mp (c b.val).property).1

 theorem ball_cap_of_star_cleanup (J B : SimpleGraph V)
    (hclean : ∀ i j, ¬ Occurs J F160.Masks.Star.mask1
      (ballSupports B 2 i) (ballSupports B 2 j)) :
    ∀ x y, (J.neighborFinset x ∩ closedHBall B 2 y).card ≤ 10 := by
  intro x y
  by_contra h
  exact hclean (.inr x) (.inl y) (star_of_eleven J B x y (by omega))

 theorem local_degree_of_ball_cap (J B : SimpleGraph V)
    (hcap : ∀ x y, (J.neighborFinset x ∩ closedHBall B 2 y).card ≤ 10)
    (x y : V) (hxy : J.Adj x y) :
    (J.neighborFinset x ∩ B.neighborFinset y).card ≤ 9 := by
  have hy : y ∉ J.neighborFinset x ∩ B.neighborFinset y := by simp
  have hsub : insert y (J.neighborFinset x ∩ B.neighborFinset y) ⊆
      J.neighborFinset x ∩ closedHBall B 2 y := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_inter.mpr ⟨(J.mem_neighborFinset _ _).mpr hxy, closedHBall_self B 2 _⟩
    · obtain ⟨hvJ,hvB⟩ := mem_inter.mp hv
      refine mem_inter.mpr ⟨hvJ, (mem_closedHBall B 2 y v).mpr ?_⟩
      exact ⟨.cons ((B.mem_neighborFinset _ _).mp hvB) .nil, by simp⟩
  have hc := (card_le_card hsub).trans (hcap x y)
  rw [card_insert_of_notMem hy] at hc
  omega

 theorem ball_cap_mono {G J B : SimpleGraph V} (hle : G ≤ J)
    (hcap : ∀ x y, (J.neighborFinset x ∩ closedHBall B 2 y).card ≤ 10) :
    ∀ x y, (G.neighborFinset x ∩ closedHBall B 2 y).card ≤ 10 := by
  intro x y
  apply (card_le_card ?_).trans (hcap x y)
  intro v hv
  obtain ⟨hvG,hvB⟩ := mem_inter.mp hv
  exact mem_inter.mpr ⟨(J.mem_neighborFinset _ _).mpr
    (hle ((G.mem_neighborFinset _ _).mp hvG)),hvB⟩

/-- Exactly the generic ball theorem plus F160's OWN star certificate.
B,D,epsilon precede the host. No rank, clustering or initial product input. -/
 theorem paid_precluster_star_cleanup (K : ℕ) (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type u) [Fintype V] (J B : SimpleGraph V),
      N ≤ Fintype.card V → B.maxDegree ≤ K →
      (J.maxDegree : ℝ) ≤ D * Real.sqrt (Fintype.card V) → F160.graph.Free J →
      ∃ C : Finset (Sym2 V), C ⊆ J.edgeFinset ∧
        (C.card : ℝ) ≤ ε * (Fintype.card V : ℝ)^(3/2 : ℝ) ∧
        J.deleteEdges C ≤ J ∧
        BallCap (J.deleteEdges C) B ∧ LocalDegreeCap (J.deleteEdges C) B := by
  let P : Unit → CertifiedMask F160.graph := fun _ => F160.Masks.Star.certified1
  obtain ⟨N,hN⟩ := bounded_ball_mask_cleanup F160.graph P K 2 D ε hD hε
  refine ⟨N,?_⟩
  intro V _ J B hn hK hd hf
  obtain ⟨C,hsub,hcost,hle,hdeg,hiso,hclean,hempty⟩ := hN V J B hn hK hd hf
  have hc : ∀ i j, ¬ Occurs (J.deleteEdges C) F160.Masks.Star.mask1
      (ballSupports B 2 i) (ballSupports B 2 j) := by
    intro i j
    exact hclean () i j
  have hb := ball_cap_of_star_cleanup (J.deleteEdges C) B hc
  exact ⟨C,hsub,hcost,hle,hb,local_degree_of_ball_cap (J.deleteEdges C) B hb⟩

end
end StarRetune134
