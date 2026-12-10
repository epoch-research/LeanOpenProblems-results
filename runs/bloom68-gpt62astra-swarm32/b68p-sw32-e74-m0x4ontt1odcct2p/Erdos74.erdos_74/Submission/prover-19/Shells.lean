import Submission.Schedule
import Submission.Residual
import Submission.Centers
import Submission.WalkBall
import Submission.BallCover
import Submission.Palette

/-! The multiscale coloring: grow the neighborhood of every exceptional edge endpoint by
one unit at each scale. Short-walk transversals give bipartite successive shells. -/

open SimpleGraph
namespace Erdos74.Disproof

variable {V : Type*}

theorem colorable_of_deletions (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ x (p : (G.deleteEdges (E : Set (Sym2 V))).Walk x x),
        p.length ≤ stageRadius i → Even p.length) : G.Colorable 4 := by
  classical
  choose E hE hwalk using h
  let T (i : ℕ) : Set V := centers E i
  let B (i : ℕ) := walkBall G (T i) i
  have hC : Monotone T := fun _ _ hij => centers_mono E hij
  have eMem {i} {a b : V} (hmem : s(a,b) ∈ E i) : a ∈ T i := left_mem_centers hmem
  apply layeredColorable G B
  · intro i; exact walkBall_mono _ (hC i.le_succ) i.le_succ
  · intro i x y hx hy; exact walkBall_step _ (hC i.le_succ) hx hy
  · have hb : B 0 = ∅ := by ext x; simp [B, walkBall, T, centers_zero hE]
    rw [hb]
    apply two_colorable_iff_forall_loop_even.mpr
    intro x; exact x.prop.elim
  · intro i
    let D := B (i+1) \ B i
    change (G.induce D).Colorable 2
    have away : ∀ x ∈ D, ∀ y ∈ D, s(x,y) ∉ (E i : Set (Sym2 V)) := by
      intro x hx y _ he
      exact hx.2 (subset_walkBall G (T i) i (eMem he))
    rw [← induce_after_deleting_elsewhere G D (E i) away]
    apply cover_bipartite (F := centers E (i+1)) (r := i+1)
    · intro x
      have ht : ∀ {a b : V}, s(a,b) ∈ (↑(E i) : Set (Sym2 V)) → a ∈ T (i+1) :=
        fun hp => hC i.le_succ (eMem hp)
      obtain ⟨a, ha, q, hq⟩ := walkBall_transfer G (↑(E i)) ht x.prop.1
      exact ⟨⟨a, ha⟩, q, hq⟩
    · intro x p hp
      have hcard := card_centers hE (i+1)
      apply hwalk i x p (hp.trans ?_)
      apply le_trans _ (cover_le_stageRadius (m := (centers E (i+1)).card) (by nlinarith))
      ring_nf
      omega
  · apply residual_bipartite G _ E stageRadius (fun n => ⟨n, self_le_stageRadius n⟩) _ hwalk
    intro i x hx y _ he
    exact hx (Set.mem_iUnion.mpr ⟨i, subset_walkBall G (T i) i (eMem he)⟩)

end Erdos74.Disproof
