import Submission.WalkBall
import Submission.Centers
import Submission.Schedule
import Submission.UnionBalls
import Submission.LayerColor
import Submission.Residual

/-! # Four-colorability from a sequence of short-walk transversals -/
open SimpleGraph
namespace Erdos74.Disproof
variable {V : Type*}

theorem colorable_of_transversals (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (E i).card ≤ i)
    (hn : ∀ i x (p : (G.deleteEdges ↑(E i)).Walk x x),
      p.length ≤ stageRadius i → Even p.length) : G.Colorable 4 := by
  classical
  let B (i : ℕ) := walkBall G (endCenters E i) i
  have hs (i : ℕ) : (endCenters E i : Set V) ⊆ endCenters E (i+1) :=
    endCenters_mono E (Nat.le_succ i)
  have hmem {i x y} (he : s(x,y) ∈ E i) : x ∈ endCenters E i :=
    mem_endCenters (le_refl i) he (Sym2.mem_mk_left ..)
  have hcontains {i x y} (he : s(x,y) ∈ E i) : x ∈ B i :=
    subset_walkBall G (endCenters E i) i (hmem he)
  apply layeredColorable G B
  · intro i
    exact walkBall_mono G (hs i) (Nat.le_succ i)
  · exact fun hx hxy => walkBall_step G (hs _) hx hxy
  · have h0 : B 0 = ∅ := by ext x; simp [B, walkBall, endCenters_zero E hcard]
    rw [h0]
    exact SimpleGraph.Colorable.of_isEmpty 2
  · intro i
    let D := B (i+1) \ B i
    change (G.induce D).Colorable 2
    have hd : ∀ x ∈ D, ∀ y ∈ D, s(x,y) ∉ (E i : Set (Sym2 V)) :=
      fun _ hx _ _ he => hx.2 (hcontains he)
    rw [← induce_after_deleting_elsewhere G D (↑(E i) : Set (Sym2 V)) hd]
    apply covered_bipartite (G.deleteEdges ↑(E i)) D (endCenters E (i+1)) (i+1) (stageRadius i)
    · intro x hx
      apply walkBall_transfer G (↑(E i) : Set (Sym2 V)) _ hx.1
      intro a b hab
      exact hs i (hmem hab)
    · apply cover_le_stageRadius
      exact (card_endCenters_le E hcard (i+1)).trans (by ring_nf; omega)
    · intro x w hw
      rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := hn i x w hw
      omega
  · exact exteriorColorable G B E stageRadius (fun m => ⟨m, self_le_stageRadius m⟩) hcontains hn

end Erdos74.Disproof
