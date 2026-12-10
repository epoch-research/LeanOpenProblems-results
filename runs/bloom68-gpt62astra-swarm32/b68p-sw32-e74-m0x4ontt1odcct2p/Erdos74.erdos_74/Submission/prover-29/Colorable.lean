import Submission.Shells
import Submission.Cover
import Submission.LayerColor

/-! Synthesis: sets of `i` edges hitting all odd walks up to length `stageRadius i`,
for every `i`, force four-colorability. -/

open SimpleGraph

namespace Erdos74.Disproof

variable {V : Type*}

theorem colorable_of_short_deletions (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ x (w : (G.deleteEdges (E : Set (Sym2 V))).Walk x x),
        w.length ≤ stageRadius i → Even w.length) : G.Colorable 4 := by
  classical
  choose E hE heven using h
  let B (i : ℕ) := walkBall G (↑(centers E i) : Set V) i
  have nextCenter (i : ℕ) : (↑(centers E i) : Set V) ⊆ ↑(centers E (i+1)) :=
    centers_mono E (Nat.le_succ i)
  have ep {i x y} (hx : s(x,y) ∈ E i) : x ∈ B i :=
    subset_walkBall G _ i (left_mem_centers hx)
  apply layeredColorable G B
  · intro i x y hx hxy
    exact walkBall_step G (nextCenter i) hx hxy
  · have hB0 : B 0 = ∅ := by ext x; simp [B, walkBall, centers_zero hE]
    rw [hB0]
    exact Colorable.of_isEmpty 2
  · intro i
    let H := G.deleteEdges (↑(E i) : Set (Sym2 V))
    let D := B (i+1) \ B i
    have hle : G.induce D ≤ H.induce D := by
      intro a b hab
      exact deleteEdges_adj.mpr ⟨hab, fun he => a.2.2 (ep he)⟩
    apply Colorable.mono_left hle
    apply covered_bipartite H D (centers E (i+1)) (i+1) (stageRadius i)
    · intro x hx
      exact walkBall_transfer G (E i : Set (Sym2 V))
        (fun he ↦ nextCenter i (left_mem_centers he)) hx.1
    · apply cover_le_stageRadius
      calc _ ≤ (i+1)*((i+1)+1) := card_centers hE _
           _ ≤ 2*(i+2)^2 := by ring_nf; omega
    · intro v p hp
      exact Nat.not_odd_iff_even.mpr (heven i v p hp)
  · exact exteriorColorable G B E stageRadius (fun m => ⟨m, self_le_stageRadius m⟩) ep heven

end Erdos74.Disproof
