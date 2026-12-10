import Submission.Centers
import Submission.Cover
import Submission.Schedule
import Submission.WalkBall
import Submission.LayerColor

/-! # Sparse cutsets at all scales give a four-coloring -/

open SimpleGraph
namespace Erdos74.Disproof

variable {V : Type*}

/-- Form the `i`th region by expanding all centers up to scale `i` to radius `i`.
Its difference from the preceding region inherits the bipartiteness of a small
ball cover after edge deletions, as no preceding exceptional edge survives there. -/
theorem colorable_of_short_deletions (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
        ∀ x (p : (G.deleteEdges (E : Set (Sym2 V))).Walk x x),
          p.length ≤ stageRadius i → Even p.length) : G.Colorable 4 := by
  classical
  choose E hE heven using h
  let T := centers E
  let C (i : ℕ) := walkBall G (T i : Set V) i
  have hsub {i : ℕ} : (↑(T i) : Set V) ⊆ ↑(T (i+1)) := centers_mono E (Nat.le_succ _)
  have hend {i : ℕ} {x y : V} (hxy : s(x,y) ∈ E i) : x ∈ T i := left_mem_centers hxy
  have hcend {i : ℕ} {x y : V} (hxy : s(x,y) ∈ E i) : x ∈ C i :=
    subset_walkBall G _ _ (hend hxy)
  apply layeredColorable G C
  · intro i x y hx hxy
    exact walkBall_step G hsub hx hxy
  · have hzero : T 0 = ∅ := centers_zero hE
    have hC : C 0 = ∅ := by ext x; simp [C, walkBall, hzero]
    rw [hC]
    exact SimpleGraph.Colorable.of_isEmpty 2
  · intro i
    let D := C (i+1) \ C i
    let H := G.deleteEdges (E i : Set (Sym2 V))
    have hle : G.induce D ≤ H.induce D := by
      intro a b hab
      exact deleteEdges_adj.mpr ⟨hab, fun he ↦ a.2.2 (hcend he)⟩
    apply SimpleGraph.Colorable.mono_left hle
    apply covered_bipartite H D (T (i+1)) (i+1) (stageRadius i)
    · intro x hx
      apply walkBall_transfer G (S := ↑(T (i+1))) (r := i+1) (E i : Set (Sym2 V)) _ hx.1
      exact fun he ↦ hsub (hend he)
    · apply cover_le_stageRadius
      exact (card_centers hE _).trans (by ring_nf; omega)
    · intro x w hl
      exact Nat.not_odd_iff_even.mpr (heven i x w hl)
  · exact exteriorColorable G C E stageRadius (fun m ↦ ⟨m, self_le_stageRadius m⟩) hcend heven

end Erdos74.Disproof
