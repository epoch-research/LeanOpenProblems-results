import Submission.Grid29.Piece17.Window
import Submission.Grid29.Pieces19

/-! Entry point into the bounded-piece grid argument from unit-independent open hues. -/
namespace Piece17
open Set SimpleGraph Function

/-- The square data format for the final grid lemma. -/
def SquareRefuter : Prop := ∀ (R : ℝ), 3 < R → ∀ (J : Type) [Fintype J]
  (F : J → Set ℂ) (G : ℂ → SimpleGraph J), OnSquare R J F G → False

theorem no_open_of_grid (grid : SquareRefuter) {I : Type} [Fintype I] (O : I → Set ℂ)
    (ho : ∀ i, IsOpen (O i)) (hc : ∀ x, ∃ i, x ∈ closure (O i))
    (hi : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) (G : ℂ → SimpleGraph I)
    (he : ∀ i j, IsClosed {z | (G z).Adj i j})
    (hconn : ∀ p, ((G p).induce {i | p ∈ closure (O i)}).Preconnected)
    (hcyc : ∀ Q : Set ℂ, IsCompact Q → (Q ∩ {p | ¬(G p).IsAcyclic}).Finite)
    (hforest : ∀ p, (armGraph Set.univ G p).IsAcyclic) : False := by
  have split (Q : Set ℂ) (hQ : IsCompact Q) (i : I) :=
    Arms19.color_chart_pieces one_pos one_pos (ho i) (hi i) (hQ.inter_right (isClosed_closure (s := O i)))
      (inter_subset_right : Q ∩ closure (O i) ⊆ closure (O i))
  obtain ⟨R,hR,J,inst,F,H,h⟩ := obtain_onSquare (fun i ↦ closure (O i)) G hc he hconn hcyc hforest (by
    intro Q hQ i
    obtain ⟨n,P,hp,hu,hdis⟩ := split Q hQ i
    refine ⟨n,P,fun j ↦ ⟨(hp j).1,(hp j).2.1,?_⟩,hu,hdis⟩
    simpa only [one_add_one_eq_two] using (hp j).2.2.2)
  exact @grid R (lt_trans (by norm_num : (3 : ℝ) < 4) hR.1) J inst F H h

end Piece17
