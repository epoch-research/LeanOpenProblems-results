import Submission.HeavyAvoid
import Submission.HeavyPeel
import Submission.Weave

/-! # Sparsity of heavy admissible paths

Too many heavy paths give a second vertex supporting many marked endpoint pairs.
Choose `t` left vertices with a common rich shore; the last-edge graph out of
one of them can be pruned to supply the other two shores for `weave`.
-/
namespace E571
open Finset SimpleGraph HeavyTools
open scoped Classical

theorem heavy_sparse {k t j D K E : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) (ht : 0 < t)
    (hK : 0 < K) (hE : 0 < E) (hD : 0 < D) :
    ∃ L d0 : ℕ, 0 < L ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ),
      d0 ≤ d → (∀ x, G.degree x ≤ K*d) → ∀ A : Finset (Word V j),
      Prepared G j D A → ¬ Full G k t → E * (heavy A L).card ≤ Fintype.card V * d^j := by
  cases j with
  | zero => omega
  | succ m =>
    obtain ⟨M, hw⟩ := weave hj hjk ht
    let F := commonCoeff (E*D) (K^m) K t
    let avoid := (m+1+1)*M*(D*D)
    let prune := D*(t+1) + M*D*(K^m*F+1)
    let L := max avoid prune + 1
    have haL : avoid < L := Nat.lt_succ_of_le (le_max_left ..)
    have hpL : prune < L := Nat.lt_succ_of_le (le_max_right ..)
    refine ⟨L, 2*(2*(E*D)*K^m)*t + E, by omega, ?_⟩
    intro V _ G d hd hdeg A hA hfree
    by_contra! hmany
    have hd' : 2*(2*(E*D)*K^m)*t < d := by omega
    have hm : 0 < m := by omega
    obtain ⟨w, I, T, hI, hstar, hmass, hdisj, hrich⟩ :=
      marked_shores G A hA hm hK hdeg hd' hmany
    change d^m ≤ F*T.card at hmass
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < I.card by omega)
    have hnT : T.Nonempty := by
      apply card_pos.mp; by_contra! hn
      have := pow_pos (by omega : 0 < d) m
      simp [show T.card = 0 by omega] at hmass; omega
    have hB : (insert w I).card ≤ t+1 := hI ▸ card_insert_le w I
    have hr (y : V) (hy : y ∈ T) : D*(insert w I).card + M*D*(K^m*F+1) < (between A x y).card :=
      calc
        _ ≤ prune := Nat.add_le_add_right (Nat.mul_le_mul_left _ hB) _
        _ < L := hpL
        _ ≤ _ := hrich x hx y hy
    obtain ⟨Y, Z, hY, hnY, hnZ, hZ, hminY, hminZ⟩ :=
      last_edge_core G hA hm hD hdeg x T (insert w I) hnT hmass hr
    apply hfree
    refine hw G I Y Z w hI hnY hnZ hstar (disjoint_union_right.mpr ⟨hdisj.mono_right hY, hZ⟩)
      hminY hminZ ?_
    intro u hu y hy S hS
    apply between_avoiding hA u y S
    calc
      _ ≤ avoid := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)
      _ < L := haL
      _ ≤ _ := hrich u hu y (hY hy)

end E571
