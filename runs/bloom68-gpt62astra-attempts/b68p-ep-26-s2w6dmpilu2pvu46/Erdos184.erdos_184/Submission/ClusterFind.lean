import Submission.ClustersDefs
import Submission.Basic
import Submission.ClusterFindCut
import Submission.ClusterFindCounting

/-! Find disjoint clusters of high-degree vertices with a common reservoir.
Each new cluster gets one unused color; the construction can stop growing as
soon as a tenth of the original set has been colored. -/
namespace EG
namespace ClusterFindAux

/-- After `n` rounds we have either reached the target or retained at least
`n * s` vertices, and in both cases all colors are strictly below `n`. -/
private lemma colorClusters {H : VS} {a s : ℕ} {rel : ℕ → ℕ → Prop}
    (hnext : ∀ U ⊆ H, 10 * U.card < a → ∃ C : VS, C ⊆ H \ U ∧ s ≤ C.card ∧
      ∀ x ∈ C, ∀ y ∈ C, rel x y) (n : ℕ) :
    ∃ (U : VS) (c : ℕ → ℕ), U ⊆ H ∧ (a ≤ 10 * U.card ∨ n * s ≤ U.card) ∧
      (∀ x ∈ U, c x < n) ∧ (∀ x ∈ U, ∀ y ∈ U, c x = c y → rel x y) := by
  induction n with
  | zero => exact ⟨∅, fun _ => 0, Finset.empty_subset _, Or.inr (by simp), by simp, by simp⟩
  | succ n ih =>
    obtain ⟨U, c, hU, hsize, hc, hgood⟩ := ih
    by_cases hdone : a ≤ 10 * U.card
    · exact ⟨U, c, hU, Or.inl hdone, fun x hx => (hc x hx).trans (Nat.lt_succ_self n), hgood⟩
    obtain ⟨C, hC, hlarge, hpair⟩ := hnext U hU (lt_of_not_ge hdone)
    have hdis : Disjoint U C := Finset.disjoint_sdiff.mono_right hC
    refine ⟨U ∪ C, fun x => if x ∈ U then c x else n,
      Finset.union_subset hU (hC.trans Finset.sdiff_subset), Or.inr ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdis, Nat.succ_mul]
      exact Nat.add_le_add (hsize.resolve_left hdone) hlarge
    · intro x _
      change (if x ∈ U then c x else n) < n + 1
      split_ifs with h
      · exact (hc x h).trans (Nat.lt_succ_self n)
      · exact Nat.lt_succ_self n
    · intro x hx y hy heq
      by_cases h₁ : x ∈ U <;> by_cases h₂ : y ∈ U <;> simp only [h₁, h₂, if_true, if_false] at heq
      · exact hgood x h₁ y h₂ heq
      · exact ((hc x h₁).ne heq).elim
      · exact ((hc y h₂).ne heq.symm).elim
      · exact hpair x ((Finset.mem_union.mp hx).resolve_left h₁) y ((Finset.mem_union.mp hy).resolve_left h₂)

end ClusterFindAux

/-- Find many vertices grouped into fewer than or equal to `q^10` clusters,
with a disjoint reservoir containing many common neighbours of each pair in
the same cluster. -/
theorem clusterFind {E : ES} {X T : VS} {q : ℕ} (hq : 2^120 ≤ q) (hs : q^100 ≤ X.card)
    (hs' : X.card ≤ q^101) (ht : T.card ≤ 3*X.card) (hx : X ⊆ T) (hE : On E T)
    (hi : X.card ≤ 2*(X.filter (fun x => q^98 ≤ (nb E T x).card)).card) :
    ∃ U M : VS, ∃ c : ℕ → ℕ, U ⊆ X ∧ M ⊆ T ∧ Disjoint U M ∧ X.card ≤ 10*U.card ∧
      (∀ x ∈ U, c x < q^10) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → c x = c y →
        4*q^40+40 ≤ (nb E M x ∩ nb E M y).card) := by
  obtain ⟨H, M, hHX, hMT, hdis, hsize, hdeg⟩ := ClusterFindAux.splitHigh hx hE hi
  have hnext (U : VS) (hU : U ⊆ H) (hsmall : 10 * U.card < X.card) :
      ∃ C : VS, C ⊆ H \ U ∧ q^92 ≤ C.card ∧ ∀ x ∈ C, ∀ y ∈ C,
        4*q^40+40 ≤ (nb E M x ∩ nb E M y).card := by
    have hrem := Finset.card_sdiff_add_card_eq_card hU
    apply ClusterFindAux.oneCluster (T := T) (nb E M) hq (by omega)
    · exact (Finset.card_le_card (Finset.sdiff_subset.trans hHX)).trans hs'
    · exact ht.trans (Nat.mul_le_mul_left _ hs')
    · exact fun _ _ => (Finset.filter_subset _ _).trans hMT
    · exact fun x h => hdeg x (Finset.mem_sdiff.mp h).1
  obtain ⟨U, c, hU, hcover, hc, hpair⟩ := ClusterFindAux.colorClusters hnext (q^10)
  refine ⟨U, M, c, hU.trans hHX, hMT, hdis.mono_left hU, ?_, hc, fun x hx y hy _ => hpair x hx y hy⟩
  rcases hcover with h | h
  · exact h
  · have hcmp : q^101 ≤ q^10*q^92 := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    have := hs'.trans (hcmp.trans h)
    omega

end EG
