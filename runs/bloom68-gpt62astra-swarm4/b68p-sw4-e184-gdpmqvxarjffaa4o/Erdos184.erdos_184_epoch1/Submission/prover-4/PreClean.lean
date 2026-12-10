import Submission.PrepNum
import Submission.PrepCount
import Submission.PrepSlice
import Submission.SepIter
import Submission.SepChunk
import Submission.SepCost

/-! # Preparing a cut-dense core for compression -/

namespace EG184

universe u

/-- Clean the boundary of `C`, retaining a dense core whose exterior neighborhoods
see distinct colors, and pay for all removed edges within the linear cost budget. -/
theorem pre_clean {V : Type u} [Fintype V] [DecidableEq V] (law : BipCostLaw.{u})
    (G : SimpleGraph V) (C H : Finset V) (A t : ℕ) (ht : 100 ≤ t) (hk : t^80 ≤ C.card)
    (hcore : CutDense (G.induce (C : Set V)) t) (hH : H ⊆ Cᶜ) (hHc : H.card ≤ A*C.card)
    (hfront : t^80 * cross G (Cᶜ \ H) C ≤ C.card^2) :
    ∃ (P : SimpleGraph V) (K : Finset V) (q : ℕ) (col : V → Fin q),
      P ≤ G ∧ K ⊆ C ∧ ReadyCore P K C.card t q col ∧ cost G ≤ cost P + (2*A+20)*C.card := by
  classical
  let k := C.card
  let m := cross G (Cᶜ \ H) C
  let L := k / t^64
  let r := k / t^24
  let B := Prep.boundaryGraph G C H
  -- Peel long cycles before separating the remaining boundary into colored chunks.
  obtain ⟨F, hF, hshort, hpeel⟩ := Sep.peel_long B L
  let fees := cost (B \ F)
  have hfee : fees * (L+1) ≤ m :=
    (Nat.le_add_right _ _).trans (hpeel.trans (Prep.boundary_edges G C H))
  have hr : 0 < r := Prep.radius_pos ht hk
  obtain ⟨X, _, hz, col, hcol⟩ :=
    Sep.exists_alias (Sep.chunk_of_short F L hshort) Finset.univ C r hr
  simp only [Finset.univ_inter] at hz
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hcol
  let O := Prep.overloaded F C t
  have hy : O.card*k ≤ t^20*m := (Prep.over_count F C t).trans
    (Nat.mul_le_mul_left _ (Prep.frontier_of_le G C H F hF))
  obtain ⟨_, hfees, hX, hremoved, hpalette⟩ :=
    Prep.prep_budget t k m fees X.card O.card ht hk hfront hfee hz hy
  -- Only separator vertices and overloaded rows can be lost from the core.
  let K := C \ (X ∪ O)
  have hK : K ⊆ C := Finset.sdiff_subset
  have keep {x : V} (hx : x ∈ K) : x ∈ C ∧ x ∉ X ∧ x ∉ O := by
    simpa only [K, Finset.mem_sdiff, Finset.mem_union, not_or] using hx
  have hdel : C \ K ⊆ X ∪ O := by
    intro x hx
    obtain ⟨hxC, hxK⟩ := Finset.mem_sdiff.mp hx
    by_contra hn
    exact hxK (Finset.mem_sdiff.mpr ⟨hxC, hn⟩)
  have hsmall : 4*t*(C \ K).card ≤ k :=
    (Nat.mul_le_mul_left _ ((Finset.card_le_card hdel).trans (Finset.card_union_le _ _))).trans hremoved
  have hhalf : k ≤ 2*K.card := by
    have htwo : 2*(C \ K).card ≤ k :=
      (Nat.mul_le_mul_right _ (by omega : 2 ≤ 4*t)).trans hsmall
    have hsum : (C \ K).card + K.card = k := Finset.card_sdiff_add_card_eq_card hK
    omega
  let P := Prep.cleaned G C H F X K
  have hP : P ≤ G := Prep.cleaned_le G C H F X K
  have outside {u x : V} (hu : u ∉ K) (hx : x ∈ K) (ha : P.Adj u x) :
      u ∉ C ∧ u ∉ H ∧ u ∉ X ∧ F.Adj u x := Prep.cleaned_cross G C H F X K hH hK hu hx ha
  refine ⟨P, K, 2*r, col, hP, hK, ?_, ?_⟩
  · refine ⟨hhalf, Finset.card_le_card hK, hpalette, ?_, ?_, ?_, ?_⟩
    · rw [show P.induce (K : Set V) = G.induce (K : Set V) from
          Prep.cleaned_inner G C H F X K hH hK]
      exact Prep.restricted_density hcore hK hsmall
    · intro x hx
      have low : t^20 * (Cᶜ.filter (F.Adj x)).card ≤ k := by
        apply le_of_not_gt
        intro hov
        exact (keep hx).2.2 (Finset.mem_filter.mpr ⟨hK hx, hov⟩)
      have sub : Kᶜ.filter (P.Adj x) ⊆ Cᶜ.filter (F.Adj x) := by
        intro u hu
        obtain ⟨huK, hxu⟩ := Finset.mem_filter.mp hu
        obtain ⟨huC, _, _, hux⟩ := outside (Finset.mem_compl.mp huK) hx hxu.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr huC, hux.symm⟩
      exact (Nat.mul_le_mul_left _ (Finset.card_le_card sub)).trans low
    · have hsurv : cross P Kᶜ K ≤ m := by
        apply Prep.surviving_cross G P C H K hK
        intro u x hu hx ha
        obtain ⟨huC, huH, _, _⟩ := outside hu hx ha
        exact ⟨huC, huH, hP ha⟩
      exact (Nat.mul_le_mul_left _ hsurv).trans hfront
    · intro u hu x hx y hy hxy
      obtain ⟨_, _, huX, hux⟩ := outside hu hx.1 hx.2
      have huy := (outside hu hy.1 hy.2).2.2.2
      exact hcol u huX ⟨(keep hx.1).2.1, hK hx.1, hux⟩ ⟨(keep hy.1).2.1, hK hy.1, huy⟩ hxy
  · apply (Prep.cleaned_cost law G C H F X K hH hK hF).trans
    change cost P + 2*(k+H.card) + fees + 2*(k+X.card) + 2*k ≤ cost P + (2*A+20)*k
    have hHk : H.card ≤ A*k := hHc
    rw [Nat.add_mul, Nat.mul_assoc]
    omega

end EG184
