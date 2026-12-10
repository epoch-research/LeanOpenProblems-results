import Submission.E713.PortPanelsDefs
import Submission.E713.PortLowBlocked
import Submission.E713.PortProbeAPI

/-! # Rerooted ordered squares at bad primaries

A strong secondary only needs to be counted *once per primary*, using nonemptiness
of the local matching. With no such secondary every offending ordered square reroots
at a blocked pair outside `A`. We count both orders of its primary, so the square
weight is the second factorial moment `C(C-1)`, with no factors of two suppressed. -/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V]

/-- All bad off-diagonal primary pairs, with the normalization of `Panels.badW`. -/
def panelBad (G : SimpleGraph V) (T k : ℕ) : Finset (V×V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ p ∉ panelGood G T k

/-- Blocked orientations outside the macro relation. -/
def panelExceptions (G : SimpleGraph V) (T k : ℕ) : Finset (V×V) :=
  (blockedPairs G).filter fun p => p ∉ panelA G T k

/-- Ordered squares whose rerooted secondary lies in `S`. -/
def panelSquares (G : SimpleGraph V) (S : Finset (V×V)) : ℕ :=
  ∑ q ∈ S, C G q.1 q.2 * (C G q.1 q.2 - 1)

/-- All bad primaries can be counted either by a matching edge or by an ordered
square at an exceptional secondary. Neither charging mechanism presupposes regularity. -/
theorem panel_badCard_le_matching_add_squares (G : SimpleGraph V) (T k : ℕ) :
    (panelBad G T k).card ≤ (probeMatching G).mass + panelSquares G (panelExceptions G T k) := by
  classical
  let D := (univ : Finset V).offDiag
  let M := D.filter (fun p => (matchF G p.1 p.2).Nonempty)
  let S := panelExceptions G T k
  let R (q : V×V) := (matchCommon G q.1 q.2).offDiag
  have hin : panelBad G T k ⊆ M ∪ S.biUnion R := by
    rintro ⟨y,z⟩ hp
    obtain ⟨hyz,hbad⟩ := (mem_filter.mp hp).2
    obtain ⟨⟨a,b⟩,hs,hnA⟩ := panel_bad_witness hyz hbad
    obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hs
    by_cases hst : Strong G a b
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hyz⟩,
        matchF_nonempty_of_strong hyz hab ha hb hst⟩)
    · obtain ⟨hya,hza⟩ := mem_matchCommon.mp ha
      obtain ⟨hyb,hzb⟩ := mem_matchCommon.mp hb
      apply mem_union_right _ (mem_biUnion.mpr ⟨(a,b),?_,?_⟩)
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hab,hst⟩,hnA⟩
      · exact mem_offDiag.mpr ⟨mem_matchCommon.mpr ⟨hya.symm,hyb.symm⟩,
          mem_matchCommon.mpr ⟨hza.symm,hzb.symm⟩,hyz⟩
  have hM : M.card ≤ (probeMatching G).mass := by
    calc
      _ = ∑ _ ∈ M, 1 := card_eq_sum_ones M
      _ ≤ ∑ p ∈ M, (matchF G p.1 p.2).card := sum_le_sum fun _ hp => card_pos.mpr (mem_filter.mp hp).2
      _ ≤ ∑ p ∈ D, (matchF G p.1 p.2).card := sum_le_sum_of_subset (filter_subset ..)
  have hSq : (S.biUnion R).card ≤ panelSquares G S := by
    simpa only [R,offDiag_card,← Nat.mul_sub_one,card_matchCommon,panelSquares] using
      (card_biUnion_le (s := S) (t := R))
  exact (card_le_card hin).trans ((card_union_le ..).trans (Nat.add_le_add hM hSq))

/-- Rerooted factorial moment on bounded-codegree pairs. -/
theorem panelSquares_le_mul_sum (G : SimpleGraph V) (S : Finset (V×V)) (L : ℕ)
    (h : ∀ q ∈ S, C G q.1 q.2 ≤ L) : panelSquares G S ≤ L*(∑ q ∈ S, C G q.1 q.2) := by
  unfold panelSquares
  rw [mul_sum]
  exact sum_le_sum fun q hq => ((Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans (h q hq))).trans_eq
    (Nat.mul_comm ..))

theorem panel_low_squares_le (G : SimpleGraph V) (L : ℕ) :
    panelSquares G (lowBlocked G L) ≤ L * (∑ q ∈ lowBlocked G L, C G q.1 q.2) :=
  panelSquares_le_mul_sum G _ L (fun _ h => (mem_filter.mp h).2)

/-- Apply the existing simple-path transversal count to the *ordered square count*
on bounded-codegree blocked pairs. No division or strict lower-degree assumption. -/
theorem panel_low_squares_budget (G : SimpleGraph V) (L t B d : ℕ)
    (hd : ∀ v, G.degree v = 0 ∨ d ≤ G.degree v) (hnear : ∀ z, (nearF G z t).card ≤ B) :
    (d-(B+bigK+2))*panelSquares G (lowBlocked G L) ≤ L*(2*bigK*(t+L)*(Fintype.card V)^2) := by
  have h₁ := Nat.mul_le_mul_left (d-(B+bigK+2)) (panel_low_squares_le G L)
  have h₂ := Nat.mul_le_mul_left L (sum_lowBlocked_le G L t B d hd hnear)
  exact h₁.trans ((Nat.mul_left_comm ..).le.trans h₂)

/-- Mid-blocked orientations are above the absolute `largeBlocked` cutoff but still
below the macro threshold. Their square count pays only `T` times the first moment. -/
def panelMid (G : SimpleGraph V) (T : ℕ) : Finset (V×V) :=
  (largeBlocked G).filter fun q => C G q.1 q.2 < T

theorem panel_mid_squares_le (G : SimpleGraph V) (T : ℕ) :
    panelSquares G (panelMid G T) ≤ T*(4*bigK*Darts G) := by
  have h := panelSquares_le_mul_sum G (panelMid G T) T (fun _ hp => (mem_filter.mp hp).2.le)
  exact h.trans (Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (filter_subset ..)).trans (sum_largeBlocked_le G)))

/-- Live pairs, and their swaps, contribute at most `Δ²` squares per orientation. -/
theorem panel_live_squares_le (G : SimpleGraph V) (T k Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) :
    panelSquares G (panelLiveEither G T k) ≤ 2*(Live G T k).card*Δ^2 := by
  let S := panelLiveEither G T k
  have cap (p : V×V) : C G p.1 p.2 ≤ Δ :=
    (show C G p.1 p.2 ≤ G.degree p.1 from card_le_card inter_subset_left).trans (hΔ _)
  calc
    _ ≤ ∑ _ ∈ S, Δ^2 := sum_le_sum fun q _ =>
      (Nat.mul_le_mul (cap q) ((Nat.sub_le ..).trans (cap q))).trans_eq (sq _).symm
    _ = S.card*Δ^2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_panelLiveEither_le G T k)

private theorem panelSquares_union_le (G : SimpleGraph V) (S U : Finset (V×V)) :
    panelSquares G (S ∪ U) ≤ panelSquares G S + panelSquares G U :=
  Nat.le.intro (sum_union_inter (s₁ := S) (s₂ := U) (f := fun p => C G p.1 p.2*(C G p.1 p.2-1)))

/-- Dichotomy for each exceptional secondary, followed by actual ordered square
counts. Overlaps between the low, mid and live charge sets are harmless. -/
theorem panel_exception_squares_le (G : SimpleGraph V) (T k Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) :
    panelSquares G (panelExceptions G T k) ≤
      (4*bigK+4)*(∑ q ∈ lowBlocked G (4*bigK+4), C G q.1 q.2) +
      T*(4*bigK*Darts G) + 2*(Live G T k).card*Δ^2 := by
  classical
  let L := 4*bigK+4
  let S := lowBlocked G L
  let M := panelMid G T
  let U := panelLiveEither G T k
  have inc : panelExceptions G T k ⊆ (S ∪ M) ∪ U := by
    intro p hp
    obtain ⟨hblock,hnA⟩ := mem_filter.mp hp
    by_cases hl : p ∈ U
    · exact mem_union_right _ hl
    apply mem_union_left
    by_cases hs : C G p.1 p.2 ≤ L
    · exact mem_union_left _ (mem_filter.mpr ⟨hblock,hs⟩)
    · apply mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hblock,(lt_of_not_ge hs).le⟩,?_⟩)
      exact lt_of_not_ge fun hT => hnA (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hblock).2.1,hT,hl⟩)
  calc
    _ ≤ panelSquares G ((S ∪ M) ∪ U) := sum_le_sum_of_subset inc
    _ ≤ panelSquares G (S ∪ M) + panelSquares G U := panelSquares_union_le ..
    _ ≤ _ := Nat.add_le_add ((panelSquares_union_le G S M).trans
      (Nat.add_le_add (panel_low_squares_le G L) (panel_mid_squares_le G T))) (panel_live_squares_le G T k Δ hΔ)

/-- Large bad primaries are paid directly by the ordered wedge tail, moderate ones
by their number times the weight cutoff. -/
theorem panel_badW_le_tail_add_card (G : SimpleGraph V) (T k L₀ : ℕ) :
    (panelData G T k).badW ≤ tailW G L₀ + L₀*(panelBad G T k).card := by
  classical
  let B := panelBad G T k
  let w (p : V×V) := C G p.1 p.2
  let large := B.filter fun p => L₀ < w p
  let small := B.filter fun p => ¬L₀ < w p
  have hsplit : (∑ p ∈ large, w p) + (∑ p ∈ small, w p) = (panelData G T k).badW :=
    sum_filter_add_sum_filter_not B _ _
  have htail : (∑ p ∈ large, w p) ≤ tailW G L₀ := by
    apply sum_le_sum_of_subset
    intro p hp
    obtain ⟨hb,hL⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2.1,hL⟩
  have hsm : (∑ p ∈ small, w p) ≤ L₀*B.card := by
    calc
      _ ≤ ∑ _ ∈ small, L₀ := sum_le_sum fun _ hp => le_of_not_gt (mem_filter.mp hp).2
      _ = L₀*small.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_filter_le ..)
  exact hsplit.symm.le.trans (Nat.add_le_add htail hsm)

/-- Main finite bad-weight bound, including every factor needed for the order of
cutoffs: fix `L₀` by wedge UI, then make the macro threshold small relative to `√n`. -/
theorem panel_badW_le (G : SimpleGraph V) (T k L₀ Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) :
    (panelData G T k).badW ≤ tailW G L₀ + L₀*((probeMatching G).mass +
      (4*bigK+4)*(∑ q ∈ lowBlocked G (4*bigK+4), C G q.1 q.2) +
      T*(4*bigK*Darts G) + 2*(Live G T k).card*Δ^2) := by
  have h₁ := panel_badCard_le_matching_add_squares G T k
  have h₂ := panel_exception_squares_le G T k Δ hΔ
  apply (panel_badW_le_tail_add_card G T k L₀).trans
  apply Nat.add_le_add_left (Nat.mul_le_mul_left L₀ ?_)
  omega

end E713.Port
