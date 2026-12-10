import Submission.BridgeContracts
import Submission.FlowerSystem
import Submission.Regular
import Submission.SparseLift
import Submission.SparseScale
import Submission.SparseSelect

/-! The edge count of a family of admissible paths forces a subdivided copy with two anchors. -/

namespace Erdos571.Sparse
open Asymptotics Filter Finset Fintype SimpleGraph Function Flower Anchor
open scoped Classical

private lemma extremal_at_zero {W : Type*} (F : SimpleGraph W) : extremalNumber 0 F = 0 := by
  apply Nat.eq_zero_of_le_zero
  conv_lhs => arg 1; rw [← Fintype.card_fin 0]
  rw [extremalNumber_le_iff]
  intro G _ _
  simpa using G.card_edgeFinset_le_card_choose_two

/-- Assemble the upper-bound transfer from the admissible-path dichotomy and regularization. -/
theorem ear_upper_of_bridge
    (bridge : ∀ (L s t K : ℕ), 0 < L → 0 < s → 0 < t → 0 < K → GoodBridge L s t K)
    {W : Type} [Fintype W] (F : SimpleGraph W) (c : W → Bool) (l : ℕ) {x : ℝ}
    (hconn : F.Connected) (_hEdge : F.edgeSet.Nonempty)
    (hc : ∀ ⦃v w⦄, F.Adj v w → c v ≠ c w) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hF : (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)^(1+x)) :
    (fun n : ℕ => (extremalNumber n (EarGraph F c l) : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1+1/((l : ℝ)+2-x)) := by
  obtain ⟨B, hB, hFbound⟩ := eventually_bound_to_global hF
  have : Nonempty W := hconn.nonempty
  have hW : 0 < Fintype.card W := card_pos
  apply Regular.isBigO_extremal_of_regNat (EarGraph F c l) (by exact div_pos zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) l]))
  intro K hK
  obtain ⟨C, hC, hBridge⟩ := bridge (l+1) _ _ K (by omega) hW hW hK
  obtain ⟨D, hD, hprivate⟩ := select_private l C
  obtain ⟨A, hA, _, hscale⟩ := scale_forces_with_threshold l K (C*D) hK (by positivity) hx0 hx1 hB
  refine ⟨A, hA, ?_⟩
  intro V _ _ G _ d hd hdeg hdlarge
  obtain ⟨hCDd, hforce⟩ := hscale (Fintype.card V) d card_pos hd hdlarge
  have hCd : C ≤ d := (Nat.le_mul_of_pos_right _ hD).trans hCDd
  rcases hBridge G d hCd hdeg ‹Nonempty V› with ⟨sys⟩ | ⟨w, v, S, _, hS⟩
  · exact system_contains_ear F c hc G (Classical.choice sys)
  by_contra hfree
  let A₀ : Fiber G l := {
    u := w, v := v, paths := S
    steps := fun p hp => (SeqCount.mem_paths.mp (hS.simple hp)).1
    simple := fun p hp => (SeqCount.mem_paths.mp (hS.simple hp)).2
    src := fun p hp => (hS.anchors p hp).1
    dst := fun p hp => (hS.anchors p hp).2 }
  obtain ⟨P, hP⟩ := hprivate G A₀ (fun y z => hS.pairBound y z)
    (fun i z => hS.helperBound (ixI i) z (by simp) (by dsimp [ixI]; omega))
  obtain ⟨n, hn, hnum⟩ := P.extremal_bound F c hc hconn hfree
  have hBound : d ^ (l+3) ≤ C*D * Fintype.card V * extremalNumber n F := calc
    _ ≤ C * Fintype.card V * A₀.paths.card := hS.large
    _ ≤ C * Fintype.card V * (D * extremalNumber n F) := Nat.mul_le_mul_left _ (hP.trans (Nat.mul_le_mul_left D hnum))
    _ = _ := by ac_rfl
  have hnpos : 0 < n := by
    by_contra! hn0
    have := Nat.eq_zero_of_le_zero hn0
    rw [this, extremal_at_zero, Nat.mul_zero] at hBound
    exact (not_lt_of_ge hBound) (Nat.pow_pos hd)
  have hn' : n ≤ 2 * K * d := hn.trans <| by rw [mul_assoc, two_mul]; exact Nat.add_le_add (hdeg P.u).2 (hdeg P.v).2
  have hBoundR : (d : ℝ) ^ (l+3) / ((C * D : ℕ) * (Fintype.card V : ℝ)) ≤ (extremalNumber n F : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    rw [mul_comm]
    exact_mod_cast hBound
  have hN : (n : ℝ) ≤ 2*(K : ℝ)*d := by exact_mod_cast hn'
  exact (not_le_of_gt hforce) <| calc
    _ ≤ (extremalNumber n F : ℝ) := hBoundR
    _ ≤ B*(n : ℝ)^(1+x) := hFbound n hnpos
    _ ≤ B*(2*(K : ℝ)*d)^(1+x) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hN (by linarith)) hB.le

end Erdos571.Sparse
