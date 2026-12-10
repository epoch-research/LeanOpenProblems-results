import Submission.FixedScores

/-! # Extract a constant level or thin all level fibres

A level is heavy when it contains more than `n / K` distinct first-role
labels. Count those labels to bound the number of heavy levels, but count
original marks to decide which subfamily to retain.
-/

namespace Erdos104.AlikeQuota

open Finset
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Density cost of selecting a single heavy level. -/
def levelCost (J K : ℕ) : ℕ := 2 * (K + 1) * J

/-- Retain a dense constant level, or retain at least half of the marks with
at most `n / K` distinct first-role labels per level. No pair cap is needed. -/
theorem levels {E A X : Type*} (S : Finset E) (a : E → A) (α : A → X) {n J : ℕ}
    (hn : 0 < n) (hnA : (S.image a).card ≤ n) (rich : n ^ 2 ≤ J * S.card)
    (K : ℕ) (hK : 0 < K) :
    ∃ M ⊆ S, (n ^ 2 ≤ levelCost J K * M.card ∧ ∃ s, ∀ e ∈ M, α (a e) = s) ∨
      (n ^ 2 ≤ 2 * J * M.card ∧ ∀ x, K * ((M.image a).filter (fun i => α i = x)).card ≤ n) := by
  classical
  let tag (e : E) := α (a e)
  let weight (x : X) := ((S.image a).filter fun i => α i = x).card
  let T := S.filter fun e => n / K < weight (tag e)
  let L := S.filter fun e => ¬ n / K < weight (tag e)
  have partition : T.card + L.card = S.card := card_filter_add_card_filter_not _
  by_cases half : S.card ≤ 2 * T.card
  · let H := T.image tag
    have few : H.card ≤ K := by
      apply Nat.le_of_mul_le_mul_right _ hn
      calc
        H.card * n = ∑ _x ∈ H, n := by simp
        _ ≤ ∑ x ∈ H, weight x * K := sum_le_sum fun x hx => by
          obtain ⟨e, he, rfl⟩ := mem_image.mp hx
          exact ((Nat.div_lt_iff_lt_mul hK).mp (mem_filter.mp he).2).le
        _ = (∑ x ∈ H, weight x) * K := (sum_mul ..).symm
        _ ≤ n * K := Nat.mul_le_mul_right _ ((sum_card_fiberwise_eq_card_filter (S.image a) H α).le.trans
          ((card_filter_le ..).trans hnA))
        _ = K * n := Nat.mul_comm ..
    let C (x : X) := T.filter fun e => tag e = x
    have pos : 0 < S.card := Nat.pos_of_mul_pos_left ((pow_pos hn 2).trans_le rich)
    have hT : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, _, hmax⟩ := H.exists_max_image (fun x => (C x).card) (hT.image tag)
    have count : T.card ≤ (C x).card * H.card := card_le_mul_card_image (f := tag) T _ hmax
    have bound := count.trans (Nat.mul_le_mul_left _ (few.trans (Nat.le_succ K)))
    refine ⟨C x, (filter_subset ..).trans (show T ⊆ S from filter_subset ..),
      Or.inl ⟨?_, x, fun e he => (mem_filter.mp he).2⟩⟩
    calc
      n ^ 2 ≤ J * (2 * T.card) := rich.trans (Nat.mul_le_mul_left _ half)
      _ ≤ J * (2 * ((C x).card * (K + 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)
      _ = levelCost J K * (C x).card := by unfold levelCost; ring
  · have many : S.card ≤ 2 * L.card := by omega
    have sub : L ⊆ S := filter_subset ..
    have light (e : E) (he : e ∈ L) : weight (tag e) ≤ n / K := le_of_not_gt (mem_filter.mp he).2
    refine ⟨L, sub, Or.inr ⟨(rich.trans (Nat.mul_le_mul_left _ many)).trans_eq (by ring), ?_⟩⟩
    intro x
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hK).mp (PolarScores.fiber_bound sub a α light x)

end Erdos104.AlikeQuota
