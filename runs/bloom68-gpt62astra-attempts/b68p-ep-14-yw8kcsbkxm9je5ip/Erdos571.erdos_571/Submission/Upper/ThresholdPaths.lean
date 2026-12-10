import Submission.Upper.Bounce
import Submission.Upper.Pool
import Submission.Upper.Middle
import Submission.Upper.Four
import Submission.Upper.IntervalFees

/-! # Path charge for the original hub tree

All local estimates in this module forbid the same single clean power. We
first uniformize the packing cutoff and the degree floor, then sum over
ordered template paths. Neither choice depends on the host order or degree.
-/

namespace Erdos571.Hub.Threshold
open Finset SimpleGraph Batch Local Alg

variable {h k t : ℕ} (a : Hubs h → ℕ)

/-- The local estimates at all lengths needed to filter this template. -/
theorem few_all (hk : 2 ≤ k) (ht : 0 < t) :
    ∀ j, 2 ≤ j → j ≤ k → Few (cleanPower (template a k) t) j := by
  apply few_of_fewSupport _ hk (pool_two a hk) _ (fun _ hj _ ↦ movable_middle a hk ht hj)
  intro even hfour
  by_cases long : 6 ≤ k
  · exact pool_three a long
  · obtain ⟨m, hm⟩ := even
    obtain rfl : k = 4 := by omega
    exact four_three_of_two a (pool_two a (by decide))

/-- Raising the packing cutoff can only remove rich paths, even though a
richness witness is an entire indexed family, not a count of traces. -/
private theorem raw_antitone {V : Type} [Fintype V] (G : SimpleGraph V) (j : ℕ) {s S : ℕ}
    (hs : s ≤ S) : rawRichPaths G j S ⊆ rawRichPaths G j s := by
  intro p hp
  obtain ⟨paths, ends, sep⟩ := Bounce.mem_raw.mp hp
  let ix := Fin.castLEEmb hs
  exact Bounce.mem_raw.mpr ⟨paths ∘ ix, fun i ↦ ends (ix i),
    fun i l hil ↦ sep (ix i) (ix l) (ix.injective.ne hil)⟩

/-- One common richness cutoff `s` for **every** length in `[2,k]`.
The path counts are taken at the maximum-degree scale `D`. -/
theorem raw_uniform (hk : 2 ≤ k) (ht : 0 < t) (A : ℕ) :
    ∃ s N : ℕ, ∀ (n D : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      N ≤ D → (∀ v, G.degree v ≤ D) → (cleanPower (template a k) t).Free G →
      ∀ j ∈ Icc 2 k, A * (rawRichPaths G j s).card ≤ n * D^j := by
  classical
  let J := Icc 2 k
  have per (j : ℕ) : ∃ s N : ℕ, j ∈ J → ∀ (n D : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      N ≤ D → (∀ v, G.degree v ≤ D) → (cleanPower (template a k) t).Free G →
      A * (rawRichPaths G j s).card ≤ n * D^j := by
    by_cases hj : j ∈ J
    · obtain ⟨s,N,good⟩ := few_all a hk ht j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 A
      exact ⟨s,N,fun _ ↦ good⟩
    · exact ⟨0,0,fun hj' ↦ (hj hj').elim⟩
  choose cut floor good using per
  refine ⟨J.sup cut, J.sup floor, ?_⟩
  intro n D G _ hD deg free j hj
  have sub := raw_antitone G j (le_sup (s := J) (f := cut) hj)
  exact (Nat.mul_le_mul_left A (card_le_card sub)).trans
    (good j hj n D G ((le_sup (f := floor) hj).trans hD) deg free)

/-- The actual raw-host path charge (including the number of designated
paths in the template and the per-trace extension counts) is an arbitrarily
small fraction of `n * D^b` for this forbidden graph. -/
theorem pathCharge_fraction (hk : 2 ≤ k) (ht : 0 < t) (A : ℕ) :
    ∃ s N : ℕ, ∀ (n D : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      N ≤ D → (∀ v, G.degree v ≤ D) → (cleanPower (template a k) t).Free G →
      A * pathCharge (template a k) G k s (fun j ↦ D^(Interval.b a k-j)) ≤ n * D^(Interval.b a k) := by
  classical
  let F := template a k
  let b := Interval.b a k
  let weights (j : ℕ) := Nat.card (Segment F j)
  let Z := ∑ j ∈ Icc 2 k, weights j
  let B := (Z+1)*A
  obtain ⟨s,N,small⟩ := raw_uniform a hk ht B
  refine ⟨s,N,?_⟩
  intro n D G _ hD deg free
  let raw (j : ℕ) := (rawRichPaths G j s).card
  have per (j : ℕ) (hj : j ∈ Icc 2 k) :
      B * (weights j * (raw j * D^(b-j))) ≤ weights j * (n*D^b) := by
    by_cases path : Nonempty (Segment F j)
    · obtain ⟨p⟩ := path
      have len := Fintype.card_le_of_injective _ p.vertex.injective
      rw [Fintype.card_fin, Interval.full_card hk] at len
      have jb : j ≤ b := by dsimp [b]; omega
      calc _ = weights j * ((B * raw j) * D^(b-j)) := by ac_rfl
           _ ≤ weights j * ((n * D^j) * D^(b-j)) := Nat.mul_le_mul_left _
             (Nat.mul_le_mul_right _ (small n D G hD deg free j hj))
           _ = _ := by rw [Nat.mul_assoc n, ← pow_add, Nat.add_sub_of_le jb]
    · let : IsEmpty (Segment F j) := not_nonempty_iff.mp path
      simp [weights]
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos Z)
  calc (Z+1) * (A * pathCharge F G k s (fun j ↦ D^(b-j)))
        = ∑ j ∈ Icc 2 k, B * (weights j * (raw j * D^(b-j))) := by
          rw [← Nat.mul_assoc, pathCharge, mul_sum]
       _ ≤ ∑ j ∈ Icc 2 k, weights j * (n*D^b) := sum_le_sum per
       _ = Z * (n*D^b) := (sum_mul ..).symm
       _ ≤ (Z+1) * (n*D^b) := Nat.mul_le_mul_right _ (Nat.le_succ Z)

end Erdos571.Hub.Threshold
