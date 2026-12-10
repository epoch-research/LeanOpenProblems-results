import Mathlib
import Submission.E101.Extract.JensenSelection

/-!
# From the finite block test to a fixed bottom exponent

This optional corollary spells out the quantifiers in the audit. The thresholds
and tolerance are uniform across boards. No compactness of drawings, limit of
potentials, or uniform integrability of flag counts is needed. The only eventual
size hypothesis `room` concerns available height and the area of excluded tops at
finitely many prescribed levels, **not** the existence of any regular tree.
-/

namespace E101.Jensen

noncomputable section

open Finset

/-- If one bottom did not work, each bottom would have its own obstructing top
and board-index threshold. Feed exactly these obstructions into the finite test. -/
private lemma fixed_of_blocks {ok : ℕ → ℕ → ℕ → Prop} {M : ℕ}
    (test : ∀ cut : ℕ → ℕ, StrictMono cut → ∀ N, ∃ n ≥ N, ∃ i < M, ok n (cut i) (cut (i+1))) :
    ∃ j, ∀ K, ∃ n ≥ K, ∃ J ≥ max (j+1) K, ok n j J := by
  classical
  by_contra! h
  choose limit hlim using h
  let G := fun j => max (j+1) (limit j)
  let cut := fun i => G^[i] 0
  have next (i) : cut (i+1) = G (cut i) := Function.iterate_succ_apply' ..
  have hc : StrictMono cut := strictMono_nat_of_lt_succ fun i => by
    rw [next]; exact (Nat.lt_succ_self _).trans_le (le_max_left ..)
  obtain ⟨n, hn, i, hi, hok⟩ := test cut hc ((range M).sup fun i => limit (cut i))
  exact hlim (cut i) n ((le_sup (f := fun i => limit (cut i)) (mem_range.mpr hi)).trans hn)
    (cut (i+1)) (next i).ge hok

/-- There is **one** bottom exponent `j` permitting arbitrarily high successful
tops on arbitrarily late boards. `height` can grow as slowly as needed (e.g. to
ensure `2^J = o(board side)`), provided finitely many requested levels fit. -/
theorem exists_fixed_bottom {α : Type*} [DecidableEq α] {board : ℕ → Finset α}
    {P : (n : ℕ) → ℕ → Finpartition (board n)} (hP : ∀ n, Monotone (P n))
    {b w : ℕ → α → ℝ} {d U ε : ℝ} (hs : ∀ n, (board n).Nonempty)
    (bounds : ∀ n, Bounds (board n) (b n) (w n) d U) (hε : 0 < ε)
    (height : ℕ → ℕ) (ban : ℕ → ℕ → Finset (Finset α))
    (room : ∀ T N, ∃ n ≥ N, T ≤ height n ∧ ∀ J ≤ T, area (ban n J) ≤ (d/2)*(board n).card) :
    ∃ j : ℕ, ∀ K : ℕ, ∃ n ≥ K, ∃ J ≥ max (j+1) K, J ≤ height n ∧
      ∃ H ∈ (P n J).parts, H ∉ ban n J ∧ Buffered H (b n) (w n) d U ∧
        (bad (P n) j J H (b n) (w n) d U).card ≤ ε * H.card := by
  let τ := rate d U * ε * (d/2)
  have hd := (bounds 0).density_pos
  have hτ : 0 < τ := by have := rate_pos hd (bounds 0).one_le_cap; dsimp [τ]; positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (2/τ)
  have htest := (div_le_iff₀ hτ).mp hM
  apply fixed_of_blocks (M := M)
  intro cut hc N
  obtain ⟨n, hn, ht, hz⟩ := room (cut M) N
  have room_i (i : ℕ) (hi : i < M) := hc.monotone (Nat.succ_le_of_lt hi)
  obtain ⟨i, hi, good⟩ := exists_block_top (hP n) (hs n) (bounds n) cut
    (fun i _ => hc.monotone (Nat.le_succ i)) hε.le htest (ban n) (fun i hi => hz _ (room_i i hi))
  exact ⟨n, hn, i, hi, (room_i i hi).trans ht, good⟩

end

end E101.Jensen
