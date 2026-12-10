import Submission.Trim184Colors
import Submission.Trim184Load
import Submission.Cover184

/-! # Terminal-capped colored paths and finished discarded pieces

The final saturated set `A` has `A.card * s^778 ≤ 6 * U.card` by counting
ends. On the specified range of sizes this implies `A.card^4 ≤ U.card`.
The small-cover theorem finishes all edges charged to saturation in at most
`14 * U.card` pieces; the two boundary edges per original path cost at most
`6 * U.card` additional pieces.
-/

namespace EG184.Routing

variable {V : Type*}

set_option exponentiation.threshold 1001 in
private theorem fourth_power_budget {a s N : ℕ} (hs : 2 ≤ s) (hlo : s^1000 ≤ N)
    (hhi : N ≤ s^1001) (h : a * s^778 ≤ 6 * N) : a^4 ≤ N := by
  have hpos : 0 < s := by omega
  have hcap : a * s^778 ≤ (6 * s^223) * s^778 := calc
    _ ≤ 6 * N := h
    _ ≤ 6 * s^1001 := Nat.mul_le_mul_left _ hhi
    _ = _ := by rw [Nat.mul_assoc, ← pow_add]
  have hsmall : a ≤ s^226 := calc
    _ ≤ 6 * s^223 := Nat.le_of_mul_le_mul_right hcap (pow_pos hpos _)
    _ ≤ s^3 * s^223 := Nat.mul_le_mul_right _ ((show 6 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left hs 3))
    _ = s^226 := (pow_add s 3 223).symm
  calc
    a^4 ≤ (s^226)^4 := Nat.pow_le_pow_left hsmall _
    _ = s^904 := (pow_mul s 226 4).symm
    _ ≤ s^1000 := Nat.pow_le_pow_right hpos (by decide)
    _ ≤ N := hlo

open scoped Classical in
/-- Partition a graph covered by `S` into retained `S`-terminal paths and
finished cycles or edges. The same cap holds across *all* colors, with an
absolute cutoff `2` and absolute cost constant `20`. -/
theorem exists_trimmed_paths (E : Finset (Sym2 V)) (U S : Finset V) (lab : V → Label) (s : ℕ)
    (hs : 2 ≤ s) (hlo : s^1000 ≤ U.card) (hhi : U.card ≤ s^1001) (hE : proper E)
    (hU : supported E U) (hSU : S ⊆ U) (hS : ∀ e ∈ E, ∃ x ∈ e, x ∈ S) :
    ∃ (P : Multiset (Colored V)) (G : Multiset (List V)), coloredSum P + wordSum G = E.val ∧
      (∀ cp ∈ P, Clean E lab cp ∧ terminalIn S cp.2) ∧ P.card ≤ 3 * U.card ∧
      (∀ v, (coloredEnds P).count v ≤ s^778) ∧ (∀ p ∈ G, good p) ∧ G.card ≤ 20 * U.card := by
  classical
  obtain ⟨R, hR, hr, hnR⟩ := exists_colored_paths E U lab hE hU
  obtain ⟨P, X, B, acc⟩ := Trimming.trim_account E S lab (s^778) R hS hr
  have hnP := acc.size.trans hnR
  let A := S.filter (fun v ↦ s^778 ≤ (coloredEnds P).count v)
  have hAS : A ⊆ S := Finset.filter_subset ..
  have hmass : A.card * s^778 ≤ 6 * U.card := calc
    _ = ∑ _v ∈ A, s^778 := by simp
    _ ≤ ∑ v ∈ A, (coloredEnds P).count v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v ∈ S, (coloredEnds P).count v := Finset.sum_le_sum_of_subset hAS
    _ = (coloredEnds P).card := Multiset.sum_count_eq_card (by
      intro v hv
      obtain ⟨cp, hcp, hm⟩ := Multiset.mem_bind.mp hv
      exact Trimming.terminal_mem (acc.valid cp hcp).2 hm)
    _ ≤ 2 * P.card := Trimming.coloredEnds_card_le P
    _ ≤ 6 * U.card := by omega
  have hA := fourth_power_budget hs hlo hhi hmass
  have total := acc.balance.trans hR
  have sub : X ≤ E.val := calc
    X ≤ coloredSum P + X := le_add_self
    _ ≤ coloredSum P + X + B := le_self_add
    _ = E.val := total
  -- `X` is already nodup: turning it into a finset does not erase edges.
  let H : Finset (Sym2 V) := ⟨X, Multiset.nodup_of_le sub E.nodup⟩
  have hH : H ⊆ E := Finset.val_le_iff.mp sub
  obtain ⟨J, hJ, hj, hnJ⟩ := small_vertex_cover_bound U A H (hAS.trans hSU)
    (fun e he ↦ hE e (hH he)) (fun e he ↦ hU e (hH he)) (by
      intro e he
      obtain ⟨v, hv, hvs, hfull⟩ := acc.covered e he
      exact ⟨v, hv, Finset.mem_filter.mpr ⟨hvs, hfull⟩⟩)
  change wordSum J = X at hJ
  have hcJ : J.card ≤ 7 * (U.card + A.card^4) := by exact_mod_cast hnJ
  obtain ⟨T, hT, ht, hnT⟩ := CoverPacking.singles B
  change wordSum T = B at hT
  refine ⟨P, J + T, ?_, acc.valid, hnP, acc.load, ?_, ?_⟩
  · rw [wordSum, Multiset.add_bind]; change coloredSum P + (wordSum J + wordSum T) = E.val
    rwa [hJ, hT, ← add_assoc]
  · intro p hp; exact (Multiset.mem_add.mp hp).elim (hj p) (ht p)
  · rw [Multiset.card_add, hnT]
    have := acc.boundary; omega

end EG184.Routing
