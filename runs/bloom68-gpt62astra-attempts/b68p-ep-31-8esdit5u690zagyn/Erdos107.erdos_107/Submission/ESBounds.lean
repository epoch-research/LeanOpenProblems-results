import Submission.ESLower
import Submission.ESSmall
import Submission.ESRootedUpper

/-! # The two general classical bounds and small sharp instances

The abbreviation `ES107Upper.cardSet` is the defining set in `Submission.Spec`.
This file is independent of both theorem placeholders.
-/

open EuclideanGeometry ES107Upper

namespace ES107Bounds

/-- The exact-size and the at-least-size formulations define the same threshold. -/
theorem mem_of_le {n N M : ℕ} (hN : N ∈ cardSet n) (hNM : N ≤ M) : M ∈ cardSet n := by
  intro P hc hp
  obtain ⟨Q, hQ, hcard⟩ := Finset.exists_subset_card_eq (s := P) (hc ▸ hNM)
  obtain ⟨S, hs, hsub, hcv⟩ := hN Q hcard (Set.Triplewise.mono (Finset.coe_subset.mpr hQ) hp)
  exact ⟨S, hs, hsub.trans (Finset.coe_subset.mpr hQ), hcv⟩

/-- The high-join construction and nonemptiness from cups/caps give the lower bound on the infimum. -/
theorem lower (n : ℕ) (hn : 3 ≤ n) : 2^(n-2) + 1 ≤ sInf (cardSet n) := by
  obtain ⟨P, hc, hp, havoid⟩ := ES107Lower.exists_lower (n-2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at havoid
  have hmem := Nat.sInf_mem (cardSet_nonempty n hn)
  by_contra! h
  exact havoid ((mem_of_le hmem (show sInf (cardSet n) ≤ 2^(n-2) by omega)) P hc hp)

theorem bounds (n : ℕ) (hn : 3 ≤ n) :
    2^(n-2)+1 ≤ sInf (cardSet n) ∧ sInf (cardSet n) ≤ Nat.choose (2*n-4) (n-2)+1 :=
  ⟨lower n hn, sInf_cardSet_le n hn⟩

/-- With the construction in hand, it remains only to force the polygon at the proposed size. -/
theorem sharp_iff_mem (n : ℕ) (hn : 3 ≤ n) :
    sInf (cardSet n) = 2^(n-2)+1 ↔ 2^(n-2)+1 ∈ cardSet n :=
  ⟨(· ▸ Nat.sInf_mem (cardSet_nonempty n hn)), fun h => (Nat.sInf_le h).antisymm (lower n hn)⟩

/-- The one-root upper estimate: in the radial frame one can use a shorter positive chain. -/
theorem rooted_upper (n : ℕ) (hn : 3 ≤ n) :
    sInf (cardSet n) ≤ Nat.choose (2*n-5) (n-3) + 2 := by
  rcases eq_or_lt_of_le hn with rfl | h
  · exact sInf_cardSet_le 3 (by decide)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2*(a+3)-5 = a+(a+1) by omega, show a+3-3 = a by omega]
  apply Nat.sInf_le
  exact ES107Small.geometric_upper (by omega) (ES107Small.forces_rooted_choose a)

/-- The first three cases of the proposed formula. -/
theorem small_cases (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5) : sInf (cardSet n) = 2^(n-2)+1 := by
  interval_cases n
  · exact (sInf_cardSet_le 3 (by decide)).antisymm (lower 3 (by decide))
  · exact (rooted_upper 4 (by decide)).antisymm (lower 4 (by decide))
  · exact (sharp_iff_mem 5 (by decide)).2 ES107Small.nine_mem_cardSet_five

end ES107Bounds
