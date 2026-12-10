import Submission.Core
import Submission.RouteStepSuffix

/-! Routing and paying for one nonempty set of rods sharing a slot. -/
namespace EG
open Finset
open scoped Classical
open Route

theorem routeStep {P : Finset Rod} {d : ℕ → ℕ} {opts : ℕ → Finset ℕ} {j : ℕ}
    (hn : P.Nonempty)
    (hshape : ∀ p ∈ P, p.a ≠ p.b ∧ p.b ≠ p.c ∧ p.a ≠ p.c)
    (hsep : (P : Set Rod).PairwiseDisjoint Rod.verts)
    (hb : ∀ p ∈ P, ∀ x ∈ p.tips, ∀ q ∈ P, Disjoint (opts x) q.verts)
    (hav : ∀ p ∈ P, ∀ x ∈ p.tips, d x ≤ 2*(opts x).card)
    (hslot : ∀ p ∈ P, 6 * p.level d ≤ j ∧ j < 12 * p.level d) : Nonempty (Step P d opts j) := by
  classical
  let g : Geometry P opts := ⟨hshape, hsep, hb⟩
  obtain ⟨c, hv, hstop⟩ := Chain.exists_stalled hn opts
  have hlast := Chain.sub hv c.last_mem
  let x := c.last.exit
  have htip : x ∈ c.last.rod.tips := c.last.exit_tip
  have hd := hav _ hlast x htip
  have hl : c.last.rod.level d ≤ d x := by
    rcases (show x = c.last.rod.a ∨ x = c.last.rod.c by simpa [Rod.tips] using htip) with eq | eq
    · rw [eq]; exact min_le_left ..
    · rw [eq]; exact min_le_right ..
  have hj : j < 12 * d x := (hslot _ hlast).2.trans_le (Nat.mul_le_mul_left 12 hl)
  by_cases seen : d x ≤ 4 * (opts x ∩ c.blues).card
  · have hpos : (opts x ∩ c.blues).Nonempty := card_pos.mp (by omega)
    obtain ⟨Q, hs, hQ, hc, hbuy⟩ := Chain.seen_suffix g hv hpos
    change (opts x ∩ c.blues).card ≤ Q.card at hc
    exact hbuy.step (hs.trans (Chain.sub hv)) hQ (Or.inl ⟨rfl, by omega⟩)
  · let S := opts x \ c.blues
    have hs : S ⊆ opts x := sdiff_subset
    have hc : d x ≤ 4 * S.card := by
      have eq := card_sdiff_add_card_inter (opts x) c.blues
      dsimp [S]; omega
    obtain ⟨Q, k, hQ, hmem, hk, hbuy, hmiss⟩ := Chain.fresh_suffix g hv hs
      (fun _ ha => (mem_sdiff.mp ha).2) hstop
    exact hbuy.step (hQ.trans (Chain.sub hv)) ⟨_, hmem⟩
      (Or.inr ⟨hk, x, ⟨_, hmem, htip⟩, S, hs, hc, hmiss⟩)

end EG
