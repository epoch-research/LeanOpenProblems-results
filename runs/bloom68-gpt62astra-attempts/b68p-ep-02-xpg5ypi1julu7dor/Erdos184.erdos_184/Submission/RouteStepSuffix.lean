import Submission.RouteStepClose

/-! Search a certified chain from its beginning. When the first usable blue
is met, the still-intact tail is long enough. For a stall, skipped rods miss
the entire reserved set, not just the connector ultimately used. -/
namespace EG.Route.Chain
open Finset
open scoped Classical

variable {P : Finset Rod} {opts : ℕ → Finset ℕ}

/-- Close from the first connector in the exit's list. Each seen listed blue
is among the connectors at or after this one, of which there are exactly as
many as there are rods in the purchased tail. -/
theorem seen_suffix (g : Geometry P opts) {c : Chain} (h : c.Valid P opts)
    (hpos : (opts c.last.exit ∩ c.blues).Nonempty) :
    ∃ Q : Finset Rod, Q ⊆ c.rods ∧ Q.Nonempty ∧ (opts c.last.exit ∩ c.blues).card ≤ Q.card ∧
      Bought Q opts 1 := by
  induction c with
  | one r => simp [blues] at hpos
  | more r b t ih =>
    by_cases hit : b ∈ opts t.last.exit
    · refine ⟨t.rods, subset_insert .., ⟨_, t.last_mem⟩, ?_,
        buy_close g h.1 h.2.2.2.2.1 hit h.2.2.2.2.2⟩
      have hc : (more r b t).blues.card = t.rods.card := by
        rw [blues, card_insert_of_notMem h.2.2.2.2.2, card_eq h.1]
      exact (card_le_card inter_subset_right).trans hc.le
    · have eq : opts (more r b t).last.exit ∩ (more r b t).blues = opts t.last.exit ∩ t.blues :=
        inter_insert_of_notMem hit
      obtain ⟨Q, hs, hn, hc, hbuy⟩ := ih h.1 (eq ▸ hpos)
      exact ⟨Q, hs.trans (subset_insert ..), hn, eq ▸ hc, hbuy⟩

/-- All live rod tips outside the purchased set miss `S`. -/
def Misses (P Q : Finset Rod) (S : Finset ℕ) (opts : ℕ → Finset ℕ) : Prop :=
  ∀ p ∈ P \ Q, ∀ z ∈ p.tips, Disjoint S (opts z)

/-- Either retire the last rod by itself, or close at the earliest tip that
sees the reserved fresh set. This retires even the bypassed rod. -/
theorem fresh_suffix (g : Geometry P opts) {c : Chain} (h : c.Valid P opts) {S : Finset ℕ}
    (hx : S ⊆ opts c.last.exit) (hf : ∀ a ∈ S, a ∉ c.blues) (hout : Misses P c.rods S opts) :
    ∃ (Q : Finset Rod) (k : ℕ), Q ⊆ c.rods ∧ c.last.rod ∈ Q ∧ k ≤ 3 ∧ Bought Q opts k ∧
      Misses P Q S opts := by
  induction c with
  | one r => exact ⟨{r.rod}, 2, Subset.rfl, mem_singleton_self _, by decide, buy_one g h, hout⟩
  | more r b t ih =>
    by_cases h₁ : Disjoint S (opts r.entry)
    · by_cases h₂ : Disjoint S (opts r.exit)
      · have miss : Misses P t.rods S opts := by
          intro p hp z hz
          obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
          by_cases eq : p = r.rod
          · subst p
            rw [Piece.tips_eq] at hz
            rcases mem_insert.mp hz with rfl | hz
            · exact h₁
            · rw [mem_singleton] at hz; simpa [hz] using h₂
          · exact hout p (mem_sdiff.mpr ⟨hp, by simpa [rods, eq] using hn⟩) z hz
        obtain ⟨Q, k, hs, hl, hk, hbuy, hmiss⟩ := ih h.1 hx
          (fun a ha hm => hf a ha (mem_insert_of_mem hm)) miss
        exact ⟨Q, k, hs.trans (subset_insert ..), hl, hk, hbuy, hmiss⟩
      · obtain ⟨a, ha, hy⟩ := not_disjoint_iff.mp h₂
        exact ⟨_, 3, Subset.rfl, last_mem _, le_rfl, buy_bypass g h hy (hx ha) (hf a ha), hout⟩
    · obtain ⟨a, ha, hy⟩ := not_disjoint_iff.mp h₁
      exact ⟨_, 1, Subset.rfl, last_mem _, by decide, buy_close g h hy (hx ha) (hf a ha), hout⟩

end EG.Route.Chain
