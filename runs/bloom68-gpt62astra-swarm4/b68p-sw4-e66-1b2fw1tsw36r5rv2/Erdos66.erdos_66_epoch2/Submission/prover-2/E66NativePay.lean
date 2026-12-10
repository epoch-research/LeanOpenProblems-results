import Submission.E66PayBudget
import Submission.E66PhysicalPay

/-! # Realization of the native grid, wrapper costs and monitor prices

All budgets are those of the *same* factory as the colors, tags and calendar. The
free inner and outer bills may still be chosen for any additional finite costs.
-/
noncomputable section
namespace E66PayBudget
open E66PhysicalPay E66Cohort E66Layout E66RowTags Filter

def bill (F : Factory {}) : Bill := ⟨M F,B F,U F,Pcount F,fun r ↦ 2^(F.tag r)⟩

theorem atSite (F : Factory {}) (z : Policy) : ∀ᶠ k : ℕ in atTop, ∀ x, Window k x →
    AtSite (F.physical z) F.schedule (bill F) k x := by
  let P := F.physical z
  filter_upwards [range_data F z] with k h x hx
  obtain ⟨_,_,hm,h₁,hd,hw⟩ := h x hx
  let r := F.schedule.roundOf (P.era x)
  have wc (b : ℕ) (hb : F.Seen r b) : wrap P b ≤ U F k := by
    change (1+2^b/(F.guard b * F.prime b))*F.guard b ≤ U F k
    rw [Nat.mul_comm]; exact (hw b hb).1
  refine ⟨hm,wc _ (Or.inl rfl),wc _ (Or.inr rfl),?_,h₁,?_⟩
  · exact Nat.pow_le_pow_right (Nat.mul_pos (by decide) (U_pos F k)) (Nat.add_le_add_right (Nat.mul_le_mul_left 26 hd) _)
  · exact fun e he ↦ (hw e.bits (F.seen_link he)).2

/-- Full exact f145 arithmetic bill; includes unfitted reference widths and finite
startup anomalies by localizing the size assertions, not by changing any prime. -/
theorem tuned_paid (inner : ℕ → ℕ) (outer : Charge {}) (z : Policy) : let F := tuned inner outer
    Paid (F.physical z) F.schedule (bill F) := by
  let F := tuned inner outer
  refine ⟨fun t ↦ Nat.two_pow_pos _,fun _ ↦ le_rfl,?_,?_,Eventually.of_forall fun _ _ h ↦ count_le F h,atSite F z⟩
  · filter_upwards [F.tag_count_le] with r hr
    exact ((Nat.pow_le_pow_right (by decide) (F.tag.mono r.le_succ)).trans hr).trans (Nat.le_succ _)
  · filter_upwards [paid inner outer] with k h; exact h.trans (Nat.le_succ _)

private theorem atom_pos {q : Requests} (F : Factory q) {s w i j : ℕ}
    (he : atom w i j ∈ (F.schedule.layout s).links) : 0<w := by
  simpa only [atom, Link.xs] using ((F.schedule.layout_regular s).xpos.1 _ (Finset.mem_image_of_mem Link.xs he)).1

/-- `pitch w` is the axis of the *actual immutable cohort*. A moved y-product uses
old axis labels on both sides and the cohort determinant, not random independence. -/
def grid {q : Requests} (F : Factory q) (z : Policy) : Grid (F.physical z) where
  pitch w := (F.spec w).P
  axes := by
    intro s w i j he
    have hw := atom_pos F he
    have hx := F.schedule.layout_indices he
    have cap := F.slots_le (F.seen_link he)
    change 4*F.schedule.d (F.schedule.roundOf s) ≤ (F.spec w).P at cap
    simp only [atom,Link.xi,Link.yi,Nat.mul_div_cancel _ hw] at hx
    exact ⟨hx.1.trans_le ((Nat.mul_le_mul_right _ (by decide : 2≤4)).trans cap),hx.2.trans_le cap⟩
  unit e i := F.den_ne e.bits (row e) i
  nonopp e i j := F.sum_ne e.bits (row e) i (row e) j
  moved := by
    intro s t w k x y π i j _ _ hx hy hxy hm hk ho _
    obtain ⟨v,hv⟩ := hm
    have hw := atom_pos F (ho v)
    change (∏ v, (F.denom (atom w (x v) (y (π v))) j : ZMod (F.prime w))) ≠
      (-1 : ZMod (F.prime w))^k * ∏ v, (F.denom (atom w (x v) (y v)) i : ZMod (F.prime w))
    simpa only [Fintype.card_fin] using F.atom_det w hw hx hy hxy π (fun _ ↦ i) (fun _ ↦ j) hv (by simpa only [Fintype.card_fin] using hk)

end E66PayBudget
