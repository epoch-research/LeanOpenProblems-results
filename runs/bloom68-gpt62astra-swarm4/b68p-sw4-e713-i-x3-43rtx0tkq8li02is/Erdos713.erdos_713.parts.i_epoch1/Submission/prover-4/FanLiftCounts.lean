import Submission.FanMicro

/-! # Cluster loads of the canonical fan

A terminal contributes itself and its private layers. Counting terminals of a
*single* bundle is important: the two auxiliary column bundles each receive
exactly six guards, not fifteen. Nothing in these counts assumes `r` is large.
-/

namespace Erdos713.Fan

open Finset

/-- Number of odd terminals at a bundle (plain flags, guard sources, or `w₀`). -/
def oddMultiplicity (b : Bundle) := Fintype.card {o : OddSlot // o.owner = b}

/-- Number of guards with targets at a bundle. Each contributes `t r` targets. -/
def guardMultiplicity (b : Bundle) := Fintype.card {g : Guard // (Sum.inr (colOf g) : Bundle) = b}

private lemma sum_clones (r : ℕ) (f : Clone r → ℕ) :
    ∑ a, f a = (∑ b, f (.anchor b)) + (∑ o, f (.odd o)) + (∑ e, f (.even e)) +
      (∑ o, ∑ l, ∑ i, f (.olayer o l i)) + ∑ e, ∑ l, ∑ i, f (.elayer e l i) := by
  rw [← (Clone.proxyTypeEquiv r).sum_comp f]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Clone.proxyTypeEquiv, Equiv.coe_fn_mk, add_assoc]

/-- One anchor, `1+2r` clones per odd slot, and `1+3r` per target. -/
theorem clone_owner_card (r : ℕ) (b : Bundle) :
    Fintype.card {a : Clone r // a.owner = b} = 1 + oddMultiplicity b * (1 + 2*r) +
      guardMultiplicity b * t r * (1 + 3*r) := by
  let v (b' : Bundle) : ℕ := if b' = b then 1 else 0
  have ha : (∑ i, v i) = 1 := by simp [v]
  have ho : (∑ o : OddSlot, v o.owner) = oddMultiplicity b := by
    simp [v, oddMultiplicity, Fintype.card_subtype]
  have he : (∑ g : Guard, v (.inr (colOf g))) = guardMultiplicity b := by
    simp [v, guardMultiplicity, Fintype.card_subtype]
  rw [Fintype.card_subtype, card_filter]
  change (∑ a : Clone r, v a.owner) = _
  rw [sum_clones]
  simp only [Clone.owner, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ha, ho, he, Nat.cast_id]
  ring

/-- A single column receives at most six guards; a single row has at most six
odd slots, including its true-line flags. The maximum even multiplicity occurs
at each of the two auxiliary columns. -/
theorem bundle_slot_bounds (b : Bundle) : oddMultiplicity b ≤ 6 ∧ guardMultiplicity b ≤ 6 :=
  (by decide : ∀ b, oddMultiplicity b ≤ 6 ∧ guardMultiplicity b ≤ 6) b

theorem aux_col_targets : guardMultiplicity (.inr .z₁) = 6 ∧ guardMultiplicity (.inr .z₂) = 6 := by decide

/-- In fact `2s/5` (and hence `s/2`) suffices, including all layers and the anchor. -/
theorem clone_owner_two_fifths (r : ℕ) (b : Bundle) :
    5 * Fintype.card {a : Clone r // a.owner = b} ≤ 2 * s r := by
  obtain ⟨ho,hg⟩ := bundle_slot_bounds b
  rw [clone_owner_card, s]
  have h₁ := Nat.mul_le_mul_right (1 + 2*r) ho
  have h₂ := Nat.mul_le_mul_right (1 + 3*r) (Nat.mul_le_mul_right (t r) hg)
  nlinarith only [h₁, h₂]

theorem clone_owner_half (r : ℕ) (b : Bundle) :
    2 * Fintype.card {a : Clone r // a.owner = b} ≤ s r := by
  have := clone_owner_two_fifths r b
  omega

/-- In the shared `uvw` cluster there are exactly the ordinary representative
and all `t r * m₀ r` witnesses for the `wu` guard. -/
theorem uvw_line_load (r : ℕ) :
    Fintype.card {e : Ext r // e.line = .plain .uvw} = 1 + h r := by
  let v (j : MLine) : ℕ := if j = .plain .uvw then 1 else 0
  have hl : (∑ l : Line, v (.plain l)) = 1 := by decide
  have hg : (∑ g : Guard, v (guardLine g)) = 1 := by decide
  rw [Fintype.card_subtype, card_filter]
  change (∑ e : Ext r, v e.line) = _
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Ext.line]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, hl, hg, Nat.cast_id, mul_one, h]

/-- Even the shared-line load is at most `3s/5`. -/
theorem packet_add_one_le (r : ℕ) : 5 * (1 + h r) ≤ 3 * s r := by
  by_cases hr : 5 ≤ r
  · dsimp [s, h, t, m₀]
    nlinarith [Nat.mul_le_mul_left (r*r) hr]
  · interval_cases r <;> decide

theorem ext_line_three_fifths (r : ℕ) (j : MLine) :
    5 * Fintype.card {e : Ext r // e.line = j} ≤ 3 * s r :=
  (Nat.mul_le_mul_left 5 (ext_line_load r j)).trans (packet_add_one_le r)

/-- Local witnesses only have to meet two clones of the *same* cluster. -/
theorem Port.owner_src_eq_dst {r : ℕ} (p : Port r) : p.src.owner = p.dst.owner := by cases p <;> rfl

end Erdos713.Fan
