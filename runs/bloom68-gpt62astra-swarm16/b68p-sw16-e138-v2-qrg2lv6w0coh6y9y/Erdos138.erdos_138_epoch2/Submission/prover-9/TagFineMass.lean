import Submission.TagFineDefs

/-!
# Deterministic mass estimates for the two sparse refinements

`Dmass` separates changes on good slots from the possible loss of every exceptional
slot. Its other branch adds the local sign counts on disjoint, nonexceptional long
fibers. The words themselves need not arise from a particular table construction.
-/

namespace Erdos138.TagFine

open Finset

variable {T : Type*}

/-- Positions not belonging to an exceptional tag. -/
noncomputable def goodSlots (k : ℕ) (w : ℕ → T) (Xtags : T → Prop) : Finset ℕ := by
  classical exact (range k).filter fun i => ¬ Xtags (w i)

/-- Good positions whose tag occurs at least `s` times in the prefix. -/
noncomputable def goodLongSlots (k s : ℕ) (w : ℕ → T) (Xtags : T → Prop) : Finset ℕ :=
  (goodSlots k w Xtags).filter fun i => s ≤ (fiber k w (w i)).card

/-- In an XOR refinement the changed slots are exactly the true table slots. -/
theorem filter_ne_xor_eq {ι : Type*} (S : Finset ι) (prev edits : ι → Bool) :
    (S.filter fun i => prev i ≠ xor (prev i) (edits i)) = S.filter (fun i => edits i = true) := by
  apply filter_congr
  intro i _
  cases prev i <;> cases edits i <;> decide

/-- Each occurrence of `z` either survives or is one of the changed slots. -/
theorem bitcount_le_add_flips (k : ℕ) (prev next : ℕ → Bool) (z : Bool) :
    bitcount k prev z ≤ bitcount k next z + ((range k).filter (fun i => prev i ≠ next i)).card := by
  classical
  unfold bitcount
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  obtain ⟨hi, hp⟩ := mem_filter.mp hi
  by_cases heq : prev i = next i
  · exact mem_union_left _ (mem_filter.mpr ⟨hi, heq.symm.trans hp⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hi, heq⟩)

open scoped Classical in
/-- Charge an arbitrary number of edits on exceptional tags to their total slot count;
only edits on the remaining slots have to be controlled. -/
theorem bitcount_le_add_bad_flips (k : ℕ) (w : ℕ → T) (Xtags : T → Prop)
    (prev next : ℕ → Bool) (z : Bool) :
    bitcount k prev z ≤ bitcount k next z + ((range k).filter (fun i => Xtags (w i))).card +
      ((goodSlots k w Xtags).filter (fun i => prev i ≠ next i)).card := by
  classical
  have hsub : (range k).filter (fun i => prev i ≠ next i) ⊆
      (range k).filter (fun i => Xtags (w i)) ∪
        (goodSlots k w Xtags).filter (fun i => prev i ≠ next i) := by
    intro i hi
    obtain ⟨hi, hdiff⟩ := mem_filter.mp hi
    by_cases hx : Xtags (w i)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi, hx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi, hx⟩, hdiff⟩)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  simpa only [Nat.add_assoc] using (bitcount_le_add_flips k prev next z).trans (Nat.add_le_add_left h _)

/-- A sparse second stage cannot erase a bit entirely when it changes strictly fewer
slots than the common lower bound for the previous counts. No integrality of `u` is needed. -/
theorem bitcount_pos_of_few_flips {k : ℕ} {prev next : ℕ → Bool} {u : ℝ}
    (hprev : ∀ z : Bool, u ≤ (bitcount k prev z : ℝ))
    (hflips : (((range k).filter (fun i => prev i ≠ next i)).card : ℝ) < u) (z : Bool) :
    0 < bitcount k next z := by
  by_contra! hz
  have h := bitcount_le_add_flips k prev next z
  rw [Nat.le_zero.mp hz, zero_add] at h
  exact hflips.not_ge ((hprev z).trans (by exact_mod_cast h))

/-- Witness form of `bitcount_pos_of_few_flips`. -/
theorem exists_bit_of_few_flips {k : ℕ} {prev next : ℕ → Bool} {u : ℝ}
    (hprev : ∀ z : Bool, u ≤ (bitcount k prev z : ℝ))
    (hflips : (((range k).filter (fun i => prev i ≠ next i)).card : ℝ) < u) (z : Bool) :
    ∃ i < k, next i = z := by
  simpa only [bitcount, card_pos, Finset.Nonempty, mem_filter, mem_range] using
    bitcount_pos_of_few_flips hprev hflips z

/-- Per-fiber sign counts on the nonexceptional tags of multiplicity `≥ s`. The
numerator is the cardinality of the whole fiber, not the number of distinct keys. -/
abbrev FiberSignMass (k s R : ℕ) (w : ℕ → T) (Xtags : T → Prop) (next : ℕ → Bool) : Prop :=
  ∀ t, ¬ Xtags t → s ≤ (fiber k w t).card → ∀ z : Bool,
    ((fiber k w t).card : ℝ) / (8*R) ≤ (((fiber k w t).filter (fun i => next i = z)).card : ℝ)

/-- On a fixed fiber the coarse bit is constant, so XOR by the coarse word just
permutes the two local sign counts. This converts raw table balance to new-word balance. -/
theorem FiberSignMass.xor_tag {k s R : ℕ} {w : ℕ → T} {Xtags : T → Prop} {edits : ℕ → Bool}
    (h : FiberSignMass k s R w Xtags edits) (b : T → Bool) :
    FiberSignMass k s R w Xtags (fun i => xor (b (w i)) (edits i)) := by
  classical
  intro t hx hs z
  refine (h t hx hs (xor (b t) z)).trans_eq ?_
  congr 2
  apply filter_congr
  intro i hi
  change edits i = xor (b t) z ↔ xor (b (w i)) (edits i) = z
  rw [show w i = t from (mem_filter.mp hi).2]
  cases b t <;> cases edits i <;> cases z <;> decide

/-- Sum the local estimates over the tags actually present. Every good long slot
appears on the left exactly once; the right counts only occurrences of `z`. -/
theorem goodLong_mass_le {k s R : ℕ} {w : ℕ → T} {Xtags : T → Prop} {next : ℕ → Bool}
    (hlocal : FiberSignMass k s R w Xtags next) (z : Bool) :
    ((goodLongSlots k s w Xtags).card : ℝ) / (8*R) ≤ (bitcount k next z : ℝ) := by
  classical
  let ts := ((range k).image w).filter (fun t => ¬ Xtags t ∧ s ≤ (fiber k w t).card)
  have hslots : ∑ t ∈ ts, (fiber k w t).card = (goodLongSlots k s w Xtags).card := by
    calc
      _ = ((range k).filter (fun i => w i ∈ ts)).card := sum_card_fiberwise_eq_card_filter _ _ _
      _ = _ := by
        rw [goodLongSlots, goodSlots, filter_filter]
        apply congrArg card (filter_congr ?_)
        intro i hi
        simp only [ts, mem_filter, mem_image_of_mem w hi, true_and]
  let S := (range k).filter (fun i => next i = z)
  have hcount : ∑ t ∈ ts, ((fiber k w t).filter (fun i => next i = z)).card ≤ bitcount k next z := by
    calc
      _ = ∑ t ∈ ts, (S.filter (fun i => w i = t)).card := by
        exact sum_congr rfl fun t _ => congrArg card (filter_comm _ _ _)
      _ = (S.filter (fun i => w i ∈ ts)).card := sum_card_fiberwise_eq_card_filter _ _ _
      _ ≤ S.card := card_filter_le ..
  rw [← hslots, Nat.cast_sum, sum_div]
  refine (sum_le_sum (s := ts) (fun t ht => hlocal t (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2 z)).trans ?_
  exact_mod_cast hcount

open scoped Classical in
/-- Parameterized first-stage estimate. A retained coarse mass `a - e - f` and
an aggregate long-fiber mass `l / (8*R)` both suffice to certify the target `u`. -/
theorem Dmass_of_bounds {k s R : ℕ} {w : ℕ → T} {Xtags : T → Prop} {prev next : ℕ → Bool}
    {a l e f u : ℝ}
    (hcases : (∀ z : Bool, a ≤ (bitcount k prev z : ℝ)) ∨ l ≤ ((goodLongSlots k s w Xtags).card : ℝ))
    (hX : (((range k).filter (fun i => Xtags (w i))).card : ℝ) ≤ e)
    (hflips : (((goodSlots k w Xtags).filter (fun i => prev i ≠ next i)).card : ℝ) ≤ f)
    (hlocal : FiberSignMass k s R w Xtags next)
    (hcoarse : u + e + f ≤ a) (hlong : u ≤ l / (8*R)) (z : Bool) :
    u ≤ (bitcount k next z : ℝ) := by
  rcases hcases with hc | hl
  · have hh : (bitcount k prev z : ℝ) ≤ (bitcount k next z : ℝ) +
        (((range k).filter (fun i => Xtags (w i))).card : ℝ) +
        (((goodSlots k w Xtags).filter (fun i => prev i ≠ next i)).card : ℝ) := by
      exact_mod_cast bitcount_le_add_bad_flips k w Xtags prev next z
    linarith only [hc z, hcoarse, hX, hflips, hh]
  · exact hlong.trans ((div_le_div_of_nonneg_right hl (by positivity)).trans (goodLong_mass_le hlocal z))

open scoped Classical in
/-- Deterministic first-stage mass: coarse balance or many good long slots suffice.
All divisions are real. No lower bound on `s` or finiteness assumption on `T` is needed. -/
theorem Dmass {k s R : ℕ} {w : ℕ → T} {Xtags : T → Prop} {prev next : ℕ → Bool}
    (hR : 2 ≤ R)
    (hcases : (∀ z : Bool, (k : ℝ) / 16 ≤ (bitcount k prev z : ℝ)) ∨
      (k : ℝ) / 2 ≤ ((goodLongSlots k s w Xtags).card : ℝ))
    (hX : (((range k).filter (fun i => Xtags (w i))).card : ℝ) ≤ (k : ℝ) / 64)
    (hflips : (((goodSlots k w Xtags).filter (fun i => prev i ≠ next i)).card : ℝ) < (k : ℝ) / 64)
    (hlocal : FiberSignMass k s R w Xtags next) (z : Bool) :
    (k : ℝ) / (32*R) ≤ (bitcount k next z : ℝ) := by
  apply Dmass_of_bounds hcases hX hflips.le hlocal _ _ z
  · have hden : (32 : ℝ) ≤ 32*R := by
      have hr : (2 : ℝ) ≤ R := by exact_mod_cast hR
      linarith
    have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k) (by norm_num : (0 : ℝ) < 32) hden
    linarith only [h]
  · rw [div_div]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg k)
    · positivity
    · have : 0 ≤ (R : ℝ) := by positivity
      linarith

end Erdos138.TagFine
