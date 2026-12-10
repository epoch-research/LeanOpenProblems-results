import Mathlib

/-! The diagonal charge for a finite system of antipodally labelled residue levels. -/
namespace Erdos126.Charge
open Finset
open scoped Classical

/-- Every active small label has a distinct large opposite witness. -/
theorem card_active_le {τ : Type*} (A : Finset ℕ) (f : ℕ → τ) (s : τ → τ)
    (h : ℕ → ℝ) (c t : ℝ)
    (hsame : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → f a = f b → t ≤ h a + h b + c)
    (hopp : ∀ a ∈ A, ∀ b ∈ A, f a = s (f b) → t ≤ h a + h b + c) :
    (A.filter (fun a => ∃ b ∈ A, f a = s (f b))).card ≤
      2 * (A.filter (fun a => t ≤ 2 * h a + c)).card := by
  classical
  let T := A.filter (fun a => ∃ b ∈ A, f a = s (f b))
  let B := A.filter (fun a => t ≤ 2 * h a + c)
  let U := T \ B
  have hTA : T ⊆ A := filter_subset _ _
  have h_wit (a : ℕ) (ha : a ∈ U) : ∃ b ∈ B, f a = s (f b) := by
    obtain ⟨hat, hab⟩ := mem_sdiff.mp ha
    obtain ⟨haA, b, hbA, he⟩ := mem_filter.mp hat
    have hsmall : ¬t ≤ 2 * h a + c := fun H => hab (mem_filter.mpr ⟨haA, H⟩)
    refine ⟨b, mem_filter.mpr ⟨hbA, ?_⟩, he⟩
    linarith [hopp a haA b hbA he]
  let g a := if H : a ∈ U then (h_wit a H).choose else 0
  have hg (a : ℕ) (ha : a ∈ U) : g a ∈ B ∧ f a = s (f (g a)) := by
    simpa only [g, dif_pos ha] using (h_wit a ha).choose_spec
  have hU : U.card ≤ B.card := by
    refine card_le_card_of_injOn g (fun a ha => (hg a ha).1) ?_
    intro a ha b hb he
    by_contra hab
    have heq : f a = f b := (hg a ha).2.trans (he ▸ (hg b hb).2.symm)
    obtain ⟨hat, han⟩ := mem_sdiff.mp ha
    obtain ⟨hbt, hbn⟩ := mem_sdiff.mp hb
    have hsmall_a : ¬t ≤ 2 * h a + c := fun H => han (mem_filter.mpr ⟨hTA hat, H⟩)
    have hsmall_b : ¬t ≤ 2 * h b + c := fun H => hbn (mem_filter.mpr ⟨hTA hbt, H⟩)
    linarith [hsame a (hTA hat) b (hTA hbt) hab heq]
  have hh : T ⊆ U ∪ B := by
    intro a ha
    by_cases hB : a ∈ B
    · exact mem_union_right _ hB
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, hB⟩)
  have hu := (card_le_card hh).trans (card_union_le U B)
  change T.card ≤ 2 * B.card
  omega

/-- Counting the allowable positive exponents for one vertex. -/
theorem count_levels_le (L : Finset ℕ) {w H : ℝ} (hw : 0 < w) (hH : 0 ≤ H)
    (hpos : ∀ e ∈ L, 0 < e) : w * ((L.filter (fun e : ℕ => (e : ℝ) * w ≤ H)).card : ℝ) ≤ H := by
  have hsub : L.filter (fun e : ℕ => (e : ℝ) * w ≤ H) ⊆ Icc 1 ⌊H / w⌋₊ := by
    intro e he
    obtain ⟨heL, hew⟩ := mem_filter.mp he
    exact mem_Icc.mpr ⟨hpos e heL, Nat.le_floor ((le_div_iff₀ hw).2 hew)⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_one_sub_one] at hcard
  have hreal : ((L.filter (fun e : ℕ => (e : ℝ) * w ≤ H)).card : ℝ) ≤ H / w :=
    (Nat.cast_le.mpr hcard).trans (Nat.floor_le (div_nonneg hH hw.le))
  simpa [mul_comm] using (le_div_iff₀ hw).1 hreal

/-- Per-place charge for an arbitrary finite set `L` of positive levels of cost `w`. -/
theorem levels_charge_le {τ : ℕ → Type*} (A L : Finset ℕ)
    (f : (e : ℕ) → ℕ → τ e) (s : (e : ℕ) → τ e → τ e) (h : ℕ → ℝ) (c w : ℝ)
    (hw : 0 < w) (hH : ∀ a ∈ A, 0 ≤ 2 * h a + c) (hpos : ∀ e ∈ L, 0 < e)
    (hsame : ∀ e ∈ L, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → f e a = f e b →
      (e : ℝ) * w ≤ h a + h b + c)
    (hopp : ∀ e ∈ L, ∀ a ∈ A, ∀ b ∈ A, f e a = s e (f e b) →
      (e : ℝ) * w ≤ h a + h b + c) :
    w * ∑ e ∈ L, ((A.filter (fun a => ∃ b ∈ A, f e a = s e (f e b))).card : ℝ) ≤
      2 * ∑ a ∈ A, (2 * h a + c) := by
  classical
  calc
    _ ≤ w * ∑ e ∈ L, 2 * ((A.filter (fun a => (e : ℝ) * w ≤ 2 * h a + c)).card : ℝ) := by
      gcongr with e he
      exact_mod_cast card_active_le A (f e) (s e) h c ((e : ℝ) * w) (hsame e he) (hopp e he)
    _ = 2 * ∑ a ∈ A, w * ((L.filter (fun e : ℕ => (e : ℝ) * w ≤ 2 * h a + c)).card : ℝ) := by
      simp only [← Finset.sum_boole, ← Finset.mul_sum]
      rw [Finset.sum_comm (s := L) (t := A)]
      ring
    _ ≤ _ := by
      gcongr with a ha
      exact count_levels_le L hw (hH a ha) hpos

end Erdos126.Charge
