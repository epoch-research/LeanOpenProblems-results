import Submission.ShellBase

/-!
# Tables on arbitrary key types

Relabel the finitely many keys read by the words, using `none` for every other
key. Pulling a finite table back along this total map needs no default element
of the original key type or of the support.
-/

namespace SC138

open Finset

section
variable {ι : Type*} [DecidableEq ι] {k : ℕ}

private def keyLabel (S : Finset ι) (x : ι) : Option S :=
  if hx : x ∈ S then some ⟨x, hx⟩ else none

private theorem keyLabel_of_mem {S : Finset ι} {x : ι} (hx : x ∈ S) :
    keyLabel S x = some ⟨x, hx⟩ := dif_pos hx

private theorem keyLabel_eq_some {S : Finset ι} {x : ι} {i : S} :
    keyLabel S x = some i ↔ x = i.val := by
  constructor
  · intro h
    unfold keyLabel at h
    split at h
    · exact congrArg Subtype.val (Option.some.inj h)
    · contradiction
  · rintro rfl
    exact keyLabel_of_mem i.property

/-- Relabelling preserves every supported fiber and the fallback has no reads. -/
private theorem keyLabel_multiplicity {S : Finset ι} {w : Fin k → ι}
    (hw : ∀ t, w t ∈ S) (j : Option S) :
    wordMultiplicity (keyLabel S ∘ w) j = j.elim 0 (fun i => wordMultiplicity w i.val) := by
  cases j with
  | none => simp [wordMultiplicity, keyLabel, hw]
  | some i => simp [wordMultiplicity, keyLabel_eq_some]

end

/-- The fair coarse table depends only on the keys read by `A ∪ B`. -/
theorem fair_coarse_table' {ι : Type*} [DecidableEq ι] {k U J H : ℕ}
    (A B : Finset (Fin k → ι))
    (hA : ∀ w ∈ A, Function.Injective w)
    (hB : ∀ w ∈ B, ∀ i, wordMultiplicity w i * U ≤ 2*k)
    (hJ : A.card ≤ J) (hH : ∀ i, (B.filter fun w => i ∈ univ.image w).card ≤ H)
    (hbudget : (k:ℝ) * ((J:ℝ)*Real.exp (-(k:ℝ)/1000) + (H:ℝ)*Real.exp (-(U:ℝ)/1000)) < 1/16) :
    ∃ G : ι → Bool, ∀ w ∈ A ∪ B, robust k G w := by
  classical
  let S := (A ∪ B).biUnion fun w => univ.image w
  have hS {w : Fin k → ι} (hw : w ∈ A ∪ B) (t : Fin k) : w t ∈ S :=
    mem_biUnion.mpr ⟨w, hw, mem_image_of_mem w (mem_univ t)⟩
  let L (w : Fin k → ι) := keyLabel S ∘ w
  suffices h : ∃ G : Option S → Bool, ∀ v ∈ A.image L ∪ B.image L, robust k G v by
    obtain ⟨G, hG⟩ := h
    refine ⟨G ∘ keyLabel S, fun w hw => hG (L w) ?_⟩
    rw [← image_union]
    exact mem_image_of_mem L hw
  refine fair_coarse_table (A.image L) (B.image L) ?_ ?_ (card_image_le.trans hJ) ?_ hbudget
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    intro s t he
    exact hA w hw (keyLabel_eq_some.mp (he.trans (keyLabel_of_mem (hS (mem_union_left B hw) t))))
  · intro v hv j
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    rw [keyLabel_multiplicity (hS (mem_union_right A hw)) j]
    cases j with
    | none => simp
    | some i => exact hB w hw i.val
  · intro j
    rw [filter_image]
    refine card_image_le.trans ?_
    cases j with
    | none =>
      rw [filter_eq_empty_iff.mpr ?_, card_empty]
      · exact Nat.zero_le H
      · intro w hw hj
        obtain ⟨t, _, ht⟩ := mem_image.mp hj
        simp [L, keyLabel, hS (mem_union_right A hw) t] at ht
    | some i =>
      simpa only [mem_image, mem_univ, true_and, L, Function.comp_apply, keyLabel_eq_some] using hH i.val

/-- Only addresses from `W` need to be retained to select the final flip table. -/
theorem fine_flip_selection' {ι : Type*} [DecidableEq ι] {k D M J : ℕ}
    (W slow : Finset (FineSchedule k ι))
    (hm : ∀ w ∈ W, fineReadTwo w.2)
    (hg : ∀ w ∈ W, w ∉ slow → fineBalanced w.1)
    (hM : W.card ≤ M) (hJ : slow.card ≤ J) (hD : 2 ≤ D)
    (hbudget : (M : ℝ) * 2^k * (1 / (D : ℝ))^(k/16) +
      2 * (J : ℝ) * (1 - 1 / (D : ℝ))^(k/2) < 1) :
    ∃ T : ι → Bool, ∀ w ∈ W, fineNonmono T w := by
  classical
  let S := W.biUnion fun w => univ.image w.2
  have hS {w : FineSchedule k ι} (hw : w ∈ W) (t : Fin k) : w.2 t ∈ S :=
    mem_biUnion.mpr ⟨w, hw, mem_image_of_mem w.2 (mem_univ t)⟩
  let L (w : FineSchedule k ι) : FineSchedule k (Option S) := (w.1, keyLabel S ∘ w.2)
  suffices h : ∃ T : Option S → Bool, ∀ v ∈ W.image L, fineNonmono T v by
    obtain ⟨T, hT⟩ := h
    exact ⟨T ∘ keyLabel S, fun w hw => hT (L w) (mem_image_of_mem L hw)⟩
  refine fine_flip_selection (W.image L) (slow.image L) ?_ ?_ (card_image_le.trans hM)
    (card_image_le.trans hJ) hD hbudget
  · intro v hv j
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    change wordMultiplicity (keyLabel S ∘ w.2) j ≤ 2
    rw [keyLabel_multiplicity (hS hw) j]
    cases j with
    | none => simp
    | some i => exact hm w hw i.val
  · intro v hv hnot
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    exact hg w hw (fun hs => hnot (mem_image_of_mem L hs))

end SC138
