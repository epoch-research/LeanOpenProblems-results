import Mathlib

/-!
# Counting complete coprime residue blocks

This finite counting lemma converts the exact totient count on one complete
block into a lower bound on the number of wheel-coprime integers in an
initial interval.
-/

open Finset

namespace Maynard.CoprimeBlockCount

/-- In `m` complete blocks of length `q`, exactly `m * φ(q)` entries are
coprime to `q`. -/
theorem card_coprime_complete_blocks (q m : ℕ) :
    ((Finset.Ico 0 (q * m)).filter (fun a => q.Coprime a)).card = m * q.totient := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.mul_succ]
      have hsplit : Finset.Ico 0 (q * m + q) =
          Finset.Ico 0 (q * m) ∪ Finset.Ico (q * m) (q * m + q) := by
        exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)).symm
      rw [hsplit, Finset.filter_union]
      have hdis :
          Disjoint
            ((Finset.Ico 0 (q * m)).filter (fun a => q.Coprime a))
            ((Finset.Ico (q * m) (q * m + q)).filter (fun a => q.Coprime a)) :=
        (Finset.Ico_disjoint_Ico_consecutive 0 (q * m) (q * m + q)).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.card_union_of_disjoint hdis, ih, Nat.filter_coprime_Ico_eq_totient]
      rw [Nat.succ_mul]

/-- The `q`-coprime integers at most `X` contain at least `floor(X/q)`
complete blocks' worth of residues. -/
theorem card_coprime_up_to_lower (q X : ℕ) :
    (X / q) * q.totient ≤
      ((Finset.Icc 0 X).filter (fun a => q.Coprime a)).card := by
  have hqX : q * (X / q) ≤ X := Nat.mul_div_le X q
  have hsub : (Finset.Ico 0 (q * (X / q))).filter (fun a => q.Coprime a) ⊆
      (Finset.Icc 0 X).filter (fun a => q.Coprime a) := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have harange := Finset.mem_Ico.mp ha'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨harange.1, by omega⟩, ha'.2⟩
  have h := Finset.card_le_card hsub
  rw [card_coprime_complete_blocks] at h
  exact h

#print axioms card_coprime_complete_blocks
#print axioms card_coprime_up_to_lower

end Maynard.CoprimeBlockCount
