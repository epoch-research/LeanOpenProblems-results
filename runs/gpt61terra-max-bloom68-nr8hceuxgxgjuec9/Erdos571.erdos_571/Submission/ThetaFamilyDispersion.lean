import Submission.ThetaFamilySelection

/-!
# Balanced fibers leave many candidates outside a few labels

This finite counting lemma is the numerical core of the dispersed case in
the blow-up method.  It uses only integer arithmetic, so no rounding or
asymptotic assumptions are concealed.
-/

open Finset
open scoped BigOperators Classical

namespace E571ThetaFamilySelection

/-- If every label class has at most `1/p` of a finite set, then deleting
fewer than `p` labels leaves at least `D` elements whenever the whole set
has at least `p*D` elements. -/
theorem card_outside_groups_of_balanced_fibers {V L : Type*}
    [DecidableEq V] [DecidableEq L] (C : Finset V) (label : V → L)
    (p D : ℕ) (hp : 0 < p)
    (hbig : p*D ≤ C.card)
    (hbalanced : ∀ l, p * (C.filter fun x => label x = l).card ≤ C.card)
    (I : Finset L) (hI : I.card < p) :
    D ≤ (C.filter fun x => label x ∉ I).card := by
  classical
  have hremove : p * (C.filter fun x => label x ∈ I).card ≤ I.card * C.card := by
    calc
      _ = p * (∑ l ∈ I, (C.filter fun x => label x = l).card) := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
      _ = ∑ l ∈ I, p * (C.filter fun x => label x = l).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _l ∈ I, C.card := Finset.sum_le_sum (fun l _ => hbalanced l)
      _ = I.card*C.card := by simp
  have hpart : (C.filter fun x => label x ∈ I).card +
      (C.filter fun x => label x ∉ I).card = C.card :=
    Finset.card_filter_add_card_filter_not _
  have htimes : p * (C.filter fun x => label x ∈ I).card +
      p * (C.filter fun x => label x ∉ I).card = p*C.card := by
    rw [← Nat.mul_add, hpart]
  have hIprod : I.card*C.card+C.card ≤ p*C.card := by
    have h := Nat.mul_le_mul_right C.card (show I.card+1 ≤ p by omega)
    simpa [Nat.add_mul] using h
  have hout : C.card ≤ p*(C.filter fun x => label x ∉ I).card := by omega
  exact Nat.le_of_mul_le_mul_left (hbig.trans hout) hp

end E571ThetaFamilySelection
