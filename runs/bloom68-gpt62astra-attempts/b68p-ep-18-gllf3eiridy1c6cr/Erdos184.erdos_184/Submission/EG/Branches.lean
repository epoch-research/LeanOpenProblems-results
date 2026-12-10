import Submission.EG.BranchColor
import Submission.EG.BranchRefine
import Submission.EG.BufferScales
import Submission.EG.Interface

/-! # Routable branch sets for a screened patch

`EG.Branch.eventually_branches` gives the `Branches` certificate at every
sufficiently large ambient order. The edge-cut search uses only virtual
same-color selector edges; it neither pays for nor deletes split edges of `J`.
The only singleton cost here is for exterior collisions in `H'`. -/
namespace EG.Branch
open Finset

/-- The explicit binary-log cutoff is uniform in the scale, labels and edge
pools. Only the tested rows, columns and the total cardinality of `H'` matter:
there is no need to assume that it contains *only* boundary edges. -/
theorem exists_branches {V Q marks : Vs} {H' J : Ed} {n scale : ℕ} (hk : 40000 ≤ lg n)
    (hn : V.card ≤ n) (hQ : Q ⊆ V) (hq : 2 ≤ Q.card) (hj : On Q J)
    (hr : Robust Q J (betaDen n) (scale^8/3)) (hw : initialWidth n ≤ scale)
    (hthin : H'.card ≤ Q.card*scale*(lg n)^8) (hm : marks ⊆ Q)
    (hsmall : 1000000*(1+3*betaDen n)*marks.card ≤ Q.card)
    (hrow : ∀ x ∈ Q \ marks, (nbr H' (V \ Q) x).card ≤ scale^2)
    (hcol : ∀ y ∈ V \ Q, (nbr H' (Q \ marks) y).card ≤ scale^2) :
    Nonempty (Branches V Q H' J (scale^2)) := by
  classical
  obtain ⟨C⟩ := color_patch hk hn hQ hq hj hr hw hthin hm hcol
  let A := Q \ marks
  have hA : A ⊆ Q := sdiff_subset
  have hAn := (card_le_card (hA.trans hQ)).trans hn
  have hpos := width_pos hk hw
  obtain ⟨groups,p⟩ := refine C.E A (size n scale) (2*width n scale)
  obtain ⟨keep,hkeep,cost,col⟩ := trim H' (V \ Q) A C.c
  refine ⟨{
    groups := groups, sub := fun g hg => (p.sub g hg).trans hA, disj := p.apart,
    small := order_budget p hm C.good C.low C.poor hsmall (by dsimp [cap]; omega) hk rfl hpos
      (Buffer.charge_le hAn),
    keep := keep, keepSub := hkeep, cost := cost.trans C.budget,
    row := fun g hg x hx => (card_le_card (nbr_sub hkeep Subset.rfl x)).trans (hrow x (p.sub g hg hx)),
    col := fun g hg => col g (p.sub g hg) ((p.wide g hg).same_color (by omega) C.c C.monoEdge),
    route := ?_ }⟩
  intro g hg
  have hrob := (p.wide g hg).robust_inside (b := routeDen n) C.sub (fun z hz =>
    (card_le_card (nbr_sub Subset.rfl (p.sub g hg) z)).trans (C.high z (p.sub g hg hz)))
  intro ι I x y hxy hload
  exact hrob.routable (routeDen_pos n) ((card_le_card (p.sub g hg)).trans hAn) C.load_le
    (routing_rate hk hw) I x y hxy hload

open Filter in
/-- Branches for every sufficiently large ambient order, without an additional
hypothesis on `scale²` relative to `n`. -/
theorem eventually_branches : ∀ᶠ n : ℕ in atTop, ∀ {V Q marks : Vs} {H' J : Ed} {scale : ℕ},
    V.card ≤ n → Q ⊆ V → 2 ≤ Q.card → On Q J → Robust Q J (betaDen n) (scale^8/3) →
    initialWidth n ≤ scale → H'.card ≤ Q.card*scale*(lg n)^8 → marks ⊆ Q →
    1000000*(1+3*betaDen n)*marks.card ≤ Q.card →
    (∀ x ∈ Q \ marks, (nbr H' (V \ Q) x).card ≤ scale^2) →
    (∀ y ∈ V \ Q, (nbr H' (Q \ marks) y).card ≤ scale^2) →
    Nonempty (Branches V Q H' J (scale^2)) := by
  filter_upwards [Buffer.eventually_large_log 40000] with n hk
  intro V Q marks H' J scale hn hQ hq hj hr hw hthin hm hsmall hrow hcol
  exact exists_branches hk hn hQ hq hj hr hw hthin hm hsmall hrow hcol

/-- Apply the construction directly to the residual stars in `Screened`. -/
theorem branches_of_screened {V Q : Vs} {H J K : Ed} {n scale : ℕ} (hk : 40000 ≤ lg n)
    (hn : V.card ≤ n) (hQ : Q ⊆ V) (hq : 2 ≤ Q.card) (hj : On Q J)
    (hr : Robust Q J (betaDen n) (scale^8/3)) (hw : initialWidth n ≤ scale)
    (hthin : H.card ≤ Q.card*scale*(lg n)^8) (S : Screened V Q H K n (scale^2)) :
    Nonempty (Branches V Q (H \ (S.single ∪ S.taken)) J (scale^2)) :=
  exists_branches hk hn hQ hq hj hr hw ((card_le_card sdiff_subset).trans hthin)
    S.ms S.marksSmall S.row S.col

end EG.Branch
