import Submission.Primes
import Submission.WordCount
import Submission.Geometry
import Submission.Palette
import Submission.Table
import Submission.Costs
import Submission.Split

/-!
# A two-coloring at every fixed exponential scale

On `[0,C^(n^60))`, the coarse symbol is the vector of base-`C^(n^40)` quotients
modulo `2*n^60+1`. Only a few different coarse words are possible. Within any
repeated coarse fiber the digit vector moves linearly, so its squared radius
is quadratic in time, with the same leading coefficient throughout the row.

We give each coarse symbol a different prime. The three successive binary
tables are indexed by the coarse symbol, then by it together with the radius
modulo its prime, and finally by it together with the full radius. Their xor
avoids every progression in `Row C n`.
-/

namespace VDW
open Filter

theorem cofinal_avoid : CofinalAvoid := by
  classical
  intro C hC
  obtain ⟨s, t, hcost⟩ := table_costs table_choice C hC
  filter_upwards [hcost, few_words C hC, digit_shape C hC, label_primes, quadratic_palette]
    with n hsplit hword hshape hprimes hpalette
  obtain ⟨p, hinj, hp⟩ := hprimes (ZTy n) hword.1
  obtain ⟨rad, hrad⟩ := hshape
  obtain ⟨good, hpal⟩ := hpalette _ _ _ (point C n) (key C n) rad p hword.1 hword.2 hinj hp hrad
  have hrows : Fintype.card (Row C n) ≤ (N C n)^2 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using
      (Fintype.card_le_of_injective (fun v : Row C n ↦ v.val) Subtype.val_injective)
  exact three_tables C n s t hsplit _ _ _ _ _ (point C n) (fun x ↦ (key C n x, rad x))
    (reduceRadius p) Prod.fst good hrows hpal

end VDW
