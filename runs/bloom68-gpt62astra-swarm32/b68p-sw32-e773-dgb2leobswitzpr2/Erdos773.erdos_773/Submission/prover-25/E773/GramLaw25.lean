import Submission.E773.GramAssemConsumer31
import Submission.E773.GramCoherent4
import Submission.E773.GramPhysical30
import Submission.E773.ModelMinor3

/-! # The Gram law on prime bands

Use the same selected atom models for the coherent comparison and the minor estimates.
The local-test consumer accounts for omitted rows and the exceptional prime divisors.
-/

namespace E773

private theorem gramLocalTests25 {l : ℕ} (B : PrimeBand l) (hM : 128 ≤ short l) :
    GramAssemConsumer31.LocalTests B := by
  have h64 : 64 ≤ short l := by omega
  have hN := Grid1.bigN_eq_short_pow l
  have hpos : 0 < short l := lt_of_lt_of_le (by decide : 0 < 64) h64
  have h24 : (short l)^24 ≤ bigN l := by
    rw [Grid1.bigN_eq_short_pow]
    exact pow_le_pow_right' hpos (by decide : 24 ≤ 50000)
  exact {
    mean_cap := GramPhys22.norm_planarMean_le_one (bigN l)
    raw_cap := Gram30.local_raw_cap B hpos
    mean_omit := fun _ hn => GramPhys22.planarMean_ineligible_pow h64 hN hn
    pair_omit := Gram30.local_pair_omit B h64
    mean_minor := fun _ _ hn =>
      ⟨GramPhys22.planarMean_radial_minor ((by decide : 8 ≤ 64).trans h64) h24 hn,
       fun i _ => (ModelMinor3.selected_single_minor_level i h64 hn).le⟩
    pair_minor := fun p q _ _ hn r hr =>
      ⟨Gram30.local_pair_minor B h64 p q hn r hr,
       (ModelMinor3.selected_pair_minor_level r.1 r.2 h64 hn).le⟩
    mean_major := GramCoherent4.mean_major B hM
    pair_major := GramCoherent4.pair_major B hM }

/-- The unconditional Gram comparison, with no analytic-law parameters. -/
theorem gramLaw25 : GramLaw :=
  GramAssemConsumer31.gramLaw_of_localTests (S := 0) (fun _ _ B _ _ _ hM => gramLocalTests25 B hM)

end E773
