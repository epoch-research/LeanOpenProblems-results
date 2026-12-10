import Submission.HeavyController713
import Submission.HTPartition713

namespace HeavyTag713.Controller
open SimpleGraph Finset
open scoped Classical

/-- The retained-host partition on `Fin (s*q²)` supplies the rounding input
on its original class labels, with the tolerance chosen before `s` and `q`. -/
theorem partition_available : Partition := by
  intro ε hε hε1
  obtain ⟨δ, hδ, clean⟩ := HT713.exists_clean_partition.{0} hε
  refine ⟨δ, hδ, ?_⟩
  intro s q hs hq n D G Γ hfree hcap hdense hbudget hnear
  let : Nonempty (Fin n) := ⟨⟨0, Nat.mul_pos hs (pow_pos hq 2)⟩⟩
  have hD : 0 < D := Nat.cast_pos.mpr (Nat.mul_pos hs hq)
  have scale : D^2 = (s : ℝ) * Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    dsimp only [D, n]
    push_cast
    ring
  obtain ⟨K, hKG, I, part, he, hdeg, hL1, hdisj, hsize, hcover, hclose⟩ :=
    clean G Γ hs hD scale hcap (by simpa only [Fintype.card_fin] using hdense)
      (by simpa only [HT713.Pair.B, strict_badW_eq, Fintype.card_fin] using hbudget)
      (fun ⦃_ _⦄ hne hcodeg => hnear hne (by simpa only [strict_commonN_eq, card_joinSet] using hcodeg))
  refine ⟨K, hKG, I, part, Fintype.card_fin n, he, ?_, ?_, ?_, hdisj, hsize, hcover, ?_⟩
  · exact fun x => (hdeg x).trans (mul_le_mul_of_nonneg_right (by linarith only [hε1]) hD.le)
  · exact fun c => hfree (c.trans (IsContained.of_le hKG))
  · simpa only [HT713.Pair.L1, HT713.Pair.codeg, strict_commonN_eq, card_joinSet] using hL1
  · exact hclose

end HeavyTag713.Controller
