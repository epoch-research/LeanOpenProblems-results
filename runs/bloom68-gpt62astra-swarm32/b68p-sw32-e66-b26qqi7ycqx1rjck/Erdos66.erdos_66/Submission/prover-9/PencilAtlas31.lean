import Submission.StrongSupply31
import Submission.PencilSupply

/-! # Per-prime tiles for the arithmetic progression palette -/

namespace Erdos66.LocalSupply

/-- The balanced palette and its separating colouring meet the hypotheses of the pencil
construction. The prime cutoff depends only on the palette size `k`. -/
theorem primeAtlas : PerPrimeAtlas 50 := by
  intro k hk hev s hs
  obtain ⟨P, hP⟩ := Pencil.tiles_at_large k hk hev
  refine Filter.eventually_atTop.mpr ⟨P, ?_⟩
  intro p hp hprime b m hg h c hc
  obtain ⟨t, htp, hts, hK, hH, ht⟩ :=
    @hP p hprime hp s h hs (PrimePalette.palette k b m p) hg.size hg.nz hg.nonopp hg.err c hc
  exact ⟨t, htp, hts, hK.le, hH.le, ht⟩

end Erdos66.LocalSupply
