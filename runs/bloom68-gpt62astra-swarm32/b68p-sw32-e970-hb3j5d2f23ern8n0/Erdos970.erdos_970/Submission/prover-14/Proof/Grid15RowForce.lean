import Submission.Proof.Work27.MicroForcing
import Submission.Proof.Grid15Micro

/-! # From a low physical sift count to a catalog word

Both sums count the same offsets `n ∈ Icc 1 M` with `ps.prod * qs.prod ∣ x+n`.
Here `x` is the signed start of **this row**, not the start of an enclosing interval.
-/

namespace Actual15
open Finset Filter Pass31

/-- At the numeric time `T = 100k`, the translated row sum of the forcing
interface is the decoder's signed extension sum, including its centering term. -/
theorem rowSum_eq_errSum (L : ℝ) (k M w : ℕ) (x : ℤ) :
    Inner27.rowSum x M w L k (100*(k:ℝ)) = errSum L k M w x := rfl

/-- At every sufficiently late scale a single bounded catalog handles all rows
in the window. Its successful word may depend on the row, but not on the set
`S` on which the common-band agreement is tested. -/
theorem eventually_countFit_of_rowForcing (A : ℝ) (hforcing : Inner27.RowForcing A)
    (hcatalog : ∀ k : ℕ, 0 < k → ∀ B : ℝ, boxOnset k ≤ B →
      ∀ᶠ L : ℝ in atTop, CatalogAt L B k) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ B₀ ≥ (2:ℝ), ∀ B ≥ B₀, ∀ᶠ L : ℝ in atTop,
      ∃ cat : Finset Word, (cat.card:ℝ) ≤ Real.exp (L^(0.6:ℝ)) ∧
        ∀ (M w : ℕ) (x : ℤ), let s := Inner27.rowState M w
          s.Good → s.param ≤ 4 → w ≤ ⌈Real.sqrt (M:ℝ)⌉₊ →
          L^B/2 ≤ (M:ℝ) → (M:ℝ) ≤ 2*L^(1.1*B) →
          Budget18.sift x M 1 w ≤ M*Budget18.main s + A*M*Real.log L/(Real.log M)^2 →
          ∃ W ∈ cat, ∀ S, HasBand S L k →
            L^(-3*(k:ℝ)) ≤ ∑ p ∈ hits S W x, 1/(p:ℝ) := by
  obtain ⟨k,hk,C,hC,_,rows⟩ := hforcing
  refine ⟨k,hk,max C (boxOnset k),hC.trans (le_max_left ..),?_⟩
  intro B hB
  obtain ⟨hBC,hBox⟩ := max_le_iff.mp hB
  filter_upwards [rows B hBC, hcatalog k hk B hBox] with L rowL catL
  obtain ⟨cat,hsize,fit⟩ := catL
  refine ⟨cat,hsize,?_⟩
  intro M w x s hs hc hw hlo hhi hcount
  have herr := (rowL M w x hs hc hw hlo hcount).2.1
  rw [rowSum_eq_errSum] at herr
  exact fit M w x hs hlo hhi herr

end Actual15
