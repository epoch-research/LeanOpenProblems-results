import Submission.Proof.Grid15Result
import Submission.Proof.Grid15RowForce
import Submission.Proof.Work27.ActualMicroForcing
import Submission.Proof.W18.TrueRows
import Submission.Proof.Work28.CenterJoin

/-! # Near centers for signed prime covers

The outer row budget chooses a count tolerance before the slab location. At that tolerance
one grid catalog covers all eligible quotient rows. We use each row's true signed origin
`A/d`, and test the catalog word on the full micro-prime band.
-/

namespace NearFinal14
open Filter Finset Real Pass31 Pass31.Macro14
open Sec8.Room (L)

/-- Covers with at most `√X` prime rows have a bounded catalog fitting all but the
prescribed weight of the physical slab. -/
theorem cover_fits (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ B > (0:ℝ), ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime) → (P.card : ℝ) ≤ sqrt X → JacobJoin3.Covers X A P → Fits X A B ε k := by
  classical
  obtain ⟨C, _, rows⟩ := Budget18.cover_rows (C₀ := 1) zero_lt_one hε
  obtain ⟨k, hk, B, hB, grids⟩ := Actual15.eventually_countFit_of_rowForcing C
    (Inner27.actual_micro_forcing C).rows Actual15.eventually_catalogAt
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨k, hk, B, by linarith, ?_⟩
  filter_upwards [rows B (by linarith), hL.eventually (grids B le_rfl)] with X hrows hgrid
  intro A P hP hcard hcover
  obtain ⟨T, hT, hbad, hfit⟩ := hrows A P hP (by simpa only [one_mul] using hcard) hcover
  obtain ⟨cat, hsize, run⟩ := hgrid
  refine ⟨cat, T, hsize, hT, hbad, ?_⟩
  intro d hd
  have hf := hfit d hd
  have hceil : rowPrime d ≤ ⌈sqrt (Cof13.len A X d : ℝ)⌉₊ := by
    exact_mod_cast hf.band.2.trans (Nat.le_ceil _)
  obtain ⟨W, hW, test⟩ := run (Cof13.len A X d) (rowPrime d) (A/(d:ℤ)) hf.good
    (hf.compact.2.trans (by norm_num)) hceil hf.length.1 hf.length.2 (Budget18.fitted_count hf)
  have band_ok : Actual15.HasBand (microSet X k) (L X) k :=
    fun _ hp h₁ h₂ => mem_microSet_rpow.mpr ⟨hp, h₁, h₂⟩
  refine ⟨W, hW, ?_⟩
  have hits_eq : (microSet X k).filter (Reply W A d) =
      Actual15.hits (microSet X k) W (A/(d:ℤ)) := by
    ext p
    simp only [Actual15.hits, mem_filter, Reply, Int.cast_neg]
  rw [hits_eq]
  simpa only [Sec8.Room.delta, neg_mul] using test (microSet X k) band_ok

/-- Unconditional near-center law at every admissible band exponent. -/
theorem nearLaw (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1/100) : CenterJoin28.NearLaw a :=
  CenterJoin28.nearLaw_of_fits ha ha'
    (compact_F_lower (5/a) ((le_div_iff₀ ha).2 (by linarith))) cover_fits

end NearFinal14
