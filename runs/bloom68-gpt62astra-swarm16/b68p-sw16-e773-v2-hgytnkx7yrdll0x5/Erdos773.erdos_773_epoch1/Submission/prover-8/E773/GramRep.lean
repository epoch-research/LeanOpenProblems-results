import Submission.E773.GramPacketDefs
import Submission.E773.Atomic
import Submission.E773.Parity

/-! # From budgeted chirp representations to Gram expansions

`ChirpRep` describes an unclipped sum only on `rootBox`. The Gram expansion
uses the same coefficients and frequencies, with its atoms clipped to that
box. For supported inputs this gives equality of waves on all of `ℤ`.
-/

noncomputable section
namespace E773.Gram
open Finset

private theorem cut_intCast_eq (Y : ℕ) (z : ℤ) :
    cut Y (z : ℝ) = if z ∈ rootBox Y then 1 else 0 := by
  have h : (z : ℝ) ≠ 0 ∧ |(z : ℝ)| ≤ (rootN Y : ℝ) ↔ z ∈ rootBox Y := by
    rw [rootBox, mem_erase, intBox, mem_Icc, ← abs_le]
    norm_cast
  simp only [cut, h]

/-- Clipping the atoms of a supported chirp representation preserves its wave
and costs no coefficient mass. No reality assumption is needed here. -/
theorem exists_expansion_of_chirpRep {Y : ℕ} {g : Wave} {B : ℝ}
    (sg : Supported Y g) (ag : ChirpRep Y g B) :
    ∃ p : Expansion, p.size ≤ B ∧ p.wave Y = g := by
  obtain ⟨n, c, α, β, hc, hg⟩ := ag
  let p : Expansion := ⟨Fin n, univ, c, fun i => (α i, β i)⟩
  refine ⟨p, hc, ?_⟩
  funext z
  by_cases hz : z ∈ rootBox Y
  · simpa only [p, Expansion.wave, val, cut_intCast_eq, if_pos hz, one_mul] using (hg z hz).symm
  · simp [p, Expansion.wave, val, cut_intCast_eq, hz, sg z hz]

/-- The complex equal-parity average is exactly the real telescope endpoint,
coerced to `ℂ`, for inputs real on the box. -/
theorem waveParity_eq_parPair {Y : ℕ} {g k : Wave}
    (rg : ∀ z ∈ rootBox Y, (g z).im = 0) (rk : ∀ z ∈ rootBox Y, (k z).im = 0) :
    waveParity Y g k = (parPair Y g k : ℂ) :=
  (parPair_coe_eq_doubleSum rg rk).symm

theorem waveParity_re_eq_parPair {Y : ℕ} {g k : Wave}
    (rg : ∀ z ∈ rootBox Y, (g z).im = 0) (rk : ∀ z ∈ rootBox Y, (k z).im = 0) :
    (waveParity Y g k).re = parPair Y g k :=
  congrArg Complex.re (waveParity_eq_parPair rg rk)

/-- The two independent budgets and the signed (not positive-part) parity
identity used when passing an expansion estimate to `Matched.MixedGram`. -/
theorem exists_expansions_of_chirpRep {Y : ℕ} {g k : Wave} {B₁ B₂ : ℝ}
    (sg : Supported Y g) (sk : Supported Y k)
    (rg : ∀ z ∈ rootBox Y, (g z).im = 0) (rk : ∀ z ∈ rootBox Y, (k z).im = 0)
    (ag : ChirpRep Y g B₁) (ak : ChirpRep Y k B₂) :
    ∃ p q : Expansion, p.size ≤ B₁ ∧ q.size ≤ B₂ ∧ p.wave Y = g ∧ q.wave Y = k ∧
      (waveParity Y g k).re = parPair Y g k := by
  obtain ⟨p, hp, ep⟩ := exists_expansion_of_chirpRep sg ag
  obtain ⟨q, hq, eq⟩ := exists_expansion_of_chirpRep sk ak
  exact ⟨p, q, hp, hq, ep, eq, waveParity_re_eq_parPair rg rk⟩

end E773.Gram
