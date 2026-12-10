import Submission.MinorBound
import Submission.PrimitiveApprox
import Submission.Stability

/-! Realize a sufficiently small admissible rational anchor by a separated integral row. -/
namespace CyclicPack
open Matrix Filter
open scoped BigOperators Topology

theorem row_of_anchor {d : ℕ} (S : Matrix (Fin (d+1)) (Fin (d+1)) ℚ) (h : ℚ) (hh : 0 < h)
    (hcol : ∀ j, ∑ i, S i j = if j = Fin.last d then h else 0)
    (Linv : Matrix (Fin d) (Fin (d+1)) ℚ) (hLinv : Linv * S.submatrix id Fin.castSucc = 1)
    (hsep : ∀ v : Fin d → ℤ,
      (∀ i, |(S.submatrix id Fin.castSucc *ᵥ (fun j => (v j : ℚ))) i| < 1) → v = 0)
    (C : ℝ) (hsmall : ((|S.det|/h : ℚ) : ℝ) < C) :
    ∃ L : ℕ, 0 < L ∧ ∃ a : Fin (d+1) → ℤ,
      (∀ i, |(a i : ℝ)| ≤ C * ((2 : ℝ)^L)^d) ∧
      (∀ c : Fin (d+1) → ℤ, (∀ i, |c i| < (2 : ℤ)^L) → (∑ i, c i * a i) = 0 → c = 0) := by
  let T := S.submatrix id Fin.castSucc
  obtain ⟨s, hs, hminor⟩ := exists_scale_minorBound S h hh hcol C hsmall
  obtain ⟨W, hW, hlim⟩ := primitiveApprox (s • T)
  let P (l : ℕ) := (W l).submatrix id Fin.castSucc
  have hlim' : ∀ i j, Tendsto (fun l => (P l i j : ℝ) / (2 : ℝ)^l) atTop
      (𝓝 (((s • T) i j : ℚ) : ℝ)) := hlim
  have heSize := hminor P hlim'
  have heSep := stableSeparation T Linv hLinv hsep s hs P (by
    intro i j
    simpa only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul] using hlim' i j)
  have both := (heSize.and heSep).and (eventually_gt_atTop (0 : ℕ))
  obtain ⟨l, ⟨hlSize, hlSep⟩, hl⟩ := both.exists
  refine ⟨l, hl, rectNormal (P l), fun i => (hlSize i).le, ?_⟩
  intro c hc hz
  obtain ⟨v, hv⟩ := exists_mulVec_eq_of_normal_zero _ _ hz ⟨W l, rfl, hW l⟩
  have hv0 := hlSep v (by simpa only [hv] using hc)
  simpa [hv0] using hv.symm

end CyclicPack
