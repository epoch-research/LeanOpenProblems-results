import Submission.Proof.Radii20
import Submission.Proof.ShelfAsym20

/-! An enhanced BT row from a dense two-shelf model and a bound for the two
actual signed high/high discrepancies. The desired enhancement is arbitrary,
and all square and cutoff parameter choices are internal. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Host20
open Finset Real Filter Shell20
noncomputable section

/-- The actual squarefree extension at the chosen logarithmic enlargement. -/
def extension (Y b ξ : ℝ) (A E : Finset ℕ) := extra (safe Y) (upper Y b) A E ⌊Y^ξ⌋₊

theorem boosted_row {S : Count} {cross : Cross} (front : Front S cross)
    {al ah ql qh ξ ηA ηQ : ℝ} (hξ : 0<ξ) (hξ' : ξ≤1/8)
    (hal : 0<al) (hah : ah≤1/4) (hql : 0<ql) (hqh : qh≤ξ/20) (hs : qh<al)
    (hηA : 0<ηA) (hηQ : 0<ηQ) :
    ∃ u>0, ∀ C : ℝ, 0≤C → ∃ b>0, ∀ᶠ H : ℕ in atTop,
      ∀ A Q E : Finset ℕ, Shelves A Q E H al ah ql qh ηA ηQ →
      ∃ A' ⊆ A, u ≤ ∑ p∈A',(p:ℝ)⁻¹ ∧ ∀ (a drop s : ℤ) (r : ℕ → ℤ) (P : Finset ℕ),
        (safe H).primesLE ⊆ P → (∀p∈P, Int.ModEq p s (r p)) →
        cross a H drop s (extension H b ξ A' E) (safe H) (cut H b) (upper H b) ≤ H*log (log H) →
        (S a H P r:ℝ) ≤ H / price H C := by
  obtain ⟨K,hK,hf⟩ := front
  obtain ⟨u,hu,hg⟩ := support_gain hξ hξ' hal hah hql hqh hs hηA hηQ
  refine ⟨u,hu,?_⟩
  intro C hC
  obtain ⟨b,hb,hbig⟩ := hg (C+2) (by linarith)
  refine ⟨b,hb,?_⟩
  have t : Tendsto ((↑) : ℕ→ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually hbig,t.eventually (radii_eventually b hb.le),t.eventually (price_eventually C K hC hK.le),
    ((tendsto_log_atTop.comp tendsto_log_atTop).comp t).eventually_ge_atTop (K+1)] with H hbig hrad hT hcut
  intro A Q E hsl
  obtain ⟨A',hA',hmass,hg'⟩ := hbig A Q E hsl
  let L := extension H b ξ A' E
  have hg1 : (C+2)*log (log H) ≤ totMass L := by simpa only [L,extension,safe,upper,sqrt_eq_rpow] using hg'
  refine ⟨A',hA',hmass,?_⟩
  intro a drop s r P hP hr hraw
  have hl : K+1 ≤ log (log H) := hcut
  have hmain : price H C+K+log (log H)+1 ≤ log (safe H+1:ℝ)+totMass L := by
    dsimp only [price]; linarith [hg1,hrad.safe_log]
  refine hf (filter_subset ..) (L:=L) (fun d hd ↦ ⟨(mem_filter.mp hd).2.1,(mem_filter.mp hd).2.2.2.2⟩) hP
    (hrad.cut_pos.trans_le hrad.cut_safe) hrad.safe_upper hrad.cut_pos (hrad.cut_safe.trans hrad.safe_upper)
    hrad.safe_sq hrad.raw_price a drop s r hr (log (log H)) (price H C) (by linarith) hT.1 hmain hT.2 ?_
  simpa only [mul_comm (log (log H))] using hraw

end
end Erdos970.Host20
