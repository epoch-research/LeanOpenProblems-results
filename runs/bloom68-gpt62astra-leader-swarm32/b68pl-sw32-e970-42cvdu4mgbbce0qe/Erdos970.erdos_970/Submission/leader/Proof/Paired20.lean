import Submission.Proof.BindArm20

/-! Per-child hosted-square endpoint, on the exact output receipts of the inverse
and signed Selberg front. One may choose the CRT lift and erased anchor *after*
the extra tag bank has been supplied. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Host20
open Finset Real Filter HostArm20

/-- A verified paired population yields a boosted upper bound provided the two
specific signed remainders stay below `H log log H`. The critical powers
are fixed independently of the row. -/
def PairedExit (S : Count) (cross : Cross) : Prop := ∀δ κ : ℝ, 0<δ → 0<κ →
    ∃ al ah η u : ℝ, 0<al ∧ al<ah ∧ ah≤1/10000 ∧ 0<η ∧ η<al/20000 ∧ 0<u ∧
    ∀ c : ℝ, 0≤c → ∃ b>0, ∀ᶠ H : ℕ in atTop,
      ∀ (w N Q U : ℕ) (C r : ℕ→ℤ) (h : ℚ) (D E : Finset ℕ) (Z : Finset (ℕ×ℕ)),
      (w:ℝ)≤(H:ℝ)^η → (max Q U:ℕ)≤(H:ℝ)^η → (H:ℝ)^κ ≤ N → Feed δ w N Q U C r h D E Z →
      ∃ A ⊆ band H al ah h r, u ≤ ∑ p∈A,(p:ℝ)⁻¹ ∧ (∑ p∈A,(p:ℝ)⁻¹)≤2 ∧
        ∀ (a : ℤ) (P : Finset ℕ), (safe H).primesLE ⊆ P →
        (∃ drop s : ℤ, (∀p∈P,Int.ModEq p s (r p)) ∧
            cross a H drop s (extension H b (al/200) A (off H h r)) (safe H) (cut H b) (upper H b) ≤ H*log (log H)) →
          (S a H P r:ℝ) ≤ H / price H c

theorem paired_exit {S : Count} {cross : Cross} (front : Front S cross) (law : ArmLaw) : PairedExit S cross := by
  intro δ κ hδ hκ
  obtain ⟨al,ah,η,u,hal,hla,hh,hη,hη0,hu,hbig⟩ := local_exit front law (δ/2) κ (by positivity) hκ
  refine ⟨al,ah,η,u,hal,hla,hh,hη,hη0,hu,?_⟩
  intro c hc
  obtain ⟨b,hb,hH⟩ := hbig c hc
  refine ⟨b,hb, ?_⟩
  filter_upwards [hH] with H hH
  intro w N Q U C r h D E Z hw hG hN F
  obtain ⟨A,hA,hl,hh,hs⟩ := hH w N (max Q U) _ h r hw hG hN (F.toDense hδ.le)
  refine ⟨A,hA,hl,hh,?_⟩
  rintro a P hP ⟨drop,s,hr,hcross⟩
  exact hs a drop s P hP hr hcross

end Erdos970.Host20
