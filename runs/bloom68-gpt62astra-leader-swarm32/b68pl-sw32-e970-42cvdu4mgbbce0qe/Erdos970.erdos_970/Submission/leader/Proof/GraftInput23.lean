import Submission.Proof.GraftRow23
import Submission.Proof.LocalCap20

/-! Final connection to the local-cap receipt: all the analytic work left is
an upper bound on explicitly retained f355 shell sums. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Graft23
open Finset Real Filter Host20 HostArm20 ArmSupport23 CRT23
open scoped Classical
noncomputable section

/-- Estimate for actual polylogarithmically truncated signed shell sums in `(0,H]`.
The heights, tag mass, allowed primes and actual support agree with f524. The
single-lift hypotheses hold on every squareful modulus through `upper^2`. -/
def Retained : Prop := ∀ al ah rad : ℝ, 0<al → al<ah → ah≤1/10000 → 0<rad →
  ∃ C : ℝ, ∀ᶠ H : ℕ in atTop, ∀ (h : ℚ) (r : ℕ→ℤ) (T : Finset ℕ),
    (h.den:ℝ) ≤ (H:ℝ)^(al/1000) → |(h.num:ℝ)| ≤ (h.den:ℝ)*(H:ℝ)^(1+al/1000) →
    ∀ hT : T⊆band H al ah h r, (∑p∈T,(p:ℝ)⁻¹)≤2 →
    ∀ (b : ℤ) (L : Lift ((upper H rad)^2) h.den h.num b (safe H).primesLE (colors h r)),
      Data h.den h.num b (safe H).primesLE (colors h r) → (∀p∈(safe H).primesLE,Int.ModEq p L.c (r p)) →
      rowShell rad al ah (al/200) hT 1 L.c ≤ C*H

theorem signed_of_retained (hbound : Retained) : SignedInput cross := by
  intro al ah rad hal hah hhi hrad
  obtain ⟨C,hc⟩ := hbound al ah rad hal hah hhi hrad
  refine ⟨C+1,?_⟩
  have ht : Tendsto ((↑):ℕ→ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hc, actual_eventually hrad.le hal (by norm_num : (0:ℝ)<1), ht.eventually (radii_eventually rad hrad.le)] with H hs hrow hr
  intro h r T hv hA hT hmass
  have hZ := hr.safe_upper.trans (Nat.le_self_pow (by decide : (2:ℕ)≠0) _)
  obtain ⟨b,L,hD,hL,herr⟩ := hrow h r _ hZ
  exact ⟨anchor 1 h.num h.den,L.c,hL,cross_of_shell hT (herr 1 ah (al/200) T hT) (hs h r T hv hA hT hmass b L hD hL)⟩

/-- It suffices that each of these two mixed sums is priced by the same constant.
No cost for the baseline/baseline square is required at the enlarged radius. -/
theorem upper_pair {H : ℕ} {rad al ah : ℝ} {h : ℚ} {r : ℕ → ℤ} {T : Finset ℕ} (hT : T⊆band H al ah h r)
    (s : ℤ) (c : ℝ) (hs : let C := bandPalette hT; let B := safe H; let X := cut H rad; let R := upper H rad
        let K := layerCut H rad; let J := jlen X R; let U := ⌊(H:ℝ)^(al/200)⌋₊
        let A := A1 X R B U; let F := fun q ↦ Masked23.clippedErr 1 H (anchor 1 h.num h.den) q s
        ∀ A'∈({A0 X R B,A}:Finset HostFreeze29.Arm), frozen C A A' R K J J F ≤ c*H) :
    rowShell rad al ah (al/200) hT 1 s ≤ (3*c)*H := by
  dsimp only at hs
  unfold rowShell shellCross
  linarith only [hs _ (mem_insert_self ..),hs _ (mem_insert_of_mem (mem_singleton_self _))]

#print axioms signed_of_retained
#print axioms upper_pair
end
end Erdos970.Graft23
