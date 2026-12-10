import Submission.Proof.Height20
import Submission.Proof.OriginBook13

/-! # Admissible height of the actual translated host

The raw catalogue may depend on the offending row and the presentation of
one reduced rational may vary across true pairs. The estimate requires just
one representative in the finite catalogue and is uniform in all such choices.
The bound `N ≤ Y^(1+ε/8)` addresses the height of the graph used for the
selection, *not* the natural arm length appearing in the density. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Origin13
open Filter Real

/-- Natural row version; the constants in all exponent tests are fixed before
thresholds on the row and tail cutoffs. -/
lemma catalogue_height (ε : ℝ) (hε : 0<ε) : ∀ᶠ Y : ℕ in atTop,
    ∀ (N G u : ℕ) (a : ℤ) (h : ℚ),
    (N:ℝ) ≤ (Y:ℝ)^(1+ε/8) → (G:ℝ) ≤ (Y:ℝ)^(ε/64) →
    0<u → u≤4*G^8 → |a|≤8*(N:ℤ)*G^8 → h=Rat.divInt a u →
    ((h+1).den:ℝ) ≤ (Y:ℝ)^ε ∧ IsCoprime (h+1).num ((h+1).den:ℤ) ∧
      |((h+1).num:ℝ)| ≤ (h+1).den*(Y:ℝ)^(1+ε) := by
  have he : 0<ε/2 := by linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (HostArm20.height_eventually _ he),
    tendsto_natCast_atTop_atTop.eventually (height_plus_one _ hε),eventually_ge_atTop 1] with Y hH hshift hY
  intro N G u a h hN hG hu hu' ha hf
  obtain ⟨hd,_,hx⟩ := hH N G u a h
    (by convert hN using 1; congr 1; ring) (by convert hG using 1; congr 1; ring) hu hu' ha hf
  have hd' : (h+1).den=h.den := Rat.add_intCast_den h 1
  refine ⟨?_,(h+1).isCoprime_num_den,hshift h hx⟩
  rw [hd']
  exact hd.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hY) (by linarith))

end Erdos970.Origin13
