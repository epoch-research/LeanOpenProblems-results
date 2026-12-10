import Submission.TuranLower.Density
import Submission.TuranLower.Transfer
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The elementary single ordinary disjoint rooted-power lower bound at
every sufficiently large order. -/

namespace TuranLower

/-- For fixed positive counts `a,b` with `a < 2*b`, one fixed multiplicity
suffices for the ordinary Turán lower bound. The exponent is a *real*
exponent. The constants even work for all templates of these counts with
`r` independent roots. `T.power h` is a single simple graph. -/
theorem ordinary_power_lower {r a b : ℕ} (ha : 0 < a) (hb : 0 < b) (halt : a < 2*b) :
    ∃ (H n₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ (T : Pattern r a b) (h : ℕ), H ≤ h →
      ∀ n : ℕ, n₀ ≤ n → c*(n:ℝ)^(2-(a:ℝ)/b) ≤ SimpleGraph.extremalNumber n (T.power h) := by
  classical
  obtain ⟨H,D,hfield⟩ := field_order_lower (ZMod 2) (r := r) ha hb halt
  let C : ℕ := 2*2^b
  refine ⟨H, max 2 (D^b), (4*(C:ℝ)^2)⁻¹, ?_, ?_⟩
  · dsimp [C]; positivity
  intro T h hh n hn
  have hn2 : 2 ≤ n := (le_max_left ..).trans hn
  obtain ⟨j, hj, hq, hl, hu⟩ := choose_field_scale hb hn2 ((le_max_right ..).trans hn)
  let E := GaloisField 2 j
  let := Fintype.ofFinite E
  have hc : Fintype.card E = 2^j := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 j hj)
  have hlarge := hfield (E := E) (hc ▸ hq) T h hh
  rw [hc] at hlarge
  have hthin := thin_order (T.power h) hn2 (show n ≤ 2*(2^j)^b by omega) hu
  have hexp := scale_exponent hb halt.le hl
  rw [← div_eq_inv_mul, div_le_iff₀ (show 0 < 4*(C:ℝ)^2 by dsimp [C]; positivity)]
  change (SimpleGraph.extremalNumber _ _ : ℝ) ≤ 2*(C:ℝ)^2*SimpleGraph.extremalNumber n (T.power h) at hthin
  nlinarith only [hlarge, hthin, hexp]

end TuranLower
