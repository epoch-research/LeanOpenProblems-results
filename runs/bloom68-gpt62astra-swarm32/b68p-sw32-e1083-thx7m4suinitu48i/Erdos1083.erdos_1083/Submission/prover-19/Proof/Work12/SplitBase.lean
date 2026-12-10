import Submission.Proof.Work12.SplitPacking
import Submission.Proof.Work12.SplitBaseCount

/-! # Base case for the capped split polar incidence induction

For each split quadratic form and every good input, when either effective budget is
one, all flags outside genuinely doubly rich maximal nulls are bounded by
`(2 + 6*L) * R ^ ((d-e)+(d-f)-1)` with no epsilon loss.  The proof includes dimension
one and uses the *original* `Exempt` with strict threshold `L` on both colors.
-/
namespace Erdos1083.PolarClaims5
open Module QuadraticMap

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Exact integer row-base bound, valid even at `R = 1` and `f = d-1`. -/
theorem card_ordinary_a_one {d e f L R : ℕ} (Q : QuadraticForm ℝ V)
    (hdim : finrank ℝ V = 2*d+2) (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1)
    (ha : d-e = 1) (hf : f < d) (hL : 2 ≤ L) (hR : 1 ≤ R)
    {X Y : Finset (Space V)} (hX : Good (RealCanon (associated Q)) d e R X)
    (hY : Good (RealCanon (associated Q)) d f R Y) :
    (ordinary (associated Q) d e f R L X Y).card ≤ (2+6*L)*R^(d-f) := by
  apply SplitBaseCount.ordinary_card_le_of_row_cover ha hf hR hL (by simpa [ha] using hX.size)
  · exact fun U hUX => SplitBaseGeom.base_alternative Q hdim hp hn ha hf hR hY (hX.mem_carrier U hUX)
  · exact SplitPacking.good_packing Q hdim hp hn hf hR hL Y hY

/-- Ordinary flag estimates are symmetric in the two colors. -/
theorem splitClaim_swap {Cn : CanonicalSystem} {d e f L : ℕ} {ε : ℝ}
    (h : SplitClaim Cn d e f L ε) : SplitClaim Cn d f e L ε := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,hC,?_⟩
  intro E _ _ _ Q hd hp hn R hR X Y hX hY
  rw [SplitBaseCount.ordinary_card_swap (show LinearMap.BilinForm.IsSymm (associated Q) from ⟨associated_isSymm ℝ Q⟩)]
  simpa only [price, Nat.add_comm] using H E Q hd hp hn R hR Y X hY hX

/-- Full split claim for a red budget of one. It requires no smaller-dimensional
hypothesis or geometric oracle. -/
theorem splitClaim_a_one {d e f L : ℕ} {ε : ℝ}
    (ha : d-e = 1) (hf : f < d) (hL : 2 ≤ L) (hε : 0 ≤ ε) :
    SplitClaim RealCanon d e f L ε := by
  refine ⟨(2+6*L : ℝ), by positivity, ?_⟩
  intro E _ _ _ Q hd hp hn R hR X Y hX hY
  have hi := card_ordinary_a_one Q hd hp hn ha hf hL hR hX hY
  have hr : ((ordinary (associated Q) d e f R L X Y).card : ℝ) ≤ (2+6*L : ℝ) * (R : ℝ)^(d-f) := by
    exact_mod_cast hi
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [price, ha, show 1+(d-f)-1 = d-f by omega, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (le_add_of_nonneg_right hε)

/-- Full split claim when the blue effective budget is one. -/
theorem splitClaim_b_one {d e f L : ℕ} {ε : ℝ}
    (hb : d-f = 1) (he : e < d) (hL : 2 ≤ L) (hε : 0 ≤ ε) :
    SplitClaim RealCanon d e f L ε :=
  splitClaim_swap (splitClaim_a_one hb he hL hε)

end Erdos1083.PolarClaims5
