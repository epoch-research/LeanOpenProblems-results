import Submission.DenseBudget

/-! Numeric adapter to the packed-walk router used in the core elimination. -/
namespace Erdos184.DenseBudget
variable {q A : ℕ}

/-- Version with extra room for whole bins supplied as forbidden vertex sets. -/
theorem route_margin32 (h : Room q A) {H T D F E : ℕ} (hH : H ≤ scale q A 79)
    (hT : T ≤ scale q A 85) (hD : D ≤ A^3)
    (hF : F ≤ H + T + (scale q A 10+1)*(D+32) + 32)
    (hE : E ≤ 4*scale q A 10 + 16*scale q A 20 + 32) :
    4 * (F+E+scale q A 2) ≤ scale q A 1 := by
  have ha := h.largeA
  have hs := scale_pos h (show 10 ≤ 100 by decide)
  have hpow : 32 ≤ A^3 := by calc
    _ ≤ 32^3 := by decide
    _ ≤ _ := Nat.pow_le_pow_left (show 32 ≤ A by omega) _
  have h4 : (scale q A 10+1)*(D+32) ≤ 4*scale q A 10*A^3 := by
    calc
      _ ≤ (2*scale q A 10)*(2*A^3) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hB := shift h (show 4 ≤ A by omega) (show 6+3+1 ≤ 10 by decide)
  have hH' := scale_antitone h (show 6 ≤ 79 by decide)
  have hT' := scale_antitone h (show 6 ≤ 85 by decide)
  have hE' := scale_antitone h (show 6 ≤ 20 by decide)
  have hE'' := scale_antitone h (show 6 ≤ 10 by decide)
  have h6p : 32 ≤ scale q A 6 := by
    have h7p := scale_pos h (show 7 ≤ 100 by decide)
    have h67 := scale_jump h (show 32 ≤ A by omega) (show 6 < 7 by decide)
    omega
  have hgap := scale_jump h (show 32 ≤ A by omega) (show 2 < 6 by decide)
  have hgap' := scale_jump h (show 8 ≤ A by omega) (show 1 < 2 by decide)
  omega

/-- Exact `route_walks` forbidden-vertex+edge-loss budget. One may set `b=z=T=0`
independently in degenerate cases. `H` counts the heavy terminals lost from the core,
`M` is the total number of bulk+portal demands. -/
theorem dispatch_margin (h : Room q A) {m M H z b D T : ℕ} (hm : m ≤ q * scale q A 100)
    (hM : M ≤ 2*m+q) (hH : H ≤ scale q A 79) (hD : D ≤ A^3)
    (hb : b ≤ scale q A 10 + 1) (hz : z ≤ 8 * (scale q A 10 + 1) + 8)
    (hT : T ≤ 8 * scale q A 20 + 8) :
    4*(H + (z + b*((D+1)+2) + M*(D+1)/scale q A 10) + 2*(scale q A 10+T)
      + scale q A 2) ≤ scale q A 1 := by
  let S := M*(D+1) / scale q A 10
  have hS : S ≤ scale q A 85 := by
    apply saturated_le h hm hM hD
    dsimp [S]
    have := Nat.div_mul_le_self (M*(D+1)) (scale q A 10)
    calc
      _ ≤ M*(D+1) := this
      _ ≤ 4*M*(D+1) := by nlinarith
  apply route_margin32 h hH hS hD
  · change H + (z + b * (D+1+2) + S) ≤ _
    have hb' := Nat.mul_le_mul_right (D+1+2) hb
    have hmul : (scale q A 10+1)*(D+32) = (scale q A 10+1)*(D+1+2) + 29*(scale q A 10+1) := by ring
    omega
  · omega

end Erdos184.DenseBudget