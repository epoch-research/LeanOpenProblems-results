import Submission.E773.GridModel1

/-!
# Exact chart matching on the common Gaussian lattice

The cleared integer gate is the pullback of the physical square under the real
rotation. On a conjugate Gaussian sublattice the rotated point is integral: the
radial integer is unchanged, the rational phase agrees by congruence, and the
smooth phase and the gate agree at the real place.
-/

namespace E773.Grid1

noncomputable section

/-- A zero rotation denominator cannot pass even the first window. -/
theorem not_rotGate_of_gNorm_eq_zero {N : ℕ} {b z : ℤ × ℤ} (hb : gNorm b = 0) :
    ¬ rotGate N b z := by
  intro hg
  have h := hg.1.2
  rw [hb, mul_zero] at h
  exact (not_lt_of_ge h) hg.1.1

/-- The cleared gate is exactly the half-open physical square at the real place.
This also holds for `b = 0`, when both sides are false. -/
theorem rotGate_iff_real (N : ℕ) (b z : ℤ × ℤ) :
    rotGate N b z ↔
      (0 < (realRot b (gToReal z)).1 ∧ (realRot b (gToReal z)).1 ≤ (N : ℝ)) ∧
      (0 < (realRot b (gToReal z)).2 ∧ (realRot b (gToReal z)).2 ≤ (N : ℝ)) := by
  by_cases hb : gNorm b = 0
  · simp [not_rotGate_of_gNorm_eq_zero hb, realRot_int, hb]
  · have hd : 0 < gNorm b := lt_of_le_of_ne (gNorm_nonneg b) (Ne.symm hb)
    simpa only [rotGate, realRot, gToReal, rotCos, rotSin, Int.cast_neg, neg_div, neg_mul,
      sub_eq_add_neg] using
      and_congr (bandWindow_iff_real (rotA b) (-(rotB b)) (gNorm b) N z hd)
        (bandWindow_iff_real (rotB b) (rotA b) (gNorm b) N z hd)

/-- The radial integer of a point passing the gate is at most `2 N²`. -/
theorem gNorm_le_of_rotGate {N : ℕ} {b z : ℤ × ℤ} (hz : rotGate N b z) :
    gNorm z ≤ 2 * (N : ℤ) ^ 2 := by
  have hb : gNorm b ≠ 0 := fun h => not_rotGate_of_gNorm_eq_zero h hz
  obtain ⟨hx, hy⟩ := (rotGate_iff_real N b z).mp hz
  have hs := add_le_add (pow_le_pow_left₀ hx.1.le hx.2 2) (pow_le_pow_left₀ hy.1.le hy.2 2)
  rw [realRot_normSq b hb] at hs
  dsimp only [gToReal] at hs
  rw [gNorm, two_mul]
  exact_mod_cast hs

/-- Uniform support box, independent of the rotation and of the lift. -/
theorem mem_iSquare_of_rotGate {N : ℕ} {b z : ℤ × ℤ} (hz : rotGate N b z) :
    z ∈ iSquare (2 * N) := by
  have hs := gNorm_le_of_rotGate hz
  unfold gNorm at hs
  rw [mem_iSquare]
  push_cast
  refine ⟨abs_le_of_sq_le_sq' ?_ (by positivity), abs_le_of_sq_le_sq' ?_ (by positivity)⟩
  · nlinarith only [hs, sq_nonneg z.2, sq_nonneg (N : ℤ)]
  · nlinarith only [hs, sq_nonneg z.1, sq_nonneg (N : ℤ)]

theorem mem_iSquare_of_model_ne_zero {N : ℕ} {p : Lift} {b z : ℤ × ℤ}
    (hz : model N p b z ≠ 0) : z ∈ iSquare (2 * N) := by
  by_cases hg : rotGate N b z
  · exact mem_iSquare_of_rotGate hg
  · exact (hz (by simp [model, hg])).elim

@[simp] theorem norm_char1 (t : AddCircle (1 : ℝ)) : ‖char1 t‖ = 1 := Circle.norm_coe _

theorem norm_model_le_one (N : ℕ) (p : Lift) (b z : ℤ × ℤ) : ‖model N p b z‖ ≤ 1 := by
  unfold model
  split <;> simp

theorem norm_physical_le_one (N : ℕ) (p : Lift) (v : ℤ × ℤ) : ‖physical N p v‖ ≤ 1 := by
  unfold physical
  split <;> simp

/-- When the rotated point is integral, the physical gate can be tested over `ℤ`. -/
theorem rotGate_iff_of_realRot_eq {N : ℕ} {b z v : ℤ × ℤ}
    (hv : realRot b (gToReal z) = gToReal v) :
    rotGate N b z ↔ (0 < v.1 ∧ v.1 ≤ (N : ℤ)) ∧ (0 < v.2 ∧ v.2 ≤ (N : ℤ)) := by
  rw [rotGate_iff_real, hv]
  dsimp only [gToReal]
  norm_cast

theorem gNorm_single (b w : ℤ × ℤ) : gNorm (gMult (gBar b) w) = gNorm (gMult b w) := by
  simp

theorem rotGate_single (N : ℕ) (b w : ℤ × ℤ) (hb : 0 < gNorm b) :
    let v := gMult b w
    rotGate N b (gMult (gBar b) w) ↔ (0 < v.1 ∧ v.1 ≤ (N : ℤ)) ∧ (0 < v.2 ∧ v.2 ≤ (N : ℤ)) :=
  rotGate_iff_of_realRot_eq (realRot_single b w hb.ne')

/-- The radial and smooth terms agree exactly. Only the finite-modulus terms use torsion. -/
theorem modelPhase_single (p : Lift) (b w : ℤ × ℤ) (hb : 0 < gNorm b)
    (hcop : IsCoprime (gNorm b) (p.den : ℤ)) (hp : rationalOk p) :
    modelPhase p b (gMult (gBar b) w) = physicalPhase p (gMult b w) := by
  rw [modelPhase, physicalPhase, gNorm_single, realRot_single b w hb.ne',
    rotRatPhase_congr hp.1 hp.2.1 hp.2.2 (rotResidue_single b w hcop)]

/-- Exact singleton chart, including points outside the physical square. -/
theorem model_single (N : ℕ) (p : Lift) (b w : ℤ × ℤ) (hb : 0 < gNorm b)
    (hcop : IsCoprime (gNorm b) (p.den : ℤ)) (hp : rationalOk p) :
    model N p b (gMult (gBar b) w) = physical N p (gMult b w) := by
  simp only [model, hcop, true_and, rotGate_single N b w hb, modelPhase_single p b w hb hcop hp,
    physical]

/-- The common point and both physical outputs have the same radial integer. -/
theorem gNorm_pair (b c w : ℤ × ℤ) :
    let z := gMult (gMult (gBar b) (gBar c)) w
    gNorm z = gNorm (gMult (gMult b (gBar c)) w) ∧
      gNorm z = gNorm (gMult (gMult c (gBar b)) w) := by
  simp [mul_comm (gNorm c) (gNorm b)]

/-- Both gate agreements at the very same point of the common lattice. -/
theorem rotGate_pair (N : ℕ) (b c w : ℤ × ℤ) (hb : 0 < gNorm b) (hc : 0 < gNorm c) :
    let z := gMult (gMult (gBar b) (gBar c)) w
    let u := gMult (gMult b (gBar c)) w
    let v := gMult (gMult c (gBar b)) w
    (rotGate N b z ↔ (0 < u.1 ∧ u.1 ≤ (N : ℤ)) ∧ (0 < u.2 ∧ u.2 ≤ (N : ℤ))) ∧
    (rotGate N c z ↔ (0 < v.1 ∧ v.1 ≤ (N : ℤ)) ∧ (0 < v.2 ∧ v.2 ≤ (N : ℤ))) := by
  dsimp only
  constructor
  · simpa only [gMult_assoc] using rotGate_single N b (gMult (gBar c) w) hb
  · rw [gMult_comm (gBar b) (gBar c)]
    simpa only [gMult_assoc] using rotGate_single N c (gMult (gBar b) w) hc

theorem model_pair_left (N : ℕ) (p : Lift) (b c w : ℤ × ℤ) (hb : 0 < gNorm b)
    (hcop : IsCoprime (gNorm b) (p.den : ℤ)) (hp : rationalOk p) :
    model N p b (gMult (gMult (gBar b) (gBar c)) w) = physical N p (gMult (gMult b (gBar c)) w) := by
  simpa only [gMult_assoc] using model_single N p b (gMult (gBar c) w) hb hcop hp

theorem model_pair_right (N : ℕ) (p : Lift) (b c w : ℤ × ℤ) (hc : 0 < gNorm c)
    (hcop : IsCoprime (gNorm c) (p.den : ℤ)) (hp : rationalOk p) :
    model N p c (gMult (gMult (gBar b) (gBar c)) w) = physical N p (gMult (gMult c (gBar b)) w) := by
  rw [gMult_comm (gBar b) (gBar c)]
  simpa only [gMult_assoc] using model_single N p c (gMult (gBar b) w) hc hcop hp

/-- Pair chart: each atom needs coprimality only with its own denominator. -/
theorem model_pair (N : ℕ) (p p' : Lift) (b c w : ℤ × ℤ) (hb : 0 < gNorm b) (hc : 0 < gNorm c)
    (hbp : IsCoprime (gNorm b) (p.den : ℤ)) (hcp' : IsCoprime (gNorm c) (p'.den : ℤ))
    (hp : rationalOk p) (hp' : rationalOk p') :
    let z := gMult (gMult (gBar b) (gBar c)) w
    model N p b z = physical N p (gMult (gMult b (gBar c)) w) ∧
      model N p' c z = physical N p' (gMult (gMult c (gBar b)) w) :=
  ⟨model_pair_left N p b c w hb hbp hp, model_pair_right N p' b c w hc hcp' hp'⟩

/-- At the identity rotation even the chosen residue representatives are exact. -/
@[simp] theorem rotResidue_id (d : ℤ) (z : ℤ × ℤ) : rotResidue (1, 0) d z = z := by
  have hinv : (1 : ℤ).gcdA d = 1 := by
    change (Nat.xgcdAux 1 1 0 d.natAbs 0 1).2.1 = 1
    rw [Nat.xgcdAux_rec (by decide : 0 < 1), Nat.mod_one, Nat.xgcd_zero_left]
  simp [rotResidue, rotInv, gNorm, isCoprime_one_left, hinv, numRot, gMult]

/-- No torsion hypothesis is needed for the identity chart. -/
@[simp] theorem model_id (N : ℕ) (p : Lift) (z : ℤ × ℤ) : model N p (1, 0) z = physical N p z := by
  simp [model, physical, modelPhase, physicalPhase, rotGate, bandWindow, realRot, rotCos, rotSin,
    rotA, rotB, gNorm, isCoprime_one_left]

/-- Reassemble the lift into the original four physical coefficients. -/
theorem physicalPhase_eq_quadratic (p : Lift) (v : ℤ × ℤ) {pA pC pBx pBy : AddCircle (1 : ℝ)}
    (hC : p.rad = pC) (hAC : pA - pC = p.quad + (p.sm.quad : AddCircle (1 : ℝ)))
    (hBx : pBx = p.linX + (p.sm.linX : AddCircle (1 : ℝ)))
    (hBy : pBy = p.linY + (p.sm.linY : AddCircle (1 : ℝ))) :
    physicalPhase p v = v.1 ^ 2 • pA + v.2 ^ 2 • pC + v.1 • pBx + v.2 • pBy := by
  have hsm : evalSm p.sm (gToReal v) = v.1 ^ 2 • p.sm.quad + v.1 • p.sm.linX + v.2 • p.sm.linY := by
    simp [evalSm, gToReal, zsmul_eq_mul, mul_comm]
  simp only [physicalPhase, gNorm, rotRatPhase, hsm, AddCircle.coe_add, AddCircle.coe_zsmul,
    hC, sub_eq_iff_eq_add.mp hAC, hBx, hBy, add_zsmul, smul_add]
  abel

/-- The gated physical atom in the original coefficients, without a torsion or smoothness bound. -/
theorem physical_eq_quadratic (N : ℕ) (p : Lift) (v : ℤ × ℤ) {pA pC pBx pBy : AddCircle (1 : ℝ)}
    (hC : p.rad = pC) (hAC : pA - pC = p.quad + (p.sm.quad : AddCircle (1 : ℝ)))
    (hBx : pBx = p.linX + (p.sm.linX : AddCircle (1 : ℝ)))
    (hBy : pBy = p.linY + (p.sm.linY : AddCircle (1 : ℝ))) :
    physical N p v = if (0 < v.1 ∧ v.1 ≤ (N : ℤ)) ∧ (0 < v.2 ∧ v.2 ≤ (N : ℤ)) then
      char1 (v.1 ^ 2 • pA + v.2 ^ 2 • pC + v.1 • pBx + v.2 • pBy) else 0 := by
  rw [physical, physicalPhase_eq_quadratic p v hC hAC hBx hBy]

end
end E773.Grid1
