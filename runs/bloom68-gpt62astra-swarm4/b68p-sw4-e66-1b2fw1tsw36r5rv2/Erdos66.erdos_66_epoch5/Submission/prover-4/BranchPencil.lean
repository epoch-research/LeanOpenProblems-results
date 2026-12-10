import Submission.BranchPhases

/-! # Midpoints and nonzero differences of samples in common bins -/

namespace Erdos66.Branch.Rows

variable {R : Type} [CommRing R] {b p r d : ℕ} [Fact p.Prime] [Fact r.Prime]
  {e : Module.Basis (Fin b) ℤ R} {φ : R →+* ZMod p} {ψ : R →+* ZMod r}

private theorem coarse_eq_of_bins_eq {S : Rows e φ ψ d} {T : ℕ} {hT : 0 < T} {u v : ZMod p}
    (hb : S.bins T hT u = S.bins T hT v) (j : Fin d) (l : Fin b) :
    coarse T (S.phase u j l) = coarse T (S.phase v j l) :=
  congrArg Fin.val (congrFun (congrFun hb j) l)

/-- At even scale, symmetric endpoints in the same bins have the sample at their center
as a midpoint. -/
theorem samples_midpoint (S : Rows e φ ψ d) (X Y : ZMod p) (T : ℕ) (hT : 0 < T)
    (heven : Even T) (hbin : S.bins T hT (X + Y) = S.bins T hT (X - Y)) :
    S.samples T (X + Y) + S.samples T (X - Y) = (2 : ZMod r) • S.samples T X := by
  funext j
  change S.L _ + S.L _ = (2 : ZMod r) • S.L _
  rw [← map_add, ← S.L.map_smul]
  apply congrArg S.L
  funext l
  have ha : S.phase (X + Y) j l = S.phase X j l + S.phase Y j l := by
    simp only [phase, mul_add, add_mul]
  have hs : S.phase (X - Y) j l = S.phase X j l - S.phase Y j l := by
    simp only [phase, mul_sub, sub_mul]
  have hb := coarse_eq_of_bins_eq hbin j l
  rw [ha, hs] at hb
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, hs, Int.coe_castRingHom,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
    congrArg (Int.castRingHom (ZMod r)) (resid_midpoint heven hb)

/-- At a positive scale below `r`, a symmetric pair with nonzero offset in odd
characteristic has nonzero sample difference whenever its bins agree. -/
theorem samples_sub_ne_zero (S : Rows e φ ψ d) (X Y : ZMod p) (T : ℕ) (hT : 0 < T)
    (hTr : T < r) (hp : 2 < p) (hY : Y ≠ 0)
    (hbin : S.bins T hT (X + Y) = S.bins T hT (X - Y)) :
    S.samples T (X + Y) - S.samples T (X - Y) ≠ 0 := by
  have cast_ne {k q : ℕ} (hk : 0 < k) (hkq : k < q) : (k : ZMod q) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff k q).not.mpr (Nat.not_dvd_of_pos_of_lt hk hkq)
  have h2 : (2 : ZMod p) ≠ 0 := cast_ne (by decide : 0 < 2) hp
  obtain ⟨j, hj⟩ := S.separates (2 * Y) (mul_ne_zero h2 hY)
  let h (l : Fin b) : ℤ := ((S.phase (X + Y) j l).val : ℤ) - (S.phase (X - Y) j l).val
  have hsize (l : Fin b) : (h l).natAbs ≤ p := by
    dsimp only [h]
    have hu := (S.phase (X + Y) j l).val_lt
    have hv := (S.phase (X - Y) j l).val_lt
    omega
  have hcast (l : Fin b) : (h l : ZMod p) = S.a j * (2 * Y) * φ (e l) := by
    simp only [h, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, phase]
    ring
  have hL := hj h hsize hcast
  have hdiff : S.samples T (X + Y) j - S.samples T (X - Y) j =
      (T : ZMod r) • S.L (fun l ↦ (h l : ZMod r)) := by
    change S.L _ - S.L _ = _
    rw [← map_sub, ← S.L.map_smul]
    apply congrArg S.L
    funext l
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h, Int.coe_castRingHom,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.castRingHom (ZMod r)) (resid_sub_of_coarse_eq (coarse_eq_of_bins_eq hbin j l))
  intro hz
  exact (mul_ne_zero (cast_ne hT hTr) hL) (hdiff.symm.trans (congrFun hz j))

end Erdos66.Branch.Rows
