import Submission.E773.PolarRays
import Submission.E773.RayEnlargeLaw2

/-! # From synchronized pieces to a full-length cloud on the product piece

The zoom asks for a ray at every admissible pair `S,R`, not only at level
powers. Use the row window `S` in the fixed-index law and the physical window
`R * height l` to choose its index. Both choices preserve the original mesh.
-/

namespace E773.Polar7

open scoped Pointwise

-- `bigN l` has exponent 100000; do not unfold the zoom exponent.
set_option exponentiation.threshold 100000

private lemma nat_of_pos_mem {S : ℕ} {e : ℤ} (he : e ∈ pos S) :
    ∃ n : ℕ, e = (n : ℤ) ∧ 0 < n ∧ n ≤ S := by
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp he
  exact ⟨e.toNat, (Int.toNat_of_nonneg (by omega)).symm, by omega, by omega⟩

/-- The two free input windows give the precise prescribed-ray interface of the zoom. -/
theorem prescribedRays_of_syncData {l K P : ℕ} (X Y Z : Piece (bigN l) K)
    (hK : 2 ≤ K) (hl : (K ^ 11) ^ 1938 ≤ l) (hP : bigN l ≤ P)
    (hs : syncData l K P X.pts Y.pts Z.pts) :
    Zoom2.PrescribedRays P l ((K ^ 11) ^ 1938) (Z.layer 2 2) := by
  let J := K ^ 11
  have hKp : 0 < K := by omega
  have hKJ : K ≤ J := Nat.le_self_pow (by decide : 11 ≠ 0) K
  have hJ : 2 ≤ J := hK.trans hKJ
  have hJB : J ≤ J ^ 1938 := Nat.le_self_pow (by decide : 1938 ≠ 0) J
  have hlp : 0 < l := hKp.trans_le (hKJ.trans (hJB.trans hl))
  have hH : 0 < height l := Nat.pow_pos hlp
  have hwidth : J ^ 1938 * (short l) ^ 6 ≤ P := calc
    J ^ 1938 * (short l) ^ 6 ≤ l * (l ^ 2) ^ 6 := Nat.mul_le_mul_right _ hl
    _ = l ^ 13 := by rw [← pow_mul, ← pow_succ']
    _ ≤ bigN l := Nat.pow_le_pow_right hlp (by decide : 13 ≤ 100000)
    _ ≤ P := hP
  intro S R hBS hSM hBR hRmax
  -- There is no floor loss: the index window has exactly R positions.
  obtain ⟨_, _, hlocal⟩ := hs.popularLocalK_multiscale hK
  have hdiv := Nat.mul_div_cancel R hH
  have hRlo : K ^ 9 ≤ R := (Nat.pow_le_pow_right hKp (by decide : 9 ≤ 11)).trans
    (hJB.trans hBR)
  obtain ⟨k, hk, hmass, E, _, hE, hh⟩ := hlocal (R * height l) (hRlo.trans_eq hdiv.symm)
    ((Nat.le_div_iff_mul_le hH).mp hRmax)
  rw [hdiv] at hk
  obtain ⟨k, rfl, hkp, hkR⟩ := nat_of_pos_mem hk
  have hRk : R ≤ K ^ 10 * k := by
    apply Nat.le_of_mul_le_mul_right (c := height l) _ hH
    simpa only [Int.natAbs_natCast, mul_right_comm (K ^ 10) (height l) k] using hmass
  have hboard : E ⊆ pos (short l) ×ˢ pos (short l) := by
    intro a ha
    obtain ⟨hy, hyx, hx, _⟩ := hE.2 a ha
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hy.trans hyx, hx⟩,
      Finset.mem_Icc.mpr ⟨hy, hyx.le.trans hx⟩⟩
  have hcard : (short l) ^ 2 ≤ J * E.card := by
    simpa only [short, height, ← pow_mul] using hE.1
  have hSlo : J ^ 125 ≤ S := (Nat.pow_le_pow_right (hKp.trans_le hKJ)
    (by decide : 125 ≤ 1938)).trans hBS
  obtain ⟨v, hv, hSv, hray⟩ := fixedLaw (J := J) (S := S) X Y Z (k : ℤ) E
    (Nat.pow_pos hlp) hKJ hJ hSlo hSM (hl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) l))
    hwidth hboard hcard hh
  obtain ⟨v, rfl, hvp, hvS⟩ := nat_of_pos_mem hv
  have hSv' : S ≤ J ^ 125 * v := by exact_mod_cast hSv
  have hcost : J ^ 125 * K ^ 10 ≤ J ^ 1938 := by
    simp only [J, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right hKp (by decide)
  refine ⟨2 * v * k, by positivity, ?_, ?_, ?_⟩
  · calc
      S * R ≤ (J ^ 125 * v) * (K ^ 10 * k) := Nat.mul_le_mul hSv' hRk
      _ = (J ^ 125 * K ^ 10) * (v * k) := by ac_rfl
      _ ≤ J ^ 1938 * (2 * v * k) := Nat.mul_le_mul hcost
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  · exact Nat.mul_le_mul (Nat.mul_le_mul (hJ.trans hJB) hvS) hkR
  · obtain ⟨q, hq, hqB, α, b, F, hF, hc, hfit⟩ := hray
    refine ⟨q, hq, hqB, α, b, F, hF, hc, ?_⟩
    intro e he
    obtain ⟨z, hz, herr⟩ := hfit e he
    exact ⟨z, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hz,
      by simpa only [sub_sub] using herr⟩

/-- At full physical length and at the given mesh, on `Z.pts` itself. -/
theorem full_cloud_of_syncData :
    ∃ C : ℕ, ∀ {l K P : ℕ} (X Y Z : Piece (bigN l) K),
      2 ≤ K → K ^ C ≤ l → bigN l ≤ P → syncData l K P X.pts Y.pts Z.pts →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ K ^ C ∧ ∃ α b : T, cloud P (bigN l) (K ^ C) q α b Z.pts := by
  refine ⟨(11 * 1938) * Zoom2.zoomExponent, ?_⟩
  intro l K P X Y Z hK hl hP hs
  simp only [pow_mul] at hl ⊢
  have hz : 0 < Zoom2.zoomExponent := (by decide : 1 ≤ 400100).trans (Zoom2.growth_min 99999)
  have hKB : K ≤ (K ^ 11) ^ 1938 := (Nat.le_self_pow (by decide : 11 ≠ 0) K).trans
    (Nat.le_self_pow (by decide : 1938 ≠ 0) _)
  exact Zoom2.full_cloud_of_prescribed Z hK hKB hl hP (prescribedRays_of_syncData X Y Z hK
    ((Nat.le_self_pow hz.ne' _).trans hl) hP hs)

end E773.Polar7
