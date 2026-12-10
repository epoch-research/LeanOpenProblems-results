import Submission.E713.FrameDegree
/-! # A normalized finite frame estimate -/
namespace E713.Frame
open SimpleGraph Finset
open scoped Classical

private lemma normalize_count {m q H b w e δ : ℝ} (hm : 0 < m) (hH : 0 < H) (hq : q^2 = m)
    (hmH : m ≤ H^2) (hδ : 0 ≤ δ) (hb : b ≤ δ*m^2)
    (count : m^4 ≤ m*H^3*w + 142*((b+m*H)*H^4)) (pack : e*H^3 + w ≤ H^3) :
    e ≤ 1 - (q/H)^6 + 142*(δ + 1/H) := by
  have hb' : b ≤ δ*(m*H^2) := hb.trans (by rw [sq]; gcongr)
  have hw : m*H^3*w ≤ m*H^6*(1-e) := by
    nlinarith only [mul_le_mul_of_nonneg_left pack (by positivity : 0 ≤ m*H^3)]
  have count' := count.trans (add_le_add hw (show 142*((b+m*H)*H^4) ≤ 142*((δ*(m*H^2)+m*H)*H^4) by gcongr))
  apply (mul_le_mul_iff_right₀ (show 0 < m*H^6 by positivity)).mp
  have heq : m*H^6 * (1 - (q/H)^6 + 142*(δ + 1/H)) = m*H^6 - m^4 + 142*((δ*(m*H^2)+m*H)*H^4) := by
    rw [← hq]; field_simp [hH.ne']
  rw [heq]; linarith only [count']

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
noncomputable def errorBound (h : ℕ) : ℝ := 1 - (scale V / h)^6 + 142 * (deficit G + 1/(h : ℝ))

/-- One finite witness, with a common upper bound for both errors. -/
theorem finite_square (lin : Linear G) (free : D.Free G) {h : ℕ} (cap : Capped G h) (hh : scale V ≤ h) :
    ∃ L : LatinInput h, 0 < mass V → L.cellErr ≤ errorBound G h ∧ L.swapErr ≤ errorBound G h := by
  have hsize : mass V ≤ (h : ℝ)^2 := by rw [← scale_sq (V := V)]; exact pow_le_pow_left₀ scale_nonneg hh _
  have size : Fintype.card V ≤ h^2 := by dsimp only [mass] at hsize; exact_mod_cast hsize
  obtain ⟨L,w,hw,hc,hs⟩ := best_frame G lin free cap
  have hn := (good_count G lin cap size).trans (Nat.add_le_add_right hw _)
  have count : (mass V)^4 ≤ mass V*(h:ℝ)^3*w + 142*((((missing G).card : ℝ) + mass V*h)*h^4) := by
    dsimp only [mass]; exact_mod_cast hn
  refine ⟨L,fun hm => ?_⟩
  have hpos : 0 < (h : ℝ) := lt_of_lt_of_le (Real.sqrt_pos.mpr hm) hh
  have hb := missing_frac_le G lin hm
  have hδ : 0 ≤ deficit G := le_trans (by positivity) hb
  have norm (e : ℝ) (hp : e*(h:ℝ)^3+w ≤ h^3) : e ≤ errorBound G h :=
    normalize_count hm hpos scale_sq hsize hδ ((div_le_iff₀ (sq_pos_of_pos hm)).mp hb) count hp
  constructor
  · apply norm
    have he : L.cellErr * (h : ℝ)^3 = (badCells L : ℝ)*h := by
      change _ / (h : ℝ)^2 * _ = _; field_simp [hpos.ne']
    rw [he]; exact_mod_cast hc
  · apply norm
    change _ / (h : ℝ)^3 * _ + _ ≤ _
    rw [div_mul_cancel₀ _ (pow_pos hpos _).ne']; exact_mod_cast hs
end E713.Frame
