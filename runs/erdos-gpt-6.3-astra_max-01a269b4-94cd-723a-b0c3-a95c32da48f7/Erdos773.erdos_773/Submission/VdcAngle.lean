import Submission.VdcFirst

/-! On a compact interval two consecutive positive-order derivatives of `arctan`
are never simultaneously small. Thus by switching order we need not excise
shrinking bands around the zeroes of one of the derivatives. -/

noncomputable section
namespace E773.Vdc

private def z (x : ℝ) : ℂ := (-(x : ℂ) - Complex.I)⁻¹

private lemma z_im (x : ℝ) : (z x).im = 1 / (1+x^2) := by
  simp [z, Complex.inv_im, Complex.normSq_apply]
  ring_nf

private lemma z_ne (x : ℝ) : -(x : ℂ) - Complex.I ≠ 0 := by
  intro h
  simpa using congrArg Complex.im h

private lemma z_deriv (x : ℝ) : HasDerivAt z (z x ^ 2) x := by
  have h : HasDerivAt (fun t : ℝ => -(t : ℂ) - Complex.I) (-1) x := by
    simpa using (((hasDerivAt_id' x).ofReal_comp).neg.sub_const Complex.I)
  unfold z
  simpa [inv_pow, Pi.inv_def] using! h.inv (z_ne x)

private lemma z_deriv_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => (z t ^ (n+1)).im) (((n+1 : ℕ) : ℝ) * (z x ^ (n+2)).im) x := by
  have h : HasDerivAt (fun t => z t ^ (n+1)) (((n+1 : ℕ) : ℂ) * z x ^ (n+2)) x := by
    have e : ((n+1 : ℕ) : ℂ) * z x ^ (n+1-1) * z x ^ 2 =
        ((n+1 : ℕ) : ℂ) * z x ^ (n+2) := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel]
    rw [← e]
    exact (z_deriv x).pow (n+1)
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, add_zero] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

/-- Full derivative tower for `arctan`. -/
def angle : ℕ → ℝ → ℝ
  | 0 => Real.arctan
  | n + 1 => fun x => (n.factorial : ℝ) * (z x ^ (n+1)).im

lemma ders_angle : Ders angle := by
  intro i x
  cases i with
  | zero => simpa [angle, z_im] using Real.hasDerivAt_arctan x
  | succ n =>
    rw [angle, angle]
    simp only [Nat.factorial_succ, Nat.cast_mul]
    rw [mul_comm ((↑(n+1) : ℝ)), mul_assoc]
    exact (z_deriv_pow n x).const_mul _

lemma angle_pair (n : ℕ) (x : ℝ) : 0 < max |angle (n+1) x| |angle (n+2) x| := by
  have hi : (z x).im ≠ 0 := by rw [z_im]; positivity
  have h : (z x ^ (n+1)).im ≠ 0 ∨ (z x ^ (n+2)).im ≠ 0 := by
    by_contra! hh
    have hh' := hh.2
    rw [pow_succ, Complex.mul_im, hh.1, zero_mul, add_zero] at hh'
    have h0 : z x ^ (n+1) = 0 := Complex.ext (mul_eq_zero.mp hh' |>.resolve_right hi) hh.1
    exact pow_ne_zero _ (inv_ne_zero (z_ne x)) h0
  rw [lt_max_iff, abs_pos, abs_pos, angle, angle]
  exact h.imp (mul_ne_zero (by positivity)) (mul_ne_zero (by positivity))

/-- A uniform radius and bounds for the choice of order at the left endpoint.
The bounds are given in terms of a single constant `C ≥ 1`. -/
lemma compact_bands {F : ℕ → ℝ → ℝ} (hF : Ders F) (k : ℕ)
    (hpos : ∀ x, 0 < max |F k x| |F (k+1) x|) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ x ∈ Set.Icc (-R) R, ∃ i : ℕ, (i = k ∨ i = k+1) ∧
      ∀ y ∈ Set.Icc x (x+δ),
        1/C ≤ |F i y| ∧ |F i y| ≤ C ∧ |F (i+1) y| ≤ C := by
  let G := fun y => |F k y| + |F (k+1) y| + |F (k+2) y|
  let g := fun y => max |F k y| |F (k+1) y|
  let J := Set.Icc (-R) (R+1)
  have hj : IsCompact J := isCompact_Icc
  have hn : J.Nonempty := Set.nonempty_Icc.mpr (by linarith)
  have hc (i : ℕ) : Continuous (fun y => |F i y|) :=
    (continuous_iff_continuousAt.mpr fun y => (hF i y).continuousAt).abs
  obtain ⟨u, _, hu⟩ := hj.exists_isMaxOn hn
    (show Continuous G from ((hc k).add (hc _)).add (hc _)).continuousOn
  obtain ⟨v, _, hv⟩ := hj.exists_isMinOn hn
    (show Continuous g from (hc k).max (hc _)).continuousOn
  have hgv : 0 < g v := hpos v
  let C := max 1 (max (G u) (2 / g v))
  have hC : 1 ≤ C := le_max_left _ _
  have hC' : 0 < C := by linarith
  have hG : G u ≤ C := le_max_of_le_right (le_max_left _ _)
  have hg : 2 / C ≤ g v := by
    have hv' : 2 / g v ≤ C := le_max_of_le_right (le_max_right _ _)
    rw [div_le_iff₀ hC', mul_comm]
    exact (div_le_iff₀ hgv).mp hv'
  let δ := 1/(C*C)
  have hd : δ ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_mul_of_one_le_of_one_le hC hC) |>.trans (by norm_num)
  refine ⟨C, hC, δ, by dsimp [δ]; positivity, hd, ?_⟩
  intro x hx
  have hx' : x ∈ J := ⟨hx.1, hx.2.trans (by linarith)⟩
  have hxg : 2/C ≤ g x := hg.trans (hv hx')
  obtain ⟨i, hi, hi'⟩ : ∃ i, (i = k ∨ i = k+1) ∧ 2/C ≤ |F i x| := by
    rcases le_max_iff.mp hxg with h|h
    · exact ⟨k, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  have hb (y : ℝ) (hy : y ∈ J) : |F i y| ≤ C ∧ |F (i+1) y| ≤ C := by
    have h : G y ≤ C := (hu hy).trans hG
    dsimp [G] at h
    rcases hi with he|he <;> subst i <;> constructor <;>
      linarith [abs_nonneg (F k y), abs_nonneg (F (k+1) y), abs_nonneg (F (k+2) y)]
  refine ⟨i, hi, ?_⟩
  intro y hy
  have hy' : y ∈ J := ⟨hx.1.trans hy.1, by linarith [hx.2, hy.2]⟩
  refine ⟨?_, hb y hy'⟩
  obtain ⟨w, hw, he⟩ := hF.mv i hy.1
  have hw' : w ∈ J := ⟨hx'.1.trans hw.1, hw.2.trans hy'.2⟩
  have hdif : |F i x| - |F i y| ≤ 1/C := by
    refine (abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [abs_sub_comm, he, abs_mul, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    calc
      _ ≤ C*δ := mul_le_mul (hb w hw').2 (by linarith [hy.2]) (sub_nonneg.mpr hy.1) hC'.le
      _ = _ := by dsimp [δ]; field_simp
  rw [show 2 / C = 1/C + 1/C by ring] at hi'
  linarith

end E773.Vdc
