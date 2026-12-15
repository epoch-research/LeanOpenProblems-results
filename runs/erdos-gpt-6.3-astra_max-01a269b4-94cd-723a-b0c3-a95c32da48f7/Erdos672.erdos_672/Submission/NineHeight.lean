import Submission.Nine

/-! Height estimates for the two steps of the 3-descent and for a translation. -/

namespace Erdos672.Cubic.Nine

variable {x y t : ℚ} {X Y Z c : ℤ}

private theorem phi_cancel (hc : IsCoprime X Z) (h1 : c ∣ X^3 + 36*Z^3) (h2 : c ∣ X^2*Z) :
    c ∣ 36 := by
  have hco : IsCoprime (X^3 + 36*Z^3) Z := co_congr (hc.pow_left (m := 3)) ⟨36*Z^2, by ring⟩
  have hc' := hco.of_isCoprime_of_dvd_left h1
  have hx := hc'.dvd_of_dvd_mul_right h2
  apply (hc'.pow_right (n := 3)).dvd_of_dvd_mul_right
  rw [← dvd_add_right (show c ∣ X^3 by rw [pow_succ]; exact dvd_mul_of_dvd_left hx _)]
  exact h1

private theorem psi_cancel (hc : IsCoprime X Z) (h1 : c ∣ X^3 - 972*Z^3) (h2 : c ∣ 9*X^2*Z) :
    c ∣ 8748 := by
  have hco : IsCoprime (X^3 - 972*Z^3) Z := co_congr (hc.pow_left (m := 3)) ⟨-972*Z^2, by ring⟩
  have hc' := hco.of_isCoprime_of_dvd_left h1
  have hx := hc'.dvd_of_dvd_mul_right h2
  apply (hc'.pow_right (n := 3)).dvd_of_dvd_mul_right
  rw [show 8748*Z^3 = 9*X^2*X - 9*(X^3-972*Z^3) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right h1 _)

private theorem phi_bound (hy : y^2 = x^3+9) (hx : x ≠ 0) :
    ht x ^ 3 ≤ 36 * (φ x).num := by
  let A := x.num
  let B : ℤ := x.den
  have hB : 0 < B := by unfold B; positivity
  have he : x = (A:ℚ) / B := (x.num_div_den).symm
  have hA : A ≠ 0 := by intro hz; apply hx; rw [he,hz]; simp
  have hn : -9 * B^3 ≤ A^3 := by
    have ht : -(9:ℚ) ≤ x^3 := by nlinarith [sq_nonneg y]
    rw [he,div_pow,le_div_iff₀ (by positivity)] at ht
    exact_mod_cast ht
  have h0 : ht x ^ 3 ≤ A^3 + 36*B^3 := by
    change max |A| (3*B) ^ 3 ≤ _
    rcases le_total |A| (3*B) with h | h
    · rw [max_eq_right h]; linarith
    rw [max_eq_left h]
    rcases le_total 0 A with hA | hA
    · rw [abs_of_nonneg hA]; linarith [show 0 < B^3 by positivity]
    rw [abs_of_nonpos hA]; linarith [show 0 < B^3 by positivity]
  have hf : φ x = ((A^3+36*B^3:ℤ):ℚ)/((A^2*B:ℤ):ℚ) := by
    rw [φ, he]; push_cast; field_simp
  obtain ⟨c, hc, hd⟩ := Rat.num_den_mk (q := φ x) (n := A^3 + 36*B^3)
    (show A^2*B ≠ 0 by positivity) (by rw [Rat.divInt_eq_div]; exact hf)
  have hp := pos_of_mul_pos_left (hd ▸ (show 0 < A^2*B by positivity))
    (show 0 ≤ ((φ x).den:ℤ) by positivity)
  have hle := Int.le_of_dvd (show (0:ℤ) < 36 by decide)
    (phi_cancel (X := A) (Z := B) (c := c) (reduced x) ⟨_,hc⟩ ⟨_,hd⟩)
  have hpp : 0 < A^3+36*B^3 := lt_of_lt_of_le (pow_pos (ht_pos x) _) h0
  have hq := pos_of_mul_pos_right (hc ▸ hpp) hp.le
  exact h0.trans (hc.le.trans (mul_le_mul_of_nonneg_right hle hq.le))

private theorem psi_bound (ht' : 0 < t.num) : t.num^3 ≤ 17496 * ht (ψ t) := by
  let U := t.num
  let V : ℤ := t.den
  have hu : 0 < U := ht'
  have hv : 0 < V := by unfold V; positivity
  have he : ψ t = ((U^3-972*V^3:ℤ):ℚ) / ((9*U^2*V:ℤ):ℚ) := by
    rw [ψ, show t = (U:ℚ)/V from t.num_div_den.symm]
    push_cast; field_simp
  obtain ⟨c, _, h1, h2, h⟩ := ht_frac he (by positivity)
  have hle := Int.le_of_dvd (show (0:ℤ) < 8748 by decide) (psi_cancel (reduced t) h1 h2)
  have h1 := (le_abs_self _).trans ((le_max_left _ _).trans h.le)
  have h2 := (le_max_right _ _).trans h.le
  have hh := mul_le_mul_of_nonneg_right hle (ht_pos (ψ t)).le
  change U^3 ≤ _
  rcases le_total U (27*V) with hl | hl
  · linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg U), ht_pos (ψ t)]
  · linarith [pow_le_pow_left₀ (show 0 ≤ 27*V by positivity) hl 3,
      show 0 < V^3 by positivity]

theorem inverse_bound (h : y^2 = x^3+9) (hx : x ≠ 0) :
    ht x ^ 9 ≤ 816293376 * ht (ψ (φ x)) := by
  have hf := phi_bound h hx
  have hp : 0 < ht x ^ 3 := pow_pos (ht_pos x) _
  have hu : 0 < (φ x).num := by omega
  linarith only [pow_le_pow_left₀ hp.le hf 3, psi_bound hu]

private theorem bound_num {D H a b : ℤ} (he : Y^2 = X^3+9*D^6)
    (hu : |X| ≤ H) (hd : 3*D^2 ≤ H) (ha : |a| ≤ 6) (hb : |b| ≤ 15) :
    |a*X^2 + a^2*X*D^2 + 18*D^4 - 2*Y*b*D| ≤ 100*H^2 ∧
    3*(X-a*D^2)^2 ≤ 100*H^2 := by
  have hp : 0 ≤ H := (abs_nonneg X).trans hu
  have hx : X^2 ≤ H^2 := by simpa using pow_le_pow_left₀ (abs_nonneg X) hu 2
  have hD : D^2 ≤ H := by nlinarith [sq_nonneg D]
  have hw : 9*D^4 ≤ H^2 := by linarith [pow_le_pow_left₀ (by positivity) hd 2]
  have hh : 2*|Y*D| ≤ 3*H^2 := by
    have h1 : Y^2 ≤ 2*H^3 := by
      have hdx := pow_le_pow_left₀ (show 0 ≤ 3*D^2 by positivity) hd 3
      linarith [pow_le_pow_left₀ hp (show H ≤ H by rfl) 3, mul_le_mul_of_nonneg_left
        (le_trans (le_abs_self _) hu) (sq_nonneg X),
        mul_le_mul_of_nonneg_right hx hp, show 0 ≤ H^3 by positivity]
    have hy := mul_le_mul h1 (show D^2 ≤ H by nlinarith [sq_nonneg D]) (sq_nonneg D) (by positivity)
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, sq_abs, mul_pow]
    linarith [show 0 ≤ H^4 by positivity]
  have h1 : |a*X^2| ≤ 6*H^2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg X)]; exact mul_le_mul ha hx (sq_nonneg X) (by decide)
  have h2 : |a^2*X*D^2| ≤ 36*H^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg D), abs_of_nonneg (sq_nonneg a)]
    have ha2 : a^2 ≤ 36 := by nlinarith [pow_le_pow_left₀ (abs_nonneg a) ha 2, sq_abs a]
    have hl := mul_le_mul ha2 hu (abs_nonneg X) (by decide)
    nlinarith [mul_le_mul hl (show D^2 ≤ H by nlinarith [sq_nonneg D]) (sq_nonneg D) (by positivity)]
  have h3 : |2*Y*b*D| ≤ 45*H^2 := by
    rw [show 2*Y*b*D = 2*(Y*D)*b by ring, abs_mul, abs_mul, abs_of_pos (by decide : (0:ℤ)<2)]
    nlinarith [mul_le_mul hh hb (abs_nonneg b) (by positivity)]
  have h4 : |a*D^2| ≤ 2*H := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg D)]
    nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg D)]
  constructor
  · rw [abs_le]; rw [abs_le] at h1 h2 h3
    constructor <;> linarith [show 0 ≤ D^4 by positivity, sq_nonneg H]
  · have h : |X-a*D^2| ≤ 3*H := by rw [abs_le] at h4 hu ⊢; omega
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) h 2, sq_abs (X-a*D^2), sq_nonneg H]

theorem translate_bound {a b : ℤ} {u : ℚ}
    (hy : y^2 = x^3+9) (hr : (b:ℚ)^2 = (a:ℚ)^3+9) (hn : x ≠ (a:ℚ))
    (ha : |a| ≤ 6) (hb : |b| ≤ 15)
    (hf : u = ((y-b)/(x-a))^2 - x - a) : ht u ≤ 100*ht x^2 := by
  obtain ⟨X,Y,D,h⟩ := rep_exists (x := x) (y := y) 9 (by push_cast; exact hy)
  have hd := h.pos
  have hi : X-a*D^2 ≠ 0 := by
    intro he; apply hn
    rw [h.fx, sub_eq_zero.mp he]; push_cast; field_simp
  have he : u = ((a*X^2+a^2*X*D^2+18*D^4-2*Y*b*D:ℤ):ℚ)/(((X-a*D^2)^2:ℤ):ℚ) := by
    have hi' : (X:ℚ)-a*D^2 ≠ 0 := by exact_mod_cast hi
    have hn' : (X:ℚ)/D^2-a ≠ 0 := by rw [← h.fx]; exact sub_ne_zero.mpr hn
    rw [hf, plus_x hy hr hn, h.fx, h.fy]
    push_cast
    field_simp
  refine (ht_le he (sq_pos_of_ne_zero hi)).trans (max_le_iff.mpr ?_)
  exact bound_num h.eqn (by rw [ht, h.xn]; exact le_max_left ..)
    (by rw [ht, h.xd]; exact le_max_right ..) ha hb

end Erdos672.Cubic.Nine
