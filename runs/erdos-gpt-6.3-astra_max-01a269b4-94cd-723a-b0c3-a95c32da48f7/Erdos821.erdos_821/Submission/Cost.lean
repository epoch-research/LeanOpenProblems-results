import Submission.Transfer

/-! Bounds for the amplified transfer cost at the dyadic scales. -/
namespace E821.Band
open Filter

/-- The main term saves a factor `2^j` twice. For the two errors, reserve
`(D^j)^12` to absorb all the coefficients and the target normalization. -/
private lemma cost_of_bounds {D j Y w W : ℕ} {L a c : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hD : 2^6 ≤ D) (hj0 : 0 < j) (hj : j ≤ D)
    (hW : D^2 ≤ W) (ht : D^12 ≤ 2^j)
    (ha : 1 ≤ a * D) (hca : 2 * (2*c) ≤ a)
    (he : (D^j)^12 * (2*Y+2)^(4*(w+1)) ≤ W)
    (hf : ((D:ℝ)^j)^12 * (4*(j:ℝ)*L)^w ≤ w.factorial) :
    cost L D D D c Y (4*W) D j w ≤ (a^j)^2 * W := by
  let H := 2*(4*W+j*D)+1
  let P := ((D:ℝ)*(2*(j:ℝ)*D+1))^2 * (D:ℝ)^2
  have hD0 : 0 < D := by omega
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hca
  have hH0 : 0 < H := by unfold H; positivity
  have hP0 : 0 < P := by unfold P; positivity
  have hf0 := Nat.factorial_pos w
  have hjD : j*D ≤ D^2 := by rw [pow_two]; gcongr
  have hH : (H:ℝ) ≤ 2^4 * W := by
    have : H ≤ 2^4 * W := by unfold H; omega
    exact_mod_cast this
  have hP : P ≤ (D:ℝ)^10 := by
    have h : 2*j*D+1 ≤ D^3 := by
      have h1 : 1 ≤ D^2 := Nat.one_le_pow _ _ hD0
      calc
        _ ≤ 3*D^2 := by rw [mul_assoc]; omega
        _ ≤ D^3 := by rw [pow_succ' D 2]; gcongr; omega
    have h' : 2*(j:ℝ)*D+1 ≤ (D:ℝ)^3 := by exact_mod_cast h
    calc
      P ≤ ((D:ℝ)*(D:ℝ)^3)^2 * (D:ℝ)^2 := by unfold P; gcongr
      _ = _ := by ring
  have hd : (2:ℝ)^6 ≤ D := by exact_mod_cast hD
  have ht' : (D:ℝ)^12 ≤ 2^j := by exact_mod_cast ht
  have hb : (2:ℝ)^j ≤ (D:ℝ)^j := by
    exact_mod_cast Nat.pow_le_pow_left (show 2 ≤ D by omega) j
  have ha' : 1 ≤ a^j * (D:ℝ)^j := by rw [← mul_pow]; exact one_le_pow₀ ha
  have hc' : (2:ℝ)^j * (2*c)^j ≤ a^j := by rw [← mul_pow]; gcongr
  have he' : ((D:ℝ)^j)^12 * (2*(Y:ℝ)+2)^(4*(w+1)) ≤ W := by exact_mod_cast he
  change P * ((H:ℝ) * ((2*c)^j)^2 + D * ((((D:ℝ)*D*D)^j)^2 *
    ((2*(Y:ℝ)+2)^(4*(w+1)) + 2*H*(4*(j:ℝ)*L)^w / (w.factorial:ℝ)))) ≤ _
  rw [mul_add P, mul_add _ ((2*(Y:ℝ)+2)^(4*(w+1))), mul_add (D:ℝ), mul_add P]
  let T := (a^j)^2 * (W:ℝ)
  calc
    _ ≤ T/2 + (T/2^2 + T/2^2) := by
      dsimp only [T]
      refine add_le_add ?_ (add_le_add ?_ ?_)
      · grow [hP, hH, hd, ht', hc']
      · grow [hP, hd, ht', hb, ha', he']
      · grow [hP, hH, hd, ht', hb, ha', hf]
    _ = T := by ring

private lemma absorb_factor {i j k m : ℕ} (hk : 0 < k) (hij : i < j) (hm : m ≤ k) :
    k^i * m ≤ k^j := by
  apply le_trans _ (Nat.pow_le_pow_right hk hij)
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ hm

/-- Use just the factors above `k^79` in the factorial. -/
private lemma factorial_scale {k : ℕ} (hk : 8 ≤ k) :
    2^(k^80) * (4*k^28*k)^(k^80) ≤ (k^80).factorial := by
  have hk0 : 0 < k := by omega
  have h : 2*k^79 ≤ k^80 := by
    rw [pow_succ' k 79]
    exact Nat.mul_le_mul_right _ (by omega)
  have hb : 2*(4*k^28*k) ≤ k^30 := by
    rw [show 2*(4*k^28*k) = k^29*8 by ring]
    exact absorb_factor hk0 (by decide) hk
  rw [← mul_pow]
  calc
    _ ≤ (k^30)^(k^80) := Nat.pow_le_pow_left hb _
    _ ≤ (k^79)^(k^80-k^79) := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right hk0 (by omega)
    _ ≤ (k^79).factorial * (k^79)^(k^80-k^79) :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ _ := Nat.factorial_mul_pow_sub_le_factorial (by omega)

/-- The finite part of the truncation error fits inside the window. -/
private lemma finite_scale {D Y j w W : ℕ} (hD : 2^6 ≤ D) (hy : Y ≤ D) (hw : 1 ≤ w)
    (hm : (D^j)^12 ≤ 2^w) (hW : D^(w*17) ≤ W) :
    (D^j)^12 * (2*Y+2)^(4*(w+1)) ≤ W := by
  have h : 4*D ≤ D^2 := by rw [pow_two]; gcongr; omega
  calc
    _ ≤ D^w * (D^2)^(4*(w+1)) := by
      exact Nat.mul_le_mul (hm.trans (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)
    _ ≤ D^(w*17) := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ W := hW

theorem cost_scale (A : ℕ) : ∀ᶠ k : ℕ in Filter.atTop,
    let D : ℕ := 2^(k^24)
    let Y : ℕ := 2^(k^22)
    let j := k^28
    let w := k^80
    let a : ℝ := 1/(k:ℝ)^A
    let c : ℝ := 1/(k:ℝ)^(A+2)
    ∀ (L : ℝ) (W : ℕ), 1 ≤ L → L ≤ k → 2^(k^199) ≤ W →
      cost L D D D c Y (4*W) D j w ≤ (a^j)^2 * W := by
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop 28] with k hA hk
  intro D Y j w a c L W hL hLk hW
  have hk0 : 0 < k := by omega
  have hpoly (r : ℕ) (hr : r ≤ k) : k^r ≤ D := by
    calc
      _ ≤ (2^k)^r := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ ≤ 2^(k^24) := by
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        simpa using absorb_factor hk0 (by decide : 1 < 24) hr
  have hD : 2^6 ≤ D :=
    Nat.pow_le_pow_right (by decide) ((show 6 ≤ k by omega).trans (Nat.le_pow (by decide)))
  have hy : Y ≤ D := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hk0 (by decide))
  have hw : 1 ≤ w := Nat.one_le_pow _ _ hk0
  have ht : D^12 ≤ 2^j := by
    dsimp only [D, j]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (absorb_factor hk0 (by decide) (by omega))
  have hm : (D^j)^12 ≤ 2^w := by
    dsimp only [D, j, w]
    rw [← pow_mul 2, ← pow_mul 2, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (absorb_factor hk0 (by decide) (by omega))
  have hb : D^(w*17) ≤ W := by
    refine le_trans ?_ hW
    dsimp only [D, w]
    rw [← pow_mul, ← mul_assoc, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (absorb_factor hk0 (by decide) (by omega))
  have hW' : D^2 ≤ W :=
    (Nat.pow_le_pow_right (by omega : D > 0) (by omega : 2 ≤ w*17)).trans hb
  refine cost_of_bounds (by linarith) (by unfold c; positivity) hD (Nat.pow_pos hk0) (hpoly 28 hk) hW' ht
    ?_ ?_ (finite_scale hD hy hw hm hb) ?_
  · unfold a
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hpoly A hA
  · have hk2 : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    unfold c a
    rw [pow_add]
    grow [hk2]
  · calc
      _ ≤ ((D:ℝ)^j)^12 * (4*(j:ℝ)*k)^w := by gcongr
      _ ≤ (w.factorial:ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_right ((4*j*k)^w) hm).trans (factorial_scale (by omega))

end E821.Band
