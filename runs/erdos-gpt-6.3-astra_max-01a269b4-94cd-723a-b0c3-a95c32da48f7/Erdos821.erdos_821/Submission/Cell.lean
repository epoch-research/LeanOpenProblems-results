import Submission.Mix
import Submission.KloostRect

/-! A single divisibility test in the mixed term, via a modular hyperbola. -/
noncomputable section
namespace E821.Frame
open Finset Real
variable {a : Frame} {N M R H c : ℕ}

/-- Indices of the multiples of `d` in `[A,B)`, for positive `d`. -/
private def scaledIco (A B d : ℕ) := Ico ⌈(A:ℝ)/d⌉₊ ⌈(B:ℝ)/d⌉₊

private lemma multiples_Ico (A B : ℕ) {d : ℕ} (hd : 0 < d) :
    {r ∈ Ico A B | d ∣ r} = (scaledIco A B d).image (d * ·) := by
  have hm (x : ℕ) : x ∈ scaledIco A B d ↔ d*x ∈ Ico A B := by
    simp only [scaledIco, mem_Ico, lt_iff_not_ge, Nat.ceil_le,
      div_le_iff₀' (Nat.cast_pos.mpr hd : 0 < (d:ℝ)), ← Nat.cast_mul, Nat.cast_le]
  ext r
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hr, x, rfl⟩
    exact ⟨x, (hm x).mpr hr, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(hm x).mp hx, dvd_mul_right ..⟩

private lemma scaledIco_card (A B : ℕ) {d : ℕ} (hd : 0 < d) :
    (scaledIco A B d).card = #{r ∈ Ico A B | d ∣ r} := by
  rw [multiples_Ico A B hd, card_image_of_injective _ (mul_right_injective₀ hd.ne')]

/-- Substitute `r = q*x` and `y = b*z`. The residue of `x*z` is the negative
inverse of `q*b`, so it is a unit even when `n` is composite. -/
private lemma cell_rect (R c : ℕ) {n q b : ℕ} (hn : 0 < n) (hq : 0 < q) (hb : 0 < b)
    (hco : (q*b).Coprime n) :
    ∃ u : ℕ, u.Coprime n ∧ cell R c n q b =
      (#{p ∈ scaledIco R (2*R) q ×ˢ scaledIco (c*n) (4*c*n) b | p.1*p.2 ≡ u [MOD n]} : ℝ) := by
  let : NeZero n := ⟨hn.ne'⟩
  let v := ZMod.unitOfCoprime (q*b) hco
  let u := ((-v⁻¹ : (ZMod n)ˣ) : ZMod n).val
  have he (x z : ℕ) : n ∣ q*x*(b*z)+1 ↔ x*z ≡ u [MOD n] := by
    have hv : (v : ZMod n) * ↑(-v⁻¹) = -1 := by rw [Units.val_neg, mul_neg, Units.mul_inv]
    rw [show q*x*(b*z) = q*b*(x*z) by ring, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_add, Nat.cast_one, Nat.cast_mul, ← eq_neg_iff_add_eq_zero, ← hv,
      ← ZMod.natCast_eq_natCast_iff, show (u : ZMod n) = ↑(-v⁻¹) from ZMod.natCast_zmod_val _]
    exact v.mul_right_inj
  refine ⟨u, ZMod.val_coe_unit_coprime (-v⁻¹), ?_⟩
  rw [cell, grid, mult, dy, multiples_Ico _ _ hq, sum_image (mul_right_injective₀ hq.ne').injOn,
    ← sum_boole, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, filter_comm, multiples_Ico _ _ hb, sum_filter,
    sum_image (mul_right_injective₀ hb.ne').injOn]
  simp only [he]

private lemma scaledIco_error {A B : ℕ} (h : A ≤ B) (d : ℕ) :
    |((scaledIco A B d).card : ℝ) - ((B:ℝ)/d - (A:ℝ)/d)| ≤ 2 := by
  have hm : (A:ℝ)/d ≤ (B:ℝ)/d := by gcongr
  rw [scaledIco, Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono hm), abs_le]
  constructor <;> linarith only [Nat.le_ceil ((A:ℝ)/d), Nat.le_ceil ((B:ℝ)/d),
    Nat.ceil_lt_add_one (show 0 ≤ (A:ℝ)/d by positivity),
    Nat.ceil_lt_add_one (show 0 ≤ (B:ℝ)/d by positivity)]

/-- Rounding the second interval costs at most two in the main term, since
both the first interval length and the totient are at most the modulus. -/
private lemma cell_center {n m z : ℕ} {w : ℝ} (hn : 0 < n) (hm : m ≤ n)
    (hz : |(z:ℝ) - w*n| ≤ 2) :
    |(n.totient:ℝ)/(n:ℝ)^2 * ((m:ℝ)*z) - (n.totient:ℝ)/n * (w*m)| ≤ 2 := by
  have hfac : (n.totient:ℝ)/(n:ℝ)^2 * m ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity), sq]
    exact_mod_cast Nat.mul_le_mul (Nat.totient_le n) hm
  rw [show (n.totient:ℝ)/(n:ℝ)^2 * ((m:ℝ)*z) - (n.totient:ℝ)/n * (w*m) =
      (n.totient:ℝ)/(n:ℝ)^2 * m * ((z:ℝ) - w*n) by field_simp,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n.totient:ℝ)/(n:ℝ)^2 * m)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hfac).trans hz

/-- The fourth-root saving pays for all the logarithmic losses, the marker
expansion scale, and the rounding error. -/
private lemma cell_error (s : a.Span N M R H c) {n m z : ℕ} (hn : n ∈ a.pool N)
    (hm : m ≤ n) (hz : z ≤ 4*c*n) :
    8 * (n:ℝ)^((3:ℝ)/4) * tau n^2 * (1 + log n)^2 * (1 + (m:ℝ)/n) * (1 + (z:ℝ)/n) + 2 ≤
      (c:ℝ)*R*tau n^2/((a.Y^a.t:ℕ):ℝ)^5 := by
  have hn₀ := (a.pool_rough hn).1
  have hn' : n ≤ 2*N := (mem_Ico.mp (a.pool_dy N hn)).2.le
  have hl : log n ≤ a.K := by
    have h2 : 2 ≤ a.X := le_trans (by decide) (a.kbig.trans a.kx)
    apply a.log_le
    refine hn'.trans ((Nat.mul_le_mul h2 s.nx).trans ?_)
    rw [← sq]
    exact Nat.pow_le_pow_right a.xpos (by decide)
  have hc : 1 ≤ (c:ℝ) := by exact_mod_cast s.cp
  have hl' : 1 + log n ≤ 2*(a.K:ℝ) := by linarith only [hl, a.k2]
  have hm' : 1 + (m:ℝ)/n ≤ 2 := by
    have : (m:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hm)
    linarith only [this]
  have hz' : 1 + (z:ℝ)/n ≤ 2^3 * (c:ℝ) := by
    have : (z:ℝ)/n ≤ 4*(c:ℝ) := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hz)
    linarith only [this, hc]
  calc
    _ ≤ (2:ℝ)^3 * (n:ℝ)^((3:ℝ)/4) * tau n^2 * (2*(a.K:ℝ))^2 * 2 * (2^3 * (c:ℝ)) + 2 := by
      have := Real.log_natCast_nonneg n
      rw [show (8:ℝ) = 2^3 by norm_num]
      gcongr
    _ ≤ _ := by
      have hK := a.kr
      have hR : 0 < R := s.rp
      have hcp : 0 < c := s.cp
      have ht : 0 < tau n := zero_lt_one.trans_le (tau_one_le hn₀)
      have hB : 0 < a.Y^a.t := pow_pos a.ypos _
      have hnR : (n:ℝ) ≤ 2*(R:ℝ)*(a.K:ℝ)^12000 := by
        rw [s.nr, ← mul_assoc] at hn'
        exact_mod_cast hn'.trans (Nat.mul_le_mul_left _ s.hhi)
      have hy : (a.K:ℝ)^200000 ≤ ((a.Y^a.t:ℕ):ℝ) := by
        exact_mod_cast a.kle.trans (Nat.le_pow a.tpos)
      have hsize : ((a.Y^a.t:ℕ):ℝ)^900 ≤ R := by exact_mod_cast s.sizeR
      refine (add_le_add ?_ ?_).trans (add_halves _).le
      · grow [a.k2, hnR, hy, hsize]
      · grow [a.k2, hc, tau_one_le hn₀, hy, hsize]

/-- Count the pairs in the mixed cell with `q ∣ r` and `b ∣ y`. -/
theorem cell_est (s : a.Span N M R H c) (n : ℕ) (hn : n ∈ a.pool N)
    (q : ℕ) (hq : 0 < q) (hq' : q ≤ a.K^1000) (b : ℕ) (hb : 0 < b) (hco : n.Coprime b) :
    |cell R c n q b - (n.totient:ℝ)/n * (3*(c:ℝ)/b*(mult R q).card)| ≤
      (c:ℝ)*R*tau n^2/((a.Y^a.t:ℕ):ℝ)^5 := by
  have hsmall (d : ℕ) (hd : 0 < d) (hy : d ≤ a.Y) : d.Coprime n :=
    Nat.coprime_of_dvd fun p hp hpd =>
      (a.pool_rough hn).2 p hp ((Nat.le_of_dvd hd hpd).trans hy)
  have ho : Odd n :=
    (hsmall 2 (by decide) ((Nat.le_mul_of_pos_right 2 a.jpos).trans a.jy)).odd_of_left
  have hqY : q ≤ a.Y := by
    refine hq'.trans (le_trans ?_ a.kle)
    exact pow_le_pow_right₀ a.kpos (by decide)
  obtain ⟨u, hu, he⟩ := cell_rect R c ho.pos hq hb ((hsmall q hq hqY).mul_left hco.symm)
  have hx : (scaledIco R (2*R) q).card = (mult R q).card := scaledIco_card _ _ hq
  have hxn : (scaledIco R (2*R) q).card ≤ n := by
    rw [hx, mult]
    refine (card_filter_le _ _).trans ?_
    rw [dy_card]
    exact s.leN.trans (mem_Ico.mp (a.pool_dy N hn)).1
  have hz : (scaledIco (c*n) (4*c*n) b).card ≤ 4*c*n := by
    rw [scaledIco_card _ _ hb]
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    exact Nat.sub_le ..
  have hw : |((scaledIco (c*n) (4*c*n) b).card : ℝ) - 3*(c:ℝ)/b*n| ≤ 2 := by
    rw [show 3*(c:ℝ)/b*n = ((4*c*n:ℕ):ℝ)/b - ((c*n:ℕ):ℝ)/b by push_cast; ring]
    exact scaledIco_error (Nat.mul_le_mul_right n (Nat.le_mul_of_pos_left c (by decide))) b
  rw [he, ← hx]
  refine (abs_sub_le _ _ _).trans ((add_le_add ?_ (cell_center ho.pos hxn hw)).trans
    (cell_error s hn hxn hz))
  unfold scaledIco
  exact kloost_rect n ho u hu _ _ _ _

end E821.Frame
