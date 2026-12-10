import Submission.Proof.SeamCount

/-! Full-tail scale selection for the seam chart. The radix is a fixed multiple
of `Λ*⌈b^k⌉₊`, where `b^m=A`. Thus its top internal period costs exponential
base at most `b^(m-1)<A`, while its template cost has base `b^E<z`. -/

namespace Erdos138.Bootstrap
open Filter Finset

/-- Exponential room for any fixed polynomial, with a shift of one in the
argument as used in the template and skew bounds. -/
theorem eventually_polynomial_le_pow {z : ℝ} (hz : 1 < z) (P : ℝ) (J : ℕ) :
    ∀ᶠ k : ℕ in atTop, P*((k:ℝ)+1)^J ≤ z^k := by
  let C := max 1 P
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hzp := zero_lt_one.trans hz
  have H := ((tendsto_pow_const_div_const_pow_of_one_lt J hz).comp
    (tendsto_add_atTop_nat 1)).eventually_lt_const (show 0 < 1/(C*z) by positivity)
  filter_upwards [H] with k hk
  change (((k+1:ℕ):ℝ))^J / z^(k+1) < 1/(C*z) at hk
  rw [Nat.cast_add_one,pow_succ] at hk
  have H' := (div_lt_div_iff₀ (mul_pos (pow_pos hzp k) hzp) (mul_pos hC hzp)).mp hk
  have ht : C*((k:ℝ)+1)^J < z^k := (mul_lt_mul_iff_left₀ hzp).mp (by linarith only [H'])
  exact (mul_le_mul_of_nonneg_right (le_max_right 1 P) (by positivity)).trans ht.le

private theorem eventually_poly_geom_le {b z : ℝ} (hb : 0 < b) (hz : b < z) (P : ℝ) (J : ℕ) :
    ∀ᶠ k : ℕ in atTop, P*((k:ℝ)+1)^J*b^k ≤ z^k := by
  filter_upwards [eventually_polynomial_le_pow ((one_lt_div hb).mpr hz) P J] with k hk
  rw [div_pow] at hk
  exact (le_div_iff₀ (pow_pos hb k)).mp hk

/-- Explicit integer radix. The factor three covers the rounding of the
horizon; divisibility by the multiplier is exact, even when `Λ` is huge. -/
noncomputable def seamRadix (A : ℝ) (m Λ k : ℕ) : ℕ := Λ*(3*⌈(A^((m:ℝ)⁻¹))^k⌉₊)

/-- Fixed-dimension formulation: any `m≥2` with `A^E<z^m` works, so there
is no upper constraint on enlarging `m`. The radix is independent of `P,J`.
All rounding and divisibility estimates hold for this same radix. -/
theorem seam_scale_at {A z δ : ℝ} (hA : 1 < A) (hz : 1 < z) (hδ : 0 < δ)
    {m E : ℕ} (hm : 2 ≤ m) (hroom : A^E < z^m) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1/4 ∧ ∀ Λ : ℕ, 0 < Λ → ∀ (P : ℝ) (J : ℕ), ∀ᶠ k : ℕ in atTop,
      let L := ⌈A^k⌉₊
      let R := seamRadix A m Λ k
      2 ≤ R ∧ Λ*L < R^m ∧ P*((k:ℝ)+1)^J*(R:ℝ)^E ≤ z^k ∧
        (((Icc 1 L).filter (fun n ↦ chartOutside m Λ R ξ n = false)).card : ℝ) ≤ δ*L/2 := by
  have hm0 : 0 < m := by omega
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm0
  have hAp := zero_lt_one.trans hA
  let b := A^((m:ℝ)⁻¹)
  have hb : 1 < b := Real.one_lt_rpow hA (inv_pos.mpr hm')
  have hb0 := zero_lt_one.trans hb
  have hbm : b^m = A := Real.rpow_inv_natCast_pow hAp.le hm0.ne'
  have hbE : b^E < z := lt_of_pow_lt_pow_left₀ m (zero_lt_one.trans hz).le (by
    rw [pow_right_comm b E m,hbm]; exact hroom)
  have hbtop : b^(m-1) < A := hbm ▸ pow_lt_pow_right₀ hb (by omega : m-1 < m)
  let ξ := min (1/8:ℝ) (δ/(16*(m:ℝ)))
  have hξ : 0 < ξ := lt_min (by norm_num) (by positivity)
  have hsmall : (m:ℝ)*(8*ξ) ≤ δ/2 := by
    have HH := (le_div_iff₀ (show 0 < 16*(m:ℝ) by positivity)).mp (min_le_right (1/8:ℝ) (δ/(16*m)))
    dsimp only [ξ]; linarith only [HH]
  refine ⟨ξ,hξ,(min_le_left ..).trans_lt (by norm_num),?_⟩
  intro Λ hΛ P J
  have hΛp : 0 < (Λ:ℝ) := by exact_mod_cast hΛ
  have hΛ1 : 1 ≤ (Λ:ℝ) := by exact_mod_cast hΛ
  let C : ℝ := 6*(Λ:ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  let P' := max P 0
  have hP' : 0 ≤ P' := le_max_right _ _
  have top := eventually_poly_geom_le (pow_pos hb0 _) hbtop (C^(m-1)) 0
  have cap := eventually_poly_geom_le (pow_pos hb0 _) hbE (P'*C^E) J
  have grid := (tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop (1/ξ)
  filter_upwards [top,cap,grid] with k htop hcap hgrid
  let L := ⌈A^k⌉₊
  let T := ⌈b^k⌉₊
  let S := 3*T
  let R := Λ*S
  change 2 ≤ R ∧ Λ*L < R^m ∧ P*((k:ℝ)+1)^J*(R:ℝ)^E ≤ z^k ∧ _
  have hTlo : b^k ≤ (T:ℝ) := Nat.le_ceil _
  have hT1 : 0 < T := Nat.ceil_pos.mpr (pow_pos hb0 _)
  have hTup : (T:ℝ) ≤ 2*b^k := by
    dsimp only [T]; linarith only [Nat.ceil_lt_add_one (pow_nonneg hb0.le k),one_le_pow₀ (n:=k) hb.le]
  have hSs : (S:ℝ) = 3*(T:ℝ) := by simp [S]
  have hRs : (R:ℝ) = (Λ:ℝ)*(3*(T:ℝ)) := by simp [R,hSs]
  have hRlo : 3*(Λ:ℝ)*b^k ≤ R := by rw [hRs]; linarith only [mul_le_mul_of_nonneg_left hTlo hΛp.le]
  have hRup : (R:ℝ) ≤ C*b^k := by rw [hRs]; dsimp only [C]; linarith only [mul_le_mul_of_nonneg_left hTup hΛp.le]
  have hLup : (L:ℝ) ≤ 2*A^k := by
    dsimp only [L]; linarith only [Nat.ceil_lt_add_one (pow_nonneg hAp.le k),one_le_pow₀ (n:=k) hA.le]
  have hr2 : 2 ≤ R := calc
    2 ≤ S := by dsimp only [S]; omega
    _ ≤ R := Nat.le_mul_of_pos_left _ hΛ
  have hspan : (Λ:ℝ)*(L:ℝ) < (R:ℝ)^m := calc
    _ ≤ 2*(Λ:ℝ)*A^k := by linarith only [mul_le_mul_of_nonneg_left hLup hΛp.le]
    _ < (3*(Λ:ℝ))*A^k := mul_lt_mul_of_pos_right (by linarith only [hΛp]) (pow_pos hAp _)
    _ ≤ (3*(Λ:ℝ))^m*A^k := by gcongr; exact le_self_pow₀ (by linarith only [hΛ1]) hm0.ne'
    _ = (3*(Λ:ℝ)*b^k)^m := by rw [mul_pow (3*(Λ:ℝ)) (b^k),pow_right_comm b k m,hbm]
    _ ≤ (R:ℝ)^m := pow_le_pow_left₀ (by positivity) hRlo _
  have htop' : (R:ℝ)^(m-1) ≤ L := calc
    _ ≤ (C*b^k)^(m-1) := pow_le_pow_left₀ (by positivity) hRup _
    _ = C^(m-1)*(b^(m-1))^k := by rw [mul_pow,pow_right_comm b k (m-1)]
    _ ≤ A^k := by simpa only [pow_zero,mul_one] using htop
    _ ≤ (L:ℝ) := Nat.le_ceil _
  have hbS : b^k ≤ (S:ℝ) := by rw [hSs]; linarith only [hTlo,Nat.cast_nonneg (α:=ℝ) T]
  have hsgrid : 1 ≤ ξ*(S:ℝ) := by linarith only [(div_le_iff₀ hξ).mp (hgrid.trans hbS)]
  have hcount := chart_seam_card_le (m:=m) (L:=L) hΛ (Nat.mul_pos (by decide : 0 < 3) hT1)
    (show R = Λ*S from rfl) (by exact_mod_cast htop') hξ hsgrid
  refine ⟨hr2,by exact_mod_cast hspan,?_,?_⟩
  · calc
      P*((k:ℝ)+1)^J*(R:ℝ)^E ≤ P'*((k:ℝ)+1)^J*(R:ℝ)^E := by gcongr; exact le_max_left _ _
      _ ≤ P'*((k:ℝ)+1)^J*(C*b^k)^E := by gcongr
      _ = (P'*C^E)*((k:ℝ)+1)^J*(b^E)^k := by rw [mul_pow,pow_right_comm b k E]; ring
      _ ≤ _ := hcap
  · calc
      _ ≤ ((m-1:ℕ):ℝ)*(8*ξ*L) := hcount
      _ ≤ (m:ℝ)*(8*ξ*L) := by gcongr; exact_mod_cast Nat.sub_le m 1
      _ = ((m:ℝ)*(8*ξ))*(L:ℝ) := by ring
      _ ≤ (δ/2)*(L:ℝ) := by gcongr
      _ = _ := by ring

open scoped Classical in
/-- Spelled out with natural exponents and a real polynomial coefficient. In
fact *every* sufficiently large dimension works. The radix has been fixed as
a function of `A,m,Λ,k`, and is visibly divisible by `Λ`. -/
theorem eventual_seam_scale_raw {A z δ : ℝ} (hA : 1 < A) (hz : 1 < z) (hδ : 0 < δ) (E : ℕ) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1/4 ∧
      ∀ Λ : ℕ, 0 < Λ → ∀ (P : ℝ) (J : ℕ), ∀ᶠ k : ℕ in atTop,
        let L := ⌈A^k⌉₊
        let R := seamRadix A m Λ k
        2 ≤ R ∧ Λ ∣ R ∧ Λ*L < R^m ∧ P*((k:ℝ)+1)^J*(R:ℝ)^E ≤ z^k ∧
          (((Icc 1 L).filter (fun n : ℕ ↦ ¬ ∀ i : ℕ, 0 < i → i < m →
            ξ < Int.fract (((Λ*n:ℕ):ℝ)/(R:ℝ)^i) ∧
            Int.fract (((Λ*n:ℕ):ℝ)/(R:ℝ)^i) < 1-ξ)).card : ℝ) ≤ δ*L/2 := by
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_pow_atTop_atTop_of_one_lt hz).eventually_gt_atTop (A^E)] with m hm hr
  obtain ⟨ξ,hξ,hξ',H⟩ := seam_scale_at hA hz hδ hm hr
  refine ⟨hm,ξ,hξ,hξ',?_⟩
  intro Λ hΛ P J
  filter_upwards [H Λ hΛ P J] with k hk
  refine ⟨hk.1,dvd_mul_right ..,hk.2.1,hk.2.2.1,?_⟩
  simpa only [chartOutside_false_iff_not_all] using hk.2.2.2

/-- Choose the seam parameters *before* receiving the multiplier and
polynomial chart constants. This interface matches `ChartCertificate.size`
and `eventual_flag_refit`; take `E=6` in the norm chart application. -/
theorem eventual_seam_scale {A z δ : ℝ} (hA : 1 < A) (hz : 1 < z) (hδ : 0 < δ) (E m₀ : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ m₀ ≤ m ∧ ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1/4 ∧
      ∀ Λ : ℕ, 0 < Λ → ∀ P J : ℕ, ∀ᶠ k : ℕ in atTop,
        let L := ⌈A^k⌉₊
        ∃ R : ℕ, 2 ≤ R ∧ Λ*L < R^m ∧ ((P*(k+1)^J*R^E : ℕ) : ℝ) ≤ z^k ∧
          (((Icc 1 L).filter (fun n ↦ chartOutside m Λ R ξ n = false)).card : ℝ) ≤ δ*L/2 := by
  obtain ⟨m,hm,hm₀,hr⟩ := ((eventually_ge_atTop 2).and ((eventually_ge_atTop m₀).and
    ((tendsto_pow_atTop_atTop_of_one_lt hz).eventually_gt_atTop (A^E)))).exists
  obtain ⟨ξ,hξ,hξ',H⟩ := seam_scale_at hA hz hδ hm hr
  refine ⟨m,hm,hm₀,ξ,hξ,hξ',?_⟩
  intro Λ hΛ P J
  filter_upwards [H Λ hΛ P J] with k hk
  exact ⟨seamRadix A m Λ k,hk.1,hk.2.1,by exact_mod_cast hk.2.2.1,hk.2.2.2⟩

end Erdos138.Bootstrap
