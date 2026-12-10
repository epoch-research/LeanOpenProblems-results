import Submission.Proof.BVInd30
import Submission.Proof.BVHyper30
import Submission.Proof.BVMultiplicity30

/-! Summed progression bounds, with only the small primitive conductors exposed. -/
namespace BVProgressions30
open Finset BVInd30 BVChars30 BVMeanWrapper30 BVVaughan30 BVMultiplicity30
open scoped BigOperators Classical
noncomputable section

def mass (Y q : ℕ) : ℝ := ∑ η : Primitive q, psiMax η.val Y
private theorem mass_nonneg (Y q:ℕ) : 0 ≤ mass Y q := sum_nonneg fun _ _ ↦ psiMax_nonneg _ _

private lemma split_mass {n H Y : ℕ} {S : ℝ} (hH : 1≤H) (hS : 0 ≤ S)
    (hs : ∀ q ∈ Ioc 1 H, ∀ χ : Primitive q, psiMax χ.val Y ≤ S) :
    primitiveMass n Y ≤ (H:ℝ)^2*S + ∑ q ∈ n.divisors with H < q, mass Y q := by
  classical
  let u := n.divisors.filter (fun q ↦ 1 < q)
  have e1 : u.filter (fun q ↦ q≤H) ⊆ Ioc 1 H := by intro q h; simp only [u,mem_filter,mem_Ioc] at *; tauto
  have e2 : u.filter (fun q ↦ ¬ q≤H) = n.divisors.filter (fun q ↦ H < q) := by
    ext q; simp only [u,mem_filter,not_le]; constructor
    · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
    · rintro ⟨h,h'⟩; exact ⟨⟨h,by omega⟩,h'⟩
  have ee := sum_filter_add_sum_filter_not u (p:=fun q ↦ q ≤ H) (f:=mass Y)
  rw [e2] at ee
  change (∑ q ∈ u, mass Y q) ≤ _
  rw [←ee]; refine add_le_add ?_ le_rfl
  calc
    _ ≤ ∑ q ∈ Ioc 1 H, mass Y q := sum_le_sum_of_subset_of_nonneg e1 fun _ _ _ ↦ mass_nonneg ..
    _ ≤ ∑ q ∈ Ioc 1 H, ∑ _η : Primitive q, S := sum_le_sum (fun q hq ↦ sum_le_sum (fun χ _ ↦ hs q hq χ))
    _ = ∑ r ∈ univ.filter (fun r : Row H ↦ 1 < level r), S :=
      (sum_rows_eq_sum_levels H 1 (fun _ _ ↦ S)).symm
    _ ≤ ∑ _r : Row H, S := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ hS)
    _ ≤ _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; gcongr; exact_mod_cast card_row_le H

/-- Bounded-level BV for a fixed modulus factor `v`: an exact finite estimate for arbitrary
unit classes and endpoints. The low-conductor prefix and ordinary PNT errors are bounded by `S`.
Here `vD` can be any modulus cutoff whose thirteenth power is at most `Y`. -/
theorem bvt_theta {v D Y H : ℕ} (hv : 0 < v) (hD : 2 ≤ v*D) (hsize : (v*D)^13 ≤ Y)
    (hH : 1 ≤ H) {S:ℝ} (hS : 0≤S) (hs : ∀q∈Ioc 1 H, ∀χ:Primitive q, psiMax χ.val Y ≤ S)
    (h0 : ∀ t ≤ Y, |psiOne t - t| ≤ S) (a : ∀ d, (ZMod (v*d))ˣ) (t : ℕ → ℕ) (ht : ∀d, t d≤Y) :
    (∑ d ∈ Icc 1 D, |APtheta (v*d) (a d) (t d) - (t d:ℝ)/(v*d).totient|) ≤
        ((1+(H:ℝ)^2)*S) * (2*logWeight Y^2/v) + (3256:ℝ)*logWeight Y^9*Y/H +
          D*(2*(logWeight Y)^2+2*Real.sqrt Y*logWeight Y) := by
  classical
  have he : v*D ≤ Y := (Nat.le_self_pow (by decide : 13≠0) _).trans hsize
  have hw0 : 0 ≤ logWeight Y := zero_le_one.trans (one_le_logWeight Y)
  have hl {y : ℕ} (yy:y≤Y) : Real.log y ≤ logWeight Y := by
    rcases Nat.eq_zero_or_pos y with rfl | hp
    · simpa only [Nat.cast_zero,Real.log_zero] using hw0
    · unfold logWeight
      have := Real.log_le_log (by exact_mod_cast hp : 0 < (y:ℝ)) (show (y:ℝ) ≤ (Y:ℝ)+2 by
        have : (y:ℝ) ≤ Y := by exact_mod_cast yy
        linarith)
      linarith
  let err := 2*(logWeight Y)^2+2*Real.sqrt Y*logWeight Y
  let C := (1+(H:ℝ)^2)*S
  let F d := (∑ q ∈ (v*d).divisors with H < q, mass Y q) / ((v*d).totient : ℝ)
  have cc : 0 ≤ C := by dsimp [C]; positivity
  have hd (d : ℕ) (hd : d∈Icc 1 D) : |APtheta (v*d) (a d) (t d) - (t d:ℝ)/(v*d).totient| ≤
        C * (1/((v*d).totient:ℝ)) + F d + err := by
    have hh : 0<v*d := Nat.mul_pos hv (mem_Icc.mp hd).1
    have hh' : v*d≤Y := (Nat.mul_le_mul_left v (mem_Icc.mp hd).2).trans he
    have ee : (|psiOne (t d) - t d| + primitiveMass (v*d) Y) / ((v*d).totient:ℝ) ≤
        C * (1/((v*d).totient:ℝ)) + F d := by
      unfold C F; rw [mul_one_div, ←add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hh1 := add_le_add (h0 (t d) (ht d)) (split_mass (n:=v*d) hH hS hs)
      calc
        _ ≤ _ := hh1
        _ = _ := by ring
    calc
      _ ≤ _ := APtheta_bound hh (a d) (ht d)
      _ ≤ (C * (1/((v*d).totient:ℝ)) + F d) + 2 * logWeight Y * logWeight Y +
          2 * Real.sqrt Y * logWeight Y := by
            gcongr
            · exact hl hh'
            · exact hl le_rfl
            · exact_mod_cast ht d
            · exact hl (ht d)
      _ = _ := by dsimp [err]; ring
  have E1 := sum_one_div_totient_le hv he
  have E2 := sum_divisor_tail_div_totient_le hv he H (mass Y) (mass_nonneg Y)
  have E3 := BVHyper30.high_mean (H:=H) hD hsize hH
  change (∑ q ∈ Ioc H (v*D), mass Y q / (q:ℝ)) ≤ _ at E3
  change (∑ d ∈ Icc 1 D, F d) ≤ 2*logWeight Y^2*_ at E2
  have hF : ∑ d ∈ Icc 1 D, F d ≤ (3256:ℝ)*logWeight Y^9*Y/H := by
    refine (E2.trans (mul_le_mul_of_nonneg_left E3 (by positivity))).trans_eq ?_
    ring
  calc
    _ ≤ _ := sum_le_sum hd
    _ = C*(∑ d∈Icc 1 D,1/((v*d).totient:ℝ)) + (∑d∈Icc 1 D,F d) + D*err := by simp [sum_add_distrib,mul_sum]
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left E1 cc) hF) le_rfl

open Filter
/-- The only unproved input of the AP asymptotic in this module: maximal small-conductor
Siegel--Walfisz, with the ordinary quantitative prime number theorem included at level one. -/
def SmallPrefixes : Prop := ∀ A B : ℕ, ∀ᶠ Y:ℕ in atTop,
    (∀ t ≤ Y, |psiOne t - t| ≤ (Y:ℝ)/(logWeight Y)^A) ∧
      ∀ q : ℕ, 1 < q → (q:ℝ) ≤ (logWeight Y)^B → ∀ η:Primitive q,
        psiMax η.val Y ≤ (Y:ℝ)/(logWeight Y)^A

private theorem weight_pow_slow (k:ℕ) : ∀ᶠ Y:ℕ in atTop, logWeight Y^k ≤ (Y:ℝ)^(1/4:ℝ) := by
  have e := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (show (0:ℝ)<1/4 by norm_num)).bound
      (c:=((4:ℝ)^k)⁻¹) (by positivity)
  have ee := (tendsto_natCast_atTop_atTop (R:=ℝ)) e
  filter_upwards [ee,eventually_ge_atTop (2:ℕ)] with Y h hY
  change ‖(Real.log (Y:ℝ))^(k:ℝ)‖ ≤ _ * ‖(Y:ℝ) ^ (1/4:ℝ)‖ at h
  have hY' : 2 ≤ (Y:ℝ) := by exact_mod_cast hY
  have hl : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY'
  have h2 : Real.log ((Y:ℝ)+2) ≤ Real.log (2*(Y:ℝ)) := by apply Real.log_le_log <;> linarith
  rw [Real.log_mul (by norm_num) (by positivity : (Y:ℝ) ≠ 0)] at h2
  have hw : logWeight Y ≤ 4*Real.log Y := by unfold logWeight; linarith [Real.log_two_gt_d9]
  rw [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _),
    Real.norm_of_nonneg (by positivity)] at h
  have hc : (4:ℝ)^k ≠ 0 := by positivity
  calc
    _ ≤ (4*Real.log Y)^k := by gcongr; exact (one_le_logWeight Y).trans' zero_le_one
    _ ≤ _ := by rw [mul_pow]; calc
                  _ ≤ (4:ℝ)^k*(((4:ℝ)^k)⁻¹ * (Y:ℝ)^(1/4:ℝ)) := by gcongr
                  _ = _ := by field_simp

private theorem weight_large : Tendsto logWeight atTop atTop := by
  apply tendsto_atTop_mono' atTop (f₁:=fun Y:ℕ ↦ Real.log Y)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with Y hY
    unfold logWeight
    have he := Real.log_le_log (by exact_mod_cast hY : (0:ℝ)<Y) (show (Y:ℝ) ≤ (Y:ℝ)+2 by linarith)
    linarith
  · exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem eventual_bvt_constant (hsw : SmallPrefixes) (A:ℕ) : ∀ᶠ Y:ℕ in atTop,
    ∀ v D:ℕ, 0 < v → 2 ≤ v*D → (v*D)^13 ≤ Y → ∀ a : (d:ℕ) → (ZMod (v*d))ˣ,
      ∀t:ℕ→ℕ, (∀d,t d≤Y) →
        (∑ d ∈ Icc 1 D, |APtheta (v*d) (a d) (t d) - (t d:ℝ)/(v*d).totient|) ≤
           3270 * Y / (logWeight Y)^A := by
  let E := A+9
  let M := A+2*E+2
  filter_upwards [hsw M (E+1), weight_pow_slow (A+2), eventually_ge_atTop (2:ℕ),
    weight_large.eventually_ge_atTop (2:ℝ)] with Y hs hsmall hY hw v D hv hD hsize a t ht
  let L := logWeight Y
  have hL : 2 ≤ L := hw
  have hLpos : 0 < L := by linarith
  have hYpos : (0:ℝ) < Y := by exact_mod_cast Nat.zero_lt_of_lt hY
  have hYone : (1:ℝ) ≤ Y := by exact_mod_cast (show 1≤Y by omega)
  let H := ⌈L^E⌉₊
  have hHlo : L^E ≤ (H:ℝ) := Nat.le_ceil _
  have hEs : (1:ℝ) ≤ L^E := one_le_pow₀ (by linarith : 1≤L)
  have hH1 : 1 ≤ H := by exact_mod_cast (hEs.trans hHlo)
  have hHhi : (H:ℝ) ≤ 2 * L^E := by
    have := Nat.ceil_lt_add_one (pow_nonneg hLpos.le E); change (⌈L^E⌉₊:ℝ) ≤ _; linarith
  have hHhi' : (H:ℝ) ≤ L^(E+1) := by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hL (pow_nonneg hLpos.le E)]
  let S := (Y:ℝ)/L^M
  have hs' : ∀q∈Ioc 1 H,∀z:Primitive q,psiMax z.val Y≤S := by
    intro q hq; apply hs.2 q (mem_Ioc.mp hq).1
    exact (Nat.cast_le.mpr (mem_Ioc.mp hq).2).trans hHhi'
  have e := bvt_theta hv hD hsize hH1 (by dsimp [S]; positivity : 0≤S) hs' hs.1 a t ht
  let err := (Y:ℝ)/L^A
  have hterm1 : ((1+(H:ℝ)^2)*S)*(2*L^2/v) ≤ 10*err := by
    have hh : 1+(H:ℝ)^2 ≤ 5*L^(2*E) := by
      rw [mul_comm 2 E, pow_mul]; nlinarith [sq_le_sq' (by linarith : -(2*L^E) ≤ (H:ℝ)) hHhi]
    have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
    calc
      _ ≤ ((5 * L^(2*E))*S)*(2*L^2) := by gcongr; exact div_le_self (by positivity) hv'
      _ = _ := by dsimp [S,err,M]; rw [pow_add,pow_add]; field_simp; ring
  have hterm2 : (3256:ℝ)*L^9*Y/H ≤ 3256*err := by
    calc
      _ ≤ 3256*L^9*Y/L^E := by gcongr
      _ = _ := by dsimp [err,E]; rw [pow_add]; field_simp
  have hD4 : (D:ℝ)^4 ≤ Y := by
    exact_mod_cast calc D^4 ≤ (v*D)^4 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left D hv) _
                        _ ≤ (v*D)^13 := Nat.pow_le_pow_right (by omega) (by decide)
                        _ ≤ Y := hsize
  have hD' : (D:ℝ) ≤ (Y:ℝ)^(1/4:ℝ) := by
    have hh := Real.rpow_le_rpow (by positivity) hD4 (by norm_num : (0:ℝ) ≤ 1/4)
    rwa [← Real.rpow_natCast (D:ℝ) 4,← Real.rpow_mul (by positivity),show (↑(4:ℕ):ℝ)*(1/4)=1 by norm_num,Real.rpow_one] at hh
  have hterm3 : (D:ℝ) * (2*L^2+2*Real.sqrt Y*L) ≤ 4*err := by
    have hrt : (1:ℝ) ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hYone
    have hpoly : 2*L^2+2*Real.sqrt Y*L ≤ 4*Real.sqrt Y*L^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hrt) (sq_nonneg L),
        mul_nonneg (Real.sqrt_nonneg (Y:ℝ)) (show 0 ≤ L^2-L by nlinarith)]
    dsimp [err]; rw [mul_div_assoc',le_div_iff₀ (pow_pos hLpos A)]
    calc
      _ ≤ ((Y:ℝ)^(1/4:ℝ) * (4*Real.sqrt Y * L^2)) * L^A := by gcongr
      _ = 4*((Y:ℝ)^(1/4:ℝ)*(Y:ℝ)^(1/2:ℝ))*L^(A+2) := by rw [Real.sqrt_eq_rpow,pow_add]; ring
      _ ≤ 4*((Y:ℝ)^(1/4:ℝ)*(Y:ℝ)^(1/2:ℝ))*(Y:ℝ)^(1/4:ℝ) := by gcongr
      _ = _ := by rw [←Real.rpow_add hYpos]; rw [mul_assoc,←Real.rpow_add hYpos]; norm_num
  change _ ≤ _ at e
  calc
    _ ≤ _ := e
    _ ≤ 10*err + 3256*err + 4*err := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = _ := by dsimp [err,L]; ring

/-- Given the classical small-conductor estimates, a fixed-factor, variable-residue and
independently maximal endpoint Bombieri--Vinogradov bound to a small power level. -/
theorem eventual_bvt_theta (hsw : SmallPrefixes) (A:ℕ) : ∀ᶠ Y:ℕ in atTop,
    ∀ v D:ℕ, 0 < v → 2 ≤ v*D → (v*D)^13 ≤ Y → ∀ a : (d:ℕ) → (ZMod (v*d))ˣ,
      ∀t:ℕ→ℕ, (∀d,t d≤Y) →
        (∑ d ∈ Icc 1 D, |APtheta (v*d) (a d) (t d) - (t d:ℝ)/(v*d).totient|) ≤
           (Y:ℝ) / (logWeight Y)^A := by
  filter_upwards [eventual_bvt_constant hsw (A+1), weight_large.eventually_ge_atTop (3270:ℝ)]
    with Y hb hY v D hv hD hs a t ht
  refine (hb v D hv hD hs a t ht).trans ?_
  have hp : 0 < logWeight Y := by linarith
  rw [pow_succ,div_le_div_iff₀ (mul_pos (pow_pos hp _) hp) (pow_pos hp _)]
  nlinarith [mul_nonneg (show 0 ≤ (Y:ℝ) * logWeight Y^A by positivity) (sub_nonneg.mpr hY)]

end
end BVProgressions30
