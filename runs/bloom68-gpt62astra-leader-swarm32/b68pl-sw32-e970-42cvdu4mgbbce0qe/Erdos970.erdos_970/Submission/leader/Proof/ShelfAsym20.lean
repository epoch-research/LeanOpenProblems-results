import Submission.Proof.Broad20

/-! A positive-density pair of matched macroscopic prime shelves contributes an
arbitrarily prescribed secondary main term to an extended Selberg support. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Shell20
open Finset Filter Asymptotics
noncomputable section

/-- Fixed-width, positive harmonic matched shelves at two scales. -/
def Shelves (A Q E : Finset ℕ) (Y al ah ql qh ηA ηQ : ℝ) : Prop :=
  (∀ p∈A∪Q, Nat.Prime p ∧ p∉E) ∧ (∀ p∈A, Y^al ≤ p ∧ (p:ℝ)≤Y^ah) ∧
  (∀ p∈Q, Y^ql ≤ p ∧ (p:ℝ)≤Y^qh) ∧ (ηA ≤ ∑ p∈A,(p:ℝ)⁻¹) ∧ (ηQ ≤ ∑ p∈Q,(p:ℝ)⁻¹)

lemma gain_eventually {al ah ql qh ξ ηA ηQ : ℝ} (hξ : 0<ξ) (hξ' : ξ≤1/8)
    (hal : 0<al) (hah : ah≤1/4) (hql : 0<ql) (hqh : qh≤ξ/20) (hs : qh<al)
    (hηA : 0<ηA) (hηQ : 0<ηQ) : ∃ u>0, ∃ c>0, ∀ᶠ Y : ℝ in atTop,
    ∀ (A Q E : Finset ℕ) (R U V : ℕ), Shelves A Q E Y al ah ql qh ηA ηQ →
      Y^(1/2-ξ/4) ≤ R → Y^(3*ξ/4) ≤ U → U≤R → 2*V≤Y^(1/2+ξ/10) →
      ∃ A' ⊆ A, u ≤ ∑ p∈A',(p:ℝ)⁻¹ ∧ ∀n:ℕ, 2^n*R≤V → n*c ≤ totMass (extra R V A' E U) := by
  let k := ⌈1/ql⌉₊
  let K := ⌈8*(k+1)/ξ⌉₊
  let u : ℝ := min (1/(400*(k+1))) (min (ηA/(K+1)) (ηQ/((K+1)*(2*(k+1)))))
  have hk' := Nat.le_ceil (1/ql)
  have hk : 1≤(k:ℝ)*ql := (div_le_iff₀ hql).mp hk'
  have hK : 0<K := Nat.ceil_pos.mpr (by positivity)
  have mesh := Nat.le_ceil (8*((k:ℝ)+1)/ξ)
  have hmesh : (k+1)/(K:ℝ) ≤ ξ/8 := (div_le_iff₀ (by positivity)).mpr (by linarith [(div_le_iff₀ hξ).mp mesh])
  have hu : 0<(u:ℝ) := by dsimp [u]; positivity
  have hsmall : (k+1)*(2*u) ≤ 1/200 := by
    have h : u≤1/(400*(k+1)) := min_le_left ..
    linarith [(le_div_iff₀ (by positivity)).mp h]
  have hsa : (K+1)*u ≤ ηA := by
    have h : u≤ηA/(K+1) := (min_le_right ..).trans (min_le_left ..)
    linarith [(le_div_iff₀ (by positivity)).mp h]
  have hsq : (K+1)*(2*(k+1)*u) ≤ ηQ := by
    have h : u≤ ηQ/((K+1)*(2*(k+1))) := (min_le_right ..).trans (min_le_right ..)
    linarith [(le_div_iff₀ (by positivity)).mp h]
  refine ⟨u,hu,u^(k+1)/160,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), (tendsto_rpow_atTop (lt_min hal hql)).eventually_ge_atTop u⁻¹] with Y hY hU
  intro A Q E R U V h hr hU' huR hv
  have hatom : (Y^min al ql)⁻¹≤u := by simpa using inv_anti₀ (inv_pos.mpr hu) hU
  exact broad_gain A Q E hY hξ hξ' hql hqh hs hah hk hK hmesh hu hatom hsmall hr hU' huR hv h.1 h.2.1 h.2.2.1
    (hsa.trans h.2.2.2.1) (hsq.trans h.2.2.2.2)

private lemma floorgap {a b : ℝ} (ha : 0≤a) (hb : a<b) :
    ∀ᶠ Y : ℝ in atTop, Y^a ≤ (⌊Y^b⌋₊ : ℝ) := by
  filter_upwards [eventually_gt_atTop (1:ℝ), (tendsto_rpow_atTop (sub_pos.mpr hb)).eventually_ge_atTop 2] with Y hY hx
  have hy := zero_lt_one.trans hY
  have h1 : 1≤Y^a := Real.one_le_rpow hY.le ha
  have h2 : Y^a *2 ≤ Y^b := by
    calc
      _ ≤ Y^a*Y^(b-a) := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hy.le _)
      _ = _ := by rw [←Real.rpow_add hy]; ring_nf
  linarith [Nat.lt_floor_add_one (Y^b)]

/-- Local extra orthogonal-model mass at a square-root radius. Under two broad
matched-prime shelves, the coefficient of `log log Y` can be made arbitrarily large by a
fixed logarithmic enlargement `B`, chosen *after* the shelf masses are known. -/
theorem support_gain {al ah ql qh ξ ηA ηQ : ℝ} (hξ : 0<ξ) (hξ' : ξ≤1/8)
    (hal : 0<al) (hah : ah≤1/4) (hql : 0<ql) (hqh : qh≤ξ/20) (hs : qh<al)
    (hηA : 0<ηA) (hηQ : 0<ηQ) : ∃ u>0, ∀ K : ℝ, 0<K → ∃ B > (0:ℝ), ∀ᶠ Y : ℝ in atTop,
    ∀ A Q E, Shelves A Q E Y al ah ql qh ηA ηQ →
      ∃ A' ⊆ A, u ≤ ∑ p∈A',(p:ℝ)⁻¹ ∧ K*Real.log (Real.log Y) ≤
        totMass (extra ⌊Y^(1/2:ℝ)⌋₊ ⌊Y^(1/2:ℝ) * (Real.log Y)^B⌋₊ A' E ⌊Y^ξ⌋₊) := by
  obtain ⟨u,hu,c,hc,hgain⟩ := gain_eventually hξ hξ' hal hah hql hqh hs hηA hηQ
  refine ⟨u,hu,fun K hK ↦ ?_⟩
  let b := (K+1)/c
  have hb : 0<b := by positivity
  let B := b*Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0<B := by positivity
  have hlim := (isLittleO_log_rpow_rpow_atTop B (s:=ξ/10) (by positivity)).bound (by norm_num : (0:ℝ)<1/2)
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),hgain,hlim, (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop c,
    floorgap (a:=1/2-ξ/4) (b:=1/2) (by linarith) (by linarith), floorgap (a:=3*ξ/4) (b:=ξ) (by positivity) (by linarith)] with Y hY hh hlog hll hr hu'
  intro A Q E hS
  have hy := zero_lt_one.trans hY
  have hl : 0<Real.log Y := Real.log_pos hY
  have hll' : c≤Real.log (Real.log Y) := hll
  let R := ⌊Y^(1/2:ℝ)⌋₊; let U := ⌊Y^ξ⌋₊; let V := ⌊Y^(1/2:ℝ) * (Real.log Y)^B⌋₊
  let n := ⌊b*Real.log (Real.log Y)⌋₊
  have hur : U≤R := Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hY.le (by linarith))
  have hV : 2*(V:ℝ)≤Y^(1/2+ξ/10) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl.le _), abs_of_nonneg (Real.rpow_nonneg hy.le _)] at hlog
    rw [Real.rpow_add hy]
    have : (V:ℝ) ≤ Y^(1/2:ℝ) * (Real.log Y)^B := Nat.floor_le (by positivity)
    calc
      _ ≤ (Y^(1/2:ℝ))*(2*(Real.log Y)^B) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨A',hA,hMass,hg⟩ := hh A Q E R U V hS hr hu' hur hV
  refine ⟨A',hA,hMass,le_trans ?_ (hg n ?_)⟩
  · have hupper : b*Real.log (Real.log Y)<(n:ℝ)+1 := Nat.lt_floor_add_one _
    have hlow := mul_lt_mul_of_pos_right hupper hc
    have hbc : b*c=K+1 := div_mul_cancel₀ _ hc.ne'
    calc
      _ ≤ (b*c)*Real.log (Real.log Y)-c := by rw [hbc]; linarith
      _ ≤ _ := by linarith
  · apply Nat.le_floor
    have hnle : (n:ℝ) ≤ b*Real.log (Real.log Y) := Nat.floor_le (mul_nonneg hb.le (hc.le.trans hll'))
    have hpow : (2:ℝ)^n ≤ (Real.log Y)^B := calc
      _ = (2:ℝ)^(n:ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2:ℝ)^(b*Real.log (Real.log Y)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hnle
      _ = _ := by rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos hl]; congr 1; dsimp [B]; ring
    push_cast
    rw [mul_comm (Y^(1/2:ℝ))]
    exact mul_le_mul hpow (Nat.floor_le (by positivity)) (by positivity) (by positivity)

end
end Erdos970.Shell20
