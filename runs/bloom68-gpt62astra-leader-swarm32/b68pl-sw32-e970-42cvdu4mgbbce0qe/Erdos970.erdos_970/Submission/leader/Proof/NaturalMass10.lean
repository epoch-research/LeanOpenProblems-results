import Submission.Proof.NaturalIE10
import Submission.Proof.DivHarm10
import Submission.Proof.GammaMertens10

/-!
# Sharp small-prime-rough harmonic mass on macroscopic integer arms

The inclusion–exclusion polynomial need not be truncated. At a subset product
`d`, the reciprocal mass error in `(X,Y]` is `≪_δ X⁻ᵟ d⁻¹⁺ᵟ`. The sum of all
errors is therefore an Euler product. Its growth is dominated by a *power* of
`X`, with room to spare when the prime cutoff is polylogarithmic in `X`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Long10
open Finset Filter Topology Erdos970.Third10

/-- Real interval `(X,Y]`, avoiding every prime in the given palette. -/
noncomputable def rough (P : Finset ℕ) (X Y : ℝ) :=
  (Ioc ⌊X⌋₊ ⌊Y⌋₊).filter fun n ↦ ∀ p ∈ P, ¬p ∣ n

/-- A crude but useful bound on the *full* Rankin error product. -/
theorem euler_error (P : Finset ℕ) {W δ : ℝ} (hW : 1 ≤ W)
    (hP : ∀ p∈P, 0 < p ∧ (p:ℝ) ≤ W) (hδ : 0 ≤ δ) :
    (∏ p∈P, (1+(p:ℝ)^(-1+δ))) ≤ Real.exp (W^δ*(1+Real.log W)) := by
  have hmax : (∑ p∈P, (p:ℝ)⁻¹) ≤ 1+Real.log W := by
    calc
      _ ≤ ∑ p∈Icc 1 ⌊W⌋₊, (p:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg
        (fun p hp ↦ mem_Icc.mpr ⟨(hP p hp).1,(Nat.le_floor_iff (by linarith)).mpr (hP p hp).2⟩)
        (fun p _ _ ↦ by positivity)
      _ = (harmonic ⌊W⌋₊ : ℝ) := by simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      _ ≤ 1+Real.log ⌊W⌋₊ := harmonic_le_one_add_log _
      _ ≤ _ := add_le_add_right (Real.log_le_log (by exact_mod_cast (Nat.floor_pos.mpr hW)) (Nat.floor_le (by linarith))) _
  calc
    _ ≤ ∏ p∈P, Real.exp ((p:ℝ)^(-1+δ)) := by
      apply prod_le_prod (fun _ _ ↦ by positivity)
      intro p hp; rw [add_comm]; exact Real.add_one_le_exp _
    _ = Real.exp (∑ p∈P, (p:ℝ)^(-1+δ)) := by rw [Real.exp_sum]
    _ ≤ Real.exp (∑ p∈P, W^δ*(p:ℝ)⁻¹) := by
      apply Real.exp_le_exp.mpr; apply sum_le_sum
      intro p hp
      rw [add_comm,←sub_eq_add_neg,Real.rpow_sub_one (by exact_mod_cast (hP p hp).1.ne'), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) (hP p hp).2 hδ) (by positivity)
    _ ≤ _ := by rw [←mul_sum]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmax (by positivity))

/-- Exact full-model estimate with a completely explicit error, for arbitrary
real endpoints and an arbitrary finite subset of the sieving primes. -/
theorem long_harmonic (P : Finset ℕ) {X Y W δ : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hW : 1 ≤ W) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hP : ∀ p∈P, Nat.Prime p ∧ (p:ℝ)≤W) :
    |(∑ n ∈ rough P X Y, (n:ℝ)⁻¹) - Real.log (Y/X)*(∏ p∈P, (1-(p:ℝ)⁻¹))| ≤
    (10/δ)*X^(-δ)*Real.exp (W^δ*(1+Real.log W)) := by
  apply le_trans (rough_compare P (Ioc ⌊X⌋₊ ⌊Y⌋₊) (fun p hp ↦ (hP p hp).1)
    (fun n ↦ (n:ℝ)⁻¹) (Real.log (Y/X)) ((10/δ)*X^(-δ)) δ ?_) ?_
  · intro s hs
    exact multiple_harmonic hX hXY (prod_pos fun p hp ↦ (hP p (mem_powerset.mp hs hp)).1.pos) hδ hδ₁
  · exact mul_le_mul_of_nonneg_left (euler_error _ hW (fun p hp ↦ ⟨(hP p hp).1.pos,(hP p hp).2⟩) hδ.le) (by positivity)

/-- Relative discrepancy on natural multiples, without using partial summation. -/
theorem multiple_count {X Y : ℝ} {d : ℕ} {δ : ℝ} (hX : 0 ≤ X) (hY : 0 < Y)
    (hXY : X ≤ Y) (hd : 0 < d) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    |(((Ioc ⌊X⌋₊ ⌊Y⌋₊).filter (fun n ↦ d ∣ n)).card:ℝ) - (Y-X)/(d:ℝ)| ≤
    Y^(1-δ)*(d:ℝ)^(-1+δ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hXd := div_nonneg hX hd'.le
  have hYd := div_pos hY hd'
  have hXYd := div_le_div_of_nonneg_right hXY hd'.le
  have hset : (Ioc ⌊X⌋₊ ⌊Y⌋₊).filter (d∣·) =
      (Ioc (⌊X⌋₊/d) (⌊Y⌋₊/d)).image (fun m ↦ m*d) := by
    ext n
    simp only [mem_filter,mem_image,mem_Ioc,Nat.div_lt_iff_lt_mul hd,Nat.le_div_iff_mul_le hd]
    constructor
    · rintro ⟨hn,hdvd⟩
      exact ⟨n/d,by simpa only [Nat.div_mul_cancel hdvd] using hn,Nat.div_mul_cancel hdvd⟩
    · rintro ⟨m,hm,rfl⟩; exact ⟨hm,Nat.dvd_mul_left d m⟩
  rw [hset,card_image_of_injective _ (fun _ _ h ↦ Nat.mul_right_cancel hd h),Nat.card_Ioc,
    ←Nat.floor_div_natCast,←Nat.floor_div_natCast,Nat.cast_sub (Nat.floor_mono hXYd),sub_div]
  have he : (Y/(d:ℝ))^(1-δ) = Y^(1-δ)*(d:ℝ)^(-1+δ) := by
    rw [Real.div_rpow hY.le hd'.le,show -1+δ = -(1-δ) by ring, Real.rpow_neg hd'.le,div_eq_mul_inv]
  rw [←he]
  by_cases h : 1 ≤ Y/(d:ℝ)
  · apply le_trans _ (Real.one_le_rpow h (by linarith))
    exact abs_le.mpr ⟨by linarith [Nat.floor_le hXd,Nat.lt_floor_add_one (Y/(d:ℝ))],
      by linarith [Nat.floor_le hYd.le,Nat.lt_floor_add_one (X/(d:ℝ))]⟩
  · have h' := lt_of_not_ge h
    rw [Nat.floor_eq_zero.mpr h',Nat.floor_eq_zero.mpr (hXYd.trans_lt h'),Nat.cast_zero,sub_zero,zero_sub,abs_neg,abs_of_nonneg (sub_nonneg.mpr hXYd)]
    exact (sub_le_self _ hXd).trans (Real.self_le_rpow_of_le_one hYd.le h'.le (by linarith))

/-- Natural integer counts on `(X,Y]`, with the same Rankin error product. -/
theorem long_count (P : Finset ℕ) {X Y W δ : ℝ} (hX : 0 ≤ X) (hY : 0 < Y) (hXY : X ≤ Y)
    (hW : 1 ≤ W) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hP : ∀ p∈P,Nat.Prime p ∧ (p:ℝ)≤W) :
    |((rough P X Y).card:ℝ) - (Y-X)*(∏ p∈P, (1-(p:ℝ)⁻¹))| ≤
    Y^(1-δ)*Real.exp (W^δ*(1+Real.log W)) := by
  have h := rough_compare P (Ioc ⌊X⌋₊ ⌊Y⌋₊) (fun p hp ↦ (hP p hp).1) (fun _ ↦ (1:ℝ))
    (Y-X) (Y^(1-δ)) δ (by
      intro s hs
      have hd : 0 < ∏ p ∈ s, p := prod_pos fun p hp ↦ (hP p (mem_powerset.mp hs hp)).1.pos
      simpa using multiple_count hX hY hXY hd hδ.le hδ₁)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (euler_error _ hW (fun p hp ↦ ⟨(hP p hp).1.pos,(hP p hp).2⟩) hδ.le)
    (by positivity))

/-- Mertens' third theorem, with real prime cutoff and exact density constant. -/
theorem real_volume_limit : Tendsto (fun W:ℝ ↦ fullV ⌊W⌋₊ * Real.log W) atTop
    (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  obtain ⟨C,_,h⟩ := massAt_gamma
  have hf : Tendsto (fun W:ℝ ↦ massAt W-Real.log (Real.log W)-Real.eulerMascheroniConstant)
      atTop (𝓝 0) := (tendsto_zero_iff_abs_tendsto_zero _).mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((eventually_ge_atTop (4:ℝ)).mono fun W hW ↦ h W hW) (Real.tendsto_log_atTop.const_div_atTop _)
  have he := Real.continuous_exp.tendsto _ |>.comp (hf.neg.sub_const Real.eulerMascheroniConstant)
  simp only [neg_zero,zero_sub] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop (4:ℝ)] with W hW
  have hW' : 0 ≤ W := by linarith
  have hfloor : massAt ⌊W⌋₊ = massAt W := by
    rw [massAt_natSum _ (by positivity),massAt_natSum _ hW']
    simp
  change Real.exp (-(massAt W - Real.log (Real.log W) - Real.eulerMascheroniConstant) - Real.eulerMascheroniConstant) = _
  rw [show -(massAt W - Real.log (Real.log W) - Real.eulerMascheroniConstant) - Real.eulerMascheroniConstant =
    -massAt W + Real.log (Real.log W) by ring, ←hfloor, ←log_fullV, Real.exp_add,Real.exp_log (fullV_pos _),
    Real.exp_log (Real.log_pos (by linarith))]

/-- Choose one Rankin exponent for any fixed polylogarithmic cutoff range. -/
theorem polylog_level {e : ℝ} (he : 0 < e) : ∃ δ > (0:ℝ), δ ≤ 1 ∧
    ∀ᶠ (W:ℝ) in atTop, W^δ*(1+Real.log W) ≤ δ/2 * W^e := by
  let δ : ℝ := min 1 (e/4)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd' : δ ≤ 1 := min_le_left ..
  have hde : δ ≤ e/4 := min_le_right ..
  have ht : 0 < e - (δ+δ) := by linarith
  refine ⟨δ,hd,hd',?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop ht).eventually_ge_atTop ((1+1/δ)/(δ/2))] with W hW hbig
  have h₀ : 0 < W := by linarith
  have hpow : 1 ≤ W^δ := Real.one_le_rpow hW hd.le
  have h' := Real.log_le_rpow_div h₀.le hd
  have hbig' : 1 + 1/δ ≤ (δ/2)*W^(e-(δ+δ)) := by
    simpa [mul_comm] using (div_le_iff₀ (by positivity : 0<δ/2)).mp hbig
  calc
    W^δ * (1+Real.log W) ≤ W^δ * (W^δ + W^δ/δ) :=
      mul_le_mul_of_nonneg_left (add_le_add hpow h') (by positivity)
    _ = (1 + 1/δ)*W^(δ+δ) := by rw [Real.rpow_add h₀]; ring
    _ ≤ ((δ/2)*W^(e-(δ+δ)))*W^(δ+δ) := mul_le_mul_of_nonneg_right hbig' (by positivity)
    _ = _ := by rw [mul_assoc,←Real.rpow_add h₀,sub_add_cancel]

private lemma pp (W : ℝ) (hW : 0 ≤ W) : ∀ p∈⌊W⌋₊.primesLE, Nat.Prime p ∧ (p:ℝ)≤W := by
  intro p hp; obtain ⟨hm,hp⟩ := Nat.mem_primesLE.mp hp
  exact ⟨hp,(Nat.le_floor_iff hW).mp hm⟩

/-- For any fixed `e>0`, all sufficiently large cutoffs `W`, and simultaneously
on *all* intervals with `log X ≥ Wᵉ`, the reciprocal mass has the indicated
explicit power error about the Euler-product main term. -/
theorem polylog_harmonic {e : ℝ} (he : 0 < e) : ∃ δ > (0:ℝ), δ ≤ 1 ∧
    ∀ᶠ W : ℝ in atTop, ∀ (X Y : ℝ), 1 ≤ X → X ≤ Y → W^e ≤ Real.log X →
      |(∑ n∈rough ⌊W⌋₊.primesLE X Y, (n:ℝ)⁻¹) - Real.log (Y/X)*fullV ⌊W⌋₊| ≤
        (10/δ) * X^(-(δ/2)) := by
  obtain ⟨δ,hδ,hδ',hW⟩ := polylog_level he
  refine ⟨δ,hδ,hδ',?_⟩
  filter_upwards [hW,eventually_ge_atTop (1:ℝ)] with W h hW
  intro X Y hX hXY hs
  have hX' : 0<X := by linarith
  have h' := h.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have h'' : Real.exp (W^δ*(1+Real.log W)) ≤ X^(δ/2) := by
    rw [Real.rpow_def_of_pos hX',mul_comm (Real.log X)]
    exact Real.exp_le_exp.mpr h'
  calc
    _ ≤ _ := long_harmonic _ hX hXY hW hδ hδ' (pp W (by linarith))
    _ ≤ (10/δ)*X^(-δ)*X^(δ/2) := mul_le_mul_of_nonneg_left h'' (by positivity)
    _ = _ := by rw [mul_assoc,←Real.rpow_add hX',show -δ+δ/2= -(δ/2) by ring]

/-- The sharp Mertens-normalized slope of the large arm, uniformly in its
location and in both endpoints. The error is `η` times one plus the width in
`log W` units, so it is uniform on *any* fixed fine mesh. -/
theorem sharp_arm {e η : ℝ} (he : 0 < e) (hη : 0 < η) :
    ∀ᶠ W : ℝ in atTop, ∀ (X Y : ℝ), 1 ≤ X → X ≤ Y → W^e ≤ Real.log X →
      |(∑ n∈rough ⌊W⌋₊.primesLE X Y, (n:ℝ)⁻¹) -
        Real.exp (-Real.eulerMascheroniConstant) * (Real.log (Y/X)/Real.log W)| ≤
      η*(1+Real.log (Y/X)/Real.log W) := by
  let r := Real.exp (-Real.eulerMascheroniConstant)
  obtain ⟨δ,hδ,_,h⟩ := polylog_harmonic he
  have hp := (tendsto_rpow_neg_atTop (by positivity : 0<δ/2)).const_mul (10/δ)
  simp only [mul_zero] at hp
  have hsize := (hp.eventually (gt_mem_nhds hη))
  have hw := Metric.tendsto_nhds.mp real_volume_limit η hη
  have hS := ((Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop he))).eventually hsize
  filter_upwards [h,hw,hS,eventually_ge_atTop (2:ℝ)] with W h hv hS hW
  intro X Y hX hXY hs
  have h1 := h X Y hX hXY hs
  have hlg : 0 < Real.log W := Real.log_pos (by linarith)
  have hv' : |fullV ⌊W⌋₊ * Real.log W - r| ≤ η := by simpa [Real.dist_eq,r] using hv.le
  have hX' : 0<X := by linarith
  have hbase : Real.exp (W^e) ≤ X := by simpa [Real.exp_log hX'] using Real.exp_le_exp.mpr hs
  have hV : (10/δ)*X^(-(δ/2)) ≤ η := le_trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hbase (by linarith)) (by positivity)) hS.le
  have hk : 0 ≤ Real.log (Y/X)/Real.log W := div_nonneg
    (Real.log_nonneg ((one_le_div hX').mpr hXY)) hlg.le
  calc
    _ ≤ _ := abs_sub_le _ (Real.log (Y/X)*fullV ⌊W⌋₊) _
    _ ≤ η + |fullV ⌊W⌋₊ * Real.log W-r| * (Real.log (Y/X)/Real.log W) := by
      refine add_le_add (h1.trans hV) (le_of_eq ?_)
      rw [←abs_of_nonneg hk, ←abs_mul, abs_of_nonneg hk]
      congr 1
      field_simp [r,hlg.ne']
      rfl
    _ ≤ η + η * (Real.log (Y/X)/Real.log W) := add_le_add_right (mul_le_mul_of_nonneg_right hv' hk) _
    _ = _ := by ring

/-- The pointwise `d/φ(d)` factor left by a squarefree Selberg coefficient is
uniformly close to 1, even if the upper cutoff is exponentially large in `W`. -/
theorem totient_ratio {d : ℕ} {W : ℝ} (hW : 2 ≤ W) (hd : Squarefree d)
    (hrough : ∀ p∈d.primeFactors, W < (p:ℝ)) (hsize : Real.log d ≤ W) :
    (d:ℝ)/d.totient ≤ Real.exp (2/Real.log W) := by
  have hd' : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hpr {p:ℕ} (hp : p∈d.primeFactors) : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have htot : (d.totient:ℝ) = ∏ p∈d.primeFactors, ((p:ℝ)-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul d,Nat.prod_primeFactors_of_squarefree hd,
      Nat.div_self hd',one_mul,Nat.cast_prod]
    refine prod_congr rfl fun p hp ↦ ?_
    rw [Nat.cast_sub (hpr hp).one_le,Nat.cast_one]
  have hprod : (∏ p∈d.primeFactors, (p:ℝ)) = d := by
    rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hd]
  have hconv : (∑ p∈d.primeFactors, Real.log p) = Real.log d := by
    rw [←Real.log_prod (s:=d.primeFactors) (f:=fun p:ℕ ↦ (p:ℝ)) (fun p hp ↦ (by exact_mod_cast (hpr hp).ne_zero : (p:ℝ)≠0)),hprod]
  have hs : d.primeFactors.card * Real.log W ≤ Real.log d := by
    rw [←hconv]
    calc
      _ = ∑ _∈d.primeFactors, Real.log W := by simp
      _ ≤ _ := sum_le_sum fun p hp ↦ Real.log_le_log (by linarith) (hrough p hp).le
  have ha : 0 < W-1 := by linarith
  have hL : 0 < Real.log W := Real.log_pos (by linarith)
  calc
    _ = ∏ p∈d.primeFactors, (p:ℝ)/((p:ℝ)-1) := by rw [prod_div_distrib,hprod,htot]
    _ ≤ ∏ _∈d.primeFactors, Real.exp (1/(W-1)) := by
      apply prod_le_prod (fun p hp ↦ div_nonneg (Nat.cast_nonneg _) (by linarith [hrough p hp]))
      intro p hp
      have h₁ : 0 < (p:ℝ)-1 := by linarith [hrough p hp]
      calc
        _ = 1/((p:ℝ)-1)+1 := by field_simp; ring
        _ ≤ 1/(W-1)+1 := by gcongr; exact (hrough p hp).le
        _ ≤ _ := Real.add_one_le_exp _
    _ ≤ _ := by
      rw [←Real.exp_sum,sum_const,nsmul_eq_mul,mul_one_div,Real.exp_le_exp,div_le_div_iff₀ ha hL]
      linarith

/-- A `W=wᴮ`-rough arm in a bin of width `τ` in `log w` units has reciprocal
mass at most `e⁻ᵞ τ / B + η`. Lower endpoint open, upper endpoint closed,
both arbitrary reals; the prime cutoff grows as `w→∞`. -/
theorem power_bin {e B τ η : ℝ} (he : 0 < e) (hB : 0 < B) (ht : 0 ≤ τ) (hη : 0 < η) :
    ∀ᶠ w : ℝ in atTop, ∀ (X Y : ℝ), 1 ≤ X → X ≤ Y → w^e ≤ Real.log X →
      Real.log (Y/X) ≤ τ*Real.log w →
      (∑ n∈rough ⌊w^B⌋₊.primesLE X Y,(n:ℝ)⁻¹) ≤ Real.exp (-Real.eulerMascheroniConstant)*τ/B + η := by
  let k := τ/B
  have hk : 0 ≤ k := div_nonneg ht hB.le
  have hk' : 0 < 1+k := by linarith
  have hε := div_pos hη hk'
  have hb := (tendsto_rpow_atTop hB).eventually (sharp_arm (div_pos he hB) hε)
  filter_upwards [hb,eventually_ge_atTop (2:ℝ)] with w hw hw2
  intro X Y hX hXY hs hwidth
  have hw0 : 0 < w := by linarith
  have hlg : 0 < Real.log w := Real.log_pos (by linarith)
  have hws : (w^B)^(e/B) ≤ Real.log X := by
    rwa [←Real.rpow_mul hw0.le, mul_div_cancel₀ e hB.ne']
  have h := (abs_le.mp (hw X Y hX hXY hws)).2
  have hlog := Real.log_rpow hw0 B
  let u := Real.log (Y/X)/Real.log (w^B)
  have hu : u ≤ k := by
    dsimp [u,k]; rw [hlog,div_le_div_iff₀ (by positivity) hB]
    nlinarith [mul_le_mul_of_nonneg_right hwidth hB.le]
  change _ - Real.exp _ * u ≤ _*(1+u) at h
  apply le_trans ((sub_le_iff_le_add').mp h)
  calc
    _ ≤ Real.exp (-Real.eulerMascheroniConstant)*k + (η/(1+k))*(1+k) := by gcongr
    _ = _ := by rw [div_mul_cancel₀ η hk'.ne']; dsimp [k]; ring

#print axioms sharp_arm
#print axioms power_bin
#print axioms totient_ratio
/-- Same sharp bin bound for reciprocal *totients* on any selected squarefree
subfamily, provided `log Y ≤ W`. This allows optional coprimality constraints
or a forbidden large-prime palette on the arm at no cost to the upper bound. -/
theorem power_phi_bin {e B τ η : ℝ} (he : 0 < e) (hB : 0 < B) (ht : 0 ≤ τ) (hη : 0 < η) :
    ∀ᶠ w : ℝ in atTop, ∀ (X Y : ℝ), 1 ≤ X → X ≤ Y → w^e ≤ Real.log X →
      Real.log (Y/X) ≤ τ*Real.log w → Real.log Y ≤ w^B →
      ∀ S : Finset ℕ, (∀ n∈S, Squarefree n ∧ X<(n:ℝ) ∧ (n:ℝ)≤Y ∧
        ∀ p∈n.primeFactors, w^B < (p:ℝ)) →
      (∑ n∈S,(n.totient:ℝ)⁻¹) ≤ Real.exp (-Real.eulerMascheroniConstant)*τ/B + η := by
  let a := Real.exp (-Real.eulerMascheroniConstant)*τ/B
  have hhalf : 0 < η/2 := by positivity
  have hb := power_bin he hB ht hhalf
  have hlog := Real.tendsto_log_atTop.comp (tendsto_rpow_atTop hB)
  have htend : Tendsto (fun w:ℝ ↦ Real.exp (2/Real.log (w^B))*(a+η/2)) atTop (𝓝 (a+η/2)) := by
    simpa using ((Real.continuous_exp.tendsto 0).comp (hlog.const_div_atTop 2)).mul_const (a+η/2)
  filter_upwards [hb,(tendsto_rpow_atTop hB).eventually_ge_atTop 2,
    htend.eventually (gt_mem_nhds (by linarith : a+η/2 < a+η))] with w hw hw' hrate
  intro X Y hX hXY hs hxy hu S hS
  let W := w^B
  have hsub : S ⊆ rough ⌊W⌋₊.primesLE X Y := by
    intro n hn
    obtain ⟨hsf,hx,hy,hr⟩ := hS n hn
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hx,(Nat.le_floor_iff (by linarith)).mpr hy⟩,?_⟩
    intro p hp hpn
    obtain ⟨hP,hpW⟩ := pp W (by linarith [show 2≤W from hw']) p hp
    exact (not_lt_of_ge hpW) (hr p (Nat.mem_primeFactors.mpr ⟨hP,hpn,hsf.ne_zero⟩))
  calc
    _ ≤ ∑ n∈S, Real.exp (2/Real.log W)*(n:ℝ)⁻¹ := by
      refine sum_le_sum fun n hn ↦ ?_
      obtain ⟨hsf,hx,hy,hr⟩ := hS n hn
      have hn0 : (0:ℝ)<n := by linarith
      have hphi := totient_ratio hw' hsf hr ((Real.log_le_log hn0 hy).trans hu)
      calc
        _ = ((n:ℝ)/n.totient)*(n:ℝ)⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hphi (by positivity)
    _ = Real.exp (2/Real.log W)*(∑ n∈S, (n:ℝ)⁻¹) := (mul_sum ..).symm
    _ ≤ Real.exp (2/Real.log W)*(∑ n∈rough ⌊W⌋₊.primesLE X Y, (n:ℝ)⁻¹) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)) (Real.exp_pos _).le
    _ ≤ Real.exp (2/Real.log W)*(a+η/2) := mul_le_mul_of_nonneg_left (hw X Y hX hXY hs hxy) (Real.exp_pos _).le
    _ ≤ _ := hrate.le

#print axioms power_phi_bin
end Erdos970.Long10
