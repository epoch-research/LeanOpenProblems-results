import Submission.Proof.Twist11
import Submission.Proof.Principal7

/-! # The weak hybrid Euler bound at polylogarithmic height and conductor

The only deep input in this reduction is a subpower real-character bound at *one*,
not a hybrid zero-free region.  The other input is an upper bound on the principal
function with its pole separated.  Fixed log moments in the right half-plane are
bounded unconditionally using periodicity (`Twist11`).
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Hybrid11
noncomputable section
open Twist11 Complex Filter Finset Asymptotics
open scoped Asymptotics Topology

/-- Height point, with `L` denoting the log-size of the interval (positive). -/
def point (L y : ℝ) : ℂ := 1 + ((L⁻¹:ℝ):ℂ) + I * (y:ℂ)

@[simp] theorem point_re (L y : ℝ) : (point L y).re = 1+L⁻¹ := by simp [point]
@[simp] theorem point_im (L y : ℝ) : (point L y).im = y := by simp [point]
private theorem point_right {L : ℝ} (hL : 0<L) (y : ℝ) : 1<(point L y).re := by simp [inv_pos.2 hL]
private theorem point_dist {L : ℝ} (hL : 0<L) (y : ℝ) :
    ‖point L y - 1‖ ≤ L⁻¹ + |y| := by
  calc ‖point L y - 1‖ = ‖((L⁻¹:ℝ):ℂ) + I * (y:ℂ)‖ := by dsimp [point]; congr 1; ring
       _ ≤ _ := by simpa [abs_of_pos hL] using
                    norm_add_le (((L⁻¹:ℝ):ℂ)) (I * (y:ℂ))
private theorem point_norm {L : ℝ} (hL : 0<L) (y : ℝ) : ‖point L y‖ ≤ 1 + L⁻¹ + |y| := by
  have hn := norm_le_norm_sub_add (point L y) 1
  rw [norm_one] at hn
  linarith [point_dist hL y]

/-- Constants and fixed powers of logs are dominated by any positive power. -/
theorem polylog (A B : ℝ) (n : ℕ) (e : ℝ) (he : 0<e) (hA : 0≤A) (_hB : 0≤B) :
    ∀ᶠ L : ℝ in atTop, A*(Real.log L)^n+B ≤ L^e := by
  have ht := (isLittleO_log_rpow_rpow_atTop (n:ℝ) he).const_mul_left A
  have ha := ht.bound (show 0<(1/2:ℝ) by norm_num)
  have hb := (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (2*B))
  filter_upwards [ha,hb,eventually_ge_atTop (1:ℝ)] with L h₁ h₂ hL
  have h0 : 0≤L := by linarith
  simp only [Real.rpow_natCast, Real.norm_of_nonneg (mul_nonneg hA (pow_nonneg (Real.log_nonneg hL) _)),
      Real.norm_of_nonneg (Real.rpow_nonneg h0 e)] at h₁
  linarith

/-- The all-order form used in the log-moment convolution: heights and moduli of
fixed power of `L` have moments smaller than *any* positive power of `L`. -/
theorem moment_subpower (K j : ℕ) (e : ℝ) (he : 0<e) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      (q:ℝ)≤L^K → ∀ s : ℂ, 1<s.re → ‖s‖≤L^K → ‖moment (fun i ↦ χ (i:ZMod q)) j s‖≤L^e := by
  let A := (1+4*((K:ℝ)+2))^(j+1)
  let B := 12*(2*((j:ℝ)+1))^j
  have hh := polylog A B (j+1) e he (by dsimp [A]; positivity) (by dsimp [B]; positivity)
  filter_upwards [hh,eventually_ge_atTop (3:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with L h hL hlog
  intro q inst χ hχ hq s hs hds
  let M := ⌈L^K⌉₊+1
  have hL1 : 1≤L := by linarith
  have hL0 : 0<L := by linarith
  have hLK : 1≤L^K := one_le_pow₀ hL1
  have ha : L^K≤((⌈L^K⌉₊:ℕ):ℝ) := Nat.le_ceil _
  have hb : ((⌈L^K⌉₊:ℕ):ℝ)<L^K+1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : 1≤M := by dsimp [M]; omega
  have hsle : ‖s‖≤M := by dsimp [M]; push_cast; linarith
  have hqq : q≤⌈L^K⌉₊ := by exact_mod_cast hq.trans ha
  have hbd := char_moment χ hχ j hs h1 (Nat.add_le_add_right hqq 1) hsle
  apply hbd.trans
  have hM : (M:ℝ)≤L^(K+2) := by
    dsimp [M]; push_cast; rw [pow_add]
    nlinarith [sq_nonneg (L-3),mul_nonneg (sub_nonneg.2 hLK) (by nlinarith : 0≤L^2-1)]
  have hlM := Real.log_le_log (by exact_mod_cast h1 : 0<(M:ℝ)) hM
  rw [Real.log_pow] at hlM; push_cast at hlM
  calc _ ≤ (((1+4*((K:ℝ)+2))*(Real.log L))^(j+1))+B := by
           apply add_le_add _ le_rfl
           apply pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast h1 : 1≤(M:ℝ)); positivity)
           linarith
       _ = _ := by rw [mul_pow]
       _ ≤ _ := h

/-- The modulus-uniform pole upper-bound interface. This elementary upper bound is only
used at frequencies `0` and `2y`. -/
def PrincipalPole : Prop := ∀ K : ℕ, ∀ e : ℝ, 0<e → ∀ᶠ L : ℝ in atTop,
  ∀ (q : ℕ) [NeZero q], (q:ℝ)≤L^K → ∀ y : ℝ, |y|≤L^K →
    ‖DirichletCharacter.LFunctionTrivChar q (point L y)‖ ≤ L^e*(1+‖point L y - 1‖⁻¹)

/-- Siegel lower input on values of nonprincipal quadratic characters, including imprimitive ones. -/
def RealLower : Prop := ∀ e : ℝ, 0<e → ∃ c : ℝ, 0<c ∧
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 → χ^2=1 →
    c*(q:ℝ)^(-e)≤‖χ.LFunction 1‖

private theorem lower_subpower (hR : RealLower) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 → χ^2=1 →
      (q:ℝ)≤L^K → L^(-(1/5:ℝ))≤‖χ.LFunction 1‖ := by
  let e : ℝ := (1/10)/((K:ℝ)+1)
  have he : 0<e := by dsimp [e]; positivity
  obtain ⟨c,hc,hh⟩ := hR e he
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop (by norm_num : 0<(1/10:ℝ))).eventually
    (eventually_ge_atTop c⁻¹)] with L hL hcb
  intro q inst χ hχ hχ2 hq
  have hL0 : 0<L := by linarith
  have hq0 : 0<(q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ht : L^(-(1/10:ℝ))≤c := by
    rw [Real.rpow_neg hL0.le]
    exact (inv_le_comm₀ hc (by positivity)).mp hcb
  have hm : L^(-(1/10:ℝ))≤(q:ℝ)^(-e) := by
    calc _ ≤ L^((K:ℝ)*(-e)) := by
             apply Real.rpow_le_rpow_of_exponent_le hL
             dsimp [e]; rw [mul_neg,neg_le_neg_iff,←mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
         _ = _ := Real.rpow_natCast_mul hL0.le _ _
         _ ≤ _ := (Real.rpow_le_rpow_iff_of_neg (by positivity) hq0 (neg_lt_zero.mpr he)).mpr hq
  calc _ = L^(-(1/10:ℝ))*L^(-(1/10:ℝ)) := by rw [←Real.rpow_add hL0]; norm_num
       _ ≤ c*(q:ℝ)^(-e) := mul_le_mul ht hm (by positivity) hc.le
       _ ≤ _ := hh q χ hχ hχ2

/-- Half-strip Lipschitz estimate with one endpoint at the boundary: no analyticity
of the *absolutely summed* Dirichlet series on the boundary is required. -/
private lemma to_one (f : ℂ → ℂ) (hf : Differentiable ℂ f) {s : ℂ} {D : ℝ}
    (hs : 1<s.re) (hsM : ‖s‖≤4)
    (hD : ∀ z : ℂ, 1<z.re → ‖z‖≤4 → ‖deriv f z‖ ≤ D) :
    ‖f s-f 1‖≤D*‖s-1‖ := by
  let U := {w : ℂ | 1<w.re} ∩ Metric.closedBall 0 4
  have hc : Convex ℝ U := (convex_halfSpace_gt Complex.reLm.isLinear 1).inter (convex_closedBall 0 4)
  have hbound : ∀ x∈U, ∀ y∈U, ‖f y-f x‖≤D*‖y-x‖ := fun x hx y hy ↦
    hc.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hf z) (fun z hz ↦ hD z hz.1
      (by simpa [Metric.mem_closedBall] using hz.2)) hx hy
  have hy : s∈U := ⟨hs,by simpa [Metric.mem_closedBall] using hsM⟩
  let h : ℝ → ℂ := fun x ↦ 1+x
  have ht : Tendsto h (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hc : Continuous h := by dsimp [h]; fun_prop
    simpa [h] using hc.tendsto 0
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub ((hf.continuous.continuousAt.tendsto).comp ht)).norm)
      (tendsto_const_nhds.mul ((tendsto_const_nhds.sub ht).norm))
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht0 ht1
  apply hbound _ ⟨by simpa [h] using Set.mem_Ioi.1 ht0, ?_⟩ s hy
  rw [Metric.mem_closedBall, dist_zero_right]
  dsimp [h]
  rw [←ofReal_one,←ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by linarith [Set.mem_Ioi.1 ht0])]
  linarith [Set.mem_Iio.1 ht1]

/-- The function and its first derivative, uniformly over all nonprincipal characters. -/
theorem char_subpower (K : ℕ) (e : ℝ) (he : 0<e) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      (q:ℝ)≤L^K → ∀ s : ℂ, 1<s.re → ‖s‖≤L^K →
      ‖χ.LFunction s‖ ≤ L^e ∧ ‖deriv χ.LFunction s‖ ≤ L^e := by
  filter_upwards [moment_subpower K 0 e he,moment_subpower K 1 e he] with L h0 h1
  intro q inst χ hχ hq s hs hsM
  have hc : LSeries.abscissaOfAbsConv (fun i : ℕ ↦ χ (i:ZMod q)) < (s.re:EReal) := by
    apply lt_of_le_of_lt _ (EReal.coe_lt_coe_iff.mpr hs)
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    exact fun y hy ↦ χ.LSeriesSummable_of_one_lt_re (by simpa using hy)
  rw [χ.LFunction_eq_LSeries hs,χ.deriv_LFunction_eq_deriv_LSeries hs,LSeries_deriv hc,norm_neg]
  exact ⟨h0 q χ hχ hq s hs hsM,h1 q χ hχ hq s hs hsM⟩

private lemma absorb {L x y r : ℝ} (hL : 0<L) (h2 : 2≤L^(1/1000:ℝ))
    (hx : x≤L^(r-1/1000)) (hy : y≤L^(r-1/1000)) : x+y≤L^r := by
  calc _ ≤ 2*L^(r-1/1000) := by linarith
       _ ≤ L^(1/1000:ℝ)*L^(r-1/1000) := mul_le_mul_of_nonneg_right h2 (by positivity)
       _ = _ := by rw [←Real.rpow_add hL]; congr 1; ring

private lemma euler_fourth (L y : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hL : 1≤L)
    (h0 : ‖DirichletCharacter.LFunctionTrivChar q (point L 0)‖≤L^(101/100:ℝ))
    (h2 : ‖(χ^2).LFunction (point L (2*y))‖≤L^(51/100:ℝ)) :
    ‖(χ.LFunction (point L y))⁻¹‖≤L^(9/10:ℝ) := by
  have hpos : 0<L := by linarith
  have h := χ.norm_LFunction_product_ge_one (inv_pos.2 hpos) y
  have hz0 : point L 0 = 1+((L⁻¹:ℝ):ℂ) := by simp [point]
  have hz2 : point L (2*y) = 1+((L⁻¹:ℝ):ℂ)+2*I*(y:ℂ) := by simp [point]; ring
  nth_rw 1 [←hz0] at h
  rw [←hz2] at h
  simp only [norm_mul,norm_pow] at h
  let u := ‖χ.LFunction (point L y)‖
  change 1≤ _*u^4*_ at h
  have hu : 0<u := lt_of_le_of_ne (norm_nonneg _) (fun h0 ↦ by rw [←h0] at h; norm_num at h)
  have h4 : 1≤(L^(9/10:ℝ)*u)^4 := by
    calc _ ≤ _ := h
         _ ≤ (L^(101/100:ℝ))^3*u^4*(L^(51/100:ℝ)) := by gcongr
         _ = L^((101/100:ℝ)*3+(51/100))*u^4 := by rw [Real.rpow_add hpos,←Real.rpow_mul_natCast hpos.le]; norm_num; ring
         _ ≤ L^((9/10:ℝ)*4)*u^4 := by gcongr; norm_num
         _ = _ := by rw [mul_pow,←Real.rpow_mul_natCast hpos.le]; norm_num
  rw [norm_inv]
  change u⁻¹≤L^(9/10:ℝ)
  exact (inv_le_iff_one_le_mul₀ hu).2 (le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity) (by simpa using h4))

/-- Weak hybrid reciprocal bound. Includes the principal character away from its pole.
For the principal character at the pole one can instead use the zeta residue directly.
All quantification over the polylogarithmic conductor and height is *inside* eventually. -/
theorem hybrid (hP : PrincipalPole) (hR : RealLower) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (q:ℝ)≤L^K → ∀ y : ℝ, |y|≤L^K → (χ≠1 ∨ L^(-(1/2:ℝ))≤|y|) →
      ‖(χ.LFunction (point L y))⁻¹‖≤L^(9/10:ℝ) := by
  have he : 0<(1/1000:ℝ) := by norm_num
  filter_upwards [hP (K+1) (1/1000) he, char_subpower (K+1) (1/1000) he,lower_subpower hR K,
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop 2),eventually_ge_atTop (4:ℝ)] with L hp hc hr h2 hL4
  intro q inst χ hq y hy hh
  have hL1 : 1≤L := by linarith
  have hL0 : 0<L := by linarith
  have hLK : 1≤L^K := one_le_pow₀ hL1
  have hLf : 4*L^K≤L^(K+1) := by rw [pow_succ]; nlinarith [mul_nonneg (sub_nonneg.2 hL4) (by positivity : 0≤L^K)]
  have hq' : (q:ℝ)≤L^(K+1) := by linarith
  have hcomp {a b : ℝ} (hab : a≤b) : L^a≤L^b := Real.rpow_le_rpow_of_exponent_le hL1 hab
  have hLi : L⁻¹≤1 := inv_le_one_of_one_le₀ hL1
  have hLi' : L⁻¹≤L^(-(1/2:ℝ)) := by simpa [Real.rpow_neg hL0.le] using hcomp (by norm_num : (-1:ℝ)≤-(1/2:ℝ))
  have hlow : L^(-(1/2:ℝ))≤1 := by simpa using hcomp (by norm_num : -(1/2:ℝ)≤0)
  by_cases hdark : χ^2=1 ∧ |y|<L^(-(1/2:ℝ))
  · have hχ : χ≠1 := hh.resolve_right (not_le_of_gt hdark.2)
    have h1 := hr q χ hχ hdark.1 hq
    have hder (z : ℂ) (hz : 1<z.re) (hzM : ‖z‖≤4) : ‖deriv χ.LFunction z‖≤L^(1/1000:ℝ) :=
      (hc q χ hχ hq' z hz (by linarith)).2
    have hh := to_one _ (DirichletCharacter.differentiable_LFunction hχ) (point_right hL0 y)
      (by linarith [point_norm hL0 y,hdark.2]) hder
    have hdist : ‖point L y - 1‖ ≤ L^(-(49/100:ℝ)) := (point_dist hL0 y).trans <| absorb hL0 h2
      (hLi'.trans <| hcomp (by norm_num)) (hdark.2.le.trans <| hcomp (by norm_num))
    have hpert : ‖χ.LFunction (point L y)-χ.LFunction 1‖ ≤ L^(-(48/100:ℝ)) := by
      apply hh.trans
      calc _ ≤ L^(1/1000:ℝ)*L^(-(49/100:ℝ)) := by gcongr
           _ = _ := (Real.rpow_add hL0 _ _).symm
           _ ≤ _ := hcomp (by norm_num)
    have habs := norm_sub_norm_le (χ.LFunction 1) (χ.LFunction (point L y))
    rw [norm_sub_rev] at habs
    have hsmall : L^(-(9/10:ℝ))+L^(-(48/100:ℝ))≤L^(-(1/5:ℝ)) :=
      absorb hL0 h2 (hcomp (by norm_num)) (hcomp (by norm_num))
    have hmain : L^(-(9/10:ℝ))≤‖χ.LFunction (point L y)‖ := by linarith
    rw [norm_inv]
    exact (inv_le_comm₀ (lt_of_lt_of_le (by positivity) hmain) (by positivity)).mpr
      (by simpa [Real.rpow_neg hL0.le] using hmain)
  · apply euler_fourth _ _ χ hL1
    · have h := hp q hq' 0 (by simp; positivity)
      have hd : ‖point L 0 - 1‖⁻¹=L := by simp [point,abs_of_pos hL0]
      rw [hd] at h
      have ha : 1+L≤L^(1005/1000:ℝ) := absorb hL0 h2 (by simpa using hcomp (by norm_num : (0:ℝ)≤1005/1000-1/1000))
           (by simpa using hcomp (by norm_num : (1:ℝ)≤1005/1000-1/1000))
      calc _ ≤ _ := h
           _ ≤ L^(1/1000:ℝ)*L^(1005/1000:ℝ) := by gcongr
           _ = _ := (Real.rpow_add hL0 _ _).symm
           _ ≤ _ := hcomp (by norm_num)
    · rcases ne_or_eq (χ^2) 1 with hχ2|hχ2
      · have hs := hc q (χ^2) hχ2 hq' (point L (2*y)) (point_right hL0 _) (by
          have hh := point_norm hL0 (2*y)
          rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
          linarith)
        exact hs.1.trans <| hcomp (by norm_num)
      have hylo : L^(-(1/2:ℝ))≤|y| := le_of_not_gt (fun h ↦ hdark ⟨hχ2,h⟩)
      rw [hχ2]
      have h := hp q hq' (2*y) (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
      have hb := Complex.abs_im_le_norm (point L (2*y)-1)
      simp only [sub_im,one_im,sub_zero,point_im,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
      have hdi : ‖point L (2*y)-1‖⁻¹≤L^(1/2:ℝ) := (inv_le_comm₀ (lt_of_lt_of_le (Real.rpow_pos_of_pos hL0 (-(1/2:ℝ))) (by linarith [abs_nonneg y]))
        (by positivity)).mpr (by rw [←Real.rpow_neg hL0.le]; linarith [abs_nonneg y])
      have ha : 1+‖point L (2*y)-1‖⁻¹≤L^(505/1000:ℝ) := absorb hL0 h2
        (by simpa using hcomp (by norm_num : (0:ℝ)≤505/1000-1/1000))
        (hdi.trans <| hcomp (by norm_num))
      calc _ ≤ _ := h
           _ ≤ L^(1/1000:ℝ)*L^(505/1000:ℝ) := by gcongr
           _ = _ := (Real.rpow_add hL0 _ _).symm
           _ ≤ _ := hcomp (by norm_num)

/-- The elementary principal upper bound is a theorem (the truncated Abel identity). -/
theorem principal : PrincipalPole := by
  intro K e he
  filter_upwards [Dir7.principal_eventually K e (Nat.cast_nonneg K) he] with L h
  intro q inst hq y hy
  have h' := h q (by simpa using hq) y (by simpa using hy)
  have hpt : point L y - 1 = 1/(L:ℂ)+I*y := by simp [point,one_div]; ring
  rw [hpt]
  simpa [point,one_div] using h'

/-- The full von Mangoldt transform, normalized by the log-size. One elementary
constant exponent works for *every* fixed polylogarithmic range. -/
theorem mangoldt (hR : RealLower) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      (q:ℝ)≤L^K → ∀ y : ℝ, |y|≤L^K →
      ‖LSeries (fun n : ℕ ↦ χ (n:ZMod q) * (ArithmeticFunction.vonMangoldt n:ℂ)) (point L y) / (L:ℂ)‖ ≤
        L^(-(1/12:ℝ)) := by
  filter_upwards [hybrid principal hR K,char_subpower (K+1) (1/1000) (by norm_num),eventually_ge_atTop (4:ℝ)] with L h hc hL
  intro q inst χ hχ hq y hy
  have hL0 : 0<L := by linarith
  have hL1 : 1≤L := by linarith
  have hLK : 1≤L^K := one_le_pow₀ hL1
  have hLf : 4*L^K≤L^(K+1) := by rw [pow_succ]; nlinarith [mul_nonneg (sub_nonneg.2 hL) (by positivity : 0≤L^K)]
  have hs := point_right hL0 y
  have hM := (hc q χ hχ (by linarith) (point L y) hs (by linarith [inv_le_one_of_one_le₀ hL1,point_norm hL0 y])).2
  have H := χ.LSeries_twist_vonMangoldt_eq hs
  rw [← χ.LFunction_eq_LSeries hs,←χ.deriv_LFunction_eq_deriv_LSeries hs] at H
  change LSeries (fun n : ℕ ↦ χ (n:ZMod q) * (ArithmeticFunction.vonMangoldt n:ℂ))
    (point L y) = _ at H
  rw [H,div_eq_mul_inv,div_eq_mul_inv,norm_mul,norm_mul,norm_neg,norm_inv,norm_inv,Complex.norm_real,Real.norm_of_nonneg hL0.le]
  have hinv := h q χ hq y hy (.inl hχ)
  rw [norm_inv] at hinv
  calc _ ≤ (L^(1/1000:ℝ)*L^(9/10:ℝ))*L⁻¹ := by gcongr
       _ = L^((1/1000:ℝ)+9/10-1) := by rw [←Real.rpow_add hL0,Real.rpow_sub hL0,Real.rpow_one]; simp only [div_eq_mul_inv]
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)

end
end Erdos970.Hybrid11
#print axioms Erdos970.Hybrid11.mangoldt
