import FormalConjecturesUtil
/-! # Entropy estimates for sliding physical moduli -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66.Entropy
open Filter
open scoped Topology

/-- The color entropy sum on an active window. The exponents at birth and query may differ by one.
All quantities are already logarithmic except `2^(r+r/2)`, which counts virtual coordinates. -/
theorem color_sum {W : Finset ℕ} {r : ℕ → ℕ} {R k : ℕ} {C p : ℕ → ℝ} {g T : ℝ}
    (age : ∀ s ∈ W, R ≤ r s + 1) (kbound : W.card ≤ k) (gpos : 0 ≤ g)
    (p_pos : ∀ s ∈ W, 0 ≤ p s) (ptotal : ∑ s ∈ W, p s ≤ T)
    (at_birth : ∀ s ∈ W, C s ≤ 10 * p s / (2:ℝ)^(r s + r s/2) + g) :
    ∑ s ∈ W, C s ≤ 40*T/(2:ℝ)^(R+R/2) + k*g := by
  have cell (s) (hs : s ∈ W) : C s ≤ 40*p s/(2:ℝ)^(R+R/2)+g := by
    refine (at_birth s hs).trans (add_le_add_left ?_ g)
    have ah := age s hs
    have ed : (2:ℝ)^(R+R/2) ≤ 4*2^(r s+r s/2) := by
      convert! pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (show R+R/2 ≤ r s+r s/2+2 by omega) using 1; ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ed (p_pos s hs)]
  calc
    _ ≤ ∑ s ∈ W, (40*p s/(2:ℝ)^(R+R/2)+g) := Finset.sum_le_sum cell
    _ = 40*(∑ s ∈ W, p s)/(2:ℝ)^(R+R/2) + W.card*g :=
      by simp [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right (by linarith) (by positivity))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast kbound) gpos)

/-- Logarithm of the physical selector density multiplier. The square-root part of the full
physical modulus is exact; only the archive, colors and guard words contribute surplus entropy. -/
theorem log_selector {α : Type*} (W : Finset α) (p s c : α → ℝ) (M D : ℝ) (hD : 0 < D)
    (hp : ∀ i ∈ W, 0 < p i) (hs : ∀ i ∈ W, 0 < s i) (hc : ∀ i ∈ W, 0 < c i)
    (hM : M = D * ∏ i ∈ W, (p i * s i)^2) :
    Real.log ((∏ i ∈ W, p i) * D * ∏ i ∈ W, s i^2 * c i) =
      Real.log M / 2 + Real.log D / 2 + ∑ i ∈ W, (Real.log (s i) + Real.log (c i)) := by
  have hps : ∀ i ∈ W, 0 < (p i * s i)^2 := fun i hi ↦ sq_pos_of_pos (mul_pos (hp i hi) (hs i hi))
  have hprod : Real.log (∏ i ∈ W, (p i*s i)^2) = ∑ i ∈ W, 2*(Real.log (p i)+Real.log (s i)) := by
    rw [Real.log_prod (fun i hi ↦ (hps i hi).ne')]
    apply Finset.sum_congr rfl; intro i hi
    rw [Real.log_pow, Real.log_mul (hp i hi).ne' (hs i hi).ne']; norm_num
  have hsc : ∀ i ∈ W, 0 < s i^2*c i := fun i hi ↦ mul_pos (sq_pos_of_pos (hs i hi)) (hc i hi)
  have hlogsc : Real.log (∏ i ∈ W, s i^2*c i) = ∑ i ∈ W, (2*Real.log (s i)+Real.log (c i)) := by
    rw [Real.log_prod (fun i hi ↦ (hsc i hi).ne')]
    apply Finset.sum_congr rfl; intro i hi
    rw [Real.log_mul (sq_pos_of_pos (hs i hi)).ne' (hc i hi).ne', Real.log_pow]; norm_num
  rw [hM, Real.log_mul hD.ne' (Finset.prod_pos hps).ne', hprod,
    Real.log_mul (mul_pos (Finset.prod_pos hp) hD).ne' (Finset.prod_pos hsc).ne', hlogsc,
    Real.log_mul (Finset.prod_pos hp).ne' hD.ne', Real.log_prod (fun i hi ↦ (hp i hi).ne')]
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  ring

/-- From the slow-growth envelopes one obtains three pointwise estimates. `A` is total log
color, `G` is total log guard, `d` is archived log modulus, `T` is full log modulus, `J` is
the number of labels, and `q≈√J` is the extra gain from the virtual coordinates. -/
theorem profile_bounds {T d H J q B A G k s K : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hq : 0 < q) (hB : 1 ≤ B) (hBJ : B ≤ J)
    (hJH : J ≤ H) (hA : 0 ≤ A) (hk : 0 ≤ k) (hkH : k ≤ H) (hs : s ≤ H)
    (harch_low : T ≤ J*d) (harch_high : d*B^2 ≤ T)
    (hcolor : A ≤ 40*T/(J*q)+H^2) (hguard : G ≤ H^2) :
    A/d ≤ 40/q+H^3/T ∧
    (J*A + k*J*(s+Real.log J) + d + K*(T/B))/T ≤
      40/q+3*H^3/T+(1+K)/B ∧
    (d/2 + A+G)*B/T ≤ 40/q+2*H^3/T+1/B := by
  have hBp : 0 < B := by linarith
  have hJp : 0 < J := hBp.trans_le hBJ
  have hHp : 0 ≤ H := hJp.le.trans hJH
  have hBH := hBJ.trans hJH
  have hJA : J*A ≤ 40*T/q + H^3 := calc
    _ ≤ J*(40*T/(J*q)+H^2) := mul_le_mul_of_nonneg_left hcolor hJp.le
    _ = 40*T/q+J*H^2 := by field_simp
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hJH (sq_nonneg H)]
  have hAT : A/d ≤ J*A/T := by
    rw [div_le_div_iff₀ hd hT]
    nlinarith [mul_le_mul_of_nonneg_left harch_low hA]
  have htail : (J*A)/T ≤ 40/q+H^3/T := by
    convert! div_le_div_of_nonneg_right hJA hT.le using 1
    field
  refine ⟨hAT.trans htail,?_,?_⟩
  · have hlog : Real.log J ≤ H := (Real.log_le_self hJp.le).trans hJH
    have hrec : k*J*(s+Real.log J) ≤ 2*H^3 := calc
      _ ≤ k*J*(2*H) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hk hJp.le)
      _ ≤ H*H*(2*H) := by gcongr
      _ = _ := by ring
    have bh : d*B ≤ T := by nlinarith [mul_nonneg hd.le (show 0 ≤ B^2-B by nlinarith [mul_nonneg hBp.le (show 0≤B-1 by linarith)])]
    have hdT : d ≤ T/B := (le_div_iff₀ hBp).mpr bh
    rw [div_le_iff₀ hT]
    calc
      _ ≤ (40*T/q+H^3) +2*H^3 + T/B + K*(T/B) := by linarith
      _ = _ := by field
  · have hBA : A*B ≤ J*A := by nlinarith [mul_le_mul_of_nonneg_right hBJ hA]
    have hBG : G*B ≤ H^3 := calc
      _ ≤ H^2 * B := mul_le_mul_of_nonneg_right hguard hBp.le
      _ ≤ H^2 * H := mul_le_mul_of_nonneg_left hBH (sq_nonneg H)
      _ = _ := by ring
    have hb : d/2*B ≤ T/B := (le_div_iff₀ hBp).mpr <| by nlinarith [mul_nonneg hd.le (sq_nonneg B)]
    rw [div_le_iff₀ hT]
    calc
      _ ≤ T/B+(40*T/q+H^3)+H^3 := by nlinarith
      _ = _ := by field

/-- The power window gap implied by the archive estimate `d ≤ T/(1+k/B)`. -/
theorem arch_small {T d k B : ℝ} (hd : 0 ≤ d) (hB : 1 ≤ B) (hk : B^5 ≤ k)
    (h : d ≤ T/(1+k/B)) : d*B^2 ≤ T := by
  have hBp : 0 < B := by linarith
  have hbpow : B^3 ≤ B^5 := pow_le_pow_right₀ hB (by decide)
  have hpos : 0 < 1+k/B := by positivity [show 0 ≤ k by positivity [le_trans (pow_nonneg hBp.le 5) hk]]
  have hB2 : B^2 ≤ 1+k/B := by
    have : B^2-1 ≤ k/B := (le_div_iff₀ hBp).mpr <| by nlinarith
    linarith
  exact (mul_le_mul_of_nonneg_left hB2 hd).trans ((le_div_iff₀ hpos).mp h)

/-- The archive lower bound suffices for the `T ≤ J*d` estimate as soon as `2k ≤ r`. -/
theorem arch_not_tiny {T d : ℝ} {r k : ℕ} (hd : 0 ≤ d) (hk : 2*k ≤ r)
    (h : T/(3:ℝ)^k ≤ d) : T ≤ (2:ℝ)^r*d := by
  have hpow : (3:ℝ)^k ≤ 2^r := calc
    (3:ℝ)^k ≤ (4:ℝ)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (2:ℝ)^(2*k) := by rw [pow_mul]; norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk
  exact ((div_le_iff₀ (by positivity)).mp h).trans <| by simpa only [mul_comm d] using mul_le_mul_of_nonneg_right hpow hd

private theorem envelope_decay {T H : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hh : ∀ᶠ i in atTop, 0 ≤ H i ∧ H i ≤ (T i)^(1/8 : ℝ)) :
    Tendsto (fun i ↦ H i^3/T i) atTop (𝓝 0) := by
  apply squeeze_zero' (by filter_upwards [hh,hT.eventually_gt_atTop 0] with i h hi using div_nonneg (pow_nonneg h.1 _) hi.le)
    _ ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5/8)).comp hT)
  filter_upwards [hh,hT.eventually_gt_atTop 0] with i h ht
  calc
    H i ^3/T i ≤ ((T i)^(1/8:ℝ))^3 / T i := div_le_div_of_nonneg_right (pow_le_pow_left₀ h.1 h.2 3) ht.le
    _ = (T i)^ (-(5/8:ℝ)) := by
      rw [← Real.rpow_mul_natCast ht.le, show -(5/8:ℝ)=(1/8)*(3:ℕ)-1 by norm_num,
        Real.rpow_sub ht, Real.rpow_one]

/-- Local asymptotic conditions. All names starting with `log` in applications are already
logarithms; `H` is a slowly increasing envelope for label count, guard log, and fixed costs. -/
structure AtEpoch (T d B H A G k s : ℝ) (R : ℕ) : Prop where
  B_one : 1 ≤ B
  B_J : B ≤ (2:ℝ)^R
  J_H : (2:ℝ)^R ≤ H
  k_pos : 0 ≤ k
  k_H : k ≤ H
  guard_log_H : s ≤ H
  guard_log_pos : 0 ≤ s
  H_small : H ≤ T^(1/8 : ℝ)
  archive_pos : 0 < d
  archive_low : T ≤ (2:ℝ)^R*d
  archive_high : d*B^2 ≤ T
  color_pos : 0 ≤ A
  guard_pos : 0 ≤ G
  color : A ≤ 40*T/(2:ℝ)^(R+R/2)+H^2
  guard : G ≤ H^2

/-- Convergence of all three errors: color/archive ratio, full good-profile entropy ratio,
and log-density surplus relative to the safety gap `T/B`. -/
theorem profile_limits {T d B H A G k s : ℕ → ℝ} {r : ℕ → ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hT : Tendsto T atTop atTop) (hB : Tendsto B atTop atTop) (hr : Tendsto r atTop atTop)
    (hw : ∀ᶠ i in atTop, AtEpoch (T i) (d i) (B i) (H i) (A i) (G i) (k i) (s i) (r i)) :
    Tendsto (fun i ↦ A i/d i) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ ((2:ℝ)^(r i)*A i+k i*(2:ℝ)^(r i)*(s i+Real.log ((2:ℝ)^(r i)))+
      d i+K*(T i/B i))/T i) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ (d i/2+A i+G i)*B i/T i) atTop (𝓝 0) := by
  have qlim : Tendsto (fun i ↦ (2:ℝ)^(r i/2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp ((Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)).comp hr)
  have e₁ : Tendsto (fun i ↦ 40/(2:ℝ)^(r i/2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop qlim
  have e₂ := envelope_decay hT <| hw.mono fun i hi ↦ ⟨(by positivity : 0 ≤ (2:ℝ)^(r i)).trans hi.J_H,hi.H_small⟩
  have e₃ {x : ℝ} : Tendsto (fun i ↦ x/B i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hB
  have P := (hw.and (hT.eventually_gt_atTop 0)).mono (fun i h ↦ profile_bounds (K := K) h.2 h.1.archive_pos
    (show 0 < (2:ℝ)^(r i/2) by positivity) h.1.B_one h.1.B_J h.1.J_H h.1.color_pos h.1.k_pos h.1.k_H
    h.1.guard_log_H h.1.archive_low h.1.archive_high (by simpa only [pow_add] using h.1.color) h.1.guard)
  refine ⟨squeeze_zero' (hw.mono fun i h ↦ div_nonneg h.color_pos h.archive_pos.le) (P.mono fun i h ↦ h.1)
    (by simpa using e₁.add e₂),?_,?_⟩
  · refine squeeze_zero' ?_ (P.mono fun i h ↦ h.2.1) ?_
    · filter_upwards [hw,hT.eventually_gt_atTop 0] with i hi ht
      have j := hi.B_one.trans hi.B_J
      have hp := Real.log_nonneg j
      have ha := hi.color_pos
      have hk := hi.k_pos
      have hs := hi.guard_log_pos
      have hb := hi.B_one
      have hd := hi.archive_pos
      positivity
    · convert! (e₁.add (e₂.const_mul 3)).add (e₃ (x := (1+K))) using 1
      · ext i; ring
      · simp
  · refine squeeze_zero' ?_ (P.mono fun i h ↦ h.2.2) ?_
    · filter_upwards [hw,hT.eventually_gt_atTop 0] with i hi ht
      have ha := hi.color_pos
      have hg := hi.guard_pos
      have hb := hi.B_one
      have hd := hi.archive_pos
      positivity
    · convert! (e₁.add (e₂.const_mul 2)).add (e₃ (x := (1:ℝ))) using 1
      · ext i; ring
      · simp

/-- A logarithm and any fixed constant are negligible in the safety gap `T/B`. -/
theorem margin_decay {T B : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (h : ∀ᶠ i in atTop, 0 < B i ∧ B i ≤ (T i)^(1/8:ℝ)) (b : ℝ) :
    Tendsto (fun i ↦ Real.log (T i)*B i/T i) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ b*B i/T i) atTop (𝓝 0) := by
  have e₁ : Tendsto (fun i ↦ (T i)^(-(7/8):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp hT
  have e₂ : Tendsto (fun i ↦ 2*(T i)^(-(3/8):ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/8)).comp hT).const_mul 2
  have eb : Tendsto (fun i ↦ B i/T i) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ e₁
    · filter_upwards [h,hT.eventually_gt_atTop 0] with i hb ht using div_nonneg hb.1.le ht.le
    · filter_upwards [h,hT.eventually_gt_atTop 0] with i hb ht
      calc
        B i / T i ≤ _ := div_le_div_of_nonneg_right hb.2 ht.le
        _ = _ := by rw [show -(7/8:ℝ)=(1/8)-1 by norm_num, Real.rpow_sub ht, Real.rpow_one]
  refine ⟨?_,by simpa [mul_div_assoc] using eb.const_mul b⟩
  refine squeeze_zero' ?_ ?_ e₂
  · filter_upwards [h,hT.eventually_ge_atTop 1] with i hb ht
    exact div_nonneg (mul_nonneg (Real.log_nonneg ht) hb.1.le) (by linarith)
  · filter_upwards [h,hT.eventually_gt_atTop 1] with i hb ht
    have htp : 0 < T i := by linarith
    have hlog := Real.log_le_rpow_div htp.le (by norm_num : (0:ℝ)<1/2)
    calc
      _ ≤ (((T i)^(1/2:ℝ)/(1/2))*(T i)^(1/8:ℝ))/T i :=
        div_le_div_of_nonneg_right (mul_le_mul hlog hb.2 hb.1.le (by positivity)) htp.le
      _ = 2*((T i)^((1/2:ℝ)+1/8)/(T i)^((1:ℝ))) := by rw [Real.rpow_add htp,Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_sub htp]; norm_num

/-- The log of the selector probability is negative uniformly above the safety cutoff. `t`
is the log of the address and `b` the log of the constant in the envelope for the intensity. -/
theorem probability_margin {T d B H A G k s : ℕ → ℝ} {r : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hB : Tendsto B atTop atTop) (hr : Tendsto r atTop atTop)
    (hw : ∀ᶠ i in atTop, AtEpoch (T i) (d i) (B i) (H i) (A i) (G i) (k i) (s i) (r i))
    (b : ℝ) :
    ∀ᶠ i in atTop, ∀ t : ℝ, T i+T i/B i ≤ t →
      b+(Real.log t-t)/2+(T i/2+d i/2+A i+G i) ≤ -(T i/(4*B i)) := by
  have He := (profile_limits (K := 0) le_rfl hT hB hr hw).2.2
  obtain ⟨Hlog,Hb⟩ := margin_decay hT (hw.mono fun i h ↦
    ⟨(by linarith [h.B_one] : 0 < B i),h.B_J.trans (h.J_H.trans h.H_small)⟩) b
  filter_upwards [hw,hT.eventually_ge_atTop 8,
    He.eventually_lt_const (by norm_num : (0:ℝ) < 1/16),
    Hb.eventually_lt_const (by norm_num : (0:ℝ) < 1/16),
    Hlog.eventually_lt_const (by norm_num : (0:ℝ) < 1/8)] with i h ht he hb heL t hbt
  have hTp : 0 < T i := by linarith
  have hBp : 0 < B i := by linarith [h.B_one]
  have hgap : 0 ≤ T i/B i := by positivity
  have htp : 0 < t := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos htp hTp)
  rw [Real.log_div htp.ne' hTp.ne'] at hlog
  have hg : t/T i - 1 ≤ (t-T i)/8 := by
    rw [div_sub_one hTp.ne', div_le_div_iff_of_pos_left]
    · exact ht
    · linarith [show 0<T i/B i by positivity]
    · exact hTp
    · norm_num
  have hx (z c : ℝ) (hh : z*B i/T i < c) : z < c*(T i/B i) := by
    rw [div_lt_iff₀ hTp] at hh
    rwa [← mul_div_assoc, lt_div_iff₀ hBp]
  have h1 := hx _ _ he
  have h2 := hx _ _ hb
  have h3 := hx _ _ heL
  rw [show T i/(4*B i)=(T i/B i)/4 by ring]
  linarith

/-- Construct epoch data from the bounds on each physical primitive and the archive. No
regularity is assumed for the rows themselves; in particular each primitive retains its own
immutable size and palette. -/
theorem of_slots {W : Finset ℕ} {r : ℕ → ℕ} {R k : ℕ} {C p S : ℕ → ℝ}
    {H T d B s : ℝ} (hH : H ≤ T^(1/8:ℝ)) (hJ : (2:ℝ)^R ≤ H)
    (hR : 2*k ≤ R) (hB : 1 ≤ B) (hk : B^5 ≤ k)
    (hd : 0 < d) (hlow : T/(3:ℝ)^k ≤ d) (hhigh : d ≤ T/(1+k/B))
    (hs : 0 ≤ s) (hsg : s ≤ H) (age : ∀ i ∈ W, R ≤ r i + 1) (hW : W.card ≤ k)
    (pp : ∀ i ∈ W, 0 ≤ p i) (pT : ∑ i ∈ W, p i ≤ T)
    (cpos : ∀ i ∈ W, 0 ≤ C i) (spos : ∀ i ∈ W, 0 ≤ S i)
    (ccost : ∀ i ∈ W, C i ≤ 10*p i/(2:ℝ)^(r i + r i/2)+H) (scost : ∀ i ∈ W, S i ≤ H) :
    AtEpoch T d B H (∑ i ∈ W, C i) (∑ i ∈ W, S i) k s R := by
  have kR : k ≤ R := by omega
  have h₂ : (k:ℝ) ≤ 2^R := by exact_mod_cast (kR.trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=R))))
  have hKH := h₂.trans hJ
  have hH₀ := (by positivity : 0 ≤ (2:ℝ)^R).trans hJ
  have hHB : B ≤ k := by
    have := pow_le_pow_right₀ hB (by decide : 1 ≤ 5)
    exact (by simpa only [pow_one] using this : B ≤ B^5).trans hk
  refine ⟨hB,hHB.trans h₂,hJ,by positivity,hKH,hsg,hs,hH,hd,arch_not_tiny hd.le hR hlow,
    arch_small hd.le hB hk hhigh,Finset.sum_nonneg cpos,Finset.sum_nonneg spos,?_,?_⟩
  · have h := color_sum age hW hH₀ pp pT ccost
    have he : k*H ≤ H^2 := by simpa only [sq] using (mul_le_mul_of_nonneg_right hKH hH₀)
    exact h.trans (add_le_add_right he _)
  · calc
      _ ≤ W.card*H := by simpa using Finset.sum_le_card_nsmul W S H scost
      _ ≤ H^2 := by
        have he : (W.card:ℝ) ≤ H := ((by exact_mod_cast hW : (W.card:ℝ) ≤ k).trans hKH)
        simpa only [sq] using (mul_le_mul_of_nonneg_right he hH₀)

/-- In particular the selector probability is exponentially small for a density bounded by a
constant times `sqrt(log n/n)`, uniformly throughout each phase above its safety cutoff. -/
theorem small_selectors {T d B H A G k s : ℕ → ℝ} {r : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hB : Tendsto B atTop atTop) (hr : Tendsto r atTop atTop)
    (hw : ∀ᶠ i in atTop, AtEpoch (T i) (d i) (B i) (H i) (A i) (G i) (k i) (s i) (r i))
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ i in atTop, ∀ (n f : ℝ), 1 < n → T i+T i/B i ≤ Real.log n → f ≤ b*Real.sqrt (Real.log n/n) →
      f * Real.exp (T i/2+d i/2+A i+G i) ≤ Real.exp (-(T i/(4*B i))) := by
  filter_upwards [probability_margin hT hB hr hw (Real.log b)] with i h n f hn ht hf
  have hn₀ : 0 < n := by linarith
  have ht₀ := Real.log_pos hn
  have e : Real.sqrt (Real.log n/n) = Real.exp ((Real.log (Real.log n)-Real.log n)/2) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le).mp
    rw [Real.sq_sqrt (div_nonneg ht₀.le hn₀.le),pow_two,← Real.exp_add,add_halves,
      Real.exp_sub,Real.exp_log ht₀,Real.exp_log hn₀]
  calc
    _ ≤ b*Real.sqrt (Real.log n/n)*Real.exp (T i/2+d i/2+A i+G i) :=
      mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    _ = Real.exp ((Real.log b+(Real.log (Real.log n)-Real.log n)/2)+(T i/2+d i/2+A i+G i)) :=
      by simp [Real.exp_add,e,Real.exp_log hb]
    _ ≤ _ := Real.exp_le_exp.mpr (h (Real.log n) ht)

/-- A convenient `H ≤ T^(1/8)` estimate for a tenth-power capacity barrier and even a
full-modulus lower bound as weak as `T ≥ log 2 * i`. -/
theorem envelope_of_room {I T H : ℝ} (hH : 2 ≤ H) (hroom : H^10 ≤ I) (hT : I/2 ≤ T) :
    H ≤ T^(1/8:ℝ) := by
  have hHp : 0 ≤ H := by linarith
  have hTp : 0 ≤ T := by nlinarith [pow_nonneg hHp 10]
  have h₂ : H^8 ≤ T := by
    have : 2 ≤ H^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (pow_nonneg hHp 8)]
  rw [one_div,Real.le_rpow_inv_iff_of_pos hHp hTp (by norm_num)]
  exact_mod_cast h₂

end Erdos66.Entropy
