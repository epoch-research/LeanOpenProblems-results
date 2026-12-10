import Submission.Proof.Occupied31

/-! # Uniform floor-approximation budgets for the four structured-box exits

All local thresholds are stated with the *original* integer modulus `v*w`.
The same Fourier resolution and cancellation parameter work in every box.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Real Filter
noncomputable section
namespace Erdos970.HostScale31

structure Pay (u L:ℝ) (τ D:ℕ) : Prop where
  tau : 2 ≤ τ
  Dpos : 1 ≤ D
  Dle : (D:ℝ) ≤ L
  modes : (τ:ℝ)^4 ≤ L
  arch : 2*π*(τ:ℝ)^4 ≤ L
  error : 6/(τ:ℝ)+44*(τ:ℝ)^4/D ≤ u⁻¹

lemma buy {u L:ℝ} (hu:1≤u) (hL:100000000*u^5 ≤ L) : ∃ τ D:ℕ, Pay u L τ D := by
  let τ := ⌈16*u⌉₊
  let D := ⌈128*u*(τ:ℝ)^4⌉₊
  have hu' := zero_lt_one.trans_le hu
  have ht : 16*u ≤ (τ:ℝ) := Nat.le_ceil _
  have ht2 : (2:ℝ) ≤ τ := by linarith only [ht,hu]
  have ht0 : (0:ℝ)<τ := by linarith only [ht2]
  have htu : (τ:ℝ) ≤ 17*u := (Nat.ceil_lt_add_one (show 0 ≤ 16*u by positivity)).le.trans (by linarith only [hu])
  have hd : 128*u*(τ:ℝ)^4 ≤ D := Nat.le_ceil _
  have ht1 : 1 ≤ (τ:ℝ)^4 := one_le_pow₀ (by linarith only [ht2])
  have hdu : 1 ≤ u*(τ:ℝ)^4 := one_le_mul_of_one_le_of_one_le hu ht1
  have hd1 : (1:ℝ) ≤ D := by linarith only [hd,hdu]
  have hd' : (0:ℝ) < D := zero_lt_one.trans_le hd1
  have hdL : (D:ℝ) ≤ L := calc
    _ ≤ 128*u*(τ:ℝ)^4+1 := (Nat.ceil_lt_add_one (show 0 ≤ 128*u*(τ:ℝ)^4 by positivity)).le
    _ ≤ 129*(u*(τ:ℝ)^4) := by linarith only [hdu]
    _ ≤ 129*(u*(17*u)^4) := by gcongr
    _ ≤ 100000000*u^5 := by calc
      _ = (129*17^4)*u^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := hL
  have harch : 2*π*(τ:ℝ)^4 ≤ D := by
    apply le_trans _ hd
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht0.le _)
    linarith only [Real.pi_lt_four,hu]
  have hc1 : 6/(τ:ℝ) ≤ 1/(2*u) := (div_le_div_iff₀ ht0 (by positivity)).mpr (by linarith only [ht,hu])
  have hc2 : 44*(τ:ℝ)^4/D ≤ 1/(2*u) := (div_le_div_iff₀ hd' (by positivity)).mpr (by linarith only [hd,hdu])
  exact ⟨τ,D,by exact_mod_cast ht2,by exact_mod_cast hd1,hdL,(by linarith only [hd,ht1, mul_le_mul_of_nonneg_right hu (pow_nonneg ht0.le 4)] : (τ:ℝ)^4 ≤ D).trans hdL,harch.trans hdL,(add_le_add hc1 hc2).trans_eq (by ring)⟩

lemma eventually_pay (A J:ℝ) (hA:0≤A) (hJ:5*A+1 ≤ J) :
    ∀ᶠ Y:ℝ in atTop, ∃ τ D:ℕ, Pay ((Real.log Y)^A) ((Real.log Y)^J) τ D := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 100000000] with Y hY
  let l := Real.log Y
  have hL : (100000000:ℝ) ≤ l := hY
  have h1 : 1 ≤ l := by linarith only [hL]
  have hl := zero_lt_one.trans_le h1
  apply buy (Real.one_le_rpow h1 hA)
  change 100000000*(l^A)^5 ≤ l^J
  calc
    _ ≤ l*(l^A)^5 := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = l^(5*A+1) := by rw [←Real.rpow_mul_natCast hl.le, show (5*A+1)=1+(A*(5:ℕ)) by norm_num; ring,Real.rpow_add hl 1 (A*(5:ℕ)),Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 hJ

namespace NatBox
variable (B:NatBox)
def period := B.v*B.off
def hiBase := B.s*B.p'*B.t
def loBase := B.s*B.p*B.p'
@[simp] lemma cast_period : (B.period:ℝ)=B.box.q₀ := by simp [period,box,Box.q₀]

lemma hi_volume {Y L δ:ℝ} (f:B.Factors Y L δ) :
    B.box.vol = (B.off:ℝ)*B.hiBase*B.p*B.n := by rw [vol_eq _ f]; simp only [hiBase,Nat.cast_mul]; ring
lemma lo_volume {Y L δ:ℝ} (f:B.Factors Y L δ) :
    B.box.vol = (B.off:ℝ)*B.loBase*B.n*B.t := by simp only [vol_eq _ f,loBase,Nat.cast_mul]
lemma q₀_one {Y L δ:ℝ} (f:B.Factors Y L δ) : 1 ≤ B.box.q₀ := by
  rw [←cast_period]
  have hz : 0 < B.z := Nat.pos_of_mul_pos_right (by rw [f.split]; positivity [f.G,f.R])
  have hpos : 0 < B.period := by unfold period off; positivity [f.V,f.E,f.E']
  exact_mod_cast (show 1 ≤ B.period from hpos)
lemma vol_pos {Y L δ:ℝ} (f:B.Factors Y L δ) : 0 < B.box.vol := by
  dsimp only [box,Box.vol]; positivity [f.G,f.R,f.E,f.E',f.P,f.P',f.N,f.T]

/-- Integer large-period inputs at the unshifted modulus. `D≤X` lets the
consumer spend its price at the common, smaller parameter `D`. -/
def BigInput (Y:ℝ) (τ D:ℕ) := ∃ X:ℕ, D ≤ X ∧ 8 ≤ X ∧ X^20 ≤ B.p ∧ 2*X ≤ B.n ∧
    τ^4*(16*B.p^3*X)<B.period ∧ B.period ≤ B.p*B.n*X ∧
    ∀V:ℝ,(V=0 ∨ V=Y) → 2*π*τ^4*|V-B.box.h| ≤ X*((B.off:ℝ)*B.hiBase*B.p*B.n)

/-- Moderate-period inputs with the genuine original modulus, not a
conductor selected after a frequency. -/
def ModInput (Y:ℝ) (τ D:ℕ) := ∃ (F:ℝ) (J:ℕ), 0 ≤ F ∧ J ≤ B.n ∧ 2*D ≤ B.t ∧
    2*(F+4)*D ≤ J ∧ τ^4*(3*D*(J+1))^2 ≤ B.period ∧ B.period ≤ B.n ∧ B.period ≤ B.t ∧
    ∀V:ℝ,(V=0 ∨ V=Y) → 2*π*τ^4*|V-B.box.h| ≤ F*((B.off:ℝ)*B.loBase*B.n*B.t)

/-- One cap `F` for BOTH endpoints and every nonzero mode; the lower scale
uses `|ℓ|=1`, the upper scale `|ℓ|=τ^4`. -/
def FarInput (Y:ℝ) (τ D:ℕ) := ∃ F:ℝ, 0 ≤ F ∧ F ≤ B.n ∧ B.period*F^2 ≤ B.t ∧
    ∀V:ℝ,(V=0 ∨ V=Y) →
      D^4*((B.off:ℝ)*B.loBase*B.n*B.t) ≤ 2*π*|V-B.box.h| ∧
      2*π*τ^4*|V-B.box.h| ≤ F*((B.off:ℝ)*B.loBase*B.n*B.t) ∧ Y < |V-B.box.h|

/-- Integer clipping and model-sum inputs; deliberately not a floor bound
in the remaining case. -/
def LowInput (Y L:ℝ) := (B.period:ℝ) ≤ L^100 ∧ ∃K:ℕ, (K:ℝ) ≤ L^108 ∧
      |(B.A:ℝ)|+B.v*Y ≤ K*((B.loBase:ℝ)*B.n*B.t)

private lemma cap_mul {Ω:ℝ} (hc:0<Ω) (x f k:ℝ) (h: k*(x/Ω) ≤ f) : k*x ≤ f*Ω :=
  (div_le_iff₀ hc).mp (by simpa only [mul_div_assoc] using h)

lemma big_input {Y L u δ:ℝ} {τ D:ℕ} (f:B.Factors Y L δ) (hL:64≤L) (pay:Pay u L τ D)
    (hh:B.box.High Y L) : B.BigInput Y τ D := by
  obtain ⟨X,hX,hpow,hn,h⟩ := hh
  have hq := B.q₀_one f
  have h1L : 1 ≤ L := by linarith only [hL]
  have hraw := h _ 1 hq le_rfl h1L (mul_one _)
  have hτ : (1:ℝ) ≤ (τ:ℝ)^4 := one_le_pow₀ (by exact_mod_cast (show 1≤τ by have := pay.tau; omega))
  have hp : 1 ≤ B.box.p := by change 1 ≤ (B.p:ℝ); exact_mod_cast (show 1 ≤ B.p from f.P)
  have hq' : (τ:ℝ)^4 ≤ B.box.q₀ := calc
    _ ≤ (X:ℝ) := pay.modes.trans hX
    _ ≤ 16*B.box.p^3*X := by
      have := one_le_pow₀ (n:=3) hp
      exact le_mul_of_one_le_left (by positivity) (by linarith only [this])
    _ ≤ _ := hraw.1.le
  have hτ' := zero_lt_one.trans_le hτ
  have hr := h _ ((τ:ℝ)^4) ((one_le_div hτ').mpr hq') hτ pay.modes (div_mul_cancel₀ _ hτ'.ne')
  have hreq : (τ:ℝ)^4*(16*(B.p:ℝ)^3*X) < (B.period:ℝ) := by
    rw [mul_comm,cast_period]; exact (lt_div_iff₀ hτ').mp hr.1
  have hu : (B.period:ℝ) ≤ (B.p:ℝ)*B.n*X := by rw [cast_period]; exact hraw.2.1
  refine ⟨X,by exact_mod_cast pay.Dle.trans hX,by exact_mod_cast (show (8:ℝ)≤X by linarith only [hL,hX]),
    by exact_mod_cast (show (X:ℝ)^20 ≤ B.p from hpow),by exact_mod_cast (show 2*(X:ℝ) ≤ B.n from hn),by exact_mod_cast hreq,by exact_mod_cast hu,?_⟩
  intro V hV; rw [←hi_volume _ f]
  exact cap_mul (vol_pos _ f) _ _ _ (hraw.2.2 _ _ hV pay.arch)

lemma mod_input {Y L u δ:ℝ} {τ D:ℕ} (f:B.Factors Y L δ) (hL:64≤L) (pay:Pay u L τ D)
    (hh:B.box.Mid Y L) : B.ModInput Y τ D := by
  obtain ⟨J,hJn,hLt,h⟩ := hh
  let c := 2*π*(τ:ℝ)^4
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hq := B.q₀_one f
  have h1L : 1 ≤ L := by linarith only [hL]
  have hraw := h _ 1 hq le_rfl h1L (mul_one _)
  have hτ : (1:ℝ) ≤ (τ:ℝ)^4 := one_le_pow₀ (by exact_mod_cast (show 1≤τ by have := pay.tau; omega))
  have h1J : (1:ℝ) ≤ (J:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h3 : L ≤ 3*L*((J:ℝ)+1) := calc
    _ ≤ 3*L := by linarith only [hL]
    _ ≤ _ := le_mul_of_one_le_right (by positivity [h1L]) h1J
  have hq' : (τ:ℝ)^4 ≤ B.box.q₀ := pay.modes.trans ((h3.trans (le_self_pow₀ (h1L.trans h3) (by decide : 2≠0))).trans hraw.2.2.1)
  have hτ' := zero_lt_one.trans_le hτ
  have hr := h _ ((τ:ℝ)^4) ((one_le_div hτ').mpr hq') hτ pay.modes (div_mul_cancel₀ _ hτ'.ne')
  have hreq : (τ:ℝ)^4*(3*(D:ℝ)*(J+1))^2 ≤ (B.period:ℝ) := by
    rw [mul_comm,cast_period]; apply (le_div_iff₀ hτ').mp
    apply le_trans _ hr.2.2.1; gcongr; exact pay.Dle
  let F := max (c*B.box.height 0) (c*B.box.height Y)
  have hF : 0 ≤ F := le_trans (mul_nonneg hc (div_nonneg (abs_nonneg _) (vol_pos _ f).le)) (le_max_left ..)
  have hJ : 2*(F+4)*D ≤ J := by
    have hc' : 2*(F+4)*L ≤ J := by
      dsimp only [F]; rcases le_total (c*B.box.height 0) (c*B.box.height Y) with h|h
      · rw [max_eq_right h]; exact hraw.2.2.2 _ _ (Or.inr rfl) pay.arch
      · rw [max_eq_left h]; exact hraw.2.2.2 _ _ (Or.inl rfl) pay.arch
    exact (mul_le_mul_of_nonneg_left pay.Dle (by positivity)).trans hc'
  have hpn : (B.period:ℝ) ≤ B.n := by rw [cast_period]; exact hraw.1
  have hpt : (B.period:ℝ) ≤ B.t := by rw [cast_period]; exact hraw.2.1
  refine ⟨F,J,hF,by exact_mod_cast (show (J:ℝ) ≤ B.n from hJn),by exact_mod_cast (show 2*(D:ℝ) ≤ B.t from (mul_le_mul_of_nonneg_left pay.Dle (by norm_num : 0 ≤ (2:ℝ))).trans hLt),hJ,by exact_mod_cast hreq,by exact_mod_cast hpn,by exact_mod_cast hpt,?_⟩
  intro V hV; rw [←lo_volume _ f]
  apply cap_mul (vol_pos _ f); rcases hV with rfl|rfl; exact le_max_left ..; exact le_max_right ..

lemma far_input {Y L u δ:ℝ} {τ D:ℕ} (f:B.Factors Y L δ) (hL:64≤L) (pay:Pay u L τ D)
    (hh:B.box.Far Y L) (gap:Y/B.box.vol ≤ 16*L^3) : B.FarInput Y τ D := by
  let c := 2*π*(τ:ℝ)^4
  have hp1 : 1 ≤ 2*π := by linarith only [Real.pi_gt_three]
  have ht4 : (1:ℝ) ≤ (τ:ℝ)^4 := one_le_pow₀ (by exact_mod_cast (show 1≤τ by have := pay.tau; omega))
  have hpc : 2*π ≤ c := le_mul_of_one_le_right (zero_le_one.trans hp1) ht4
  have hc : 1 ≤ c := hp1.trans hpc
  have hq := B.q₀_one f
  let F := max (c*B.box.height 0) (c*B.box.height Y)
  have hru {V:ℝ} (hv:V=0 ∨ V=Y) := hh B.box.q₀ V c hq le_rfl hv hc pay.arch
  have hF : F ≤ B.n ∧ B.period*F^2 ≤ B.t := by
    dsimp only [F]; rw [cast_period]; rcases le_total (c*B.box.height 0) (c*B.box.height Y) with h|h
    · rw [max_eq_right h]; exact (hru (Or.inr rfl)).2
    · rw [max_eq_left h]; exact (hru (Or.inl rfl)).2
  have hFpos : 0 ≤ F := le_trans (mul_nonneg (zero_le_one.trans hc) (div_nonneg (abs_nonneg _) (vol_pos _ f).le)) (le_max_left ..)
  refine ⟨F,hFpos,hF.1,hF.2,?_⟩
  intro V hV
  have hpcL : 2*π ≤ L := hpc.trans pay.arch
  have hpi := (hh _ _ _ hq le_rfl hV hp1 hpcL).1
  have hv := vol_pos _ f
  rw [←lo_volume _ f]
  refine ⟨?_,?_,?_⟩
  · apply (le_div_iff₀ hv).mp
    rw [mul_div_assoc]
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ (D:ℝ)) pay.Dle 4).trans hpi
  · apply cap_mul hv; rcases hV with rfl|rfl; exact le_max_left ..; exact le_max_right ..
  · have hr := (hh _ _ (1:ℝ) hq le_rfl hV le_rfl (by linarith only [hL])).1
    rw [one_mul] at hr
    apply (div_lt_div_iff_of_pos_right hv).mp
    apply gap.trans_lt (lt_of_lt_of_le _ hr)
    rw [show L^4=L*L^3 by ring]
    exact mul_lt_mul_of_pos_right (by linarith only [hL]) (pow_pos (by linarith only [hL]) _)

lemma low_input {Y L δ:ℝ} (f:B.Factors Y L δ) (h:B.box.Direct Y L) : B.LowInput Y L := by
  obtain ⟨hq,K,hKL,hK⟩ := h
  have hz : 0 < B.z := Nat.pos_of_mul_pos_right (by rw [f.split]; positivity [f.G,f.R])
  have hs : 0 < B.s := Nat.pos_of_mul_pos_left (by rw [f.split]; positivity [f.G,f.R])
  have hv : (0:ℝ)<B.v := by exact_mod_cast f.V
  refine ⟨by rwa [cast_period],K,hKL,?_⟩
  apply B.box.cofactor (w:=(B.off:ℝ)) rfl (B.lo_volume f) _ hv (by unfold off; positivity [f.E,f.E'])
    (by unfold loBase; positivity [f.P,f.P']) (by positivity [f.N]) (by positivity [f.T]) hK
  change (B.v:ℝ)*((B.A:ℝ)/B.v)=(B.A:ℝ); field_simp

lemma big_nontrivial {Y L δ:ℝ} {τ D:ℕ} (f:B.Factors Y L δ) (hτ:1≤τ) (h:B.BigInput Y τ D) : 1 < B.period := by
  obtain ⟨X,_,hX,_,_,hle,_⟩ := h
  have hpos : 0<τ^4*(16*B.p^3*X) := by positivity [f.P,hX,hτ]
  omega

lemma mod_nontrivial {Y:ℝ} {τ D:ℕ} (hτ:2≤τ) (hD:1≤D) (h:B.ModInput Y τ D) : 1 < B.period := by
  obtain ⟨_,J,_,_,_,_,hle,_⟩ := h
  have h : 2 ≤ τ^4*(3*D*(J+1))^2 := calc
    2 ≤ 2^4*(3*1*(0+1))^2 := by decide
    _ ≤ _ := by gcongr; exact Nat.zero_le _
  exact h.trans hle

/-- One polylogarithmic exponent and ONE pair of numerical choices per
parent length suffice at any prescribed final log-power accuracy. `J₀` is
available for independent truncation and coefficient budgets. -/
lemma schedule (B₀ J₀ A δ₀:ℝ) (hB:0≤B₀) (hA:0≤A) (hδ₀:0<δ₀) :
    ∃J:ℕ, J₀ ≤ J ∧ B₀+3 ≤ J ∧ ∀ᶠ Y:ℝ in atTop, let L := (Real.log Y)^J
      ∃τ D:ℕ, Pay ((Real.log Y)^A) L τ D ∧ ∀ (B:NatBox) (δ:ℝ), δ₀≤δ → δ≤1/5000 → B.Factors Y L δ →
        B.Active Y δ ⌊√Y/(Real.log Y)^(B₀+2)⌋₊ ⌊√Y*(Real.log Y)^B₀⌋₊ →
        (Y^(1/1250:ℝ) < B.period → B.BigInput Y τ D) ∧
        (B.period ≤ Y^(1/1250:ℝ) → Y^(12/25:ℝ) ≤ B.n ∧ Y^(12/25:ℝ) ≤ B.t ∧
          (B.FarInput Y τ D ∨ B.ModInput Y τ D ∨ B.LowInput Y L)) := by
  let J := ⌈max J₀ (max (B₀+3) (5*A+1))⌉₊
  have hJ := Nat.le_ceil (max J₀ (max (B₀+3) (5*A+1)))
  have hJ' : max (B₀+3) (5*A+1) ≤ (J:ℝ) := (le_max_right ..).trans hJ
  have hB' : B₀+3 ≤ (J:ℝ) := (le_max_left ..).trans hJ'
  refine ⟨J,(le_max_left ..).trans hJ,hB',?_⟩
  have H := (isLittleO_log_rpow_rpow_atTop (J:ℝ) (show 0<δ₀/1000 by positivity)).bound (one_pos : (0:ℝ)<1)
  filter_upwards [H,eventually_ge_atTop (1:ℝ),NatBox.eventual_radii B₀ J hB hB',
    eventually_pay A J hA ((le_max_right ..).trans hJ'), NatBox.on_radii B₀ J δ₀ hB hB' hδ₀] with Y hs hY hr hp hb
  dsimp only at hr hb ⊢
  simp only [Real.rpow_natCast] at hr hp hb
  obtain ⟨τ,D,pay⟩ := hp
  refine ⟨τ,D,pay,?_⟩
  intro B δ hlo hhi f a
  have br := hb _ _ hlo hhi f a
  rw [B.cast_period]
  refine ⟨fun hq => B.big_input f hr.1 pay (br.1 hq),?_⟩
  intro hq; obtain ⟨hn,ht,hl⟩ := br.2 hq
  refine ⟨hn,ht,?_⟩
  rcases hl with ha | hm | hd
  · have h0 := zero_le_one.trans hY
    have hs' : (Real.log Y)^J ≤ Y^(δ₀/1000) := by
      simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg (Real.log_nonneg hY) J),abs_of_nonneg (Real.rpow_nonneg h0 _),one_mul] using hs
    have paid := (B.input f a h0 hr.1 hr.2.1 hr.2.2).pay hY hhi
      (hs'.trans (Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hlo])))
    exact Or.inl (B.far_input f hr.1 pay ha paid.gap)
  · exact Or.inr (Or.inl (B.mod_input f hr.1 pay hm))
  · exact Or.inr (Or.inr (B.low_input f hd))

end NatBox
end Erdos970.HostScale31
