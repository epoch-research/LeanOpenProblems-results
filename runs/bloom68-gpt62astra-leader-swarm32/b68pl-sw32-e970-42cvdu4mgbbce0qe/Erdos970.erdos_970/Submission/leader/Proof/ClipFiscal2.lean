import Submission.Proof.Fiscal2
import Submission.Proof.ClipAPEndpoints2
import Submission.Proof.ResMobId2

/-! Dyadic closed-interval API for the signed clipped-count estimate. Very short
open windows are differences of two full windows, with no use of a pointwise mean
for `n/φ(n)`. The extra integer endpoint costs at most `2√n`. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Shelf2
open Restrict30 ClipCount31 Filter Finset Real
open scoped Classical
noncomputable section

/-- The prime-restricted Selberg coefficient. -/
def coeff (S : Set ℕ) (n : ℕ) : ℝ := mu S n * ((n:ℝ)/n.totient)

private lemma log_small (F : ℕ) : ∀ᶠ M : ℕ in atTop, (log M)^F ≤ sqrt M / 100 := by
  have e := (isLittleO_log_rpow_rpow_atTop (F:ℝ) (by norm_num:0<(1/2:ℝ))).bound (by norm_num : 0<(1/100:ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually e] with x hx
  simp only [rpow_natCast, Real.norm_of_nonneg (pow_nonneg (log_natCast_nonneg _) _),
    ←sqrt_eq_rpow,Real.norm_of_nonneg (sqrt_nonneg _)] at hx
  linarith only [hx]

private theorem pad_exists (F : ℕ) : ∀ᶠ M : ℕ in atTop, ∃ D : ℕ,
    2*(M:ℝ)/(log M)^(F+1) ≤ (D:ℝ) ∧ 3*(D:ℝ)*(log M)^F ≤ M ∧ 2*D ≤ M := by
  have hL : Tendsto (fun n : ℕ ↦ log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [log_small (F+1),hL.eventually_ge_atTop 20,eventually_ge_atTop 1] with M hs h20 hM
  let L := log (M:ℝ)
  change 20 ≤ L at h20
  have hLp : 0<L := by linarith
  have hL1 : 1≤L := by linarith
  let D := ⌈2*(M:ℝ)/L^(F+1)⌉₊
  have hD := Nat.le_ceil (2*(M:ℝ)/L^(F+1))
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hsmall : L^(F+1) ≤ (M:ℝ) := by
    apply hs.trans
    have h₁ := sq_sqrt (Nat.cast_nonneg (α:=ℝ) M)
    have h₂ : 0 ≤ sqrt (M:ℝ) := sqrt_nonneg _
    nlinarith
  have hadj : 1 ≤ (M:ℝ)/L^(F+1) := (le_div_iff₀ (pow_pos hLp _)).mpr (by simpa only [one_mul] using hsmall)
  have hDu : (D:ℝ) ≤ 3*(M:ℝ)/L^(F+1) := by
    have hh := Nat.ceil_lt_add_one (show 0≤2*(M:ℝ)/L^(F+1) by positivity)
    change (⌈2*(M:ℝ)/L^(F+1)⌉₊:ℝ) ≤ _
    calc _ ≤ 2*(M:ℝ)/L^(F+1)+1 := hh.le
         _ ≤ 2*(M:ℝ)/L^(F+1)+(M:ℝ)/L^(F+1) := by linarith only [hadj]
         _ = _ := by ring
  have hcost : 3*(D:ℝ)*L^F ≤ M := by
    calc _ ≤ 3*(3*(M:ℝ)/L^(F+1))*L^F := by gcongr
         _ = (9/L)*(M:ℝ) := by rw [pow_succ]; field_simp; norm_num
         _ ≤ 1*(M:ℝ) := by gcongr; exact (div_le_one hLp).mpr (by linarith)
         _ = (M:ℝ) := one_mul _
  refine ⟨D,hD,hcost,?_⟩
  have hh : 2*(D:ℝ) ≤ (M:ℝ) := by
    nlinarith only [hcost, mul_le_mul_of_nonneg_right (one_le_pow₀ hL1 (n:=F)) (Nat.cast_nonneg (α:=ℝ) D), Nat.cast_nonneg (α:=ℝ) D]
  exact_mod_cast hh

private lemma chain {q x y z : ℕ} (hxy : x≤y) (hyz : y≤z) (r:(ZMod q)ˣ) (f : ℕ→ℝ) :
    ∑n∈ap x y r,f n = (∑n∈ap x z r,f n) - ∑n∈ap y z r,f n := by
  apply eq_sub_of_add_eq
  simp only [ap,sum_filter]
  exact sum_Ioc_consecutive _ hxy hyz

/-- All open cells of one dyad, with arbitrarily economical absolute allowance
for the very short ones. -/
theorem all_cells (hfull : Full) (hs : Shelves) (F K : ℕ) : ∀ᶠ M : ℕ in atTop,
    ∀ q x y : ℕ, 0<q → (q:ℝ) ≤ (log M)^K → M ≤ x → x ≤ y → y ≤ 2*M →
    ∀ (S : Set ℕ) (u : (ZMod q)ˣ), |∑ n∈ap x y u,coeff S n| ≤
      ((y:ℝ)-x)/((q:ℝ)*(log M)^(0.25:ℝ)) + (M:ℝ)/((q:ℝ)*(log M)^F) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (weighted hfull hs (F+1) K)
  have hL : Tendsto (fun n : ℕ ↦ log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [pad_exists F,hL.eventually_ge_atTop 1,eventually_ge_atTop 1,eventually_ge_atTop N]
    with M hp hL1 hM hMN
  obtain ⟨D,hDl,hDu,hD2⟩ := hp
  intro q x y hq hQ hMx hxy hy S u
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hM0 : (0:ℝ)<M := by exact_mod_cast hM
  have hlog : ∀ n≥M, log M ≤ log n := fun n hn ↦ log_le_log hM0 (Nat.cast_le.mpr hn)
  have hl : 0<log M := by linarith only [hL1]
  have h0 : 0 ≤ (y:ℝ)-x := sub_nonneg.mpr (Nat.cast_le.mpr hxy)
  have lower (a : ℕ) (ha : M ≤ a) (ha' : a ≤ 2*M) : (a:ℝ)/(log a)^(F+1) ≤ D := by
    apply le_trans _ hDl
    gcongr
    · exact_mod_cast ha'
  have long (a b : ℕ) (ha : M ≤ a) (ha' : a ≤ 2*M) (hab : a ≤ b) (hb : b ≤ 2*a)
      (hlen : (D:ℝ) ≤ (b:ℝ)-a) :
      |∑ n∈ap a b u,coeff S n| ≤ ((b:ℝ)-a)/((q:ℝ)*(log M)^(0.25:ℝ)) := by
    have hQa : (q:ℝ)≤(log a)^K := hQ.trans (pow_le_pow_left₀ hl.le (hlog a ha) _)
    apply (hN a (hMN.trans ha) b q hab hb hq hQa ((lower a ha ha').trans hlen) S u).trans
    have h₀ : 0≤(b:ℝ)-a := sub_nonneg.mpr (Nat.cast_le.mpr hab)
    gcongr
  by_cases hlen : (D:ℝ) ≤ (y:ℝ)-x
  · exact (long _ _ hMx (hxy.trans hy) hxy (by omega) hlen).trans (le_add_of_nonneg_right (by positivity))
  · have hlen' : (y:ℝ)-x < D := lt_of_not_ge hlen
    have hDy : y ≤ x+D := by
      have hh : (y:ℝ) ≤ (x:ℝ)+D := by linarith
      exact_mod_cast hh
    have hxz : y+D ≤ 2*x := by omega
    have hyz : y+D ≤ 2*y := by omega
    have hxZ := long x (y+D) hMx (hxy.trans hy) (by omega) hxz (by rw [Nat.cast_add]; linarith)
    have hyZ := long y (y+D) (hMx.trans hxy) hy (by omega) hyz (by rw [Nat.cast_add]; linarith)
    rw [chain hxy (Nat.le_add_right y D) u (coeff S)]
    apply (abs_sub _ _).trans
    apply (add_le_add hxZ hyZ).trans
    apply le_trans _ (le_add_of_nonneg_left (div_nonneg h0 (by positivity)))
    rw [←add_div, Nat.cast_add]
    have hmono : 1 ≤ (log M)^(0.25:ℝ) := one_le_rpow hL1 (by norm_num)
    calc ((y:ℝ)+D-x+(y+D-y))/((q:ℝ)*(log M)^(0.25:ℝ)) ≤ (3*(D:ℝ))/((q:ℝ)*1) := by gcongr; linarith
         _ ≤ (M:ℝ)/((q:ℝ)*(log M)^F) := by
           rw [mul_one]; apply (div_le_div_iff₀ hq0 (by positivity)).2
           apply le_of_eq_of_le _ (mul_le_mul_of_nonneg_right hDu hq0.le); ring

private lemma endpoint (S : Set ℕ) {n M : ℕ} (hn : 0 < n) (hn' : n ≤ 2*M) :
    |coeff S n| ≤ 4*sqrt M := by
  have hp : 0 < (n.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hr : (n:ℝ)/n.totient ≤ 2*sqrt n := by
    apply (div_le_iff₀ hp).mpr
    have h := mul_le_mul_of_nonneg_left (sqrt_le_two_phi n) (sqrt_nonneg (n:ℝ))
    nlinarith only [h,sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
  have hm : sqrt (n:ℝ) ≤ 2*sqrt (M:ℝ) := by
    have hn'' : (n:ℝ) ≤ 2*(M:ℝ) := by exact_mod_cast hn'
    nlinarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),sq_sqrt (Nat.cast_nonneg (α:=ℝ) M),
      sqrt_nonneg (n:ℝ),sqrt_nonneg (M:ℝ),hn'',Nat.cast_nonneg (α:=ℝ) M]
  dsimp only [coeff]; rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)/n.totient)]
  calc _ ≤ 1*(2*sqrt n) := by gcongr; exact abs_mu_le_one S n
       _ ≤ _ := by linarith only [hm]

/-- Uniform closed AP bound, including the singleton and modulus-one cells. -/
theorem ap_bound (hfull : Full) (hs : Shelves) (F K : ℕ) : ∀ᶠ M : ℕ in atTop,
    ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (log M)^K → ∀ S : Set ℕ,
    APBound (fun m : ℤ ↦ coeff S m.toNat) (M:ℤ) (2*(M:ℤ)-1) q
      (((log M)^(0.25:ℝ))⁻¹) ((M:ℝ)/((q:ℝ)*(log M)^F)) := by
  have hL : Tendsto (fun n : ℕ ↦ log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [all_cells hfull hs (F+1) K,log_small (K+(F+1)),hL.eventually_ge_atTop 2,eventually_ge_atTop 1]
    with M hall hprice hL2 hM
  intro q hq hQ S l r t hMl hlr hr ht
  let u := fiscalUnit (Q:=(q:ℤ)) (by positivity) ht
  have hl : 0 ≤ l := by omega
  have hrp : 0 ≤ r := by omega
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hL0 : 0<log M := by linarith only [hL2]
  have hlr' : l.toNat ≤ r.toNat := by omega
  have hMl' : M ≤ l.toNat := by omega
  have hrM' : r.toNat ≤ 2*M := by omega
  rw [sum_Icc_eq_left_add_ap hl hlr (show 0≤(q:ℤ) by positivity) ht (coeff S)]
  have hcell := hall q l.toNat r.toNat hq hQ hMl' hlr' hrM' S u
  have he : |coeff S l.toNat| ≤ (M:ℝ)/((q:ℝ)*(log M)^(F+1)) := by
    apply (endpoint (M:=M) S (by omega) (by omega)).trans
    apply (le_div_iff₀ (by positivity)).mpr
    calc 4*sqrt M*((q:ℝ)*(log M)^(F+1)) ≤ 4*sqrt M*((log M)^K*(log M)^(F+1)) := by gcongr
         _ = 4*sqrt M*(log M)^(K+(F+1)) := by rw [pow_add _ K (F+1)]
         _ ≤ 4*sqrt M*(sqrt M/100) := by gcongr
         _ ≤ (M:ℝ) := by nlinarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) M),Nat.cast_nonneg (α:=ℝ) M]
  have he' : |if l ≡ t [ZMOD (q:ℤ)] then coeff S l.toNat else 0| ≤ (M:ℝ)/((q:ℝ)*(log M)^(F+1)) := by
    split_ifs; exact he
    rw [abs_zero]; positivity
  apply (abs_add_le _ _).trans
  apply (add_le_add he' hcell).trans
  have hcl : (l.toNat:ℝ)=(l:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hl
  have hcr : (r.toNat:ℝ)=(r:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hrp
  rw [hcl,hcr,Int.cast_sub,Int.cast_natCast]
  calc _ = ((log M)^(0.25:ℝ))⁻¹*((r:ℝ)-(l:ℝ))/q + 2*(M:ℝ)/((q:ℝ)*(log M)^(F+1)) := by ring
       _ ≤ _ := by
         gcongr 1
         rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
         calc (2*(M:ℝ))*((q:ℝ)*(log M)^F) = (2*(M:ℝ)*(q:ℝ))*(log M)^F := by ring
              _ ≤ (log M*(M:ℝ)*(q:ℝ))*(log M)^F := by gcongr
              _ = _ := by ring

private lemma pay_power {δ a b : ℝ} (hδ : 0 < δ) (hab : a < b) :
    ∀ᶠ L : ℝ in atTop, L^a ≤ (δ*L)^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop ((δ^b)⁻¹), eventually_gt_atTop 0]
    with L h hL
  change (δ^b)⁻¹ ≤ L^(b-a) at h
  have hδb : 0<δ^b := rpow_pos_of_pos hδ _
  rw [mul_rpow hδ.le hL.le]
  have e : L^b=L^(b-a)*L^a := by rw [←rpow_add hL,sub_add_cancel]
  rw [e]
  calc L^a = δ^b*((δ^b)⁻¹*L^a) := by field_simp
       _ ≤ _ := by gcongr

/-- Budget on the global host scale `log Y`; all dyads with `Y^δ ≤ M` and
all primitive moduli `q ≤ (log Y)^T` are allowed simultaneously. -/
theorem ambient (hfull : Full) (hs : Shelves) {δ : ℝ} (hδ : 0 < δ) (F T : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ M q : ℕ, Y^δ ≤ (M:ℝ) → 0 < q → (q:ℝ) ≤ (log Y)^T →
      ∀ S : Set ℕ, APBound (fun m : ℤ ↦ coeff S m.toNat) (M:ℤ) (2*(M:ℤ)-1) q
        (((log Y)^(0.2:ℝ))⁻¹) ((M:ℝ)/((q:ℝ)*(log Y)^F)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ap_bound hfull hs (F+1) (T+1))
  filter_upwards [(tendsto_rpow_atTop hδ).eventually_ge_atTop (N:ℝ),tendsto_log_atTop.eventually_ge_atTop 2,
    eventually_gt_atTop 0,tendsto_log_atTop.eventually (pay_power (a:=(T:ℝ)) (b:=((T+1:ℕ):ℝ)) hδ (by norm_num)),
    tendsto_log_atTop.eventually (pay_power (a:=(F:ℝ)) (b:=((F+1:ℕ):ℝ)) hδ (by norm_num)),
    tendsto_log_atTop.eventually (pay_power (a:=0.2) (b:=0.25) hδ (by norm_num))]
    with Y hNY hLy2 hY hPT hPF hPa
  intro M q hMY hq hQ S
  have hNM : N≤M := by exact_mod_cast hNY.trans hMY
  have hL : 0<log Y := by linarith only [hLy2]
  have hD : δ*log Y ≤ log M := by rw [←log_rpow hY]; exact log_le_log (rpow_pos_of_pos hY _) hMY
  have hlog : 0<log M := (mul_pos hδ hL).trans_le hD
  simp only [rpow_natCast] at hPT hPF
  have hQM : (q:ℝ) ≤ (log M)^(T+1) := hQ.trans <| hPT.trans <| pow_le_pow_left₀ (by positivity) hD _
  have hβ : (log Y)^F ≤ (log M)^(F+1) := hPF.trans (pow_le_pow_left₀ (by positivity) hD _)
  have hα : (log Y)^(0.2:ℝ) ≤ (log M)^(0.25:ℝ) := hPa.trans (rpow_le_rpow (by positivity) hD (by norm_num))
  intro l r t hl hlr hr ht
  apply (hN M hNM q hq hQM S l r t hl hlr hr ht).trans
  have hrl : (0:ℝ) ≤ ((r-l:ℤ):ℝ) := by exact_mod_cast sub_nonneg.mpr hlr
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  simp only [Int.cast_natCast]
  gcongr

/-- Exact alignment of the two reconstructions of the frozen coefficient. -/
theorem coeff_eq (S : Set ℕ) (n : ℕ) : coeff S n = ResMob2.muS S n * ((n:ℝ)/n.totient) := by
  dsimp only [coeff]; congr 1
  change (((if All S n then ArithmeticFunction.moebius n else 0):ℤ):ℝ)= _
  rw [Int.cast_ite,Int.cast_zero]; rfl

end
end Erdos970.Shelf2
