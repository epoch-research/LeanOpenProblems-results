import Submission.FanPrepare713
import Submission.StabMain713
import Submission.FanPure713
import Submission.OffQuotient713

/-! # Incompatibility of universal power asymptotics with the fan-and-book obstruction -/

open Filter Finset SimpleGraph
open scoped Classical
namespace Erdos713.FanSettlement
open FanPure FanGuest Stab QuotScalar

private theorem compare_sizes (k : ℕ) (hk : 1000 ≤ k) :
    (fiberSize k : ℝ) ≤ (Fintype.card (AP k (extra k)) : ℝ) ∧
    (Fintype.card (AP k (extra k)) : ℝ) ≤ 1.001*(fiberSize k : ℝ) := by
  have hx : (1000:ℝ) ≤ k := by exact_mod_cast hk
  simp only [card_AP, extra, fiberSize, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]
  constructor
  · nlinarith only [hx]
  · nlinarith only [hx,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- The original universal hypothesis forces near-peak graphs at orders `2*r*4^j`.
The binary lower bound supplies the peak scale; the stability and quotient theorems
force the square-root quotient order to be near a power of two at that same scale. -/
theorem not_conj : ¬ Conj := by
  classical
  intro hconj
  obtain ⟨ζ, hz, stable⟩ := relative_stability (ε := eps) (by norm_num [eps])
  obtain ⟨k₀,hpre⟩ := FanPrepare.prepare.{0} ζ hz
  let k := max k₀ 1000
  have hk : 1000 ≤ k := le_max_right ..
  have hk0 : 0 < k := by omega
  obtain ⟨n₀,prep⟩ := hpre k (le_max_left ..)
  let R : ℝ := Fintype.card (AP k (extra k))
  obtain ⟨hrR,hRr⟩ := compare_sizes k hk
  have hR1 : 1 ≤ R := by dsimp only [R]; rw [card_AP]; exact_mod_cast (by omega : 1 ≤ 29 + 2*k*extra k)
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have he := offorder_extremizers hconj hk0 (η := ζ/4) (by positivity)
  have hnlim : Tendsto (offOrder k) atTop atTop := order_tendsto (r := 2*fiberSize k)
    (by unfold fiberSize; positivity)
  have hslim : Tendsto (fun j : ℕ => Real.sqrt (offOrder k j : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hnlim)
  have hl := hslim.eventually_ge_atTop (Real.sqrt R / ζ)
  have hm := hslim.eventually_ge_atTop (Real.sqrt R / rho)
  have hbud := hslim.eventually_ge_atTop ((2*((FanLift.size k : ℝ)+100))*Real.sqrt R / ell)
  have hQ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop
    ((10 : ℝ)^22)
  have hbad : ∀ᶠ j : ℕ in atTop, False := by
    filter_upwards [he,hnlim.eventually_ge_atTop n₀,hl,hm,hbud,hQ] with j hj hlarge hl hm hbud hQ
    let n := offOrder k j
    have hn0 : 0 < n := by dsimp [n,offOrder,fiberSize]; positivity
    have hn : 0 < (n:ℝ) := by exact_mod_cast hn0
    have hcard : nr (Fin n) = (n : ℝ) := by simp [nr]
    let D := Real.sqrt (R*(n:ℝ))
    have hD : 0 < D := Real.sqrt_pos.mpr (mul_pos hR hn)
    have hd₂ : D^2 = R*(n:ℝ) := Real.sq_sqrt (mul_nonneg hR.le hn.le)
    have hde : D = Real.sqrt R * Real.sqrt (n:ℝ) := Real.sqrt_mul hR.le _
    change Real.sqrt R / ζ ≤ Real.sqrt (n:ℝ) at hl
    change Real.sqrt R / rho ≤ Real.sqrt (n:ℝ) at hm
    change _ / ell ≤ Real.sqrt (n:ℝ) at hbud
    have hdn : D ≤ ζ * (n:ℝ) := by
      calc
        D = Real.sqrt R * Real.sqrt (n:ℝ) := hde
        _ ≤ (Real.sqrt (n:ℝ)*ζ)*Real.sqrt (n:ℝ) := mul_le_mul_of_nonneg_right ((div_le_iff₀ hz).mp hl) (Real.sqrt_nonneg _)
        _ = ζ*(n:ℝ) := by rw [mul_comm (Real.sqrt (n:ℝ)) ζ, mul_assoc, Real.mul_self_sqrt hn.le]
    have hρ : R ≤ rho*D := by
      have h₁ := (div_le_iff₀ (by norm_num [rho] : 0 < rho)).mp hm
      nlinarith only [Real.sq_sqrt hR.le, hde, mul_le_mul_of_nonneg_left h₁ hsR.le,
        congrArg (fun x => rho*x) hde]
    have hb : 2*((FanLift.size k:ℝ)+100) ≤ ell*D/R := by
      apply (le_div_iff₀ hR).mpr
      have h₁ := (div_le_iff₀ (by norm_num [ell] : 0 < ell)).mp hbud
      calc
        _ = (2*((FanLift.size k:ℝ)+100)*Real.sqrt R) * Real.sqrt R := by rw [mul_assoc (2*((FanLift.size k:ℝ)+100)) (Real.sqrt R) (Real.sqrt R),Real.mul_self_sqrt hR.le]
        _ ≤ (Real.sqrt (n:ℝ)*ell) * Real.sqrt R := mul_le_mul_of_nonneg_right h₁ hsR.le
        _ = _ := by rw [hde]; ring
    obtain ⟨G, hg, hed⟩ := hj
    have hge : (1-ζ/4)*(k:ℝ)*nr (Fin n)*Real.sqrt (nr (Fin n)) ≤ G.edgeFinset.card := by
      rw [hcard]
      rw [FanBook.flags_eq_twice_card_edges] at hed
      change (1-ζ/4)*(2*(k:ℝ))*(n:ℝ)*Real.sqrt (n:ℝ) ≤ 2*(G.edgeFinset.card:ℝ) at hed
      linarith only [hed]
    obtain ⟨H, hHG, hflag, hcaps⟩ := prep G hg (by simpa only [Fintype.card_fin] using hlarge) hge
    have hflag' : (1-ζ)*nr (Fin n)*D ≤ flags H := by simpa only [n, D, R, nr, Fintype.card_fin] using hflag
    have hc : ∀ H' ≤ H, ∃ L, Caps H' L R D ζ := by simpa only [n, D, R, nr, Fintype.card_fin] using hcaps
    obtain ⟨J,B,hJH,hblocks⟩ := stable H (R := R) (D := D)
      (hcard.symm ▸ hn) hR1 hD (hcard.symm ▸ hd₂) (hcard.symm ▸ hdn) hflag' hc
    have horder : nr (Fin n) = 2*(fiberSize k : ℝ)*((2:ℝ)^j)^2 := by
      simp only [hcard,n,offOrder,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact OffQuotient.obstruction J B hblocks (by omega) (fun e => hg (e.trans (.of_le (hJH.trans hHG))))
      (hcard.symm ▸ hn) hD hR (hcard.symm ▸ hd₂) hρ hrR hRr hb horder hQ
  exact hbad.exists.elim fun _ h => h

end Erdos713.FanSettlement
