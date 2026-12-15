import Submission.BoseNinetyLower
import Submission.BoseNinetyUpper

/-!
# Asymptotic conversion of the four-period expanded-scale certificates

The displayed coefficients are rational weakenings of the exact dual sums.
The coefficients, their directions, the eventual bounds, and the final
liminf/limsup relations are proved here rather than imported from the LP.
-/

open Filter Finset Real Topology Asymptotics
open scoped Asymptotics Chebyshev
open LeanPool.Zeta3Irrational.ChebyshevAux
open BoseRefinedChebyshev PsiRefinements BoseCoupledBounds BoseSharperChebyshev
open BoseCorrelatedBounds BoseWindowCertificate BoseFourPeriodWindows BoseNinetyLower BoseNinetyUpper

namespace BoseNinetyExactLimits

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

/-- Lower relation using rigorously rounded rational coefficients. -/
theorem L_relation : (80356326209/71507135700 : ℝ) * a + (2998174365102323293660283668783707831923/28046575840081462141290830399664738456000 : ℝ) * L - (7177839424236825713842398517663847591963431411/39844230096901749531748454488733515961356147200 : ℝ) * H ≤ L := by
  apply le_of_forall_pos_sub_le
  intro η hη
  let δ := η / 10
  have hδ : 0 < δ := by dsimp [δ]; linarith
  apply le_liminf_of_le ratio_cobounded_below
  filter_upwards [eventually_U_lower δ hδ,
    eventually_U_lower_div 6 (by norm_num) δ hδ,
    eventually_U_upper_div 7 (by norm_num) δ hδ,
    eventually_U_lower_div 10 (by norm_num) δ hδ,
    eventually_U_upper_div 11 (by norm_num) δ hδ,
    eventually_U_lower_div 12 (by norm_num) δ hδ,
    eventually_U_upper_div 13 (by norm_num) δ hδ,
    eventually_U_lower_div 15 (by norm_num) δ hδ,
    eventually_U_upper_div 17 (by norm_num) δ hδ,
    eventually_U_lower_div 20 (by norm_num) δ hδ,
    eventually_U_upper_div 23 (by norm_num) δ hδ,
    eventually_U_lower_div 24 (by norm_num) δ hδ,
    eventually_U_upper_div 29 (by norm_num) δ hδ,
    eventually_U_lower_div 36 (by norm_num) δ hδ,
    eventually_U_upper_div 42 (by norm_num) δ hδ,
    eventually_U_lower_div 49 (by norm_num) δ hδ,
    eventually_U_lower_div 55 (by norm_num) δ hδ,
    eventually_U_lower_div 60 (by norm_num) δ hδ,
    eventually_U_upper_div 66 (by norm_num) δ hδ,
    eventually_U_upper_div 70 (by norm_num) δ hδ,
    eventually_U_lower_div 72 (by norm_num) δ hδ,
    eventually_U_upper_div 84 (by norm_num) δ hδ,
    eventually_U_lower_div 90 (by norm_num) δ hδ,
    eventually_U_lower_div 91 (by norm_num) δ hδ,
    eventually_U_upper_div 100 (by norm_num) δ hδ,
    eventually_U_upper_div 105 (by norm_num) δ hδ,
    eventually_U_upper_div 112 (by norm_num) δ hδ,
    eventually_U_lower_div 119 (by norm_num) δ hδ,
    eventually_U_lower_div 120 (by norm_num) δ hδ,
    eventually_U_lower_div 126 (by norm_num) δ hδ,
    eventually_U_upper_div 130 (by norm_num) δ hδ,
    eventually_U_upper_div 132 (by norm_num) δ hδ,
    eventually_U_upper_div 140 (by norm_num) δ hδ,
    eventually_U_lower_div 144 (by norm_num) δ hδ,
    eventually_U_upper_div 168 (by norm_num) δ hδ,
    eventually_U_lower_div 180 (by norm_num) δ hδ,
    eventually_U_upper_div 196 (by norm_num) δ hδ,
    eventually_U_lower_div 200 (by norm_num) δ hδ,
    eventually_U_lower_div 220 (by norm_num) δ hδ,
    eventually_U_upper_div 260 (by norm_num) δ hδ,
    eventually_U_upper_div 280 (by norm_num) δ hδ,
    eventually_U_lower_div 300 (by norm_num) δ hδ,
    eventually_U_lower_div 360 (by norm_num) δ hδ,
    eventually_lower_div 90 (by norm_num) δ hδ,
    eventually_lower_div 120 (by norm_num) δ hδ,
    eventually_lower_div 143 (by norm_num) δ hδ,
    eventually_lower_div 287 (by norm_num) δ hδ,
    eventually_lower_div 288 (by norm_num) δ hδ,
    eventually_lower_div 432 (by norm_num) δ hδ,
    eventually_lower_div 480 (by norm_num) δ hδ,
    eventually_lower_div 539 (by norm_num) δ hδ,
    eventually_lower_div 540 (by norm_num) δ hδ,
    eventually_lower_div 720 (by norm_num) δ hδ,
    eventually_lower_div 864 (by norm_num) δ hδ,
    eventually_lower_div 899 (by norm_num) δ hδ,
    eventually_lower_div 900 (by norm_num) δ hδ,
    eventually_lower_div 1073 (by norm_num) δ hδ,
    eventually_lower_div 1079 (by norm_num) δ hδ,
    eventually_lower_div 1080 (by norm_num) δ hδ,
    eventually_lower_div 1189 (by norm_num) δ hδ,
    eventually_lower_div 1711 (by norm_num) δ hδ,
    eventually_lower_div 1716 (by norm_num) δ hδ,
    eventually_lower_div 1717 (by norm_num) δ hδ,
    eventually_lower_div 1728 (by norm_num) δ hδ,
    eventually_lower_div 1769 (by norm_num) δ hδ,
    eventually_lower_div 1800 (by norm_num) δ hδ,
    eventually_lower_div 2156 (by norm_num) δ hδ,
    eventually_lower_div 2160 (by norm_num) δ hδ,
    eventually_lower_div 2838 (by norm_num) δ hδ,
    eventually_lower_div 2856 (by norm_num) δ hδ,
    eventually_lower_div 3600 (by norm_num) δ hδ,
    eventually_lower_div 4290 (by norm_num) δ hδ,
    eventually_lower_div 4300 (by norm_num) δ hδ,
    eventually_lower_div 4305 (by norm_num) δ hδ,
    eventually_lower_div 4800 (by norm_num) δ hδ,
    eventually_lower_div 7194 (by norm_num) δ hδ,
    eventually_lower_div 7200 (by norm_num) δ hδ,
    eventually_lower_div 8624 (by norm_num) δ hδ,
    eventually_lower_div 8640 (by norm_num) δ hδ,
    eventually_lower_div 8844 (by norm_num) δ hδ,
    eventually_lower_div 8848 (by norm_num) δ hδ,
    eventually_lower_div 8900 (by norm_num) δ hδ,
    eventually_lower_div 11232 (by norm_num) δ hδ,
    eventually_lower_div 11830 (by norm_num) δ hδ,
    eventually_lower_div 11865 (by norm_num) δ hδ,
    eventually_lower_div 11880 (by norm_num) δ hδ,
    eventually_lower_div 14308 (by norm_num) δ hδ,
    eventually_lower_div 14364 (by norm_num) δ hδ,
    eventually_lower_div 14388 (by norm_num) δ hδ,
    eventually_lower_div 14840 (by norm_num) δ hδ,
    eventually_lower_div 14952 (by norm_num) δ hδ,
    eventually_lower_div 22000 (by norm_num) δ hδ,
    eventually_upper_div 43 (by norm_num) δ hδ,
    eventually_upper_div 59 (by norm_num) δ hδ,
    eventually_upper_div 71 (by norm_num) δ hδ,
    eventually_upper_div 89 (by norm_num) δ hδ,
    eventually_upper_div 138 (by norm_num) δ hδ,
    eventually_upper_div 170 (by norm_num) δ hδ,
    eventually_upper_div 174 (by norm_num) δ hδ,
    eventually_upper_div 234 (by norm_num) δ hδ,
    eventually_upper_div 285 (by norm_num) δ hδ,
    eventually_upper_div 348 (by norm_num) δ hδ,
    eventually_upper_div 350 (by norm_num) δ hδ,
    eventually_upper_div 354 (by norm_num) δ hδ,
    eventually_upper_div 420 (by norm_num) δ hδ,
    eventually_upper_div 426 (by norm_num) δ hδ,
    eventually_upper_div 630 (by norm_num) δ hδ,
    eventually_upper_div 636 (by norm_num) δ hδ,
    eventually_upper_div 642 (by norm_num) δ hδ,
    eventually_upper_div 645 (by norm_num) δ hδ,
    eventually_upper_div 696 (by norm_num) δ hδ,
    eventually_upper_div 705 (by norm_num) δ hδ,
    eventually_upper_div 710 (by norm_num) δ hδ,
    eventually_upper_div 715 (by norm_num) δ hδ,
    eventually_upper_div 830 (by norm_num) δ hδ,
    eventually_upper_div 840 (by norm_num) δ hδ,
    eventually_upper_div 1008 (by norm_num) δ hδ,
    eventually_upper_div 1010 (by norm_num) δ hδ,
    eventually_upper_div 1014 (by norm_num) δ hδ,
    eventually_upper_div 1020 (by norm_num) δ hδ,
    eventually_upper_div 1032 (by norm_num) δ hδ,
    eventually_upper_div 1035 (by norm_num) δ hδ,
    eventually_upper_div 1044 (by norm_num) δ hδ,
    eventually_upper_div 1045 (by norm_num) δ hδ,
    eventually_upper_div 1050 (by norm_num) δ hδ,
    eventually_upper_div 1056 (by norm_num) δ hδ,
    eventually_upper_div 1060 (by norm_num) δ hδ,
    eventually_upper_div 1065 (by norm_num) δ hδ,
    eventually_upper_div 1070 (by norm_num) δ hδ,
    eventually_upper_div 1400 (by norm_num) δ hδ,
    eventually_upper_div 1584 (by norm_num) δ hδ,
    eventually_upper_div 1595 (by norm_num) δ hδ,
    eventually_upper_div 1680 (by norm_num) δ hδ,
    eventually_upper_div 1695 (by norm_num) δ hδ,
    eventually_upper_div 1704 (by norm_num) δ hδ,
    eventually_upper_div 1705 (by norm_num) δ hδ,
    eventually_upper_div 1710 (by norm_num) δ hδ,
    eventually_upper_div 2035 (by norm_num) δ hδ,
    eventually_upper_div 2040 (by norm_num) δ hδ,
    eventually_upper_div 2088 (by norm_num) δ hδ,
    eventually_upper_div 2100 (by norm_num) δ hδ,
    eventually_upper_div 2107 (by norm_num) δ hδ,
    eventually_upper_div 2140 (by norm_num) δ hδ,
    eventually_upper_div 2530 (by norm_num) δ hδ,
    eventually_upper_div 2580 (by norm_num) δ hδ,
    eventually_upper_div 2628 (by norm_num) δ hδ,
    eventually_upper_div 2640 (by norm_num) δ hδ,
    eventually_upper_div 2695 (by norm_num) δ hδ,
    eventually_upper_div 2790 (by norm_num) δ hδ,
    eventually_upper_div 2800 (by norm_num) δ hδ,
    eventually_upper_div 3400 (by norm_num) δ hδ,
    eventually_upper_div 3420 (by norm_num) δ hδ,
    eventually_upper_div 4032 (by norm_num) δ hδ,
    eventually_upper_div 4200 (by norm_num) δ hδ,
    eventually_upper_div 4230 (by norm_num) δ hδ,
    eventually_upper_div 4235 (by norm_num) δ hδ,
    eventually_upper_div 4248 (by norm_num) δ hδ,
    eventually_upper_div 4260 (by norm_num) δ hδ,
    eventually_upper_div 4284 (by norm_num) δ hδ,
    eventually_upper_div 5340 (by norm_num) δ hδ,
    eventually_upper_div 5341 (by norm_num) δ hδ,
    eventually_upper_div 5376 (by norm_num) δ hδ,
    eventually_upper_div 7056 (by norm_num) δ hδ,
    eventually_upper_div 7128 (by norm_num) δ hδ,
    eventually_upper_div 7140 (by norm_num) δ hδ,
    eventually_upper_div 7189 (by norm_num) δ hδ,
    eventually_upper_div 8460 (by norm_num) δ hδ,
    eventually_upper_div 8496 (by norm_num) δ hδ,
    eventually_upper_div 8520 (by norm_num) δ hδ,
    eventually_upper_div 8580 (by norm_num) δ hδ,
    eventually_upper_div 8600 (by norm_num) δ hδ,
    eventually_upper_div 10591 (by norm_num) δ hδ,
    eventually_upper_div 10600 (by norm_num) δ hδ,
    eventually_upper_div 10710 (by norm_num) δ hδ,
    eventually_upper_div 10752 (by norm_num) δ hδ,
    eventually_upper_div 11160 (by norm_num) δ hδ,
    eventually_upper_div 11200 (by norm_num) δ hδ,
    eventually_upper_div 11214 (by norm_num) δ hδ,
    eventually_upper_div 13440 (by norm_num) δ hδ,
    eventually_upper_div 13447 (by norm_num) δ hδ,
    eventually_upper_div 13464 (by norm_num) δ hδ,
    eventually_upper_div 13482 (by norm_num) δ hδ,
    eventually_upper_div 14280 (by norm_num) δ hδ,
    eventually_upper_div 14300 (by norm_num) δ hδ,
    eventually_upper_div 17800 (by norm_num) δ hδ,
    eventually_upper_div 21400 (by norm_num) δ hδ,
    eventually_upper_div 21420 (by norm_num) δ hδ,
    eventually_upper_div 21960 (by norm_num) δ hδ,
    eventually_upper_div 28600 (by norm_num) δ hδ,
    eventually_ge_atTop (1 : ℝ)]
    with x hU1z hU6z hU7o hU10z hU11o hU12z hU13o hU15z hU17o hU20z hU23o hU24z hU29o hU36z hU42o hU49z hU55z hU60z hU66o hU70o hU72z hU84o hU90z hU91z hU100o hU105o hU112o hU119z hU120z hU126z hU130o hU132o hU140o hU144z hU168o hU180z hU196o hU200z hU220z hU260o hU280o hU300z hU360z hL90 hL120 hL143 hL287 hL288 hL432 hL480 hL539 hL540 hL720 hL864 hL899 hL900 hL1073 hL1079 hL1080 hL1189 hL1711 hL1716 hL1717 hL1728 hL1769 hL1800 hL2156 hL2160 hL2838 hL2856 hL3600 hL4290 hL4300 hL4305 hL4800 hL7194 hL7200 hL8624 hL8640 hL8844 hL8848 hL8900 hL11232 hL11830 hL11865 hL11880 hL14308 hL14364 hL14388 hL14840 hL14952 hL22000 hH43 hH59 hH71 hH89 hH138 hH170 hH174 hH234 hH285 hH348 hH350 hH354 hH420 hH426 hH630 hH636 hH642 hH645 hH696 hH705 hH710 hH715 hH830 hH840 hH1008 hH1010 hH1014 hH1020 hH1032 hH1035 hH1044 hH1045 hH1050 hH1056 hH1060 hH1065 hH1070 hH1400 hH1584 hH1595 hH1680 hH1695 hH1704 hH1705 hH1710 hH2035 hH2040 hH2088 hH2100 hH2107 hH2140 hH2530 hH2580 hH2628 hH2640 hH2695 hH2790 hH2800 hH3400 hH3420 hH4032 hH4200 hH4230 hH4235 hH4248 hH4260 hH4284 hH5340 hH5341 hH5376 hH7056 hH7128 hH7140 hH7189 hH8460 hH8496 hH8520 hH8580 hH8600 hH10591 hH10600 hH10710 hH10752 hH11160 hH11200 hH11214 hH13440 hH13447 hH13464 hH13482 hH14280 hH14300 hH17800 hH21400 hH21420 hH21960 hH28600 hx
  have hxpos : 0 < x := by linarith
  have hδx : 0 ≤ δ * x := mul_nonneg hδ.le hxpos.le
  have hLx : 0 ≤ L * x := mul_nonneg (BoseChebyshev.a_pos.le.trans a_le_L) hxpos.le
  have hHx : 0 ≤ H * x := mul_nonneg H_pos.le hxpos.le
  have hax : 0 ≤ a * x := mul_nonneg BoseChebyshev.a_pos.le hxpos.le
  have hc := lower_pointwise x hxpos
  have hLt : (2998174365102323293660283668783707831923/28046575840081462141290830399664738456000 : ℝ) * (L - δ) * x ≤ (ψ (x / 90) + ψ (x / 120) + 2 * ψ (x / 143) + ψ (x / 287) + 2 * ψ (x / 288) + ψ (x / 432) + ψ (x / 480) + ψ (x / 539) + 3 * ψ (x / 540) + 6 * ψ (x / 720) + 4 * ψ (x / 864) + ψ (x / 899) + 5 * ψ (x / 900) + ψ (x / 1073) + ψ (x / 1079) + 8 * ψ (x / 1080) + ψ (x / 1189) + ψ (x / 1711) + 2 * ψ (x / 1716) + ψ (x / 1717) + ψ (x / 1728) + ψ (x / 1769) + 7 * ψ (x / 1800) + ψ (x / 2156) + 11 * ψ (x / 2160) + ψ (x / 2838) + 2 * ψ (x / 2856) + 10 * ψ (x / 3600) + ψ (x / 4290) + ψ (x / 4300) + 2 * ψ (x / 4305) + 3 * ψ (x / 4800) + 2 * ψ (x / 7194) + 8 * ψ (x / 7200) + ψ (x / 8624) + 3 * ψ (x / 8640) + 2 * ψ (x / 8844) + ψ (x / 8848) + ψ (x / 8900) + ψ (x / 11232) + ψ (x / 11830) + 2 * ψ (x / 11865) + ψ (x / 11880) + ψ (x / 14308) + ψ (x / 14364) + ψ (x / 14388) + 2 * ψ (x / 14840) + ψ (x / 14952) + ψ (x / 22000)) := by
    linear_combination
      hL90 +
      hL120 +
      2 * hL143 +
      hL287 +
      2 * hL288 +
      hL432 +
      hL480 +
      hL539 +
      3 * hL540 +
      6 * hL720 +
      4 * hL864 +
      hL899 +
      5 * hL900 +
      hL1073 +
      hL1079 +
      8 * hL1080 +
      hL1189 +
      hL1711 +
      2 * hL1716 +
      hL1717 +
      hL1728 +
      hL1769 +
      7 * hL1800 +
      hL2156 +
      11 * hL2160 +
      hL2838 +
      2 * hL2856 +
      10 * hL3600 +
      hL4290 +
      hL4300 +
      2 * hL4305 +
      3 * hL4800 +
      2 * hL7194 +
      8 * hL7200 +
      hL8624 +
      3 * hL8640 +
      2 * hL8844 +
      hL8848 +
      hL8900 +
      hL11232 +
      hL11830 +
      2 * hL11865 +
      hL11880 +
      hL14308 +
      hL14364 +
      hL14388 +
      2 * hL14840 +
      hL14952 +
      hL22000
  have hHt : (ψ (x / 43) + ψ (x / 59) + ψ (x / 71) + ψ (x / 89) + ψ (x / 138) + ψ (x / 170) + 2 * ψ (x / 174) + ψ (x / 234) + ψ (x / 285) + ψ (x / 348) + ψ (x / 350) + ψ (x / 354) + 3 * ψ (x / 420) + ψ (x / 426) + 3 * ψ (x / 630) + ψ (x / 636) + ψ (x / 642) + ψ (x / 645) + 2 * ψ (x / 696) + ψ (x / 705) + ψ (x / 710) + ψ (x / 715) + ψ (x / 830) + 4 * ψ (x / 840) + ψ (x / 1008) + ψ (x / 1010) + ψ (x / 1014) + 2 * ψ (x / 1020) + ψ (x / 1032) + ψ (x / 1035) + 2 * ψ (x / 1044) + ψ (x / 1045) + ψ (x / 1050) + ψ (x / 1056) + ψ (x / 1060) + ψ (x / 1065) + ψ (x / 1070) + 4 * ψ (x / 1400) + ψ (x / 1584) + ψ (x / 1595) + 5 * ψ (x / 1680) + ψ (x / 1695) + ψ (x / 1704) + ψ (x / 1705) + ψ (x / 1710) + ψ (x / 2035) + ψ (x / 2040) + ψ (x / 2088) + 6 * ψ (x / 2100) + ψ (x / 2107) + ψ (x / 2140) + ψ (x / 2530) + ψ (x / 2580) + ψ (x / 2628) + ψ (x / 2640) + ψ (x / 2695) + ψ (x / 2790) + 5 * ψ (x / 2800) + 2 * ψ (x / 3400) + 2 * ψ (x / 3420) + 2 * ψ (x / 4032) + ψ (x / 4200) + 2 * ψ (x / 4230) + ψ (x / 4235) + ψ (x / 4248) + 2 * ψ (x / 4260) + ψ (x / 4284) + 2 * ψ (x / 5340) + ψ (x / 5341) + ψ (x / 5376) + 3 * ψ (x / 7056) + 2 * ψ (x / 7128) + 2 * ψ (x / 7140) + ψ (x / 7189) + 2 * ψ (x / 8460) + 2 * ψ (x / 8496) + ψ (x / 8520) + ψ (x / 8580) + 2 * ψ (x / 8600) + ψ (x / 10591) + 2 * ψ (x / 10600) + 2 * ψ (x / 10710) + ψ (x / 10752) + ψ (x / 11160) + 4 * ψ (x / 11200) + ψ (x / 11214) + 2 * ψ (x / 13440) + ψ (x / 13447) + 2 * ψ (x / 13464) + ψ (x / 13482) + 2 * ψ (x / 14280) + ψ (x / 14300) + 2 * ψ (x / 17800) + ψ (x / 21400) + 2 * ψ (x / 21420) + ψ (x / 21960) + ψ (x / 28600)) ≤ (7177839424236825713842398517663847591963431411/39844230096901749531748454488733515961356147200 : ℝ) * (H + δ) * x := by
    linear_combination
      hH43 +
      hH59 +
      hH71 +
      hH89 +
      hH138 +
      hH170 +
      2 * hH174 +
      hH234 +
      hH285 +
      hH348 +
      hH350 +
      hH354 +
      3 * hH420 +
      hH426 +
      3 * hH630 +
      hH636 +
      hH642 +
      hH645 +
      2 * hH696 +
      hH705 +
      hH710 +
      hH715 +
      hH830 +
      4 * hH840 +
      hH1008 +
      hH1010 +
      hH1014 +
      2 * hH1020 +
      hH1032 +
      hH1035 +
      2 * hH1044 +
      hH1045 +
      hH1050 +
      hH1056 +
      hH1060 +
      hH1065 +
      hH1070 +
      4 * hH1400 +
      hH1584 +
      hH1595 +
      5 * hH1680 +
      hH1695 +
      hH1704 +
      hH1705 +
      hH1710 +
      hH2035 +
      hH2040 +
      hH2088 +
      6 * hH2100 +
      hH2107 +
      hH2140 +
      hH2530 +
      hH2580 +
      hH2628 +
      hH2640 +
      hH2695 +
      hH2790 +
      5 * hH2800 +
      2 * hH3400 +
      2 * hH3420 +
      2 * hH4032 +
      hH4200 +
      2 * hH4230 +
      hH4235 +
      hH4248 +
      2 * hH4260 +
      hH4284 +
      2 * hH5340 +
      hH5341 +
      hH5376 +
      3 * hH7056 +
      2 * hH7128 +
      2 * hH7140 +
      hH7189 +
      2 * hH8460 +
      2 * hH8496 +
      hH8520 +
      hH8580 +
      2 * hH8600 +
      hH10591 +
      2 * hH10600 +
      2 * hH10710 +
      hH10752 +
      hH11160 +
      4 * hH11200 +
      hH11214 +
      2 * hH13440 +
      hH13447 +
      2 * hH13464 +
      hH13482 +
      2 * hH14280 +
      hH14300 +
      2 * hH17800 +
      hH21400 +
      2 * hH21420 +
      hH21960 +
      hH28600
  have hUt : (- U x - U (x / 6) + U (x / 7) - U (x / 10) + U (x / 11) - U (x / 12) + U (x / 13) - U (x / 15) + U (x / 17) - U (x / 20) + U (x / 23) - U (x / 24) + U (x / 29) - U (x / 36) + U (x / 42) - U (x / 49) - U (x / 55) - 2 * U (x / 60) + 2 * U (x / 66) + U (x / 70) - 2 * U (x / 72) + U (x / 84) - 2 * U (x / 90) - U (x / 91) + U (x / 100) + 2 * U (x / 105) + U (x / 112) - U (x / 119) - U (x / 120) - U (x / 126) + U (x / 130) + 2 * U (x / 132) + 2 * U (x / 140) - 3 * U (x / 144) + 2 * U (x / 168) - 2 * U (x / 180) + U (x / 196) - 2 * U (x / 200) - U (x / 220) + U (x / 260) + 2 * U (x / 280) - U (x / 300) - 4 * U (x / 360)) ≤ ((-80356326209/71507135700 : ℝ) * a + (341161890781/143014271400 : ℝ) * δ) * x := by
    linear_combination
      hU1z +
      hU6z +
      hU7o +
      hU10z +
      hU11o +
      hU12z +
      hU13o +
      hU15z +
      hU17o +
      hU20z +
      hU23o +
      hU24z +
      hU29o +
      hU36z +
      hU42o +
      hU49z +
      hU55z +
      2 * hU60z +
      2 * hU66o +
      hU70o +
      2 * hU72z +
      hU84o +
      2 * hU90z +
      hU91z +
      hU100o +
      2 * hU105o +
      hU112o +
      hU119z +
      hU120z +
      hU126z +
      hU130o +
      2 * hU132o +
      2 * hU140o +
      3 * hU144z +
      2 * hU168o +
      2 * hU180z +
      hU196o +
      2 * hU200z +
      hU220z +
      hU260o +
      2 * hU280o +
      hU300z +
      4 * hU360z
  have hPgap : 0 ≤ ((2998174365102323293660283668783707831923/28046575840081462141290830399664738456000 : ℝ) - (2998174365102323293660283668783707831923/28046575840081462141290830399664738456000 : ℝ)) * (L * x) := mul_nonneg (by norm_num) hLx
  have hQgap : 0 ≤ ((7177839424236825713842398517663847591963431411/39844230096901749531748454488733515961356147200 : ℝ) - (7177839424236825713842398517663847591963431411/39844230096901749531748454488733515961356147200 : ℝ)) * (H * x) := mul_nonneg (by norm_num) hHx
  have hAgap : 0 ≤ ((80356326209/71507135700 : ℝ) - (80356326209/71507135700 : ℝ)) * (a * x) := mul_nonneg (by norm_num) hax
  have hErr : 0 ≤ (4 - ((341161890781/143014271400 : ℝ) + (2998174365102323293660283668783707831923/28046575840081462141290830399664738456000 : ℝ) + (7177839424236825713842398517663847591963431411/39844230096901749531748454488733515961356147200 : ℝ))) * (δ * x) :=
    mul_nonneg (by norm_num) hδx
  have hηx : 0 ≤ η * x := mul_nonneg hη.le hxpos.le
  apply (le_div_iff₀ hxpos).2
  dsimp [δ] at *
  nlinarith only [hc, hLt, hHt, hUt, hPgap, hQgap, hAgap, hErr, hηx]

/-- Upper relation using rigorously rounded rational coefficients. -/
theorem H_relation : H ≤ (695817912313/591810819600 : ℝ) * a + (1109568512071555851421694137726220809366590697/13746403531571898996585020543273067516627204000 : ℝ) * H - (25863435888100003205839626751052404592831/210152751876410145081017512929184851822000 : ℝ) * L := by
  apply le_of_forall_pos_le_add
  intro η hη
  let δ := η / 10
  have hδ : 0 < δ := by dsimp [δ]; linarith
  apply limsup_le_of_le ratio_cobounded_above
  filter_upwards [eventually_U_upper δ hδ,
    eventually_U_upper_div 6 (by norm_num) δ hδ,
    eventually_U_lower_div 7 (by norm_num) δ hδ,
    eventually_U_upper_div 10 (by norm_num) δ hδ,
    eventually_U_lower_div 11 (by norm_num) δ hδ,
    eventually_U_upper_div 12 (by norm_num) δ hδ,
    eventually_U_lower_div 13 (by norm_num) δ hδ,
    eventually_U_upper_div 15 (by norm_num) δ hδ,
    eventually_U_lower_div 17 (by norm_num) δ hδ,
    eventually_U_upper_div 18 (by norm_num) δ hδ,
    eventually_U_lower_div 23 (by norm_num) δ hδ,
    eventually_U_upper_div 24 (by norm_num) δ hδ,
    eventually_U_lower_div 31 (by norm_num) δ hδ,
    eventually_U_upper_div 36 (by norm_num) δ hδ,
    eventually_U_lower_div 42 (by norm_num) δ hδ,
    eventually_U_upper_div 49 (by norm_num) δ hδ,
    eventually_U_upper_div 50 (by norm_num) δ hδ,
    eventually_U_upper_div 60 (by norm_num) δ hδ,
    eventually_U_lower_div 66 (by norm_num) δ hδ,
    eventually_U_lower_div 70 (by norm_num) δ hδ,
    eventually_U_upper_div 72 (by norm_num) δ hδ,
    eventually_U_upper_div 77 (by norm_num) δ hδ,
    eventually_U_lower_div 84 (by norm_num) δ hδ,
    eventually_U_upper_div 90 (by norm_num) δ hδ,
    eventually_U_upper_div 91 (by norm_num) δ hδ,
    eventually_U_upper_div 100 (by norm_num) δ hδ,
    eventually_U_lower_div 105 (by norm_num) δ hδ,
    eventually_U_lower_div 112 (by norm_num) δ hδ,
    eventually_U_upper_div 119 (by norm_num) δ hδ,
    eventually_U_upper_div 120 (by norm_num) δ hδ,
    eventually_U_lower_div 126 (by norm_num) δ hδ,
    eventually_U_lower_div 130 (by norm_num) δ hδ,
    eventually_U_lower_div 132 (by norm_num) δ hδ,
    eventually_U_upper_div 140 (by norm_num) δ hδ,
    eventually_U_upper_div 144 (by norm_num) δ hδ,
    eventually_U_upper_div 150 (by norm_num) δ hδ,
    eventually_U_lower_div 165 (by norm_num) δ hδ,
    eventually_U_upper_div 168 (by norm_num) δ hδ,
    eventually_U_upper_div 180 (by norm_num) δ hδ,
    eventually_U_lower_div 196 (by norm_num) δ hδ,
    eventually_U_lower_div 200 (by norm_num) δ hδ,
    eventually_U_upper_div 210 (by norm_num) δ hδ,
    eventually_U_upper_div 220 (by norm_num) δ hδ,
    eventually_U_lower_div 252 (by norm_num) δ hδ,
    eventually_U_lower_div 260 (by norm_num) δ hδ,
    eventually_U_lower_div 280 (by norm_num) δ hδ,
    eventually_U_upper_div 300 (by norm_num) δ hδ,
    eventually_U_upper_div 360 (by norm_num) δ hδ,
    eventually_lower_div 41 (by norm_num) δ hδ,
    eventually_lower_div 61 (by norm_num) δ hδ,
    eventually_lower_div 78 (by norm_num) δ hδ,
    eventually_lower_div 101 (by norm_num) δ hδ,
    eventually_lower_div 156 (by norm_num) δ hδ,
    eventually_lower_div 186 (by norm_num) δ hδ,
    eventually_lower_div 228 (by norm_num) δ hδ,
    eventually_lower_div 255 (by norm_num) δ hδ,
    eventually_lower_div 306 (by norm_num) δ hδ,
    eventually_lower_div 310 (by norm_num) δ hδ,
    eventually_lower_div 366 (by norm_num) δ hδ,
    eventually_lower_div 372 (by norm_num) δ hδ,
    eventually_lower_div 378 (by norm_num) δ hδ,
    eventually_lower_div 390 (by norm_num) δ hδ,
    eventually_lower_div 606 (by norm_num) δ hδ,
    eventually_lower_div 612 (by norm_num) δ hδ,
    eventually_lower_div 615 (by norm_num) δ hδ,
    eventually_lower_div 756 (by norm_num) δ hδ,
    eventually_lower_div 770 (by norm_num) δ hδ,
    eventually_lower_div 774 (by norm_num) δ hδ,
    eventually_lower_div 970 (by norm_num) δ hδ,
    eventually_lower_div 980 (by norm_num) δ hδ,
    eventually_lower_div 990 (by norm_num) δ hδ,
    eventually_lower_div 1005 (by norm_num) δ hδ,
    eventually_lower_div 1008 (by norm_num) δ hδ,
    eventually_lower_div 1010 (by norm_num) δ hδ,
    eventually_lower_div 1090 (by norm_num) δ hδ,
    eventually_lower_div 1463 (by norm_num) δ hδ,
    eventually_lower_div 1470 (by norm_num) δ hδ,
    eventually_lower_div 1512 (by norm_num) δ hδ,
    eventually_lower_div 1530 (by norm_num) δ hδ,
    eventually_lower_div 1540 (by norm_num) δ hδ,
    eventually_lower_div 1545 (by norm_num) δ hδ,
    eventually_lower_div 1548 (by norm_num) δ hδ,
    eventually_lower_div 1550 (by norm_num) δ hδ,
    eventually_lower_div 1560 (by norm_num) δ hδ,
    eventually_lower_div 1854 (by norm_num) δ hδ,
    eventually_lower_div 1860 (by norm_num) δ hδ,
    eventually_lower_div 1870 (by norm_num) δ hδ,
    eventually_lower_div 1872 (by norm_num) δ hδ,
    eventually_lower_div 2268 (by norm_num) δ hδ,
    eventually_lower_div 2280 (by norm_num) δ hδ,
    eventually_lower_div 2300 (by norm_num) δ hδ,
    eventually_lower_div 2401 (by norm_num) δ hδ,
    eventually_lower_div 2412 (by norm_num) δ hδ,
    eventually_lower_div 4536 (by norm_num) δ hδ,
    eventually_lower_div 4620 (by norm_num) δ hδ,
    eventually_lower_div 4823 (by norm_num) δ hδ,
    eventually_lower_div 4824 (by norm_num) δ hδ,
    eventually_lower_div 4830 (by norm_num) δ hδ,
    eventually_lower_div 6500 (by norm_num) δ hδ,
    eventually_lower_div 6510 (by norm_num) δ hδ,
    eventually_lower_div 8687 (by norm_num) δ hδ,
    eventually_lower_div 8700 (by norm_num) δ hδ,
    eventually_lower_div 9020 (by norm_num) δ hδ,
    eventually_lower_div 9030 (by norm_num) δ hδ,
    eventually_lower_div 12768 (by norm_num) δ hδ,
    eventually_lower_div 12810 (by norm_num) δ hδ,
    eventually_lower_div 12816 (by norm_num) δ hδ,
    eventually_lower_div 18144 (by norm_num) δ hδ,
    eventually_lower_div 21168 (by norm_num) δ hδ,
    eventually_lower_div 27216 (by norm_num) δ hδ,
    eventually_upper_div 60 (by norm_num) δ hδ,
    eventually_upper_div 96 (by norm_num) δ hδ,
    eventually_upper_div 121 (by norm_num) δ hδ,
    eventually_upper_div 216 (by norm_num) δ hδ,
    eventually_upper_div 217 (by norm_num) δ hδ,
    eventually_upper_div 360 (by norm_num) δ hδ,
    eventually_upper_div 451 (by norm_num) δ hδ,
    eventually_upper_div 481 (by norm_num) δ hδ,
    eventually_upper_div 540 (by norm_num) δ hδ,
    eventually_upper_div 600 (by norm_num) δ hδ,
    eventually_upper_div 720 (by norm_num) δ hδ,
    eventually_upper_div 721 (by norm_num) δ hδ,
    eventually_upper_div 750 (by norm_num) δ hδ,
    eventually_upper_div 900 (by norm_num) δ hδ,
    eventually_upper_div 901 (by norm_num) δ hδ,
    eventually_upper_div 910 (by norm_num) δ hδ,
    eventually_upper_div 913 (by norm_num) δ hδ,
    eventually_upper_div 924 (by norm_num) δ hδ,
    eventually_upper_div 966 (by norm_num) δ hδ,
    eventually_upper_div 1232 (by norm_num) δ hδ,
    eventually_upper_div 1440 (by norm_num) δ hδ,
    eventually_upper_div 1452 (by norm_num) δ hδ,
    eventually_upper_div 1456 (by norm_num) δ hδ,
    eventually_upper_div 1457 (by norm_num) δ hδ,
    eventually_upper_div 1800 (by norm_num) δ hδ,
    eventually_upper_div 1806 (by norm_num) δ hδ,
    eventually_upper_div 1815 (by norm_num) δ hδ,
    eventually_upper_div 1817 (by norm_num) δ hδ,
    eventually_upper_div 1820 (by norm_num) δ hδ,
    eventually_upper_div 1829 (by norm_num) δ hδ,
    eventually_upper_div 2160 (by norm_num) δ hδ,
    eventually_upper_div 2201 (by norm_num) δ hδ,
    eventually_upper_div 2205 (by norm_num) δ hδ,
    eventually_upper_div 2210 (by norm_num) δ hδ,
    eventually_upper_div 2898 (by norm_num) δ hδ,
    eventually_upper_div 3240 (by norm_num) δ hδ,
    eventually_upper_div 3248 (by norm_num) δ hδ,
    eventually_upper_div 3290 (by norm_num) δ hδ,
    eventually_upper_div 3600 (by norm_num) δ hδ,
    eventually_upper_div 3612 (by norm_num) δ hδ,
    eventually_upper_div 4320 (by norm_num) δ hδ,
    eventually_upper_div 4326 (by norm_num) δ hδ,
    eventually_upper_div 4508 (by norm_num) δ hδ,
    eventually_upper_div 4515 (by norm_num) δ hδ,
    eventually_upper_div 5400 (by norm_num) δ hδ,
    eventually_upper_div 5412 (by norm_num) δ hδ,
    eventually_upper_div 5418 (by norm_num) δ hδ,
    eventually_upper_div 6006 (by norm_num) δ hδ,
    eventually_upper_div 6480 (by norm_num) δ hδ,
    eventually_upper_div 7686 (by norm_num) δ hδ,
    eventually_upper_div 7755 (by norm_num) δ hδ,
    eventually_upper_div 7812 (by norm_num) δ hδ,
    eventually_upper_div 8100 (by norm_num) δ hδ,
    eventually_upper_div 8120 (by norm_num) δ hδ,
    eventually_upper_div 8176 (by norm_num) δ hδ,
    eventually_upper_div 10500 (by norm_num) δ hδ,
    eventually_upper_div 10815 (by norm_num) δ hδ,
    eventually_upper_div 10836 (by norm_num) δ hδ,
    eventually_upper_div 10864 (by norm_num) δ hδ,
    eventually_upper_div 12045 (by norm_num) δ hδ,
    eventually_upper_div 12240 (by norm_num) δ hδ,
    eventually_upper_div 12726 (by norm_num) δ hδ,
    eventually_upper_div 14690 (by norm_num) δ hδ,
    eventually_upper_div 15120 (by norm_num) δ hδ,
    eventually_upper_div 16200 (by norm_num) δ hδ,
    eventually_upper_div 16268 (by norm_num) δ hδ,
    eventually_upper_div 17280 (by norm_num) δ hδ,
    eventually_upper_div 18000 (by norm_num) δ hδ,
    eventually_upper_div 21000 (by norm_num) δ hδ,
    eventually_upper_div 21120 (by norm_num) δ hδ,
    eventually_upper_div 24000 (by norm_num) δ hδ,
    eventually_upper_div 25452 (by norm_num) δ hδ,
    eventually_upper_div 25480 (by norm_num) δ hδ,
    eventually_upper_div 30240 (by norm_num) δ hδ,
    eventually_upper_div 30600 (by norm_num) δ hδ,
    eventually_upper_div 31500 (by norm_num) δ hδ,
    eventually_upper_div 31640 (by norm_num) δ hδ,
    eventually_ge_atTop (1 : ℝ)]
    with x hU1o hU6o hU7z hU10o hU11z hU12o hU13z hU15o hU17z hU18o hU23z hU24o hU31z hU36o hU42z hU49o hU50o hU60o hU66z hU70z hU72o hU77o hU84z hU90o hU91o hU100o hU105z hU112z hU119o hU120o hU126z hU130z hU132z hU140o hU144o hU150o hU165z hU168o hU180o hU196z hU200z hU210o hU220o hU252z hU260z hU280z hU300o hU360o hL41 hL61 hL78 hL101 hL156 hL186 hL228 hL255 hL306 hL310 hL366 hL372 hL378 hL390 hL606 hL612 hL615 hL756 hL770 hL774 hL970 hL980 hL990 hL1005 hL1008 hL1010 hL1090 hL1463 hL1470 hL1512 hL1530 hL1540 hL1545 hL1548 hL1550 hL1560 hL1854 hL1860 hL1870 hL1872 hL2268 hL2280 hL2300 hL2401 hL2412 hL4536 hL4620 hL4823 hL4824 hL4830 hL6500 hL6510 hL8687 hL8700 hL9020 hL9030 hL12768 hL12810 hL12816 hL18144 hL21168 hL27216 hH60 hH96 hH121 hH216 hH217 hH360 hH451 hH481 hH540 hH600 hH720 hH721 hH750 hH900 hH901 hH910 hH913 hH924 hH966 hH1232 hH1440 hH1452 hH1456 hH1457 hH1800 hH1806 hH1815 hH1817 hH1820 hH1829 hH2160 hH2201 hH2205 hH2210 hH2898 hH3240 hH3248 hH3290 hH3600 hH3612 hH4320 hH4326 hH4508 hH4515 hH5400 hH5412 hH5418 hH6006 hH6480 hH7686 hH7755 hH7812 hH8100 hH8120 hH8176 hH10500 hH10815 hH10836 hH10864 hH12045 hH12240 hH12726 hH14690 hH15120 hH16200 hH16268 hH17280 hH18000 hH21000 hH21120 hH24000 hH25452 hH25480 hH30240 hH30600 hH31500 hH31640 hx
  have hxpos : 0 < x := by linarith
  have hδx : 0 ≤ δ * x := mul_nonneg hδ.le hxpos.le
  have hLx : 0 ≤ L * x := mul_nonneg (BoseChebyshev.a_pos.le.trans a_le_L) hxpos.le
  have hHx : 0 ≤ H * x := mul_nonneg H_pos.le hxpos.le
  have hax : 0 ≤ a * x := mul_nonneg BoseChebyshev.a_pos.le hxpos.le
  have hc := upper_pointwise x hxpos
  have hLt : (25863435888100003205839626751052404592831/210152751876410145081017512929184851822000 : ℝ) * (L - δ) * x ≤ ((663/691 : ℝ) * ψ (x / 41) + ψ (x / 61) + ψ (x / 78) + ψ (x / 101) + (677/691 : ℝ) * ψ (x / 156) + (15/691 : ℝ) * ψ (x / 186) + (676/691 : ℝ) * ψ (x / 228) + (436/691 : ℝ) * ψ (x / 255) + (1352/691 : ℝ) * ψ (x / 306) + (44/691 : ℝ) * ψ (x / 310) + ψ (x / 366) + ψ (x / 372) + ψ (x / 378) + (1/691 : ℝ) * ψ (x / 390) + ψ (x / 606) + (1367/691 : ℝ) * ψ (x / 612) + (156/691 : ℝ) * ψ (x / 615) + (1395/691 : ℝ) * ψ (x / 756) + (1178/691 : ℝ) * ψ (x / 770) + (371/691 : ℝ) * ψ (x / 774) + (15/691 : ℝ) * ψ (x / 970) + (197/691 : ℝ) * ψ (x / 980) + (657/691 : ℝ) * ψ (x / 990) + ψ (x / 1005) + (1295/691 : ℝ) * ψ (x / 1008) + (50/691 : ℝ) * ψ (x / 1010) + (605/691 : ℝ) * ψ (x / 1090) + (14/691 : ℝ) * ψ (x / 1463) + (1359/691 : ℝ) * ψ (x / 1470) + (860/691 : ℝ) * ψ (x / 1512) + (759/691 : ℝ) * ψ (x / 1530) + (183/691 : ℝ) * ψ (x / 1540) + (72/691 : ℝ) * ψ (x / 1545) + 2 * ψ (x / 1548) + (648/691 : ℝ) * ψ (x / 1550) + (2172/691 : ℝ) * ψ (x / 1560) + (676/691 : ℝ) * ψ (x / 1854) + (2046/691 : ℝ) * ψ (x / 1860) + (676/691 : ℝ) * ψ (x / 1870) + (617/691 : ℝ) * ψ (x / 1872) + (2086/691 : ℝ) * ψ (x / 2268) + (2485/691 : ℝ) * ψ (x / 2280) + (306/691 : ℝ) * ψ (x / 2300) + (15/691 : ℝ) * ψ (x / 2401) + (621/691 : ℝ) * ψ (x / 2412) + (2468/691 : ℝ) * ψ (x / 4536) + (959/691 : ℝ) * ψ (x / 4620) + ψ (x / 4823) + (204/691 : ℝ) * ψ (x / 4824) + (1276/691 : ℝ) * ψ (x / 4830) + 2 * ψ (x / 6500) + (423/691 : ℝ) * ψ (x / 6510) + (57/691 : ℝ) * ψ (x / 8687) + (1577/691 : ℝ) * ψ (x / 8700) + (676/691 : ℝ) * ψ (x / 9020) + (885/691 : ℝ) * ψ (x / 9030) + (1042/691 : ℝ) * ψ (x / 12768) + (1374/691 : ℝ) * ψ (x / 12810) + (700/691 : ℝ) * ψ (x / 12816) + (410/691 : ℝ) * ψ (x / 18144) + (1795/691 : ℝ) * ψ (x / 21168) + (1396/691 : ℝ) * ψ (x / 27216)) := by
    linear_combination
      (663/691 : ℝ) * hL41 +
      hL61 +
      hL78 +
      hL101 +
      (677/691 : ℝ) * hL156 +
      (15/691 : ℝ) * hL186 +
      (676/691 : ℝ) * hL228 +
      (436/691 : ℝ) * hL255 +
      (1352/691 : ℝ) * hL306 +
      (44/691 : ℝ) * hL310 +
      hL366 +
      hL372 +
      hL378 +
      (1/691 : ℝ) * hL390 +
      hL606 +
      (1367/691 : ℝ) * hL612 +
      (156/691 : ℝ) * hL615 +
      (1395/691 : ℝ) * hL756 +
      (1178/691 : ℝ) * hL770 +
      (371/691 : ℝ) * hL774 +
      (15/691 : ℝ) * hL970 +
      (197/691 : ℝ) * hL980 +
      (657/691 : ℝ) * hL990 +
      hL1005 +
      (1295/691 : ℝ) * hL1008 +
      (50/691 : ℝ) * hL1010 +
      (605/691 : ℝ) * hL1090 +
      (14/691 : ℝ) * hL1463 +
      (1359/691 : ℝ) * hL1470 +
      (860/691 : ℝ) * hL1512 +
      (759/691 : ℝ) * hL1530 +
      (183/691 : ℝ) * hL1540 +
      (72/691 : ℝ) * hL1545 +
      2 * hL1548 +
      (648/691 : ℝ) * hL1550 +
      (2172/691 : ℝ) * hL1560 +
      (676/691 : ℝ) * hL1854 +
      (2046/691 : ℝ) * hL1860 +
      (676/691 : ℝ) * hL1870 +
      (617/691 : ℝ) * hL1872 +
      (2086/691 : ℝ) * hL2268 +
      (2485/691 : ℝ) * hL2280 +
      (306/691 : ℝ) * hL2300 +
      (15/691 : ℝ) * hL2401 +
      (621/691 : ℝ) * hL2412 +
      (2468/691 : ℝ) * hL4536 +
      (959/691 : ℝ) * hL4620 +
      hL4823 +
      (204/691 : ℝ) * hL4824 +
      (1276/691 : ℝ) * hL4830 +
      2 * hL6500 +
      (423/691 : ℝ) * hL6510 +
      (57/691 : ℝ) * hL8687 +
      (1577/691 : ℝ) * hL8700 +
      (676/691 : ℝ) * hL9020 +
      (885/691 : ℝ) * hL9030 +
      (1042/691 : ℝ) * hL12768 +
      (1374/691 : ℝ) * hL12810 +
      (700/691 : ℝ) * hL12816 +
      (410/691 : ℝ) * hL18144 +
      (1795/691 : ℝ) * hL21168 +
      (1396/691 : ℝ) * hL27216
  have hHt : ((27/691 : ℝ) * ψ (x / 60) + ψ (x / 96) + ψ (x / 121) + (699/691 : ℝ) * ψ (x / 216) + 2 * ψ (x / 217) + (251/691 : ℝ) * ψ (x / 360) + (14/691 : ℝ) * ψ (x / 451) + (14/691 : ℝ) * ψ (x / 481) + (2720/691 : ℝ) * ψ (x / 540) + (1482/691 : ℝ) * ψ (x / 600) + (57/691 : ℝ) * ψ (x / 720) + ψ (x / 721) + (677/691 : ℝ) * ψ (x / 750) + (2931/691 : ℝ) * ψ (x / 900) + (676/691 : ℝ) * ψ (x / 901) + (895/691 : ℝ) * ψ (x / 910) + ψ (x / 913) + (84/691 : ℝ) * ψ (x / 924) + (544/691 : ℝ) * ψ (x / 966) + (337/691 : ℝ) * ψ (x / 1232) + (5192/691 : ℝ) * ψ (x / 1440) + (15/691 : ℝ) * ψ (x / 1452) + (484/691 : ℝ) * ψ (x / 1456) + ψ (x / 1457) + (7298/691 : ℝ) * ψ (x / 1800) + (719/691 : ℝ) * ψ (x / 1806) + (1220/691 : ℝ) * ψ (x / 1815) + (14/691 : ℝ) * ψ (x / 1817) + (748/691 : ℝ) * ψ (x / 1820) + ψ (x / 1829) + (1051/691 : ℝ) * ψ (x / 2160) + (82/691 : ℝ) * ψ (x / 2201) + (15/691 : ℝ) * ψ (x / 2205) + (1368/691 : ℝ) * ψ (x / 2210) + (489/691 : ℝ) * ψ (x / 2898) + (184/691 : ℝ) * ψ (x / 3240) + (1175/691 : ℝ) * ψ (x / 3248) + (175/691 : ℝ) * ψ (x / 3290) + (1395/691 : ℝ) * ψ (x / 3600) + (774/691 : ℝ) * ψ (x / 3612) + (1199/691 : ℝ) * ψ (x / 4320) + (719/691 : ℝ) * ψ (x / 4326) + (695/691 : ℝ) * ψ (x / 4508) + ψ (x / 4515) + (2353/691 : ℝ) * ψ (x / 5400) + ψ (x / 5412) + (1367/691 : ℝ) * ψ (x / 5418) + (145/691 : ℝ) * ψ (x / 6006) + (561/691 : ℝ) * ψ (x / 6480) + (1008/691 : ℝ) * ψ (x / 7686) + (269/691 : ℝ) * ψ (x / 7755) + (436/691 : ℝ) * ψ (x / 7812) + (1057/691 : ℝ) * ψ (x / 8100) + (15/691 : ℝ) * ψ (x / 8120) + (1069/691 : ℝ) * ψ (x / 8176) + (589/691 : ℝ) * ψ (x / 10500) + (629/691 : ℝ) * ψ (x / 10815) + (648/691 : ℝ) * ψ (x / 10836) + (1175/691 : ℝ) * ψ (x / 10864) + (1185/691 : ℝ) * ψ (x / 12045) + (775/691 : ℝ) * ψ (x / 12240) + (274/691 : ℝ) * ψ (x / 12726) + (591/691 : ℝ) * ψ (x / 14690) + (1707/691 : ℝ) * ψ (x / 15120) + (876/691 : ℝ) * ψ (x / 16200) + (1488/691 : ℝ) * ψ (x / 16268) + (308/691 : ℝ) * ψ (x / 17280) + (1094/691 : ℝ) * ψ (x / 18000) + (113/691 : ℝ) * ψ (x / 21000) + (676/691 : ℝ) * ψ (x / 21120) + (1958/691 : ℝ) * ψ (x / 24000) + (676/691 : ℝ) * ψ (x / 25452) + (15/691 : ℝ) * ψ (x / 25480) + (1112/691 : ℝ) * ψ (x / 30240) + (15/691 : ℝ) * ψ (x / 30600) + (254/691 : ℝ) * ψ (x / 31500) + (15/691 : ℝ) * ψ (x / 31640)) ≤ (1109568512071555851421694137726220809366590697/13746403531571898996585020543273067516627204000 : ℝ) * (H + δ) * x := by
    linear_combination
      (27/691 : ℝ) * hH60 +
      hH96 +
      hH121 +
      (699/691 : ℝ) * hH216 +
      2 * hH217 +
      (251/691 : ℝ) * hH360 +
      (14/691 : ℝ) * hH451 +
      (14/691 : ℝ) * hH481 +
      (2720/691 : ℝ) * hH540 +
      (1482/691 : ℝ) * hH600 +
      (57/691 : ℝ) * hH720 +
      hH721 +
      (677/691 : ℝ) * hH750 +
      (2931/691 : ℝ) * hH900 +
      (676/691 : ℝ) * hH901 +
      (895/691 : ℝ) * hH910 +
      hH913 +
      (84/691 : ℝ) * hH924 +
      (544/691 : ℝ) * hH966 +
      (337/691 : ℝ) * hH1232 +
      (5192/691 : ℝ) * hH1440 +
      (15/691 : ℝ) * hH1452 +
      (484/691 : ℝ) * hH1456 +
      hH1457 +
      (7298/691 : ℝ) * hH1800 +
      (719/691 : ℝ) * hH1806 +
      (1220/691 : ℝ) * hH1815 +
      (14/691 : ℝ) * hH1817 +
      (748/691 : ℝ) * hH1820 +
      hH1829 +
      (1051/691 : ℝ) * hH2160 +
      (82/691 : ℝ) * hH2201 +
      (15/691 : ℝ) * hH2205 +
      (1368/691 : ℝ) * hH2210 +
      (489/691 : ℝ) * hH2898 +
      (184/691 : ℝ) * hH3240 +
      (1175/691 : ℝ) * hH3248 +
      (175/691 : ℝ) * hH3290 +
      (1395/691 : ℝ) * hH3600 +
      (774/691 : ℝ) * hH3612 +
      (1199/691 : ℝ) * hH4320 +
      (719/691 : ℝ) * hH4326 +
      (695/691 : ℝ) * hH4508 +
      hH4515 +
      (2353/691 : ℝ) * hH5400 +
      hH5412 +
      (1367/691 : ℝ) * hH5418 +
      (145/691 : ℝ) * hH6006 +
      (561/691 : ℝ) * hH6480 +
      (1008/691 : ℝ) * hH7686 +
      (269/691 : ℝ) * hH7755 +
      (436/691 : ℝ) * hH7812 +
      (1057/691 : ℝ) * hH8100 +
      (15/691 : ℝ) * hH8120 +
      (1069/691 : ℝ) * hH8176 +
      (589/691 : ℝ) * hH10500 +
      (629/691 : ℝ) * hH10815 +
      (648/691 : ℝ) * hH10836 +
      (1175/691 : ℝ) * hH10864 +
      (1185/691 : ℝ) * hH12045 +
      (775/691 : ℝ) * hH12240 +
      (274/691 : ℝ) * hH12726 +
      (591/691 : ℝ) * hH14690 +
      (1707/691 : ℝ) * hH15120 +
      (876/691 : ℝ) * hH16200 +
      (1488/691 : ℝ) * hH16268 +
      (308/691 : ℝ) * hH17280 +
      (1094/691 : ℝ) * hH18000 +
      (113/691 : ℝ) * hH21000 +
      (676/691 : ℝ) * hH21120 +
      (1958/691 : ℝ) * hH24000 +
      (676/691 : ℝ) * hH25452 +
      (15/691 : ℝ) * hH25480 +
      (1112/691 : ℝ) * hH30240 +
      (15/691 : ℝ) * hH30600 +
      (254/691 : ℝ) * hH31500 +
      (15/691 : ℝ) * hH31640
  have hUt : (U x + U (x / 6) - U (x / 7) + U (x / 10) - U (x / 11) + U (x / 12) - U (x / 13) + U (x / 15) - (676/691 : ℝ) * U (x / 17) + (676/691 : ℝ) * U (x / 18) - (14/691 : ℝ) * U (x / 23) + (14/691 : ℝ) * U (x / 24) - U (x / 31) + 2 * U (x / 36) - (719/691 : ℝ) * U (x / 42) + (15/691 : ℝ) * U (x / 49) + (676/691 : ℝ) * U (x / 50) + (1355/691 : ℝ) * U (x / 60) - U (x / 66) - (204/691 : ℝ) * U (x / 70) + (204/691 : ℝ) * U (x / 72) + U (x / 77) - (774/691 : ℝ) * U (x / 84) + (774/691 : ℝ) * U (x / 90) + U (x / 91) + U (x / 100) - U (x / 105) - (1175/691 : ℝ) * U (x / 112) + (57/691 : ℝ) * U (x / 119) + (2485/691 : ℝ) * U (x / 120) - (1367/691 : ℝ) * U (x / 126) - 2 * U (x / 130) - U (x / 132) + (212/691 : ℝ) * U (x / 140) + (1170/691 : ℝ) * U (x / 144) + 2 * U (x / 150) - (1235/691 : ℝ) * U (x / 165) + (663/691 : ℝ) * U (x / 168) + (558/691 : ℝ) * U (x / 180) - (1488/691 : ℝ) * U (x / 196) - (570/691 : ℝ) * U (x / 200) + (1374/691 : ℝ) * U (x / 210) + (676/691 : ℝ) * U (x / 220) - (1396/691 : ℝ) * U (x / 252) - (269/691 : ℝ) * U (x / 260) - (15/691 : ℝ) * U (x / 280) + (2806/691 : ℝ) * U (x / 300) + (1810/691 : ℝ) * U (x / 360)) ≤ ((695817912313/591810819600 : ℝ) * a + (484088032836911/211276462597200 : ℝ) * δ) * x := by
    linear_combination
      hU1o +
      hU6o +
      hU7z +
      hU10o +
      hU11z +
      hU12o +
      hU13z +
      hU15o +
      (676/691 : ℝ) * hU17z +
      (676/691 : ℝ) * hU18o +
      (14/691 : ℝ) * hU23z +
      (14/691 : ℝ) * hU24o +
      hU31z +
      2 * hU36o +
      (719/691 : ℝ) * hU42z +
      (15/691 : ℝ) * hU49o +
      (676/691 : ℝ) * hU50o +
      (1355/691 : ℝ) * hU60o +
      hU66z +
      (204/691 : ℝ) * hU70z +
      (204/691 : ℝ) * hU72o +
      hU77o +
      (774/691 : ℝ) * hU84z +
      (774/691 : ℝ) * hU90o +
      hU91o +
      hU100o +
      hU105z +
      (1175/691 : ℝ) * hU112z +
      (57/691 : ℝ) * hU119o +
      (2485/691 : ℝ) * hU120o +
      (1367/691 : ℝ) * hU126z +
      2 * hU130z +
      hU132z +
      (212/691 : ℝ) * hU140o +
      (1170/691 : ℝ) * hU144o +
      2 * hU150o +
      (1235/691 : ℝ) * hU165z +
      (663/691 : ℝ) * hU168o +
      (558/691 : ℝ) * hU180o +
      (1488/691 : ℝ) * hU196z +
      (570/691 : ℝ) * hU200z +
      (1374/691 : ℝ) * hU210o +
      (676/691 : ℝ) * hU220o +
      (1396/691 : ℝ) * hU252z +
      (269/691 : ℝ) * hU260z +
      (15/691 : ℝ) * hU280z +
      (2806/691 : ℝ) * hU300o +
      (1810/691 : ℝ) * hU360o
  have hPgap : 0 ≤ ((25863435888100003205839626751052404592831/210152751876410145081017512929184851822000 : ℝ) - (25863435888100003205839626751052404592831/210152751876410145081017512929184851822000 : ℝ)) * (L * x) := mul_nonneg (by norm_num) hLx
  have hQgap : 0 ≤ ((1109568512071555851421694137726220809366590697/13746403531571898996585020543273067516627204000 : ℝ) - (1109568512071555851421694137726220809366590697/13746403531571898996585020543273067516627204000 : ℝ)) * (H * x) := mul_nonneg (by norm_num) hHx
  have hAgap : 0 ≤ ((695817912313/591810819600 : ℝ) - (695817912313/591810819600 : ℝ)) * (a * x) := mul_nonneg (by norm_num) hax
  have hErr : 0 ≤ (4 - ((484088032836911/211276462597200 : ℝ) + (25863435888100003205839626751052404592831/210152751876410145081017512929184851822000 : ℝ) + (1109568512071555851421694137726220809366590697/13746403531571898996585020543273067516627204000 : ℝ))) * (δ * x) :=
    mul_nonneg (by norm_num) hδx
  have hηx : 0 ≤ η * x := mul_nonneg hη.le hxpos.le
  apply (div_le_iff₀ hxpos).2
  dsimp [δ] at *
  nlinarith only [hc, hLt, hHt, hUt, hPgap, hQgap, hAgap, hErr, hηx]

/-- Eliminate the factorial-transform coefficient. -/
theorem coupled_ratio : (56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400 : ℝ) * H ≤ L := by
  have hlower := L_relation
  have hupper := H_relation
  linarith

/-- A simple rational corollary, exceeding 0.9. -/
theorem coupled_ratio_nine_div_ten : (9/10 : ℝ) * H ≤ L := by
  have h := coupled_ratio
  have hr : (9/10 : ℝ) ≤ (56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400 : ℝ) := by norm_num
  have hh : 0 ≤ H := H_pos.le
  nlinarith

#print axioms H_relation
#print axioms coupled_ratio
#print axioms coupled_ratio_nine_div_ten

#print axioms L_relation

end BoseNinetyExactLimits
