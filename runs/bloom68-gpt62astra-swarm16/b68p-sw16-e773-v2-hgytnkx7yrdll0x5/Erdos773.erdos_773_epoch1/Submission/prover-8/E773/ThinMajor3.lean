import Submission.E773.AxisMajor3
import Submission.E773.ChartMajorGlobal3
import Submission.E773.ThinSelect3

/-! Original signed packet inverse. Major arcs for both ordered headers
and the difference of the carriers are forced by a large off-diagonal term. -/
noncomputable section
set_option exponentiation.threshold 2000001
namespace E773.Gram
open Finset
namespace ThinMajor3

private theorem poly_base {D : ℕ} (hD : 2 ≤ D) : (4*D)^3000 ≤ D^9000 := by
  have h4 : 4 ≤ D^2 := by nlinarith
  calc
    _ ≤ (D^2*D)^3000 := Nat.pow_le_pow_left (Nat.mul_le_mul_right D h4) _
    _ = (D^3)^3000 := by rw [pow_succ D 2]
    _ = _ := (pow_mul D 3 3000).symm

/-- Combine three separate denominators into one admissible packet header. -/
lemma fits_of_major {Y H : ℕ} {b : Pair} (hA : Maj Y H 2 (sig b))
    (hP : Maj Y H 1 (linP b)) (hB : Maj Y H 1 (linH b)) :
    ∃ r : Rat3, fits Y (H^3) b r := by
  obtain ⟨a,ha,hau,p,hp⟩ := hA
  obtain ⟨c,hc,hcu,q,hq⟩ := hP
  obtain ⟨d,hd,hdu,r,hr⟩ := hB
  have haz : (a:ℝ) ≠ 0 := by positivity
  have hcz : (c:ℝ) ≠ 0 := by positivity
  have hdz : (d:ℝ) ≠ 0 := by positivity
  let R : Rat3 := ⟨a*c*d,p*(c:ℤ)*d,q*(a:ℤ)*d,r*(a:ℤ)*c,by positivity⟩
  refine ⟨R, ?_⟩
  dsimp [fits,R]
  have hden : a*c*d ≤ H^3 := calc
    _ ≤ H*H*H := Nat.mul_le_mul (Nat.mul_le_mul hau hcu) hdu
    _ = _ := by ring
  have hsmall : (H:ℝ) ≤ (H^3:ℕ) := by exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) H
  refine ⟨hden, ?_,?_,?_⟩ <;> push_cast
  · rw [show (p:ℝ)*c*d/(a*c*d)=(p:ℝ)/a by field_simp]
    exact hp.trans (by exact_mod_cast hsmall)
  · rw [show (q:ℝ)*a*d/(a*c*d)=(q:ℝ)/c by field_simp]
    simpa only [pow_one, Nat.cast_pow] using hq.trans hsmall
  · rw [show (r:ℝ)*a*c/(a*c*d)=(r:ℝ)/d by field_simp]
    simpa only [pow_one, Nat.cast_pow] using hr.trans hsmall

private theorem maj_of_local {Y H j : ℕ} {x : ℝ} (hY : 0 < rootN Y)
    (h : Erdos773.ChirpLinear3.Major j (rootN Y) H x) : Maj Y H j x := by
  obtain ⟨q,hq,hqH,a,ha⟩ := h
  exact ⟨q,hq,by exact_mod_cast hqH,a,(le_div_iff₀ (by positivity)).mp ha⟩

/-- All original-chart axes selected by the density step may be used. -/
theorem of_selected {Y D : ℕ} {b c : Pair} {G : Finset (ℕ × ℕ)}
    (hD : 2 ≤ D) (hY : D^2000000 ≤ Y) (hden : Y^2 ≤ 50*D^3*G.card)
    (hG : ThinSelect3.LargeOn Y (D:ℝ) b c G) :
    (∃ r : Rat3, fits Y (D^2000000) b r) ∧
    (∃ s : Rat3, fits Y (D^2000000) c s) ∧
    Maj Y (D^2000000) 2 (tau b - tau c) := by
  let K := (4*D)^3000
  let H := (2*K)^72
  have hD1 : 1 ≤ D := by omega
  have hK : 1 ≤ K := one_le_pow₀ (by omega)
  have hdenK : 50*D^3 ≤ K := by
    calc
      _ ≤ (4*D)^3 := by rw [mul_pow]; omega
      _ ≤ K := Nat.pow_le_pow_right (by omega) (by decide)
  have h2K : 2*K ≤ D^9001 := by
    rw [pow_succ D 9000, Nat.mul_comm 2 K]
    exact Nat.mul_le_mul (poly_base hD) hD
  have hcut : (2*K)^40 ≤ Y := by
    calc
      _ ≤ (D^9001)^40 := Nat.pow_le_pow_left h2K _
      _ = D^(9001*40) := (pow_mul ..).symm
      _ ≤ D^2000000 := Nat.pow_le_pow_right hD1 (by decide)
      _ ≤ _ := hY
  have hYpos : 0 < Y := lt_of_lt_of_le (by positivity : 0 < D^2000000) hY
  have hN : 0 < rootN Y := pow_pos hYpos _
  have hU : 0 < longU Y := pow_pos hYpos _
  obtain ⟨hAb,hAc,hC,hPb,hPc,hHb,hHc⟩ := E773.common_slope_major (σ:=sig b) (σ':=sig c)
    (C:=tau b - tau c) (p0:=linP b) (p':=linP c) (h:=linH b) (h':=linH c)
    hK hcut (hden.trans (Nat.mul_le_mul_right _ hdenK))
    (fun w hw => ⟨(hG w hw).1,(hG w hw).2.1⟩)
    (fun w hw => by
      have hh := (hG w hw).2.2
      rw [show 2*(D:ℝ) = ((2*D:ℕ):ℝ) by simp] at hh
      obtain ⟨q,hq,hqK,ha,_,hc,hp,hr⟩ := rootSum_major (by omega : 1 ≤ 2*D) hU hh
      exact ⟨q,hq,by simpa only [← Nat.mul_assoc, show 2*2=4 by decide, K] using And.intro hqK (And.intro ha (And.intro hc (And.intro hp hr)))⟩)
  have hsize : H^3 ≤ D^2000000 := by
    calc
      _ = ((2*K)^72)^3 := rfl
      _ ≤ ((D^9001)^72)^3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h2K _) _
      _ = D^((9001*72)*3) := by simp only [pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right hD1 (by decide)
  have mono {p : Pair} (z : ∃ r : Rat3, fits Y (H^3) p r) :
      ∃ r : Rat3, fits Y (D^2000000) p r := by
    obtain ⟨r,h1,h2,h3,h4⟩ := z
    have hm' : ((H^3:ℕ):ℝ) ≤ (D^2000000:ℕ) := by exact_mod_cast hsize
    exact ⟨r,h1.trans hsize,h2.trans hm',h3.trans hm',h4.trans hm'⟩
  refine ⟨mono (fits_of_major (maj_of_local hN hAb) (maj_of_local hN hPb) (maj_of_local hN hHb)),
    mono (fits_of_major (maj_of_local hN hAc) (maj_of_local hN hPc) (maj_of_local hN hHc)),?_⟩
  obtain ⟨q,hq,hqH,a,ha⟩ := maj_of_local hN hC
  have hm := (Nat.le_self_pow (by decide : 3 ≠ 0) H).trans hsize
  exact ⟨q,hq,hqH.trans hm,a,ha.trans (by exact_mod_cast hm)⟩
end ThinMajor3

/-- The unstarred, ordered off-diagonal term uses the full squared palette
cardinality as its denominator. Neither individual high carrier need be major. -/
theorem thin_off_large_major {Y D : ℕ} {b c : Pair} (hD : 2 ≤ D) (hY : D^2000000 ≤ Y)
    (hpal : Y ≤ D*(palette Y).card)
    (hbig : 1/(D:ℝ) ≤ ‖(∑ m ∈ palette Y, ∑ n ∈ (palette Y).erase m, thin Y m n b c)/
      ((palette Y).card:ℂ)^2‖) :
    (∃ r : Rat3, fits Y (D^2000000) b r) ∧ (∃ s : Rat3, fits Y (D^2000000) c s) ∧
    Maj Y (D^2000000) 2 (tau b-tau c) := by
  obtain ⟨G,_,hd,hg⟩ := ThinSelect3.select_off (by omega) hpal hbig
  exact ThinMajor3.of_selected hD hY hd hg

/-- Also valid on any subset of the palette square with a large normalized
average of norms; no requirement to omit the diagonal here. -/
theorem thin_large_major {Y D : ℕ} {b c : Pair} {T : Finset (ℕ × ℕ)}
    (hD : 2 ≤ D) (hY : D^2000000 ≤ Y) (hpal : Y ≤ D*(palette Y).card)
    (hT : T ⊆ palette Y ×ˢ palette Y)
    (hbig : 1/(D:ℝ) ≤ (∑ w ∈ T, ‖thin Y w.1 w.2 b c‖)/((palette Y).card:ℝ)^2) :
    (∃ r : Rat3, fits Y (D^2000000) b r) ∧ (∃ s : Rat3, fits Y (D^2000000) c s) ∧
    Maj Y (D^2000000) 2 (tau b-tau c) := by
  obtain ⟨G,_,hd,hg⟩ := ThinSelect3.select_of_avg_norm (by omega) hpal hT hbig
  exact ThinMajor3.of_selected hD hY hd hg
end E773.Gram
