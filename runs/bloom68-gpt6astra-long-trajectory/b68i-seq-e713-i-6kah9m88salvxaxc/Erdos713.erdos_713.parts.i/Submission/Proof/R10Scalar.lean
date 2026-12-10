import Submission.Proof.R10ScalarProfile
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset ActualContext
namespace Density160
noncomputable section
open scoped Classical

def phi (r : ℕ) : ℝ := ((Scalar.beta r : ℝ)-100)/300
def off (r : ℕ) : ℝ := if r=3 then 0 else 1/20

theorem phi_values : (List.range 10).map (fun i => phi (i+1)) =
    [-100/300,-50/300,0,-33/300,-6/300,15/300,30/300,48/300,66/300,84/300] := by
  norm_num [phi,Scalar.beta,List.range_succ]

theorem F_low {t : ℝ} (ht : 0 < t) (h3 : t ≤ 3) : F t = 1/t := by
  apply min_eq_left
  have hh : tau*t ≤ 3*tau := by unfold tau; linarith
  have hd : tau ≤ (3*tau)/t := (le_div_iff₀ ht).mpr hh
  rw [add_div]
  linarith

theorem F_high {t : ℝ} (ht : 3 ≤ t) : F t = (1+3*tau)/t-tau := by
  apply min_eq_right
  have ht0 : 0 < t := by linarith
  have hh : 3*tau ≤ tau*t := by unfold tau; linarith
  have hd : (3*tau)/t ≤ tau := (div_le_iff₀ ht0).mpr hh
  rw [add_div]
  linarith

/-- Exact rational form used to turn the integer inequalities into square-root
bounds. Truncation is natural-number truncation of the actual integer data. -/
theorem F_ratio (s B : ℕ) (hs : 0 < s) :
    F (1+(B : ℝ)/(s : ℝ)^2) =
      (10000*(s : ℝ)^2 - (B-2*s^2 : ℕ))/(10000*((s : ℝ)^2+B)) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hs2 : (0 : ℝ) < (s : ℝ)^2 := sq_pos_of_pos hsR
  have hden : (0 : ℝ) < (s : ℝ)^2+B := by positivity
  by_cases hB : B ≤ 2*s^2
  · have hBR : (B : ℝ) ≤ 2*(s : ℝ)^2 := by exact_mod_cast hB
    have h3 : 1+(B : ℝ)/(s : ℝ)^2 ≤ 3 := by
      have := (div_le_iff₀ hs2).mpr hBR
      linarith
    rw [F_low (by positivity) h3, Nat.sub_eq_zero_of_le hB, Nat.cast_zero, sub_zero]
    field_simp
  · have hB' : 2*s^2 ≤ B := by omega
    have hBR : 2*(s : ℝ)^2 ≤ (B : ℝ) := by exact_mod_cast hB'
    have h3 : 3 ≤ 1+(B : ℝ)/(s : ℝ)^2 := by
      have := (le_div_iff₀ hs2).mpr hBR
      linarith
    rw [F_high h3,Nat.cast_sub hB',Nat.cast_mul,Nat.cast_pow]
    norm_num [tau]
    field_simp
    <;> ring

theorem integer_to_sqrt (s B Z : ℕ) (hs : 0 < s) (hB : B ≤ 9*s^2)
    (hZ : Z^2*(s^2+B) ≤ 27*s^2*(10000*s^2-(B-2*s^2))) :
    (Z : ℝ)/(300*s) ≤ Real.sqrt (3*F (1+(B : ℝ)/(s : ℝ)^2)) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hs2 : (0 : ℝ) < (s : ℝ)^2 := sq_pos_of_pos hsR
  have hden : (0 : ℝ) < (s : ℝ)^2+B := by positivity
  have hsub : B-2*s^2 ≤ 10000*s^2 := by omega
  have hZR : (Z : ℝ)^2*((s : ℝ)^2+B) ≤
      27*(s : ℝ)^2*(10000*(s : ℝ)^2-(B-2*s^2 : ℕ)) := by
    exact_mod_cast hZ
  have hZR' : ((Z : ℝ)/(300*s))^2 ≤ 3*F (1+(B : ℝ)/(s : ℝ)^2) := by
    rw [F_ratio s B hs, div_pow, ← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity : 0 < (300*(s : ℝ))^2)
      (by positivity : 0 < 10000*((s : ℝ)^2+B))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hZR (by norm_num : (0 : ℝ) ≤ 10000)]
  exact Real.le_sqrt_of_sq_le hZR'

variable {V : Type*} [Fintype V]

theorem sum_phi (D : Finset V) (r : V → ℕ) :
    (∑ y ∈ D, phi (r y)) = ((∑ y ∈ D, Scalar.beta (r y) : ℕ)-100*(D.card : ℝ))/300 := by
  unfold phi
  rw [← sum_div,sum_sub_distrib]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_sum]
  ring

theorem histogram_target (D : Finset V) (r : V → ℕ)
    (hr : ∀ y ∈ D, 1 ≤ r y ∧ r y ≤ 10) (hs : 0 < D.card)
    (hz : 0 < Scalar.z (histogram D r)) :
    (Scalar.z (histogram D r) : ℝ)/(300*D.card) =
      1+off D.card+phi D.card - (∑ y ∈ D, phi (r y))/(D.card : ℝ) := by
  have hsR : (0 : ℝ) < D.card := by exact_mod_cast hs
  have hz' : 0 < D.card*(300+(if D.card=3 then 0 else 15)+Scalar.beta D.card) -
      ∑ y ∈ D, Scalar.beta (r y) := by
    simpa [Scalar.z,histogram_sum D r hr,histogram_dot D r hr] using hz
  have hsub : (∑ y ∈ D, Scalar.beta (r y)) ≤
      D.card*(300+(if D.card=3 then 0 else 15)+Scalar.beta D.card) := by omega
  unfold Scalar.z
  rw [histogram_sum D r hr,histogram_dot D r hr,Nat.cast_sub hsub,sum_phi]
  by_cases h3 : D.card=3
  · simp only [h3,if_pos,off,phi,Nat.cast_mul,Nat.cast_add]
    norm_num
    ring
  · simp only [h3,if_neg,off,phi,Nat.cast_mul,Nat.cast_add]
    push_cast
    field_simp
    <;> ring

/-- The actual scalar score: physical support-square mass, divided by the
square of the original whole-star order. -/
def starScore (J H : SimpleGraph V) (x : V) (D : Finset V) : ℝ :=
  Real.sqrt (3*F (1+(sigma J H x D : ℝ)/(D.card : ℝ)^2))

/-- Rank-ten scalar phi law, proved on every actual clean WHOLE star. -/
theorem actual_scalar (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    (hr : RankBound J H 10) {x : V} {D : Finset V}
    (hD : D ∈ parts J H x) (hc : PatchClean J H (x,D)) :
    1+off D.card+phi D.card -
      (∑ y ∈ D, phi (cell J H y x).card)/(D.card : ℝ) ≤ starScore J H x D := by
  let r : V → ℕ := fun y => (cell J H y x).card
  let h := histogram D r
  obtain ⟨hz,hB,hZ⟩ := actual_integer_certificate J H hr hD
  have hp := (parts_nonempty hD).card_pos
  have hrange := actual_rank_range J H hr hD
  rw [← histogram_target D r hrange hp hz]
  apply (integer_to_sqrt D.card (Scalar.bound h) (Scalar.z h) hp hB hZ).trans
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply F_antitone (by positivity)
  have hb := actual_sigma_envelope J H hcl hr hD hc
  have hbr : (sigma J H x D : ℝ) ≤ Scalar.bound h := by exact_mod_cast hb
  simpa [add_comm] using add_le_add_left (div_le_div_of_nonneg_right hbr (sq_nonneg (D.card : ℝ))) 1

end
end Density160
