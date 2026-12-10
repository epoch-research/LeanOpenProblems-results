import Submission.Proof.HostLaw20

/-! Pass from interpolation-form heights to the exact reduced numerator and
period bounds in a reciprocal box of the host square. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.HostArm20
open Finset Filter Real

/-- The height conversion remains valid after replacing an unreduced form by
its canonical denominator, even if an exceptional row uses another presentation. -/
lemma reduced_bounds {h:ℚ} (a:ℤ) (u:ℕ) (hu : 0<u) (hf : h=Rat.divInt a u) (t:ℝ)
    (ha : |(a:ℝ)| ≤ (u:ℝ)*t) :
    h.den ≤ u ∧ IsCoprime h.num (h.den:ℤ) ∧ |(h.num:ℝ)|≤(h.den:ℝ)*t := by
  refine ⟨Nat.le_of_dvd hu (by rw [hf]; exact Int.natCast_dvd_natCast.mp (Rat.den_dvd a u)),h.isCoprime_num_den,?_⟩
  have hd : 0 < (h.den : ℝ) := by exact_mod_cast h.den_pos
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hraw : h.num*(u:ℤ)=a*(h.den:ℤ) :=
    (Rat.divInt_eq_divInt_iff (Int.natCast_ne_zero.mpr h.den_nz) (Int.natCast_ne_zero.mpr hu.ne')).mp
      ((Rat.num_divInt_den h).trans hf)
  have hreal : (h.num:ℝ)*(u:ℝ)=(a:ℝ)*(h.den:ℝ) := by exact_mod_cast hraw
  have hab := congrArg abs hreal
  rw [abs_mul,abs_mul,abs_of_pos hu',abs_of_pos hd] at hab
  refine le_of_mul_le_mul_right ?_ hu'
  rw [hab,mul_right_comm,mul_comm (h.den:ℝ)]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left ha hd.le

/-- Uniform input to the scale selector from a line catalogue with heights
`u≤4G^8`, `|a|≤8N G^8`. The ambient graph can be as large as `Y^(1+ε/4)`
while `G≤Y^(ε/32)`. -/
theorem height_eventually (ε : ℝ) (hε : 0<ε) : ∀ᶠ Y:ℝ in atTop, ∀ (N G : ℕ) (u : ℕ) (a : ℤ) (h : ℚ),
    (N:ℝ)≤Y^(1+ε/4) → (G:ℝ)≤Y^(ε/32) → 0<u → u≤4*G^8 → |a|≤8*(N:ℤ)*G^8 →
    h=Rat.divInt a u → (h.den:ℝ)≤Y^ε ∧ IsCoprime h.num (h.den:ℤ) ∧ |(h.num:ℝ)|≤(h.den:ℝ)*Y^(1+ε) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop (by positivity : 0<ε/4)).eventually_ge_atTop 8] with Y hY hW
  intro N G u a h hN hG hu hub hab hf
  let W := Y^(ε/4)
  have h1 : 1≤W := by dsimp [W]; linarith
  have hy := zero_lt_one.trans hY
  have h4 : W^4=Y^ε := by rw [←Real.rpow_mul_natCast hy.le,show (ε/4)*(4:ℕ)=ε by push_cast; ring]
  have h8 : (G:ℝ)^8≤W := calc
    _ ≤ (Y^(ε/32))^8 := by gcongr
    _ = _ := by rw [←Real.rpow_mul_natCast hy.le]; dsimp [W]; congr 1; ring
  have h12 : W≤W^2 := by simpa using pow_le_pow_right₀ h1 (by decide : 1≤2)
  have four : 4*W ≤ W^4 := calc
    _ ≤ W*W := by gcongr; dsimp [W]; linarith
    _ ≤ W^4 := by rw [←pow_two]; exact pow_le_pow_right₀ h1 (by decide)
  have eight : 8*W^2≤W^4 := calc
    _ ≤ W^2*W^2 := mul_le_mul_of_nonneg_right ((show 8≤W from hW).trans h12) (sq_nonneg _)
    _ = _ := by ring
  rw [rpow_add hy,rpow_one] at hN
  have ht : |(a:ℝ)|≤ (u:ℝ)*Y^(1+ε) := by
    have ha : |(a:ℝ)|≤8*(N:ℝ)*G^8 := by exact_mod_cast hab
    calc
      _ ≤ 8*(Y*W)*W := ha.trans (by gcongr)
      _ = Y*(8*W^2) := by ring
      _ ≤ Y*W^4 := mul_le_mul_of_nonneg_left eight hy.le
      _ ≤ _ := by rw [rpow_add hy,rpow_one,←h4]; exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hu)
  obtain ⟨hd,hr,ha⟩ := reduced_bounds a u hu hf _ ht
  refine ⟨?_,hr,ha⟩
  calc
    _ ≤ (u:ℝ) := by exact_mod_cast hd
    _ ≤ 4*(G:ℝ)^8 := by exact_mod_cast hub
    _ ≤ 4*W := by gcongr
    _ ≤ _ := four.trans_eq h4

end Erdos970.HostArm20
