import Submission.Proof.IntervalBrun18

/-! Relative, exponentially decreasing fundamental-lemma error on deep interval rows. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Brun18.Deep
open Finset
noncomputable section

def avoid (a : ℤ) (H : ℕ) (P : Finset ℕ) (r : ℕ → ℤ) : Finset ℤ :=
  (Ico a (a+H)).filter fun x ↦ ∀p∈P,¬ x ≡ r p [ZMOD p]

/-- Changing the origin realizes arbitrary one-class-per-prime phases. -/
theorem realize (a : ℤ) (H : ℕ) (P : Finset ℕ) (r : ℕ → ℤ) (hp : ∀p∈P,p.Prime) :
    ∃ b : ℤ, ((avoid a H P r).card : ℝ) = obs b H 1 P := by
  classical
  let E := Nat.chineseRemainderOfFinset (fun p : ℕ ↦ (r p % p).toNat) id P
    (fun p h ↦ (hp p h).ne_zero) (fun p h q h' hn ↦ (Nat.coprime_primes (hp p h) (hp q h')).mpr hn)
  let A := (E.val : ℤ)
  have hR (p : ℕ) (h : p∈P) : A ≡ r p [ZMOD p] := by
    have hh := Int.natCast_modEq_iff.mpr (E.property p h)
    have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast (hp p h).ne_zero
    change A ≡ ((r p % p).toNat : ℤ) [ZMOD p] at hh
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp0)] at hh
    exact hh.trans (by simp [Int.ModEq])
  have hdiv (p : ℕ) (h : p∈P) (x : ℤ) : p ∣ (x-A).natAbs ↔ x ≡ r p [ZMOD p] := by
    rw [← Int.natCast_dvd, ← Int.modEq_iff_dvd]
    exact ⟨fun hh ↦ hh.symm.trans (hR p h),fun hh ↦ (hR p h).trans hh.symm⟩
  refine ⟨a-A,?_⟩
  simp only [obs,val,one_dvd,true_and,sum_boole]
  norm_cast
  apply Finset.card_bij' (fun x _ ↦ x-A) (fun x _ ↦ x+A) _ _ _ _
  · intro x hx; have hh := mem_filter.mp hx; have hi := mem_Ico.mp hh.1
    exact mem_filter.mpr ⟨mem_Ico.mpr (by constructor <;> omega),fun p hP ↦ mt (hdiv p hP x).1 (hh.2 p hP)⟩
  · intro x hx; have hh := mem_filter.mp hx; have hi := mem_Ico.mp hh.1
    apply mem_filter.mpr; refine ⟨mem_Ico.mpr (by constructor <;> omega),?_⟩
    intro p hP; have h := hdiv p hP (x+A); rw [add_sub_cancel_right] at h
    exact mt h.2 (hh.2 p hP)
  · intro _ _; abel
  · intro _ _; abel

/-- Uniform across all origins and phases. Equivalently the relative error is at most
`2^(-t)` whenever the cofactor length `H` is at least `b^(128*(t+2))`. -/
theorem exponential (a : ℤ) (H b t : ℕ) (P : Finset ℕ) (r : ℕ → ℤ)
    (hb : 2≤b) (hP : ∀p∈P,p.Prime ∧ p≤b) (hH : b^(128*(t+2))≤H) :
    |((avoid a H P r).card:ℝ)-(H:ℝ)*vol P recp| ≤ ((H:ℝ)*vol P recp)/(2:ℝ)^t := by
  obtain ⟨A,hA⟩ := realize a H P r fun p hp ↦ (hP p hp).1
  rw [hA]
  have hfund := fundamental A H b t (by omega) P hP 1 one_ne_zero (by simp)
  simp only [Nat.cast_one,div_one] at hfund
  have hcP : P.card≤b := by
    exact (card_le_card (show P⊆Ioc 0 b from fun p hp ↦ mem_Ioc.mpr ⟨(hP p hp).1.pos,(hP p hp).2⟩)).trans_eq (by simp)
  have hvol : 1/((b:ℝ)+1) ≤ vol P recp := (show 1/((b:ℝ)+1) ≤ 1/((P.card:ℝ)+1) by gcongr).trans
    (density_card P (fun p hp ↦ (hP p hp).1.two_le))
  let M : ℝ := H*vol P recp
  have hv0 : 0≤vol P recp := le_trans (by positivity) hvol
  have hm : 0≤M := mul_nonneg (by positivity) hv0
  have hbR : 2≤(b:ℝ) := by exact_mod_cast hb
  have hd : relerr t ≤ 1/(2:ℝ)^(t+1) := by
    unfold relerr; simp only [one_div]; apply inv_anti₀ (by positivity); exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hh : cost b t*((b:ℝ)+1)*(2:ℝ)^(t+1) ≤ H := calc
    _ ≤ (b:ℝ)^(64*(t+2))*b^2*b^(t+1) := by
      unfold cost; gcongr
      nlinarith only [hbR,sq_nonneg ((b:ℝ)-2)]
    _ = (b:ℝ)^(64*(t+2)+2+(t+1)) := by rw [←pow_add,←pow_add]
    _ ≤ (b:ℝ)^(128*(t+2)) := by apply pow_le_pow_right₀ (by linarith); omega
    _ ≤ _ := by exact_mod_cast hH
  have hk : cost b t ≤ M/(2:ℝ)^(t+1) := by
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ (H:ℝ)/((b:ℝ)+1) := by rw [le_div_iff₀ (by positivity)]; linarith only [hh]
         _ ≤ _ := by simpa only [M,div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg H)
  calc _ ≤ M*relerr t+cost b t := hfund
       _ ≤ M*(1/(2:ℝ)^(t+1)) + M/(2:ℝ)^(t+1) := add_le_add (mul_le_mul_of_nonneg_left hd hm) hk
       _ = _ := by change _ = M/(2:ℝ)^t; rw [pow_succ]; ring

/-- The same estimate directly in the cofactor's real logarithmic scale. -/
theorem exponential_log (a : ℤ) (H b : ℕ) (P : Finset ℕ) (r : ℕ → ℤ)
    (hb : 2≤b) (hP : ∀p∈P,p.Prime ∧ p≤b) (hle : b^256 ≤ H) :
    |((avoid a H P r).card:ℝ)-(H:ℝ)*vol P recp| ≤
      ((H:ℝ)*vol P recp) * (8 * Real.exp (-(Real.log 2/128)*(Real.log H/Real.log b))) := by
  have hbR : 2≤(b:ℝ) := by exact_mod_cast hb
  have hb0 : 0<(b:ℝ) := by linarith
  have hH : 0<H := lt_of_lt_of_le (pow_pos (by omega : 0<b) _) hle
  have hH0 : 0<(H:ℝ) := by exact_mod_cast hH
  have hlb : 0<Real.log (b:ℝ) := Real.log_pos (by linarith)
  let x := Real.log (H:ℝ)/Real.log (b:ℝ)
  have h256 : 256 ≤ x := by
    apply (le_div_iff₀ hlb).mpr
    have h' : (b:ℝ)^256 ≤ H := by exact_mod_cast hle
    have hh := Real.log_le_log (pow_pos hb0 _) h'
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  let t := ⌊x/128⌋₊-2
  have hfl : 2≤⌊x/128⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hte : t+2=⌊x/128⌋₊ := Nat.sub_add_cancel hfl
  have htle : 128*(t+2:ℝ)≤x := by
    have h := Nat.floor_le (show 0≤x/128 by linarith)
    rw [← hte,Nat.cast_add] at h; norm_num at h; linarith only [h]
  have htup : x/128 ≤ (t:ℝ)+3 := by
    have h := Nat.lt_floor_add_one (x/128)
    rw [←hte,Nat.cast_add] at h; norm_num at h; linarith only [h]
  have htH : b^(128*(t+2)) ≤ H := by
    suffices (b:ℝ)^(128*(t+2))≤H by exact_mod_cast this
    rw [← Real.log_le_log_iff (pow_pos hb0 _) hH0,Real.log_pow]
    push_cast; exact (le_div_iff₀ hlb).mp htle
  have he := exponential a H b t P r hb hP htH
  have hl2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have he2 : Real.exp (3*Real.log (2:ℝ)) = 8 := by
    rw [show 3*Real.log (2:ℝ)= (3:ℕ)*Real.log 2 by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num)]; norm_num
  have hpow : ((2:ℝ)^t)⁻¹ ≤ 8*Real.exp (-(Real.log 2/128)*x) := by
    rw [←he2,← Real.exp_add,←Real.exp_log (pow_pos (by norm_num : (0:ℝ)<2) t),←Real.exp_neg,Real.log_pow]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right htup hl2.le]
  rw [div_eq_mul_inv] at he
  exact he.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hH0.le <|
    vol_nonneg fun p hp ↦ by linarith [(recp_small (hP p hp).1).2]))

end
end Brun18.Deep
#print axioms Brun18.Deep.exponential_log
