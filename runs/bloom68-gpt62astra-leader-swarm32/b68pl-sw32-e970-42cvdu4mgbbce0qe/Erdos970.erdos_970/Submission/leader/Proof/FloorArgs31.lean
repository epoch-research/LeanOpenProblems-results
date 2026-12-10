import Submission.Proof.FloorParam31

/-! # Arguments for a reciprocal floor call at the two true endpoints -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.HostScale31.NatBox
open Real Finset
variable {B:NatBox} {Y:ℕ} {L δ:ℝ} {τ D:ℕ}

private lemma endpoints {z:ℤ} (hz:z∈({0,(Y:ℤ)}:Finset ℤ)) : (z:ℝ)=0 ∨ (z:ℝ)=Y := by
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl <;> simp

/-- Although frequencies actually start at `2π`, a half-size saving
parameter passes even the extra tests down to `α=1`. -/
lemma far_args (f:B.Factors Y L δ) (h:B.FarInput Y τ D) (z:ℤ) (hz:z∈({0,(Y:ℤ)}:Finset ℤ))
    (α:ℝ) (ha:1≤α) (ha':α≤2*π*(τ:ℝ)^4) : let F := α*(|(z:ℝ)-B.A/B.v|/((B.off:ℝ)*B.loBase*B.n*B.t))
    ((D:ℝ)/2)^4 ≤ F ∧ F ≤ B.n ∧ (B.v:ℝ)*B.off*F^2 ≤ B.t := by
  obtain ⟨F,hF,hFn,hFq,hboth⟩ := h
  obtain ⟨h1,h2,_⟩ := hboth _ (endpoints hz)
  have hΩ : 0 < (B.off:ℝ)*B.loBase*B.n*B.t := by rw [←B.lo_volume f]; exact B.vol_pos f
  let x := |(z:ℝ)-B.box.h|
  let Ω := (B.off:ℝ)*B.loBase*B.n*B.t
  have hx : 0 ≤ x := abs_nonneg _
  have hπ : 2*π*x ≤ 16*x := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) hx
  have hc : α*(x/Ω) ≤ F := by
    rw [←mul_div_assoc,div_le_iff₀ hΩ]; exact (mul_le_mul_of_nonneg_right ha' hx).trans h2
  refine ⟨?_,hc.trans hFn,?_⟩
  · apply le_trans _ (le_mul_of_one_le_left (div_nonneg hx hΩ.le) ha)
    apply (le_div_iff₀ hΩ).mpr
    change (D:ℝ)^4*Ω ≤ 2*π*x at h1
    linarith only [h1,hπ]
  · have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans ha) (div_nonneg hx hΩ.le)) hc 2) (by positivity : 0 ≤ (B.period:ℝ))
    change (B.v:ℝ)*B.off*(α*(x/Ω))^2 ≤ B.t
    have hp := h2.trans hFq; simpa only [period,Nat.cast_mul] using hp

lemma far_price {u:ℝ} (pay:Pay u L τ D) (hu:1≤u) : 1 ≤ (D:ℝ)/2 ∧ 6/(τ:ℝ)+44*(τ:ℝ)^4/(D/2) ≤ 2*u⁻¹ := by
  have ht : (1:ℝ)≤τ := by exact_mod_cast (show 1≤τ by have := pay.tau; omega)
  have hd : (0:ℝ)<D := by exact_mod_cast (show 0<D from pay.Dpos)
  have he := pay.error
  refine ⟨?_,?_⟩
  · have hu' : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
    have hh := he.trans hu'
    have hp : 0≤6/(τ:ℝ) := by positivity
    have h44 : 44*(τ:ℝ)^4/D ≤ 1 := by linarith only [hh,hp]
    have hd2 := (div_le_one hd).mp h44
    linarith only [hd2,one_le_pow₀ (n:=4) ht]
  · calc
      _ = 6/(τ:ℝ)+2*(44*(τ:ℝ)^4/D) := by ring
      _ ≤ 2*(6/(τ:ℝ)+44*(τ:ℝ)^4/D) := by linarith only [show 0≤6/(τ:ℝ) by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by norm_num)

end Erdos970.HostScale31.NatBox
