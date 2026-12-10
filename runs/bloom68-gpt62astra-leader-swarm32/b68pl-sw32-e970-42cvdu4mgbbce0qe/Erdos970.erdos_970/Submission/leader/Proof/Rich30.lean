import Submission.Proof.Restrict30
import Submission.Proof.SiftAP30
import Submission.Proof.ShelfMass30
import Submission.Proof.ShelfBudget30

/-! # Uniform sparse multiplicative support in long arithmetic progressions -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Rich30
open Finset Filter ShelfMass30 Restrict30
open scoped Classical

/-- Either one half of a multiplicative partition or its complement is sparse in
*every* unit residue class and *every* interval of sufficient length. No
prescribed location for the interval and no upper bound on its endpoint. -/
theorem shelves (K : ℕ) {σ : ℝ} (hσ : σ ≤ 0.49) : ∀ᶠ x : ℕ in atTop, ∀ q : ℕ,
    0 < q → (q : ℝ) ≤ (Real.log (x:ℝ))^K → ∀ S : Set ℕ, ∃ T : Set ℕ,
    (T=S ∨ T=Sᶜ) ∧ ∀ (a z : ℕ) (r : (ZMod q)ˣ), (x:ℝ)^(0.85:ℝ) ≤ ((z-a:ℕ):ℝ) →
    (((ap a z r).filter (All T)).card : ℝ) ≤ 12*((z-a:ℕ):ℝ)/((q:ℝ)*(Real.log (x:ℝ))^σ) := by
  have hL := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [ShelfBudget30.budget K,hL, eventually_ge_atTop (1:ℕ)] with x hx hx1 hpos
  intro q hq hqL S
  obtain ⟨hL0,b,hb,hbud⟩ := hx
  obtain ⟨hf,hh⟩ := hbud q hq hqL
  obtain ⟨P,hP,hm,hV⟩ := split S b q hq
  have hbp : 0 < Real.log ((b+1:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1<b+1 by omega))
  let L := Real.log (x:ℝ)
  have hL' : 1 ≤ L := hx1
  have hxpos : 0 < (x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have hpow : (L^(0.49:ℝ))^2 = L^(2*(0.49:ℝ)) := by rw [← Real.rpow_mul_natCast hL0.le]; norm_num [L]
  have hV1 : V P*L^(0.49:ℝ) ≤ 1 := by
    have h : (V P*L^(0.49:ℝ))^2 * Real.log ((b+1:ℕ):ℝ) ≤ 1*Real.log ((b+1:ℕ):ℝ) := calc
      _ = (V P^2*Real.log ((b+1:ℕ):ℝ))*L^(2*(0.49:ℝ)) := by rw [mul_pow, hpow]; ring
      _ ≤ (1+Real.log q/Real.log 2)*L^(2*(0.49:ℝ)) := mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg hL0.le _)
      _ ≤ _ := by simpa only [one_mul] using hf
    have := (mul_le_mul_iff_left₀ hbp).1 h
    nlinarith only [this, sq_nonneg (V P*L^(0.49:ℝ)-1)]
  have hV0 : 0 ≤ V P := by
    apply prod_nonneg; intro p hp
    exact sub_nonneg.mpr <| (div_le_one (by exact_mod_cast (hP _ hp).1.pos)).mpr (by exact_mod_cast (hP _ hp).1.one_le)
  have hV2 : V P ≤ 1/L^σ := (le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)).2 <|
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL' hσ) hV0).trans hV1
  obtain ⟨T,hT,hn⟩ : ∃ T : Set ℕ, (T=S ∨ T=Sᶜ) ∧ ∀ p ∈ P, p ∉ T := by
    rcases hm with hm | hm
    · exact ⟨Sᶜ, Or.inr rfl, fun p hp h => h (hm p hp)⟩
    · exact ⟨S, Or.inl rfl, hm⟩
  refine ⟨T,hT,?_⟩
  intro a z r ha
  have hz : a ≤ z := by
    by_contra! hex
    simp only [Nat.sub_eq_zero_of_le hex.le,Nat.cast_zero] at ha
    exact (not_lt.mpr ha) (Real.rpow_pos_of_pos hxpos _)
  obtain ⟨hqh,hdeep⟩ := hh (z-a) ha
  have hrow := SiftAP30.upper_real (x:=a) (r:ZMod q) P hq hqh hb hP hdeep
  have sub : (ap a z r).filter (All T) ⊆ SiftAP30.apAvoid a (z-a) q r P := by
    intro n hh
    obtain ⟨hh,hs⟩ := mem_filter.mp hh
    obtain ⟨hi,hr⟩ := mem_filter.mp hh
    have hpos' := (mem_Ioc.mp hi).1
    refine mem_filter.mpr ⟨?_,hr,?_⟩
    · simpa only [Nat.add_sub_of_le hz] using hi
    · intro p hp hd
      exact hn p hp <| hs p (Nat.mem_primeFactors.mpr ⟨(hP p hp).1,hd,(Nat.zero_lt_of_lt hpos').ne'⟩)
  change _ ≤ 12*((z-a:ℕ):ℝ)/((q:ℝ)*L^σ)
  calc
    _ ≤ ((SiftAP30.apAvoid a (z-a) q r P).card:ℝ) := by exact_mod_cast card_le_card sub
    _ ≤ 12*((z-a:ℕ):ℝ)/q*V P := hrow
    _ ≤ 12*((z-a:ℕ):ℝ)/q*(1/L^σ) := mul_le_mul_of_nonneg_left hV2 (by positivity)
    _ = _ := by ring

end Erdos970.Rich30
