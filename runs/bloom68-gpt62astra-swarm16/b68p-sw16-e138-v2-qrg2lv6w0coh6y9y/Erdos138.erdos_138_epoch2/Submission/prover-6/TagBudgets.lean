import Submission.TagNumeric

/-! Concrete numerical estimates needed by both table-refinement passes. -/

namespace Erdos138.Tag.Scale
open Filter Finset Real

noncomputable def maxPrime (t : ℕ) : ℕ := ⌊exp (2*(t:ℝ)^7)⌋₊
abbrev cutoff (t : ℕ) := t^7 / 16
abbrev wordBound (q t : ℕ) := ((kLen t + grid t + 2)^q)^nDim t
abbrev tagBound (t : ℕ) := grid t ^ nDim t

lemma Cost.eventually_lt_exp {d e : ℕ} {f : ℕ → ℝ} (hf : Cost d f) (hde : d < e) {c : ℝ} (hc : 0<c) :
    ∀ᶠ t : ℕ in atTop, f t < exp (c * (t:ℝ)^e) := by
  filter_upwards [hf.cancel hde hc (show (0:ℝ)<1 by norm_num)] with t ht
  rw [neg_mul,exp_neg,←div_eq_mul_inv, div_lt_one (by positivity)] at ht
  exact ht

/-- Prime channels for the entire fine-cell palette, uniformly as `t → ∞`. -/
theorem eventually_channels : ∀ᶠ t : ℕ in atTop, ∀ (T : Type*) [Fintype T], Fintype.card T ≤ tagBound t →
    ∃ p : T ↪ ℕ, (∀ z, (p z).Prime ∧ kLen t < p z ∧ p z ≤ maxPrime t) ∧
      ∀ z, exp ((t:ℝ)^7) ≤ p z := by
  have h₁ := Cost.size_tags.eventually_lt_exp (e:=7) (by decide) (c:=1) (by norm_num)
  have h₂ := (Cost.nat_pow_succ 15).eventually_lt_exp (e:=7) (by decide) (c:=1) (by norm_num)
  filter_upwards [h₁,h₂,eventually_ge_atTop (128:ℕ)] with t htags hlen ht
  intro T _ hT
  have h128 : 128 ≤ (t:ℝ)^7 := by
    exact (show (128:ℝ)≤t by exact_mod_cast ht).trans
      (by simpa using pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ t by omega)) (by decide : 1≤7))
  simp only [one_mul] at htags hlen
  obtain ⟨p,hp⟩ := Erdos138.Tag.prime_table_of_large _ h128 T ((show (Fintype.card T:ℝ) ≤ tagBound t by exact_mod_cast hT).trans htags.le)
  refine ⟨p,fun z ↦ ⟨(hp z).1,?_,?_⟩,fun z ↦ (hp z).2.1.le⟩
  · have h : ((kLen t:ℕ):ℝ) < exp ((t:ℝ)^7) := by
      exact (show (kLen t:ℝ) ≤ ((t^15+1 : ℕ):ℝ) by exact_mod_cast (by omega : t^15≤t^15+1)).trans_lt hlen
    exact_mod_cast h.trans (hp z).2.1
  · exact Nat.le_floor (hp z).2.2

lemma cutoff_mass (t : ℕ) : shortLen t * cutoff t ≤ kLen t / 8 := by
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  have hh := Nat.div_mul_le_self (t^7) 16
  calc shortLen t * cutoff t * 8 ≤ t^8*(t^7/16*16) := by dsimp [shortLen,cutoff]; rw [←mul_assoc]; omega
    _ ≤ t^8*t^7 := Nat.mul_le_mul_left _ hh
    _ = _ := by dsimp [kLen]; ring

/-- A budget with slack for the short-tag catalogue tests, even including a length parameter. -/
theorem eventually_guard_budget (j : ℕ) {c K : ℝ} (hc : 0<c) (hK : 0<K) :
    ∀ᶠ t : ℕ in atTop, 2*(wordBound j t:ℝ)*(shortLen t+1:ℝ)*(kLen t+1:ℝ)*exp (-c*(cutoff t:ℝ)) < K := by
  have h₁ := Cost.word_bound j
  have h₂ : Cost 6 (fun t ↦ (shortLen t+1:ℝ)) := by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,shortLen] using ((Cost.nat_pow_succ 8).up (e:=6) (by decide))
  have h₃ : Cost 6 (fun t ↦ (kLen t+1:ℝ)) := by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,kLen] using ((Cost.nat_pow_succ 15).up (e:=6) (by decide))
  have h₄ := ((((Cost.const 6 2 (by norm_num)).mul h₁).mul h₂).mul h₃).cancel (e:=7) (by decide) (c:=c/32) (by positivity) hK
  filter_upwards [h₄,eventually_ge_atTop (32:ℕ)] with t ht h32
  apply lt_of_le_of_lt ?_ ht
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_monotone
  have h32': 32 ≤ t^7 := h32.trans (Nat.le_self_pow (by decide : 7 ≠ 0) _)
  have hh : t^7 ≤ 32 * cutoff t := by dsimp [cutoff]; omega
  have hh' : (t:ℝ)^7 ≤ 32*(cutoff t:ℝ) := by exact_mod_cast hh
  linarith only [mul_le_mul_of_nonneg_left hh' hc.le]

lemma Cost.maxPrime : Cost 7 (fun t ↦ (Scale.maxPrime t:ℝ)) := by
  apply (Cost.exact_exp 7 2 (by norm_num)).mono
  exact Eventually.of_forall fun t ↦ ⟨by positivity,Nat.floor_le (exp_pos _).le⟩

/-- The local union bound in the modular pass. -/
theorem eventually_mod_budget (R : ℕ) (hR : 0<R) {K : ℝ} (hK : 0<K) :
    ∀ᶠ t : ℕ in atTop, (tagBound t:ℝ)*(kLen t+1:ℝ)*2*(maxPrime t:ℝ)^3 * exp (-(shortLen t:ℝ)/(8*R)) < K := by
  have h₁ := Cost.size_tags.up (e:=7) (by decide)
  have h₂ : Cost 7 (fun t ↦ (kLen t+1:ℝ)) := by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,kLen] using ((Cost.nat_pow_succ 15).up (e:=7) (by decide))
  have h₃ := (((h₁.mul h₂).mul (Cost.const 7 2 (by norm_num))).mul (Cost.maxPrime.pow 3)).cancel (e:=8) (by decide) (c:=1/(8*R)) (by positivity) hK
  simpa only [shortLen,Nat.cast_pow,neg_div, one_div,neg_mul, mul_comm ((8*(R:ℝ))⁻¹),div_eq_mul_inv,one_mul] using h₃

/-- The local union bound in the true-norm pass. -/
theorem eventually_true_budget (D R : ℕ) (hR : 0<R) {K : ℝ} (hK : 0<K) :
    ∀ᶠ t : ℕ in atTop, (tagBound t:ℝ)*(kLen t+1:ℝ)*2*(4*(cap D t:ℝ)+1)^3 * exp (-(hugeLen t:ℝ)/(8*R)) < K := by
  have h₁ := Cost.size_tags.up (e:=10) (by decide)
  have h₂ : Cost 10 (fun t ↦ (kLen t+1:ℝ)) := by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,kLen] using ((Cost.nat_pow_succ 15).up (e:=10) (by decide))
  have h₃ := (((Cost.const 10 4 (by norm_num)).mul (Cost.norm_cap D)).add (Cost.const 10 1 (by norm_num))).pow 3
  have h₄ := (((h₁.mul h₂).mul (Cost.const 10 2 (by norm_num))).mul h₃).cancel (e:=11) (by decide) (c:=1/(8*R)) (by positivity) hK
  simpa only [hugeLen,Nat.cast_pow,neg_div,one_div,neg_mul,mul_comm ((8*(R:ℝ))⁻¹),div_eq_mul_inv,one_mul] using h₄

end Erdos138.Tag.Scale
