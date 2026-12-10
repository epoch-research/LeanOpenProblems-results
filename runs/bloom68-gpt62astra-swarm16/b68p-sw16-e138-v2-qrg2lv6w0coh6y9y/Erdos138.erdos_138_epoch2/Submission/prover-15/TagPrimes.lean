import Mathlib

/-! Prime moduli for the tag refinement. -/

namespace Erdos138.Tag
open Filter Finset Real

private def primesTo (n : ℕ) : Finset ℕ := (Finset.range (n+1)).filter Nat.Prime

@[simp] private lemma primesTo_card (n : ℕ) : (primesTo n).card = Nat.primeCounting n := by
  simp [primesTo, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private lemma primesTo_mono {a b : ℕ} (hab : a ≤ b) : primesTo a ⊆ primesTo b := by
  intro p hp
  simp_all [primesTo]
  omega

/-- Fixed polynomial growth is dominated by `exp(β k)`. -/
lemma eventually_poly_le_exp {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, (k+1 : ℝ)^j ≤ exp (β*k) := by
  have hlim := (tendsto_exp_mul_div_rpow_atTop (j : ℝ) β hβ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.eventually_ge_atTop ((2:ℝ)^j), eventually_ge_atTop (1:ℕ)] with k h1 hk
  simp only [Function.comp_apply, Real.rpow_natCast] at h1
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  calc (k+1:ℝ)^j ≤ (2*(k:ℝ))^j := by gcongr; linarith
    _ = 2^j*(k:ℝ)^j := mul_pow _ _ _
    _ ≤ _ := (le_div_iff₀ (pow_pos (by linarith : 0 < (k:ℝ)) j)).mp h1

/-- A prime channel per tag in an exponential interval with parameter `x`. -/
theorem prime_table_of_large (x : ℝ) (hx : 128 ≤ x) (τ : Type*) [Fintype τ]
    (hτ : (Fintype.card τ : ℝ) ≤ exp x) :
    ∃ p : τ ↪ ℕ, ∀ t, (p t).Prime ∧ exp x < p t ∧ (p t : ℝ) ≤ exp (2*x) := by
  let z := exp x
  have hz : 0 < z := exp_pos _
  have hx0 : 0 < x := by linarith
  have hzlarge : 32*(x+1) ≤ z := by
    have h := Real.add_one_le_exp (x / 2)
    have h' : (1+x/2)^2 ≤ exp x := calc
      (1+x/2)^2 ≤ (exp (x/2))^2 := by gcongr; linarith
      _ = _ := by rw [sq,←exp_add]; congr 1; ring
    dsimp [z]; nlinarith [mul_nonneg (show 0 ≤ x-128 by linarith) (show 0 ≤ x by linarith)]
  have hzs : 2 ≤ z^2 := by nlinarith
  have hlog : log (z^2) = 2*x := by simp [z, log_pow]
  have hlog' : log (z^2+2) ≤ log 2 + 2*x := by
    rw [← hlog, ← Real.log_mul (by norm_num) (by positivity : z^2 ≠ 0)]
    gcongr; linarith
  have hpi := Chebyshev.pi_ge' (x := z^2) (by linarith)
  have hlog2 : (1:ℝ)/2 < log 2 := by linarith [Real.log_two_gt_d9]
  have hpb : 3*z ≤ ((Nat.primeCounting ⌊z^2⌋₊):ℝ) := by
    apply le_trans ?_ hpi
    rw [hlog, le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right hlog2.le (show 0 ≤ z^2-1 by linarith)
    have hl := mul_le_mul_of_nonneg_right hzlarge hz.le
    nlinarith [Real.log_two_lt_d9]
  let S := primesTo ⌊z^2⌋₊ \ primesTo ⌊z⌋₊
  have hsubset : primesTo ⌊z⌋₊ ⊆ primesTo ⌊z^2⌋₊ := primesTo_mono (Nat.floor_mono (by nlinarith : z≤z^2))
  have hcard₁ : Nat.primeCounting ⌊z⌋₊ ≤ ⌊z⌋₊+1 := by
    rw [← primesTo_card]; exact (Finset.card_filter_le _ _).trans_eq (card_range _)
  have hcard₂ : Fintype.card τ + Nat.primeCounting ⌊z⌋₊ ≤ Nat.primeCounting ⌊z^2⌋₊ := by
    have hh₁ : ((Fintype.card τ):ℝ) ≤ z := hτ
    have hh₂ : ((Nat.primeCounting ⌊z⌋₊):ℝ) ≤ z+1 := by
      have h₀ := Nat.floor_le hz.le
      exact (show ((Nat.primeCounting ⌊z⌋₊):ℝ) ≤ (⌊z⌋₊:ℝ)+1 by exact_mod_cast hcard₁).trans (by linarith)
    exact_mod_cast (show ((Fintype.card τ):ℝ)+ (Nat.primeCounting ⌊z⌋₊:ℝ) ≤ Nat.primeCounting ⌊z^2⌋₊ by linarith)
  have hSc : Fintype.card τ ≤ Fintype.card (↥S) := by
    simp [S, Finset.card_sdiff_of_subset hsubset]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hSc
  refine ⟨f.trans (Function.Embedding.subtype _), fun t ↦ ?_⟩
  let p := (f t).1
  have hmem := (f t).2
  change p.Prime ∧ z < p ∧ (p:ℝ) ≤ exp (2*x)
  change p ∈ S at hmem
  simp only [S, Finset.mem_sdiff, primesTo, mem_filter, mem_range] at hmem
  obtain ⟨⟨ha,hp⟩,hl⟩ := hmem
  have h₁ : ⌊z⌋₊ < p := by by_contra! he; exact hl ⟨by omega,hp⟩
  have h₂ : p ≤ ⌊z^2⌋₊ := by omega
  refine ⟨hp, Nat.lt_of_floor_lt h₁, ?_⟩
  have he : exp (2*x) = z^2 := by rw [two_mul,exp_add,pow_two]
  rw [he]
  exact (show (p:ℝ) ≤ (⌊z^2⌋₊:ℝ) by exact_mod_cast h₂).trans (Nat.floor_le (by positivity))

/-- Enough prime moduli in an exponential window, with distinct moduli for all tags. -/
theorem eventually_prime_table {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (τ : Type*) [Fintype τ], Fintype.card τ ≤ (k+1)^j →
      ∃ p : τ ↪ ℕ, ∀ t, (p t).Prime ∧ exp (β*k) < p t ∧ (p t : ℝ) ≤ exp (2*β*k) := by
  have hh := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hβ).eventually_ge_atTop 128
  filter_upwards [hh, eventually_poly_le_exp hβ j] with k hk hpoly
  intro τ _ hτ
  rw [mul_assoc]
  exact prime_table_of_large _ hk τ ((show (Fintype.card τ:ℝ) ≤ ((k:ℝ)+1)^j by exact_mod_cast hτ).trans hpoly)

/-- Distinct prime obstructions consume disjoint factors of the leading coefficient. -/
theorem log_budget_of_dvd {τ : Type*} [Fintype τ] {A : ℕ} (hA : 0 < A)
    (p : τ ↪ ℕ) (hp : ∀ t, (p t).Prime) {x : ℝ} (hx : ∀ t, exp x ≤ p t) :
    ((Finset.univ.filter (fun t ↦ p t ∣ A)).card:ℝ) * x ≤ log A := by
  classical
  let s := Finset.univ.filter (fun t ↦ p t ∣ A)
  have hmem : s.map p ⊆ A.primeFactors := by
    intro q hq
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hp t, (mem_filter.mp ht).2, hA.ne'⟩
  have hdvd : (∏ t ∈ s, p t) ∣ A := by
    have hh := (Finset.prod_dvd_prod_of_subset (s.map p) A.primeFactors id hmem).trans (Nat.prod_primeFactors_dvd A)
    simpa using hh
  have hprod : (∏ t ∈ s, (p t:ℝ)) ≤ A := by exact_mod_cast Nat.le_of_dvd hA hdvd
  have hpow : (exp x)^s.card ≤ ∏ t ∈ s, (p t:ℝ) := by
    simpa only [prod_const] using (Finset.prod_le_prod (s:=s) (fun _ _ ↦ (exp_pos x).le) (fun t _ ↦ hx t))
  exact (Real.le_log_iff_exp_le (by positivity : 0<(A:ℝ))).mpr (by
    rw [Real.exp_nat_mul]; exact hpow.trans hprod)

end Erdos138.Tag
