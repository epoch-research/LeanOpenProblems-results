import Submission.Assembly
/-! # Passage from an arithmetic subsequence to all lengths -/
namespace E138
open Filter

theorem geometric_avoidance (hm : MacroSpec) (ht : TagSpec) (hc : CountSpec) (hp : ParamSpec)
    (hs : SpliceSpec) (b : ℕ) : ∀ᶠ k : ℕ in atTop, ∃ f : ℕ → Fin 2,
      ∀ a d, 1 ≤ a → 0 < d → a+(k-1)*d ≤ b^k → ∀ c, ¬∀ i < k, f (a+i*d) = c := by
  obtain ⟨S,hS,hgood⟩ := many_good hm ht hc hp hs (2*b)
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.1 hgood
  filter_upwards [eventually_ge_atTop ((t₀+1)*S)] with k hk
  let t := k/S
  have hst : S*t ≤ k := Nat.mul_div_le ..
  have ht₁ : t₀+1 ≤ t := (Nat.le_div_iff_mul_le hS).2 hk
  obtain ⟨f,hf⟩ := ht₀ t (by omega)
  have hlt2 : k ≤ 2*(S*t) := by
    have h1 := Nat.mod_lt k hS
    have h2 : S*t + k%S = k := Nat.div_add_mod ..
    have h3 : S ≤ S*t := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hpow : b^k ≤ 2^(2*b*(S*t)) := calc
    _ ≤ (2^b)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
    _ = 2^(b*k) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left b hlt2).trans_eq (by ring))
  refine ⟨finTwoEquiv.symm ∘ f, ?_⟩
  intro a d _ha hd hab c hall
  apply hf a d hd (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le_sub_right hst 1)) a)
    (hab.trans hpow)) (finTwoEquiv c)
  intro i
  simpa using congrArg finTwoEquiv (hall i.val (lt_of_lt_of_le i.isLt hst))
end E138
