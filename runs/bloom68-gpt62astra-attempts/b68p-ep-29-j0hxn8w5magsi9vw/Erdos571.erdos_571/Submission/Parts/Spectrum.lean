import Submission.Parts.Transfer
import Submission.Parts.Seeds
import Submission.Parts.Lower

/-! Realization of the rational excesses by iterated template expansions. -/
namespace ET

private def Attained (x : ℝ) : Prop :=
  ∃ P : Pat, 0 < Fintype.card P.A ∧ Fintype.card P.A ≤ Fintype.card P.E ∧
    1 - (Fintype.card P.A : ℝ)/(Fintype.card P.E : ℝ) = x ∧ P.Upper x

private lemma attained_zero : Attained 0 :=
  ⟨seed, by decide, by decide, by rw [show Fintype.card seed.A = 1 by decide, show Fintype.card seed.E = 1 by decide]; norm_num, seed_upper⟩

private lemma attained_step (x : ℝ) (k : ℕ) (hx₀ : 0 ≤ x) (hx₁ : x < 1) (h : Attained x) :
    Attained (((k : ℝ)+2-x)⁻¹) := by
  obtain ⟨P, ha, hab, heq, hu⟩ := h
  have hb : 0 < Fintype.card P.E := ha.trans_le hab
  have hb' : 0 < (Fintype.card P.E : ℝ) := by exact_mod_cast hb
  have ha' : 0 < (Fintype.card P.A : ℝ) := by exact_mod_cast ha
  have hden : 0 < (Fintype.card P.E : ℝ)*((k : ℝ)+1)+Fintype.card P.A := by positivity
  have hdiv : (k : ℝ)+2-x = ((Fintype.card P.E : ℝ)*((k : ℝ)+1)+Fintype.card P.A)/Fintype.card P.E := by
    rw [← heq]; field_simp; ring
  refine ⟨P.expand k, ?_, ?_, ?_, P.upper_expand hx₀ hx₁ (Fintype.card_pos_iff.mp hb) hu k⟩
  · rw [Pat.card_expand_A]; omega
  · rw [Pat.card_expand_A, Pat.card_expand_E, Nat.mul_succ]; omega
  · rw [hdiv, inv_div]
    push_cast [Pat.card_expand_A, Pat.card_expand_E]
    field_simp; ring

/-- The exponent of a clean power of `P` is bounded below by the incidence
construction and above by the iterated link bound, with the same fixed template. -/
theorem spectrum (p q : ℕ) (hpq : p < q) : ∃ (P : Pat) (t : ℕ),
    Asymptotics.IsTheta Filter.atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n (P.graph t) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 + (p : ℝ)/q)) := by
  obtain ⟨P, ha, hab, heq, hu⟩ := generate_rational Attained attained_zero attained_step p q hpq
  obtain ⟨t, ht, hlo⟩ := lower P ha hab
  have hpow : 2 - (Fintype.card P.A : ℝ)/(Fintype.card P.E : ℝ) = 1 + (p : ℝ)/q := by linarith
  exact ⟨P,t,upper_bigO P (by positivity) hu t ht,hpow ▸ hlo⟩

end ET
