import Submission.Product
import Submission.Reduction

/-!
# The case of distributed valuation information

`Probe.cap n A` is the maximum number of distinguishable members of `A` using
`n` queries of the form `v_p`, with `p` chosen as a function of past answers.
Here we isolate the remaining case of the sum-product bound.
-/
open Finset Real
open scoped Pointwise
noncomputable section
namespace Erdos52
open Erdos52.Probe

lemma cap_mul_le {δ : ℝ} (hd : 0 < δ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (A : Finset ℤ), 1 < A.card → (∀ a ∈ A, a ≠ 0) → ∀ n : ℕ,
    (cap n A : ℝ) * A.card ≤ C^(n+1) * ((A.card:ℝ)^2)^δ * growth A := by
  obtain ⟨C,hc,h⟩ := adaptive hd
  refine ⟨C,hc,?_⟩
  intro A ha hz n
  have hp : 0 < C := zero_lt_one.trans_le hc
  obtain ⟨q,hq,_⟩ := cap_spec n A
  obtain ⟨D,hs,hi,he⟩ := select_reps A (answers n q)
  rw [← hq,he,card_image_of_injOn hi]
  have hD := card_le_card hs
  have hm : (D.card:ℝ)*A.card ≤ (A.card:ℝ)^2 := by
    rw [sq]; gcongr
  have hg : (D*A).card ≤ growth A :=
    (card_le_card (mul_subset_mul hs (Subset.refl A))).trans (le_max_right _ _)
  have hf : (A+A).card ≤ growth A := le_max_left _ _
  rcases h n q A D ha (fun a hu ↦ hz a (hs hu)) hi with h'|h'
  · refine hm.trans (h'.trans ?_); gcongr
  · refine h'.trans ?_; gcongr

/-- The sum-product conjecture with the extra hypothesis of a large set
of distinct responses to a short adaptive prime query tree. -/
theorem few_queries {ε : ℝ} (he : 0 < ε) :
    ∃ (ρ c : ℝ), 0 < ρ ∧ 0 < c ∧ ∀ A : Finset ℤ, 1 < A.card → (∀ a ∈ A, a ≠ 0) →
    ∀ n : ℕ, n ≤ ρ * log A.card → (A.card:ℝ)^(1-ε/2) ≤ cap n A →
      c * (A.card:ℝ)^(2-ε) ≤ growth A := by
  obtain ⟨C,hc,h⟩ := cap_mul_le (show 0 < ε/8 by positivity)
  have hcp : 0 < C := zero_lt_one.trans_le hc
  have hcl := log_nonneg hc
  let ρ := (ε/4) / (1 + log C)
  have hp : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,C⁻¹,hp,by positivity,?_⟩
  intro A ha hz n hn ht
  have h₁ : (1:ℝ) < A.card := by exact_mod_cast ha
  have h₂ : (0:ℝ) < A.card := zero_lt_one.trans h₁
  have hl := log_pos h₁
  have h₃ : C^n ≤ (A.card:ℝ)^(ε/4) := by
    rw [rpow_def_of_pos h₂, ← exp_log hcp, ← exp_nat_mul]
    apply exp_le_exp.mpr
    have hu : ρ * (1+log C) = ε/4 := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hn hcl,congrArg (fun v ↦ log A.card * v) hu,
      mul_pos hp hl]
  have hh := h A ha hz n
  rw [pow_succ' C,rpow_def_of_pos (by positivity : (0:ℝ)<(A.card:ℝ)^2), log_pow] at hh
  push_cast at hh
  have ht' := (mul_le_mul_of_nonneg_right ht h₂.le).trans hh
  refine (inv_mul_le_iff₀ hcp).mpr ?_
  rw [rpow_def_of_pos h₂] at ht' h₃ ⊢
  have hm : exp (log A.card * (1 - ε/2)) * (A.card:ℝ) =
      exp (log A.card * (2-ε)) * exp (log A.card * (ε/4)) *
        exp (2*log A.card*(ε/8)) := by
    rw [← exp_add,← exp_add]
    nth_rw 2 [← exp_log h₂]
    rw [← exp_add]; congr 1; ring
  rw [hm] at ht'
  have h₄ := ht'.trans (show _ ≤ C * exp (log A.card * (ε/4)) *
    exp (2*log A.card*(ε/8)) * growth A by gcongr)
  apply le_of_mul_le_mul_right _ (show 0 < exp (log A.card * (ε/4)) *
    exp (2*log A.card*(ε/8)) from by positivity)
  linarith

/-- A valuation pattern is distributed here if even adaptively chosen prime
queries cannot distinguish `|A|^(1-ε/2)` of the members at this depth. -/
def distributed (ε ρ : ℝ) (A : Finset ℤ) : Prop :=
  ∀ n : ℕ, n ≤ ρ * log A.card → (cap n A : ℝ) < (A.card:ℝ)^(1-ε/2)

private lemma signed {ε c : ℝ} (he : 0 < ε) (he' : ε < 1) (hc : 0 < c)
    (h : ∀ A : Finset ℤ, 1 < A.card → (∀ a ∈ A, 0 < a) →
      c * (A.card:ℝ)^(2-ε) ≤ growth A) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ, C * (A.card:ℝ)^(2-ε) ≤ growth A := by
  refine ⟨min c 1 / 9,by positivity,?_⟩
  intro A
  have hg := card_le_growth A
  have hp : 0 < 2-ε := by linarith
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp [zero_rpow hp.ne']
  have hlo : 1 ≤ (growth A:ℝ) := by exact_mod_cast ha.card_pos.trans_le hg
  obtain ⟨B,hb,hg',hcnt⟩ := positive_part A
  have bound : (3:ℝ)^(2-ε) ≤ 9 := by
    refine le_trans (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (show 2-ε ≤ 2 by linarith)) ?_
    norm_num
  rcases le_or_gt B.card 1 with hB|hB
  · have hA : (A.card:ℝ) ≤ 3 := by exact_mod_cast (show A.card ≤ 3 by omega)
    have ht := (rpow_le_rpow (by positivity) hA hp.le).trans bound
    refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (min_le_right ..)
      (by norm_num : (0:ℝ) ≤ 9)) ht (by positivity) (by norm_num)) ?_
    linarith
  have hA : (A.card:ℝ) ≤ 3 * B.card := by exact_mod_cast (show A.card ≤ 3 * B.card by omega)
  have ht := rpow_le_rpow (by positivity) hA hp.le
  rw [mul_rpow (by norm_num) (by positivity)] at ht
  have hbt : (A.card:ℝ)^(2-ε) ≤ 9 * (B.card:ℝ)^(2-ε) :=
    ht.trans (mul_le_mul_of_nonneg_right bound (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_left hbt (by positivity : 0 ≤ min c 1 / 9)) ?_
  have ht := h B hB hb
  rw [← mul_assoc,div_mul_cancel₀ _ (by norm_num : (9:ℝ) ≠ 0)]
  exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans
    (ht.trans (by exact_mod_cast hg'))

/-- It suffices to handle the residual case for every fixed positive query rate,
however small. -/
theorem reduce_to_distributed (h :
    ∀ (ε ρ : ℝ), 0 < ε → ε < 1 → 0 < ρ →
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, 1 < A.card → (∀ a ∈ A, 0 < a) →
      distributed ε ρ A → c * (A.card:ℝ)^(2-ε) ≤ growth A) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
      (max (A+A).card (A*A).card : ℝ) ≥ C * (A.card:ℝ)^(2-ε) := by
  intro ε he he'
  obtain ⟨ρ,c,hp,hc,hf⟩ := few_queries he
  obtain ⟨d,hd,ht⟩ := h ε ρ he he' hp
  have hu : ∀ A : Finset ℤ, 1 < A.card → (∀ a ∈ A, 0 < a) →
      min c d * (A.card:ℝ)^(2-ε) ≤ growth A := by
    intro A ha hz
    by_cases hdis : distributed ε ρ A
    · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans
        (ht A ha hz hdis)
    · unfold distributed at hdis
      push Not at hdis
      obtain ⟨n,hn,hc⟩ := hdis
      exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans
        (hf A ha (fun a h ↦ (hz a h).ne') _ hn hc)
  obtain ⟨C,hC,hA⟩ := signed he he' (lt_min hc hd) hu
  refine ⟨C,hC,fun A ↦ ?_⟩
  rw [ge_iff_le,← Nat.cast_max]
  exact hA A

end Erdos52
