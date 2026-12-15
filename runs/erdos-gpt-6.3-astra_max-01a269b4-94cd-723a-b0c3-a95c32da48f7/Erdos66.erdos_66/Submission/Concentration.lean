import Submission.CombineTests
import Submission.Verification
import Submission.Entropy
import Submission.Trim
import Submission.Distant

/-!
# Concentration for one block

We only need a bound on failures after a successful past, not a bound
conditional on that past. We work throughout with the same joint law.
The exceptional events are bounded by averaging in different orders.
-/
namespace Erdos66
open Finset Filter

private lemma Law.avg_le {Ω : Type} (μ : Law Ω) {f : Ω → ℝ} {a : ℝ}
    (h : ∀ x, f x ≤ a) : μ.avg f ≤ a := (μ.avg_mono h).trans_eq (μ.avg_const a)

private lemma Law.prob_given {Ω : Type} (μ : Law Ω) {P : Prop} {Q : Ω → Prop} {a : ℝ}
    (ha : 0 ≤ a) (h : P → μ.prob Q ≤ a) : μ.prob (fun x ↦ P ∧ Q x) ≤ a := by
  by_cases hp : P
  · exact (μ.prob_mono fun _ hx ↦ hx.2).trans (h hp)
  · simpa only [Law.prob, hp, false_and, if_false, avg_const] using ha

section
variable {μ ν : Law Table} {π : Law (Key → Bool)} {P : Trial → Prop} {a : ℝ}

private lemma via_shifts (h : ∀ u ω, μ.prob (fun τ ↦ P (τ,u,ω)) ≤ a) :
    (trialLaw μ ν π).prob P ≤ a := by
  unfold Law.prob trialLaw
  rw [Law.combine, μ.avg_comm]
  exact Law.avg_le _ fun x ↦ h x.1 x.2

private lemma via_colors (h : ∀ τ ω, ν.prob (fun u ↦ P (τ,u,ω)) ≤ a) :
    (trialLaw μ ν π).prob P ≤ a := by
  simp only [Law.prob, trialLaw, Law.combine]
  refine μ.avg_le fun τ ↦ ?_
  rw [ν.avg_comm]
  exact π.avg_le (h τ)

private lemma via_coins (h : ∀ τ u, π.prob (fun ω ↦ P (τ,u,ω)) ≤ a) :
    (trialLaw μ ν π).prob P ≤ a :=
  μ.avg_le fun τ ↦ ν.avg_le (h τ)

end

namespace Book

theorem one_block : OneBlock := by
  classical
  intro q
  obtain ⟨k, hk⟩ := trim_laws q
  obtain ⟨t, ht⟩ := far_laws q
  let W := (k+2)^q.L
  have hW : 0 < W := by unfold W; positivity
  have hd : Tendsto (fun b : ℕ ↦ 3/2*q.α*b) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos (by norm_num) q.hα)
  filter_upwards [hk, ht, tests q W hW, few q, sites q, mean_bounds q q.ε q.he,
    hd.eventually_ge_atTop q.R] with b htrim hfar htest hfew hs hm hR
  intro B hv hr b₀ μ ν π hμ hν hπ
  obtain ⟨hsc, hth⟩ := htrim B hv
  obtain ⟨hp, hl⟩ := hfar B hv hr b₀
  have hπ' := hπ.mono (subset_biUnion_of_mem B.vertices (mem_neighborhood.mpr (q.refl b)))
  let p := trialLaw μ ν π
  let F₁ (x : Trial) := ¬B.Scarce x.1 q b
  let F₂ (x : Trial) := B.Scarce x.1 q b ∧ ¬B.Thin x.1 x.2.1 q b W
  let F₃ (x : Trial) := Past (B.sample x) b₀ b ∧ ¬B.ready x.1 x.2.1 x.2.2 q b₀ b t
  let F₄ (x : Trial) := B.ready x.1 x.2.1 x.2.2 q b₀ b t ∧ ¬poolGoal (B.sample x) q b₀ b
  let F₅ (x : Trial) := B.Thin x.1 x.2.1 q b W ∧ poolGoal (B.sample x) q b₀ b ∧
    ¬BlockOK (B.sample x) b₀ b (12*q.ε)
  have h₁ : p.prob F₁ ≤ 1/(b:ℝ)^3 := via_shifts fun _ _ ↦ hsc μ hμ
  have h₂ : p.prob F₂ ≤ 1/(b:ℝ)^3 := by
    refine via_colors fun τ _ ↦ ?_
    exact ν.prob_given (by positivity) fun hc ↦ hth τ hc ν hν
  have h₃ : p.prob F₃ ≤ 1/(b:ℝ)^3 := via_shifts fun u ω ↦ hp u ω μ hμ
  have h₄ : p.prob F₄ ≤ 1/(b:ℝ)^3 := via_coins fun τ u ↦ hl τ u π hπ'
  have h₅ : p.prob F₅ ≤ 6/(b:ℝ)^3 := by
    refine via_coins fun τ u ↦ ?_
    exact π.prob_given (by positivity) fun hw ↦
      finish_tests hR (hs B hv) (hm B hv) (htest B τ u π hv (hfew B hv) hw hπ) b₀
  calc
    _ ≤ p.prob (fun x ↦ (F₁ x ∨ F₂ x) ∨ (F₃ x ∨ F₄ x) ∨ F₅ x) := by
      refine p.prob_mono ?_
      rintro ⟨τ, u, ω⟩ ⟨hprev, hbad⟩
      by_cases hc : B.Scarce τ q b
      · by_cases hw : B.Thin τ u q b W
        · right
          by_cases hready : B.ready τ u ω q b₀ b t
          · by_cases hpool : poolGoal (B.chosen τ u ω) q b₀ b
            · exact .inr ⟨hw, hpool, hbad⟩
            · exact .inl (.inr ⟨hready, hpool⟩)
          · exact .inl (.inl ⟨hprev, hready⟩)
        · exact .inl (.inr ⟨hc, hw⟩)
      · exact .inl (.inl hc)
    _ ≤ (1/(b:ℝ)^3 + 1/(b:ℝ)^3) + ((1/(b:ℝ)^3 + 1/(b:ℝ)^3) + 6/(b:ℝ)^3) :=
      (p.prob_or_le _ _).trans (add_le_add ((p.prob_or_le F₁ F₂).trans (add_le_add h₁ h₂))
        ((p.prob_or_le _ F₅).trans (add_le_add ((p.prob_or_le F₃ F₄).trans (add_le_add h₃ h₄)) h₅)))
    _ = _ := by ring

end Book
end Erdos66
