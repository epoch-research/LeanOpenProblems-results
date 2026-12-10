import Submission.E713.PowerLaw
import Submission.E713.Trim
import Submission.E713.Saving
import Submission.E713.Shadow
import Submission.E713.Tables
import Submission.E713.Word
import Submission.E713.Torsion

/-! # The order obstruction for the bipartite graph `J`

A power equivalent would make near-sharp hosts available at every large order.
The structure of their paired common neighborhoods then puts every such order
within one percent of a power of two or three. The orders `4*3^j` and `5*3^j`
cannot both satisfy this requirement.
-/

namespace E713
open SimpleGraph Asymptotics Filter

private lemma not_close_three {j k t : ℕ} (h4 : 4 ≤ t) (h5 : t ≤ 5)
    (hl : 99 * (t * 3^j) ≤ 100 * 3^k) (hu : 100 * 3^k ≤ 101 * (t * 3^j)) : False := by
  have hp : 0 < (3:ℕ)^j := pow_pos (by decide) _
  by_cases h : k ≤ j+1
  · have h' := Nat.pow_le_pow_right (by decide : 0 < 3) h
    rw [pow_succ] at h'
    have h₁ := Nat.mul_le_mul_right (3^j) h4
    omega
  · have h' := Nat.pow_le_pow_right (by decide : 0 < 3) (show j+1+1 ≤ k by omega)
    rw [pow_succ, pow_succ] at h'
    have h₁ := Nat.mul_le_mul_right (3^j) h5
    omega

private lemma not_eventually_powerNear : ¬ (∀ᶠ n : ℕ in atTop, PowerNear n) := by
  rw [eventually_atTop]
  rintro ⟨j, hj⟩
  have ht (z : ℕ) : z ≤ 3^z := by
    induction z with
    | zero => decide
    | succ z ih => rw [pow_succ]; have := pow_pos (by decide : 0 < (3:ℕ)) z; omega
  have branch (t : ℕ) (h4 : 4 ≤ t) (h5 : t ≤ 5) :
      ∃ k : ℕ, 99 * (t * 3^j) ≤ 100 * 2^k ∧ 100 * 2^k ≤ 101 * (t * 3^j) := by
    have hge : j ≤ t*3^j := (ht j).trans (Nat.le_mul_of_pos_left _ (by omega))
    obtain ⟨p,k,hp,hlo,hhi⟩ := hj (t*3^j) hge
    rcases hp with rfl | rfl
    · exact ⟨k,hlo,hhi⟩
    · exact (not_close_three h4 h5 hlo hhi).elim
  obtain ⟨k₄, h₄, h₄'⟩ := branch 4 (by decide) (by decide)
  obtain ⟨k₅, h₅, h₅'⟩ := branch 5 (by decide) (by decide)
  have hp := pow_pos (by decide : 0 < (3:ℕ)) j
  by_cases h : k₅ ≤ k₄
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  · have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show k₄+1 ≤ k₅ by omega)
    rw [pow_succ] at h'
    omega

/-- The common-word graph does not have a positive power equivalent. -/
theorem not_power (α c : ℝ) (hα : α ∈ Set.Ico 1 2) (hc : 0 < c) :
    ¬ IsEquivalent atTop (fun n : ℕ => (extremalNumber n J : ℝ))
      (fun n : ℕ => c * (n : ℝ)^α) := by
  intro he
  obtain ⟨hb, hl⟩ := consequences hα hc he
  obtain ⟨G, hf, hd, hq⟩ := trim hb hl
  have hm := saved hb hf hd
  obtain ⟨ht,D,hD,hh⟩ := tables hf hd hq hm (shadowSave hf hd hm)
  exact not_eventually_powerNear (powerNear hd hD ht (medial hf hd hD hh))

theorem bipartite_J : J.IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)) ?_⟩
  rintro (a|w) (b|z) h
  · exact h.elim
  · exact (by decide : (0 : Fin 2) ≠ 1)
  · exact (by decide : (1 : Fin 2) ≠ 0)
  · exact h.elim

open scoped Classical in
theorem edges_J : 2 ≤ J.edgeFinset.card := by
  let g : Gate := (0,0)
  let a : VJ := .inl (.inl g)
  let u : VJ := .inr (g,0)
  let v : VJ := .inr (g,1)
  apply le_trans _ (J.degree_le_card_edgeFinset a)
  apply Finset.one_lt_card.mpr
  exact ⟨u,(J.mem_neighborFinset _ _).mpr (Or.inl rfl),v,
    (J.mem_neighborFinset _ _).mpr (Or.inl rfl), by decide⟩

end E713
