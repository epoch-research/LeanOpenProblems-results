import Submission.Power
import Submission.Stars

open Filter SimpleGraph Asymptotics

namespace Erdos713

variable {q : ℕ} {H : SimpleGraph (Fin q)} {α c : ℝ}

lemma upper_exponent {s t : ℕ} (hs : 0 < s)
    (h : H ⊑ completeBipartiteGraph (Fin s) (Fin t)) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α * s ≤ 2 * s - 1 := by
  let C := (2 * s) ^ s + 2 ^ s * s.factorial * t
  have h' : α * s ≤ ((s - 1 + s : ℕ) : ℝ) := by
    apply upper_of_monomial hc hf (C := (C : ℝ))
    apply Eventually.frequently
    filter_upwards with n
    rw [Real.rpow_natCast]
    exact_mod_cast stars_bound_ex H hs h n
  rw [Nat.cast_add, Nat.cast_sub hs, Nat.cast_one] at h'
  linarith

lemma upper_exponent_strict {s t : ℕ} (hs : 0 < s)
    (h : H ⊑ completeBipartiteGraph (Fin s) (Fin t)) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) (hi : α ∉ Set.range ((↑) : ℚ → ℝ)) :
    α < 2 - 1 / s := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hle := upper_exponent hs h hc hf
  rcases lt_or_eq_of_le hle with h'|h'
  · rw [lt_sub_iff_add_lt, ← mul_lt_mul_iff_left₀ hs', add_mul, div_mul_cancel₀ _ hs'.ne']
    linarith
  · apply (hi ?_).elim
    refine ⟨(2 * (s : ℚ) - 1) / s, ?_⟩
    push_cast
    exact (div_eq_iff hs'.ne').mpr h'.symm

/-- Either color class may be used for the star bound. -/
lemma bipartite_subgraph (h : H.IsBipartite) :
    H ⊑ completeBipartiteGraph (Fin q) (Fin q) := by
  obtain ⟨c, hc⟩ := h
  let f (v : Fin q) : Fin q ⊕ Fin q := if c v = 0 then .inl v else .inr v
  have hf : Function.Injective f := by
    have hl : Function.LeftInverse (Sum.elim id id) f := by
      intro v; simp [f]; split <;> simp
    exact hl.injective
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro u v huv
  have hne : c u ≠ c v := hc huv
  by_cases hu : c u = 0
  · simp [f, hu, show c v ≠ 0 by omega]
  · simp [f, hu, show c v = 0 by omega]

end Erdos713
