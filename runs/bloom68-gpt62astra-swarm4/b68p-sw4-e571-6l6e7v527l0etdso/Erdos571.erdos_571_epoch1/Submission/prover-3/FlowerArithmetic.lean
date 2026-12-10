import Mathlib

/-!
# Arithmetic closure and the star bound for rational Turán exponents
-/

namespace Erdos571.Flower

section Arithmetic

variable (P : ℕ → ℕ → Prop) (base : P 1 1)
    (step : ∀ a b ℓ, P a b → P (a + ℓ * b) ((ℓ + 1) * b + a))

include base step

/-- The closure operations generate every *reduced* pair `0 < a ≤ b` exactly.
For `a < b`, set `d = b - a` and write `a = r + ℓ * d` with `1 ≤ r ≤ d`.
Then `(r, d)` is a coprime predecessor with smaller denominator. -/
theorem closure_of_coprime {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hc : a.Coprime b) :
    P a b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases heq : a = b
    · subst b
      have ha1 : a = 1 := (Nat.coprime_self _).mp hc
      simpa [ha1] using base
    -- In a non-base pair the old denominator is the difference `b - a`.
    let d := b - a
    have hd : 0 < d := Nat.sub_pos_of_lt (lt_of_le_of_ne hab heq)
    let ℓ := (a - 1) / d
    let r := (a - 1) % d + 1
    have hr : r ≤ d := Nat.mod_lt _ hd
    have ha' : r + ℓ * d = a := by
      have hdiv := Nat.mod_add_div' (a - 1) d
      dsimp [r, ℓ]
      omega
    have hsum : d + a = b := Nat.sub_add_cancel hab
    have hb' : (ℓ + 1) * d + r = b := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hcop : r.Coprime d := by
      rw [← Nat.coprime_add_mul_right_left r d ℓ, ha']
      exact (Nat.coprime_sub_self_right hab).2 hc
    have prev := ih d (by omega) (Nat.zero_lt_succ _) hr hcop
    simpa only [ha', hb'] using step r d ℓ prev

/-- Closure under the flower step realizes every rational exponent in `[1, 2)`. -/
theorem exists_pair_of_rational_degree (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ a b : ℕ, P a b ∧ 0 < a ∧ 0 < b ∧ 2 - (a : ℝ) / b = (α : ℝ) := by
  let q : ℚ≥0 := ⟨2 - α, by linarith⟩
  have hq : q ≤ 1 := show 2 - α ≤ 1 by linarith
  have hn : 0 < q.num := NNRat.num_pos.mpr (show 0 < 2 - α by linarith)
  have hd : (0 : ℚ≥0) < q.den := by exact_mod_cast q.den_pos
  have hle : q.num ≤ q.den := by
    exact_mod_cast (div_le_one hd).mp (q.num_div_den.trans_le hq)
  refine ⟨q.num, q.den, closure_of_coprime P base step hn hle q.coprime_num_den, hn, q.den_pos, ?_⟩
  rw [← NNRat.cast_def, show (q : ℝ) = ((2 - α : ℚ) : ℝ) from NNRat.cast_mk ..]
  push_cast
  ring

end Arithmetic

section Stars

open SimpleGraph Filter Asymptotics

/-- A vertex with `t` distinct neighbors would be the center of a copy of `K₁,ₜ`. -/
lemma degree_lt_of_star_free {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (hfree : (completeBipartiteGraph (Fin 1) (Fin t)).Free G)
    (v : V) [Fintype (G.neighborSet v)] : G.degree v < t := by
  by_contra! hdeg
  rw [← G.card_neighborFinset_eq_degree] at hdeg
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hdeg
  apply hfree
  refine completeBipartiteGraph_isContained_iff.mpr ⟨{v}, s, by simp, by simpa using hcard, ?_⟩
  intro u hu w hw
  obtain rfl : u = v := Finset.mem_singleton.mp hu
  exact (G.mem_neighborFinset _ _).mp (hs hw)

/-- Sum the star-free degree cap using the handshaking lemma. -/
lemma two_mul_card_edgeFinset_le_of_star_free {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} (hfree : (completeBipartiteGraph (Fin 1) (Fin t)).Free G) :
    2 * G.edgeFinset.card ≤ Fintype.card V * (t - 1) := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc
    ∑ v : V, G.degree v ≤ ∑ _ : V, (t - 1) :=
      Finset.sum_le_sum fun v _ ↦ Nat.le_pred_of_lt (degree_lt_of_star_free hfree v)
    _ = _ := by simp

/-- The extremal number of the star is at most `⌊n(t-1)/2⌋`. -/
theorem extremalNumber_star_le (n t : ℕ) :
    extremalNumber n (completeBipartiteGraph (Fin 1) (Fin t)) ≤ n * (t - 1) / 2 := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hfree
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  rw [Nat.mul_comm _ 2]
  exact two_mul_card_edgeFinset_le_of_star_free hfree

/-- The star supplies the linear (`1 + 0`) base case, with Big-O constant `(t-1)/2`. -/
theorem extremalNumber_star_isBigO (t : ℕ) (ht : 0 < t) :
    (fun n : ℕ ↦ (extremalNumber n (completeBipartiteGraph (Fin 1) (Fin t)) : ℝ))
      =O[atTop] (fun n ↦ (n : ℝ) ^ (1 + (0 : ℝ))) := by
  refine isBigO_iff.mpr ⟨((t : ℝ) - 1) / 2, .of_forall fun n ↦ ?_⟩
  simp only [add_zero, Real.rpow_one, Real.norm_natCast]
  have hn := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (extremalNumber_star_le n t)
  have bound : (extremalNumber n (completeBipartiteGraph (Fin 1) (Fin t)) : ℝ) * 2 ≤
      (n : ℝ) * ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hn
  rw [Nat.cast_sub ht, Nat.cast_one] at bound
  linarith only [bound]

end Stars

#print axioms exists_pair_of_rational_degree
#print axioms extremalNumber_star_isBigO

end Erdos571.Flower
