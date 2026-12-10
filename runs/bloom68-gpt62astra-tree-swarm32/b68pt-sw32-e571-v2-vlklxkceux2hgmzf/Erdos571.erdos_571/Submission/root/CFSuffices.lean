import FormalConjecturesUtil

/-! # By-exponent arithmetic criterion via negative continued fractions -/

open Filter SimpleGraph

namespace Erdos571

theorem fracGen (P : ℚ → Prop)
    (base : ∀ m : ℕ, 2 ≤ m → P (1 / (m : ℚ)))
    (step : ∀ k : ℕ, 1 ≤ k → ∀ b : ℚ, 0 < b → b < 1 → P b → P (1 / ((k : ℚ) + 1 - b)))
    {x : ℚ} (hx : 0 < x) (h1 : x < 1) : P x := by
  have gen : ∀ q p : ℕ, 0 < p → p < q → P ((p : ℚ)/q) := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro p hp hpq
      let k := q/p
      let r := q%p
      have hdiv : k * p + r = q := Nat.div_add_mod' q p
      have hr : r < p := Nat.mod_lt _ hp
      have hk : 1 ≤ k := (Nat.one_le_div_iff hp).mpr hpq.le
      have hp' : (0:ℚ) < p := by exact_mod_cast hp
      have hq' : (0:ℚ) < q := by exact_mod_cast hp.trans hpq
      have hk' : (0:ℚ) < k := by exact_mod_cast hk
      have hdiv' : (k:ℚ) * p + r = q := by exact_mod_cast hdiv
      by_cases h0 : r = 0
      · have hk2 : 2 ≤ k := by
          by_contra! hn
          have : k = 1 := by omega
          simp [this, h0] at hdiv
          omega
        convert base k hk2 using 1
        simp only [h0, Nat.cast_zero, add_zero] at hdiv'
        field_simp
        linarith
      · let s := p-r
        have hs : 0 < s := by dsimp [s]; omega
        have hsp : s < p := by dsimp [s]; omega
        have hsr : s+r = p := by dsimp [s]; omega
        have hsr' : (s:ℚ) + r = p := by exact_mod_cast hsr
        have hpS := ih p hpq s hs hsp
        have hb : (s:ℚ)/p < 1 := (div_lt_one hp').mpr (by exact_mod_cast hsp)
        have H := step k hk _ (div_pos (by exact_mod_cast hs) hp') hb hpS
        have heq : (k:ℚ)+1-(s:ℚ)/p = (q:ℚ)/p := by
          field_simp
          linarith
        simpa only [heq, one_div, inv_div] using H
  let p := x.num.toNat
  have hn := Rat.num_pos.mpr hx
  have hp : 0 < p := by dsimp [p]; omega
  have hf : (p:ℚ) / x.den = x := by
    dsimp [p]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le, Rat.num_div_den]
  have hlt : (p:ℚ) < x.den := (div_lt_one (by exact_mod_cast x.pos)).mp (hf.trans_lt h1)
  rw [← hf]; exact gen _ _ hp (by exact_mod_cast hlt)

theorem fracGenZero (P : ℚ → Prop) (base : P 0)
    (step : ∀ k : ℕ, 1 ≤ k → ∀ b : ℚ, 0 ≤ b → b < 1 → P b → P (1 / ((k:ℚ) + 1 - b)))
    {x : ℚ} (hx : 0 ≤ x) (h1 : x < 1) : P x := by
  rcases eq_or_lt_of_le hx with h | h
  · exact h ▸ base
  refine fracGen P (fun m hm => ?_) (fun k hk b hb => step k hk b hb.le) h h1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  simpa using step k (by omega) 0 (le_refl _) (by norm_num) base

abbrev HasExponent571 (r : ℚ) :=
  ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (r : ℝ))

theorem gen571 (P : ℚ → Prop) (hs : ∀ b, P b → HasExponent571 (1+b))
    (base : P 0)
    (step : ∀ k : ℕ, 1 ≤ k → ∀ b : ℚ, 0 ≤ b → b < 1 → P b → P (1 / ((k:ℚ) + 1 - b))) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α h1 h2
  have h := hs (α-1) (fracGenZero P base step (by linarith) (by linarith))
  simpa using h

end Erdos571

