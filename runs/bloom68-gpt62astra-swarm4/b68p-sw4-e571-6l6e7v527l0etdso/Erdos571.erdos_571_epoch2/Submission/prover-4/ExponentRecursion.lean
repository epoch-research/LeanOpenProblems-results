import Submission.LowerBound

/-! Arithmetic and finite-graph handoff for the anchored exponent construction.
No graph upper bound is assumed as an axiom. `target_of_anchor_steps` is an
implication from a base, the quantitative recurrence, and a witness extractor. -/

open Filter SimpleGraph Asymptotics
open Fintype (card)

namespace Erdos571.Anchor

/-- Starting at zero, the transformations `x ↦ 1/(k+1−x)`, `k ≥ 1`, generate
*every* rational in `[0,1)`. This does not require the input fraction `p/q`
to be reduced. Its predecessor has numerator `(k+1)*p−q < p`, where
`k = (q−1)/p`, including the case of exact divisibility. -/
theorem rat_anchor_induction (P : ℚ → Prop) (base : P 0)
    (step : ∀ x : ℚ, 0 ≤ x → x < 1 → P x → ∀ k : ℕ, 0 < k → P (1 / ((k : ℚ) + 1 - x)))
    (x : ℚ) (hx : 0 ≤ x) (hx' : x < 1) : P x := by
  have fractions : ∀ p q : ℕ, p < q → P ((p : ℚ) / q) := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro q hpq
      by_cases hp0 : p = 0
      · simpa [hp0] using base
      have hp : 0 < p := Nat.pos_of_ne_zero hp0
      let k := (q-1) / p
      have hk : 0 < k := Nat.div_pos (by omega) hp
      have hk₁ : k * p < q := (Nat.div_mul_le_self (q-1) p).trans_lt (by omega)
      have bound : q ≤ k*p + p := by
        have h := Nat.lt_div_mul_add (a := q-1) hp
        change q-1 < k*p+p at h
        omega
      let r := k*p+p-q
      have hr : r+q = k*p+p := Nat.sub_add_cancel bound
      have hrp : r < p := by omega
      have hrp' : (r : ℚ) / p < 1 := (div_lt_one (by exact_mod_cast hp)).mpr (by exact_mod_cast hrp)
      have hs := step _ (by positivity) hrp' (ih r hrp p hrp) k hk
      have hr' : (r : ℚ) + q = (k : ℚ) * p + p := by exact_mod_cast hr
      have e : (k : ℚ)+1 - r/p = q/p := by
        field_simp [show (p : ℚ) ≠ 0 by exact_mod_cast hp0]; linarith
      simpa only [e, one_div_div] using hs
  let p := x.num.toNat
  have hp : (p : ℤ) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  have hp' : (p : ℚ) = (x.num : ℚ) := by exact_mod_cast hp
  have he : (p : ℚ) / x.den = x := hp' ▸ x.num_div_den
  have hden : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have hpq : (p : ℚ) < x.den := (div_lt_one hden).mp (he.trans_lt hx')
  exact he ▸ fractions p x.den (by exact_mod_cast hpq)

/-- Witness predicate phrased on `Fin q`, as in the original target. The argument
`x` is the excess `α−1`, rather than the Turán exponent `α` itself. -/
def FinWitness (x : ℚ) : Prop :=
  ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 + (x : ℝ)))

/-- Transport an arbitrary finite bipartite witness onto `Fin q`, without any
vertex-set definitional identification. -/
theorem finWitness_of_iso_type {V : Type*} [Fintype V] (x : ℚ) (G : SimpleGraph V)
    (hbip : G.IsBipartite)
    (hΘ : IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 + (x : ℝ)))) : FinWitness x := by
  let e := Fintype.equivFin V
  let H := G.map e
  have e' : G ≃g H := Iso.map e G
  refine ⟨card V, H, Colorable.of_hom e'.symm.toHom hbip, ?_⟩
  simpa only [← extremalNumber_congr_right e'] using hΘ

/-- The unconditional formalized clean-power lower bound turns a uniform
family of upper estimates into a *single* witness. The parameter `t₀` in the
hypotheses permits a construction providing its upper only for large powers. -/
theorem finWitness_of_power_upper {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    [Nonempty A] (D : Lower.Pattern R A B) (x : ℚ)
    (hab : card A ≤ card B)
    (hcalc : 1 + (x : ℝ) = 2 - (card A : ℝ) / card B) (t₀ : ℕ)
    (upper : ∀ t ≥ t₀, (D.power t).IsBipartite ∧
      (fun n : ℕ => (extremalNumber n (D.power t) : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (1 + (x : ℝ)))) : FinWitness x := by
  obtain ⟨t₁,hl⟩ := D.power_lower hab
  let t := max t₀ t₁
  obtain ⟨hb,hu⟩ := upper t (le_max_left _ _)
  exact finWitness_of_iso_type x (D.power t) hb
    ⟨hu, by simpa only [hcalc] using hl t (le_max_right _ _)⟩

/-- The calibrated change of template counts: if `x = 1−a/b`, then replacing
the counts `(a,b)` by `(a+(k−1)b,kb+a)` gives exactly the negative-CF step. -/
theorem anchor_counts {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    (1 - ((a+(k-1)*b : ℕ) : ℚ) / ((k*b+a : ℕ) : ℚ)) =
      1 / ((k : ℚ) + 1 - (1 - (a : ℚ)/b)) := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
  have he : (k : ℚ) + 1 - (1 - (a : ℚ)/b) = (k*b+a)/b := by
    field_simp; ring
  rw [he, one_div_div]
  have hd : (k : ℚ)*b+a ≠ 0 := ne_of_gt (by positivity)
  field_simp [hd]; ring

/-- A reusable implication with the exact positive target, without importing
`Spec.lean` or its declarations. The inductive invariant `P` may carry e.g.
connectedness, a bipartition, template counts, and upper estimates for powers. -/
theorem target_of_anchor_steps (P : ℚ → Prop) (base : P 0)
    (step : ∀ x : ℚ, 0 ≤ x → x < 1 → P x → ∀ k : ℕ, 0 < k → P (1 / ((k : ℚ) + 1 - x)))
    (witness : ∀ x : ℚ, 0 ≤ x → x < 1 → P x → FinWitness x) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α h1 h2
  have h0 : 0 ≤ α-1 := by linarith
  have hlt : α-1 < 1 := by linarith
  obtain ⟨q,G,hb,hΘ⟩ := witness _ h0 hlt (rat_anchor_induction P base step _ h0 hlt)
  exact ⟨q,G,hb, by simpa using hΘ⟩

end Erdos571.Anchor
