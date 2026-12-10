import FormalConjecturesUtil

/-!
# Arithmetic closure for the density parameters in Erdős problem 571

`Generated a b` records the closure of the pair `(1, 1)` under the operation
`(a, b) ↦ (a + (k - 1) * b, a + k * b)` for `1 ≤ k`. The first coordinate
is the number of nonroot vertices and the second is the number of edges.
The arithmetic results here do not depend on any graph construction.
-/

namespace Erdos571Proof

/-- The arithmetic closure of the initial nonroot/edge counts `(1, 1)`. -/
inductive Generated : ℕ → ℕ → Prop
  | base : Generated 1 1
  | step {a b k : ℕ} (hk : 1 ≤ k) (h : Generated a b) :
      Generated (a + (k - 1) * b) (a + k * b)

/-- Any predicate containing `(1, 1)` and closed under the generating operation
holds for every generated pair. -/
theorem Generated.closed {P : ℕ → ℕ → Prop} {a b : ℕ}
    (h : Generated a b) (hbase : P 1 1)
    (hstep : ∀ a b k : ℕ, 1 ≤ k → P a b →
      P (a + (k - 1) * b) (a + k * b)) : P a b := by
  induction h with
  | base => exact hbase
  | @step a b k hk _ ih => exact hstep a b k hk ih

/-- Every positive, ordered coprime pair is generated.

The strong induction parameter is the second coordinate. For `a < b`, put
`d = b - a`, `q = (a - 1) / d`, and `r = (a - 1) % d + 1`. Then `(r, d)`
is a smaller positive ordered coprime pair, and the step with `k = q + 1`
recovers `(a, b)`. When `b ≥ 2 * a`, this automatically gives `k = 1`.
-/
theorem generated_of_coprime {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hcop : a.Coprime b) : Generated a b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases heq : a = b
    · subst a
      have hb : b = 1 := (Nat.coprime_self b).mp hcop
      subst b
      exact Generated.base
    · let d := b - a
      let q := (a - 1) / d
      let r := (a - 1) % d + 1
      have hdpos : 0 < d := by dsimp [d]; omega
      have hdlt : d < b := by dsimp [d]; omega
      have hrpos : 1 ≤ r := by dsimp [r]; omega
      have hrle : r ≤ d := by
        have hmod := Nat.mod_lt (a - 1) hdpos
        dsimp [r]
        omega
      have ha_eq : r + q * d = a := by
        calc
          r + q * d = (a - 1) % d + d * ((a - 1) / d) + 1 := by
            dsimp [r, q]
            ring
          _ = a - 1 + 1 := by rw [Nat.mod_add_div]
          _ = a := Nat.sub_add_cancel ha
      have hcop_ad : a.Coprime d := (Nat.coprime_sub_self_right hab).mpr hcop
      have hcop_rd : r.Coprime d := by
        apply (Nat.coprime_add_mul_right_left r d q).mp
        rwa [ha_eq]
      have hparent : Generated r d := ih d hdlt hrpos hrle hcop_rd
      have hb_eq : r + (q + 1) * d = b := by
        rw [Nat.add_mul, one_mul, ← Nat.add_assoc, ha_eq]
        exact Nat.add_sub_of_le hab
      have hnext := Generated.step (k := q + 1) (Nat.succ_le_succ (Nat.zero_le q)) hparent
      simpa only [Nat.add_sub_cancel, ha_eq, hb_eq] using hnext

/-- A predicate stable under the generating operation holds for all positive,
ordered coprime pairs. This avoids having to use `Generated` at call sites. -/
theorem coprime_pair_closure {P : ℕ → ℕ → Prop}
    (hbase : P 1 1)
    (hstep : ∀ a b k : ℕ, 1 ≤ k → P a b →
      P (a + (k - 1) * b) (a + k * b))
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hcop : a.Coprime b) : P a b :=
  (generated_of_coprime ha hab hcop).closed hbase hstep

/-- Every rational exponent in `[1, 2)` has the form `2 - a / b` with
positive ordered coprime natural-number parameters. -/
theorem rational_density_representation (α : ℚ) (hα₁ : 1 ≤ α) (hα₂ : α < 2) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a ≤ b ∧ a.Coprime b ∧
      (α : ℝ) = 2 - (a : ℝ) / (b : ℝ) := by
  let β : ℚ := 2 - α
  have hβpos : 0 < β := by dsimp [β]; linarith
  have hβle : β ≤ 1 := by dsimp [β]; linarith
  have hnum : 0 < β.num := Rat.num_pos.mpr hβpos
  have habs : (β.num.natAbs : ℚ) = β.num := by
    rw [← Int.cast_natCast β.num.natAbs, Int.natAbs_of_nonneg hnum.le]
  have hratio : (β.num.natAbs : ℚ) / (β.den : ℚ) = β := by
    rw [habs]
    exact β.num_div_den
  have hbpos : (0 : ℚ) < β.den := by exact_mod_cast β.den_pos
  have hab : β.num.natAbs ≤ β.den := by
    have hdiv : (β.num.natAbs : ℚ) / (β.den : ℚ) ≤ 1 := by
      rw [hratio]
      exact hβle
    exact_mod_cast ((div_le_one hbpos).mp hdiv)
  refine ⟨β.num.natAbs, β.den, ?_, β.den_pos, hab, β.reduced, ?_⟩
  · exact Int.natAbs_pos.mpr (ne_of_gt hnum)
  · have hrat : α = 2 - (β.num.natAbs : ℚ) / (β.den : ℚ) := by
      rw [hratio]
      dsimp [β]
      ring
    simpa only [Rat.cast_sub, Rat.cast_ofNat, Rat.cast_div, Rat.cast_natCast] using
      congrArg (fun x : ℚ => (x : ℝ)) hrat

/-- The parameters representing a rational exponent can be chosen generated. -/
theorem rational_generated_density_representation
    (α : ℚ) (hα₁ : 1 ≤ α) (hα₂ : α < 2) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a ≤ b ∧ a.Coprime b ∧ Generated a b ∧
      (α : ℝ) = 2 - (a : ℝ) / (b : ℝ) := by
  obtain ⟨a, b, ha, hb, hab, hcop, hα⟩ := rational_density_representation α hα₁ hα₂
  exact ⟨a, b, ha, hb, hab, hcop, generated_of_coprime ha hab hcop, hα⟩

/-- Apply an arbitrary closed predicate directly to the parameters of a
rational exponent in `[1, 2)`. -/
theorem rational_density_closure {P : ℕ → ℕ → Prop}
    (hbase : P 1 1)
    (hstep : ∀ a b k : ℕ, 1 ≤ k → P a b →
      P (a + (k - 1) * b) (a + k * b))
    (α : ℚ) (hα₁ : 1 ≤ α) (hα₂ : α < 2) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a ≤ b ∧ a.Coprime b ∧ P a b ∧
      (α : ℝ) = 2 - (a : ℝ) / (b : ℝ) := by
  obtain ⟨a, b, ha, hb, hab, hcop, hgen, hα⟩ :=
    rational_generated_density_representation α hα₁ hα₂
  exact ⟨a, b, ha, hb, hab, hcop, hgen.closed hbase hstep, hα⟩

end Erdos571Proof
