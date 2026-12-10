import Submission.DensifyPowers
import Submission.DensifySimonovits

/-!
# From the sparse half of eligible clean powers to Erdős 571

`densifies` closes the clean witness class under `(a,b) ↦ (a,a+b)`;
`extension_upper` is the rational multi-anchor upper. Both take
`RegularizeBridge` explicitly. Here `regularizeBridge` supplies the
proved bridge. `erdos_simonovits_upper` also provides the ordinary upper
for arbitrary real defects in `[0,1]`.

For `erdos_571_of_sparse_half`, supply `Eligible.realizable e upper`
for each sparse pair. The input `upper : PowerUpper a b G R` may also
be obtained by `powerUpper_of_forces`. The conclusion is exactly the
statement in `Spec`; neither of its declarations is imported.
-/

namespace E571.Densify
open SimpleGraph Asymptotics Filter
universe u

/-- The bridge parameter in the reduction modules is discharged here. -/
theorem regularizeBridge : RegularizeBridge.{u} := @E571.extremalNumber_isBigO_of_forces

/-- Closure at the level of *actual* template counts rather than of ratios. -/
abbrev Densifies (P : ℕ → ℕ → Prop) := ∀ a b, 0 < a → a < b → P a b → P a (a+b)

theorem realizable_densifies : Densifies Realizable.{u} :=
  fun _ _ ha hab => densifies regularizeBridge ha hab

/-- Only exponents with excess at most `1/2`, strictly above `1`. The upper
input includes an eligible template of the indicated actual counts. -/
abbrev SparseHalf := ∀ a b : ℕ, 0 < a → a < b → b ≤ 2*a → Realizable.{u} a b

/-- For `b > 2a` go down to `b-a > a`. Induction on the positive denominator
stops in the sparse half, including equality `b = 2a`; fractions need not be reduced. -/
theorem all_pairs_of_sparse_half (reg : RegularizeBridge.{u}) (sparse : SparseHalf.{u}) (a b : ℕ)
    (ha : 0 < a) (hab : a < b) : Realizable.{u} a b := by
  by_cases h : b ≤ 2*a
  · exact sparse a b ha hab h
  · have h' := all_pairs_of_sparse_half reg sparse a (b-a) ha (by omega)
    have hd := densifies reg ha (by omega : a < b-a) h'
    simpa only [Nat.add_sub_of_le hab.le] using hd
termination_by b
decreasing_by omega

private theorem defect_pair {α : ℚ} (h₁ : 1 < α) (h₂ : α < 2) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ 2 - (a:ℚ)/b = α := by
  let d := 2-α
  have hd : 0 < d := sub_pos.mpr h₂
  have hl : d < 1 := by dsimp [d]; linarith
  have hn := Rat.num_pos.mpr hd
  have hcast : (d.num.toNat:ℚ) = (d.num:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn.le
  have hf : (d.num.toNat:ℚ)/(d.den:ℚ) = d := hcast ▸ d.num_div_den
  have hb : (0:ℚ) < d.den := by exact_mod_cast d.pos
  have ha : (d.num.toNat:ℚ) < d.den := by simpa only [one_mul] using (div_lt_iff₀ hb).mp (hf.trans_lt hl)
  refine ⟨d.num.toNat,d.den,by omega,by exact_mod_cast ha,?_⟩
  rw [hf]; dsimp [d]; ring

/-- Exact conclusion of `Submission.Spec` from the single sparse-half input.
For `α=1` we use the audited linear example, without any density hypothesis. -/
theorem erdos_571_of_sparse_half (sparse : SparseHalf.{u}) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α h₁ h₂
  rcases h₁.eq_or_lt with rfl | h₁
  · exact Erdos571Audit.realized_one
  · obtain ⟨a,b,ha,hab,rfl⟩ := defect_pair h₁ h₂
    exact (all_pairs_of_sparse_half regularizeBridge sparse a b ha hab).realized ha hab

end E571.Densify
