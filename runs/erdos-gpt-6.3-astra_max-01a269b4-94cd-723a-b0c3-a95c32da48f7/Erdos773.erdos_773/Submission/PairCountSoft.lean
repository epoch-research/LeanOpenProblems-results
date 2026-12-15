import Submission.Data
import Submission.Reps

/-! # Uniform representation bounds at polynomial scales -/
noncomputable section
open Filter Finset
namespace E773

variable [Scale]

/-- A bound valid for every positive power gives a single mild bound. Take an
approximate infimum of the admissible bounds at each index. -/
private theorem poly_mild (B : ℕ) (P : ℕ → ℝ → Prop)
    (mono : ∀ {m n : ℕ} {u v : ℝ}, m ≤ n → u ≤ v → P n u → P m v)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, P n ((n : ℝ) ^ ε)) :
    ∃ k : ℕ → ℝ, Mild (val k) ∧ ∀ᶠ i in U, 1 ≤ k i ∧ P (R i ^ B) (k i) := by
  let S (i : ℕ) := {u : ℝ | 1 ≤ u ∧ P (R i ^ B) u}
  have low (i : ℕ) : BddBelow (S i) := ⟨1, fun _ hu => hu.1⟩
  have good (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in U, (R i : ℝ) ^ ε ∈ S i := by
    -- The slightly larger radius also handles B = 0.
    have ht : Tendsto (fun i => R i ^ (B+1)) U atTop :=
      (tendsto_pow_atTop (Nat.succ_ne_zero B)).comp R_grows
    filter_upwards [R_atTop 1, ht.eventually (h (ε / (B+1 : ℕ)) (by positivity))] with i hi hb
    refine ⟨Real.one_le_rpow (by exact_mod_cast hi) hε.le,
      mono (Nat.pow_le_pow_right hi (Nat.le_succ B)) ?_ hb⟩
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_div_cancel₀ _ (by positivity)]
  have ne : ∀ᶠ i in U, (S i).Nonempty := (good 1 one_pos).mono fun _ hi => ⟨_, hi⟩
  have hm : Mild (val fun i => sInf (S i)) := by
    apply mild_of_rpow'
    · exact vle.mpr <| ne.mono fun _ hi => le_csInf hi fun _ hu => zero_le_one.trans hu.1
    · exact fun ε hε => vle.mpr <| (good ε hε).mono fun i hi => csInf_le (low i) hi
  refine ⟨fun i => sInf (S i) + 1, hm.add mild_one, ?_⟩
  filter_upwards [ne] with i hi
  obtain ⟨x, hx, hlt⟩ := exists_lt_of_csInf_lt hi (lt_add_one (sInf (S i)))
  exact ⟨hx.1.trans hlt.le, mono le_rfl hlt.le hx.2⟩

/-- Uniform mild multiplicity for a nonzero product, sum of squares, or
    difference of squares in a polynomial range. -/
theorem reps_mild (B : ℕ) :
    ∃ k : ℕ → ℝ, Mild (val k) ∧ ∀ᶠ i in U, 1 ≤ k i ∧
      ∀ n : ℤ, n ≠ 0 → n.natAbs ≤ R i ^ B → ∀ S : Finset ZZ,
        ((∀ p ∈ S, p.1 * p.2 = n) ∨ (∀ p ∈ S, p.1 ^ 2 + p.2 ^ 2 = n) ∨
          (∀ p ∈ S, p.1 ^ 2 - p.2 ^ 2 = n)) → (S.card : ℝ) ≤ k i := by
  refine poly_mild B (fun N K => ∀ n : ℤ, n ≠ 0 → n.natAbs ≤ N → ∀ S : Finset ZZ,
      ((∀ p ∈ S, p.1 * p.2 = n) ∨ (∀ p ∈ S, p.1 ^ 2 + p.2 ^ 2 = n) ∨
        (∀ p ∈ S, p.1 ^ 2 - p.2 ^ 2 = n)) → (S.card : ℝ) ≤ K) ?_ reps_subpow
  intro _ _ _ _ hN hK h n hn hnN S hS
  exact (h n hn (hnN.trans hN) S hS).trans hK

/-- The number of positive divisors is uniformly mild in every polynomial range. -/
theorem divisors_mild (B : ℕ) :
    ∃ k : ℕ → ℝ, Mild (val k) ∧ ∀ᶠ i in U, 1 ≤ k i ∧
      ∀ n : ℕ, n ≤ R i ^ B → (n.divisors.card : ℝ) ≤ k i := by
  refine poly_mild B (fun N K => ∀ n : ℕ, n ≤ N → (n.divisors.card : ℝ) ≤ K) ?_
    divisors_subpow
  intro _ _ _ _ hN hK h n hn
  exact (h n (hn.trans hN)).trans hK

end E773
