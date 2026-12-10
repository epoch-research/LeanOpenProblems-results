import Submission.Proof713.LatinExtract713.Adapter
import Submission.Proof713.Latin713.Stability

/-! # Excluding nearly full clean nets at geometric midpoints

The quotient has `b ≈ 2 * 4^t` vertices, but the side of its partial
Latin table is the integer cap `D ≈ √b`.  This file transfers those two
limits into the **natural-number** window used by `Latin.no_table_at_midpoint`.
The net input is exactly the conclusion of `eventually_cleanNet_nat` at
`K = 10^40`.  The limits can be taken along any filter, in particular along
subsequences, and neither the quotient order nor the cap needs to be
positive at the initial indices.
-/

namespace Erdos713.LatinExtract
open Filter Topology SimpleGraph

variable {ι : Type*} {l : Filter ι} {n b D t : ι → ℕ}

/-- A doubled quotient of a host at order `4 * 4^t` has order `2 * 4^t`
up to relative error tending to zero. No exact equality `2*b=n` is used. -/
theorem quotient_midpoint_scale
    (hdouble : Tendsto (fun k ↦ 2 * (b k : ℝ) / (n k : ℝ)) l (𝓝 1))
    (horder : Tendsto (fun k ↦ (n k : ℝ) / (4 * (4 : ℝ) ^ t k)) l (𝓝 1)) :
    Tendsto (fun k ↦ (b k : ℝ) / (2 * (4 : ℝ) ^ t k)) l (𝓝 1) := by
  have hpos := horder.eventually_const_lt (by norm_num : (0 : ℝ) < 1)
  apply (show Tendsto _ l (𝓝 (1 : ℝ)) from (one_mul (1 : ℝ)) ▸ hdouble.mul horder).congr'
  filter_upwards [hpos] with k hk
  have hn : (n k : ℝ) ≠ 0 := ne_of_gt <| (div_pos_iff_of_pos_right (by positivity)).mp hk
  field_simp
  ring

private theorem four_pow_eq_sq (m : ℕ) : (4 : ℝ)^m = ((2 : ℝ)^m)^2 := by
  rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]

/-- Take square roots of the *normalized* quotient orders, not of two
unbounded sequences separately. -/
theorem sqrt_div_two_pow_midpoint
    (hb : Tendsto (fun k ↦ (b k : ℝ) / (2 * (4 : ℝ)^t k)) l (𝓝 1)) :
    Tendsto (fun k ↦ Real.sqrt (b k) / (2 : ℝ)^t k) l (𝓝 (Real.sqrt 2)) := by
  have hs : Tendsto (fun k ↦ (b k : ℝ) / ((2 : ℝ)^t k)^2) l (𝓝 2) := by
    have hl := (tendsto_const_nhds (x := (2 : ℝ))).mul hb
    simp only [mul_one] at hl
    apply hl.congr
    intro k
    rw [four_pow_eq_sq]
    ring
  apply ((Real.continuous_sqrt.tendsto _).comp hs).congr
  intro k
  simp only [Function.comp_apply, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ)^t k)]

/-- `D / 2^t → √2` for the *actual padded side* of the extracted table. -/
theorem cap_div_two_pow_midpoint
    (hb : Tendsto (fun k ↦ (b k : ℝ) / (2 * (4 : ℝ)^t k)) l (𝓝 1))
    (hcap : Tendsto (fun k ↦ (D k : ℝ) / Real.sqrt (b k)) l (𝓝 1)) :
    Tendsto (fun k ↦ (D k : ℝ) / (2 : ℝ)^t k) l (𝓝 (Real.sqrt 2)) := by
  have h := hcap.mul (sqrt_div_two_pow_midpoint hb)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [hb.eventually_const_lt (by norm_num : (0 : ℝ) < 1)] with k hk
  have hpos : (0 : ℝ) < b k := (div_pos_iff_of_pos_right (by positivity)).mp hk
  field_simp [ne_of_gt (Real.sqrt_pos.2 hpos)]

/-- The two precise integer inequalities of `Latin.no_table_at_midpoint`. -/
theorem eventually_midpoint_window
    (hb : Tendsto (fun k ↦ (b k : ℝ) / (2 * (4 : ℝ)^t k)) l (𝓝 1))
    (hcap : Tendsto (fun k ↦ (D k : ℝ) / Real.sqrt (b k)) l (𝓝 1)) :
    ∀ᶠ k in l, 6 * 2^t k ≤ 5 * D k ∧ 5 * D k ≤ 8 * 2^t k := by
  have h := cap_div_two_pow_midpoint hb hcap
  have h₁ : 6 / (5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h₂ : Real.sqrt 2 < 8 / (5 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  filter_upwards [h.eventually_const_lt h₁, h.eventually_lt_const h₂] with k hk₁ hk₂
  have hp : 0 < (2 : ℝ)^t k := by positivity
  have hlo := (lt_div_iff₀ hp).mp hk₁
  have hhi := (div_lt_iff₀ hp).mp hk₂
  constructor
  · exact_mod_cast (show 6 * (2 : ℝ)^t k ≤ 5 * (D k : ℝ) by linarith)
  · exact_mod_cast (show 5 * (D k : ℝ) ≤ 8 * (2 : ℝ)^t k by linarith)

/-- A near-full extracted net at a midpoint forces an ordinary split-Fano
copy.  The cap may be zero at exceptional indices. -/
theorem eventually_contains_of_midpoint_net
    {V : ι → Type*} [∀ k, Fintype (V k)] {J : (k : ι) → SimpleGraph (V k)}
    (hb : Tendsto (fun k ↦ (Fintype.card (V k) : ℝ) / (2 * (4 : ℝ)^t k)) l (𝓝 1))
    (hcap : Tendsto (fun k ↦ (D k : ℝ) / Real.sqrt (Fintype.card (V k))) l (𝓝 1))
    (hnet : ∀ᶠ k in l, ∃ N : CleanNet (J k) (D k),
      10^40 * (D k ^ 2 - N.corners.card) ≤ D k ^ 2) :
    ∀ᶠ k in l, Binary.D ⊑ J k := by
  classical
  filter_upwards [eventually_midpoint_window hb hcap, hnet] with k hwin hN
  obtain ⟨N, hn⟩ := hN
  obtain ⟨hlo, hhi⟩ := hwin
  have hp : 0 < 2^t k := by positivity
  let : NeZero (D k) := NeZero.of_pos (by omega)
  by_contra hfree
  obtain ⟨T, hT⟩ := cleanNet_table N hfree
  have he := T.card_sub_holes
  rw [Fintype.card_fin, hT] at he
  have hh : T.holes = D k ^ 2 - N.corners.card := by omega
  exact Latin.no_table_at_midpoint (b := t k) T (by simpa only [hh, Fintype.card_fin] using hn)
    (by simpa only [Fintype.card_fin] using hlo) (by simpa only [Fintype.card_fin] using hhi)

end Erdos713.LatinExtract
