import Submission.MarkEnd7
import Submission.ChartWindow

/-! # From finite table rounding to the marked quotient gap -/

open Filter
namespace Erdos713.Mark

/-- The third certificate of `no_power_of_prune_round_gap`, from a single
positive-tolerance table-rounding theorem above any finite cutoff. -/
theorem gap_of_tableRounding
    (hRound : ∃ ε > (0 : ℝ), ∃ L : ℕ, Plane713.TableRounding ε L) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ᶠ k : ℕ in atTop, ∀ d : ℕ,
      ¬NearQuotient d (3*2^k) γ := by
  classical
  obtain ⟨ε, hε, L, hL⟩ := hRound
  obtain ⟨γ, hγ, hγ', K, hK⟩ := Plane713.gap_of_rounding hε hL
  refine ⟨γ, hγ, hγ', eventually_atTop.2 ⟨K, ?_⟩⟩
  rintro k hk d ⟨C, Q, h4, hNF, hlo, hhi, hdense⟩
  exact (hK k hk Q (Plane713.linear_of_cycle4_free h4) hNF ⟨hlo, hhi⟩).not_ge hdense

/-- Interpolate separate positive loss budgets for occupancy and bad triples
into the single tolerance of `Plane713.TableRounding`. -/
theorem tableRounding_of_eventual {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ᶠ d : ℕ in atTop, ∀ T : Plane713.AlmostTable d,
      (1-a)*(d:ℝ)^2 ≤ T.used.card → (T.badTriples.card:ℝ) ≤ b*(d:ℝ)^3 →
      ∃ p : ℕ, (9/10:ℝ)*d ≤ 2^p ∧ (2:ℝ)^p ≤ (11/10:ℝ)*d) :
    ∃ ε > (0 : ℝ), ∃ L : ℕ, Plane713.TableRounding ε L := by
  let ε := min (a/16) (b/64)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have ha' : 16*ε ≤ a := by linarith only [show ε ≤ a/16 from min_le_left ..]
  have hb' : 64*ε ≤ b := by linarith only [show ε ≤ b/64 from min_le_right ..]
  obtain ⟨L, hL⟩ := eventually_atTop.1 hw
  refine ⟨ε, hε, L, ?_⟩
  intro d hd T hu hbad
  exact hL d hd T
    ((mul_le_mul_of_nonneg_right (sub_le_sub_left ha' 1) (sq_nonneg (d:ℝ))).trans hu)
    (hbad.trans (mul_le_mul_of_nonneg_right hb' (by positivity)))

/-- With at most 5% order distortion, the scalar conclusion of `stable_card`
(with tolerance at most 1%) suffices for the power window in `TableRounding`. -/
theorem power_window_of_stable_card {d p : ℕ} {M t : ℝ} (ht : t ≤ 1/100)
    (hlo : (19/20:ℝ)*d ≤ M) (hhi : M ≤ (21/20:ℝ)*d)
    (hp : (1-t)*M ≤ (2:ℝ)^p) (hp' : (1-4*t)*(2:ℝ)^p ≤ M) :
    (9/10:ℝ)*d ≤ (2:ℝ)^p ∧ (2:ℝ)^p ≤ (11/10:ℝ)*d := by
  have hd := Nat.cast_nonneg (α := ℝ) d
  have hM : 0 ≤ M := (mul_nonneg (by norm_num) hd).trans hlo
  constructor
  · nlinarith only [hd, hlo, hp, mul_le_mul_of_nonneg_right ht hM]
  · nlinarith only [hd, hhi, hp', mul_le_mul_of_nonneg_right ht (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) p)]

end Erdos713.Mark

#print axioms Erdos713.Mark.gap_of_tableRounding
#print axioms Erdos713.Mark.tableRounding_of_eventual
#print axioms Erdos713.Mark.power_window_of_stable_card
