import Submission.R970.MarkedRange13
import Submission.R970.GraphSelector5

/-! # The signed cofactor-area handoff on the p5 selector

Only cofactor data enter here. The width lower bound uses p13's unconditional
signed area and p1's actual terminal prime windows; it needs no prime-row or
Siegel–Walfisz assumption. -/

namespace Erdos970.GraphCofArea1
open Finset Filter GraphEuler5 GraphCylinder5 GraphPrimeSide5 GraphSelector5 Annulus MarkedSmall

noncomputable abbrev signedM (J Q : ℝ) (a : ℤ) (b : ℕ) (c : ℕ → ℕ) : Finset ℤ :=
  smallGraphM (core Q a b c) (evenFactor a b c) (markSet Q a b c) Q J

/-- The coefficient is fixed before the outer log exponents or phase. -/
noncomputable abbrev gain (J : ℝ) := areaGain J (tau185 / 3)

theorem gain_pos {J : ℝ} (hJ : 1 ≤ J) : 0 < gain J :=
  areaGain_pos hJ (div_pos tau185_pos (by norm_num))

/-- Every signed index meets the literal cofactor hypotheses on a p5 prime row. -/
theorem mem_prime_inputs {J Q w : ℝ} {a m : ℤ} {b : ℕ} {c : ℕ → ℕ}
    (sel : Selection w Q a b c) (hb : 0 < b) (hm : m ∈ signedM J Q a b c) :
    m ≠ 0 ∧ m.natAbs.Coprime b ∧ (m.natAbs : ℝ) ≤ Q ^ (J + 2) ∧
    TwoOK a b m (phase c) ∧ Avoids a b c (inner Q) m ∧ MarkCase a b c (marks Q) m := by
  obtain ⟨hne,hcop,hav,hsize,he,hs⟩ := (mem_smallGraphM_iff hb).mp hm
  exact ⟨hne,hcop,hsize,sel.prime_inputs m hav he hs⟩

/-- The signed index set and its true terminal prime windows simultaneously
supply the cardinality, height, p5 predicates, width and Euler balance. -/
structure Supply (J Q R w : ℝ) (a : ℤ) (b : ℕ) (c : ℕ → ℕ) (u v : ℤ → ℝ) : Prop where
  card_upper : ((signedM J Q a b c).card : ℝ) ≤ 2 * Q ^ (J + 2)
  admissible : ∀ m ∈ signedM J Q a b c, m ≠ 0 ∧ m.natAbs.Coprime b ∧
    TwoOK a b m (phase c) ∧ Avoids a b c (inner Q) m ∧ MarkCase a b c (marks Q) m
  size : ∀ m ∈ signedM J Q a b c, (bm b m : ℝ) ≤ Q ^ (2 * J + 2)
  window : ∀ m ∈ signedM J Q a b c, TerminalWidthRow a b R Q m (u m) (v m)
  width : gain J * b * R * Q * ((b.totient : ℝ) / b * V (aligned a b c (inner Q))) ≤
    ∑ m ∈ signedM J Q a b c, (v m - u m)
  balance : w ≤ Real.log Q * V (aligned a b c (inner Q)) * V (unaligned a b (phase c) (inner Q))

/-- One absolute Euler constant; for each fixed height exponent the threshold in
`Q` is uniform in the positive radius, the reduced rational and every phase. -/
theorem eventually_supply : ∃ w > (0 : ℝ), ∀ (J : ℝ), 1 ≤ J → ∀ᶠ Q : ℝ in atTop,
    ∀ {a : ℤ} {b : ℕ} (c : ℕ → ℕ) {R : ℝ}, 0 < b → a.natAbs.Coprime b → 0 < R →
      (b : ℝ) + |(a : ℝ)| / R ≤ Q ^ J → ∃ u v : ℤ → ℝ, Supply J Q R w a b c u v := by
  obtain ⟨w,hw,hs⟩ := eventually_selection
  refine ⟨w,hw,fun J hJ => ?_⟩
  filter_upwards [hs, eventually_smallGraph_terminal_windows J hJ (tau185/3),
    eventually_gt_atTop (0:ℝ)] with Q sel area hQ
  intro a b c R hb ha hR hgt
  have h := sel a b c hb ha
  obtain ⟨u,v,hwin,hwidth,_⟩ := area (a:=a) hb hR hgt h.factor h.core_primes
    h.core_factor h.mark_set h.mark_core h.mark_mass
  change gain J * b * R * Q * V (core Q a b c) ≤ _ at hwidth
  rw [core_product c ha hb] at hwidth
  refine ⟨u,v,cardM hQ.le,?_,?_,hwin,hwidth,h.euler_balance⟩
  · intro m hm
    obtain ⟨hne,hcop,_,hrest⟩ := mem_prime_inputs h hb hm
    exact ⟨hne,hcop,hrest⟩
  · intro m hm
    have hbQ : (b:ℝ) ≤ Q^J := (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hR.le)).trans hgt
    have hmag := (mem_prime_inputs h hb hm).2.2.1
    calc
      (bm b m : ℝ) = (b : ℝ) * m.natAbs := Nat.cast_mul ..
      _ ≤ Q^J * Q^(J+2) := mul_le_mul hbQ hmag (Nat.cast_nonneg _) (Real.rpow_nonneg hQ.le _)
      _ = Q^(2*J+2) := by rw [← Real.rpow_add hQ]; congr 1; ring

end Erdos970.GraphCofArea1
