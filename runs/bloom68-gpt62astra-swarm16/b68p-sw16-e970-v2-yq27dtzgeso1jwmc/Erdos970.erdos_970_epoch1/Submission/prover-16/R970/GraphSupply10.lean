import Submission.R970.PhysicalBox10
import Submission.R970.ClosedPop10
import Submission.R970.RowLift11

/-! # Joining the small- and large-height rational graphs on every economical box

The two graph branches concern the same unweighted prime population and the same
annular marked indices, before deleting *any* terminals. Rates are chosen before
the micro-window exponent, the number of axes, the height, the dyad, all physical
labels and every source from the dictionary. -/
namespace Erdos970.GraphSupply
open Annulus GraphBridge GraphConsumer F185 PhysicalBox10 LargeGraphRows10 Finset Filter Real
noncomputable section

/-- A single-cast mean of the *natural* graph count on the full closed prime band. -/
abbrev Mean (c R Q : ℝ) (f : ℚ) (l : ℕ → ℕ) : Prop :=
  c * (Q/log Q) * (closedPrimes R).card ≤ ((∑ P ∈ closedPrimes R,
    (markedIndices f.num f.den Q l (inner Q) (marks Q) P).card : ℕ) : ℝ)

/-- Boundary for the small-height estimate. The constant may depend on its fixed
polynomial height cutoff, but not on the width of the logarithmic window. -/
def SmallRows : Prop := ∀ J : ℕ, 1 ≤ J → ∃ c > (0:ℝ), ∀ a : ℝ, 0 < a → ∃ Q₀ : ℝ,
  ∀ᶠ R : ℝ in atTop, ∀ Q : ℝ, Q₀ ≤ Q → Q ≤ (log R)^a →
    (log R)^2 ≤ ((⌊Q⌋₊-2 : ℕ) : ℝ) → ∀ (f : ℚ) (l : ℕ → ℕ),
      height R f ≤ Q^J → Mean c R Q f l

/-- All finite moduli/labels in the small and large graph conventions have been
identified by `LargeGraphRows10`, including ramified small primes. No prime count
is assumed: the lower population on the closed interval comes from Chebyshev. -/
theorem all_rows (hs : SmallRows) : ∃ c > (0:ℝ), ∀ a : ℝ, 0 < a → ∃ Q₀ : ℝ,
    ∀ᶠ R : ℝ in atTop, ∀ Q : ℝ, Q₀ ≤ Q → Q ≤ (log R)^a → (log R)^2 ≤ ((⌊Q⌋₊-2 : ℕ) : ℝ) →
      (closedPrimes R).Nonempty ∧ (∀ P ∈ closedPrimes R, ∀ p ∈ inner Q ∪ marks Q, p < P) ∧
      ∀ (f : ℚ) (l : ℕ → ℕ), (height R f)^2 ≤ R → Mean c R Q f l := by
  obtain ⟨J,g,hg,large⟩ := eventually_closed_mean
  obtain ⟨e,he,small⟩ := hs (2*J+2) (by omega)
  obtain ⟨dens,hdens,pop⟩ := eventually_closed_pop
  refine ⟨min g e, lt_min hg he, fun a ha => ?_⟩
  obtain ⟨Q₀,low⟩ := small a ha
  refine ⟨max 2 Q₀,?_⟩
  filter_upwards [large dens hdens,low,pop,eventually_gt_atTop (1:ℝ),
    RowScales11.eventually_const_mul_log_rpow_le 1 a 1 zero_lt_one] with R upper lower hpop hR hroom
  intro Q hlo hhi hlen
  have hQ : 2 ≤ Q := (le_max_left ..).trans hlo
  have hQ' : 1 < Q := by linarith
  have hU : 0 ≤ Q/log Q := (div_pos (by linarith) (log_pos hQ')).le
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hQR : Q ≤ R := hhi.trans (by simpa only [one_mul,rpow_one] using hroom)
  have hlt : ∀ P ∈ closedPrimes R, ∀ p ∈ inner Q ∪ marks Q, p < P := by
    intro P hP p hp
    have hbelow := (small_prime hQ hp).2.trans (rpow_le_self_of_one_le hQ'.le (by norm_num))
    exact Nat.cast_lt.mp (hbelow.trans_lt (lt_of_le_of_lt hQR (by linarith only [hR₀,(mem_closedPrimes.mp hP).2.1])))
  have hc : 0 < ((closedPrimes R).card : ℝ) := (div_pos (mul_pos hdens hR₀) (log_pos hR)).trans_le hpop
  refine ⟨card_pos.mp (Nat.cast_pos.mp hc),hlt, fun f l hK => ?_⟩
  by_cases split : Q^(2*J+2) ≤ height R f
  · have h := upper Q f l hQ'.le hlen split hK hpop hlt
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left ..) hU) (Nat.cast_nonneg _)) h
  · have h := lower Q ((le_max_right ..).trans hlo) hhi hlen f l (le_of_not_ge split)
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right ..) hU) (Nat.cast_nonneg _)) h

/-- Projection of an *actual* tag; the word geometry is only needed at existing
leaves. `3.7·10⁻¹ ≤ log R/log H ≤ 4.3·10⁻¹` stays with the scale argument below. -/
structure Geometry (b : Box ℕ (List ℕ)) (s H : ℕ) (R Q : ℝ) : Prop where
  terms : b.ps = closedPrimes R
  parent_eq : ∀ P ∈ b.ps, ∀ u ∈ b.gs, b.parent P u = (b.m*u.prod)*P
  word : ∀ P ∈ b.ps, ∀ u ∈ b.gs, u.length ≤ s+1 ∧ ∀ q ∈ u, log (q : ℝ) ≤ (log H)^(0.08 : ℝ)
  leaf : ∀ P ∈ b.ps, ∀ u ∈ b.gs, Leaf b H Q P u

/-- One uniform terminal window. In particular the numerator and denominator in
`allMean` may vary with the entire lower word, but not with the terminal. -/
structure Analytic (c A : ℝ) (s H : ℕ) (R Q : ℝ) : Prop where
  env : RowScales11.Envelope A 1 s H R Q
  inhabited : (closedPrimes R).Nonempty
  larger : ∀ P ∈ closedPrimes R, ∀ p ∈ inner Q ∪ marks Q, p < P
  allMean : ∀ (f : ℚ) (l : ℕ → ℕ), (height R f)^2 ≤ R → Mean c R Q f l

/-- Endpoint and all-source estimates, at a single dyad. -/
structure Dyad (rates : Rates) (J K : ℕ) (A : ℝ) (s H : ℕ) (Q : ℝ) : Prop where
  endpoint : EndpointColumnBounds.{0} J K (log H) Q rates.c₁ rates.C
  graph : ∀ R : ℝ, (H:ℝ)^(0.37:ℝ) ≤ R → R ≤ (H:ℝ)^(0.43:ℝ) → Analytic rates.c₂ A s H R Q

/-- The integer `s` may be chosen after the endpoint exponent `K`; taking the
ambient threshold after `s` avoids any constraint on this choice. -/
theorem dyads_of_small (hs : SmallRows) : ∃ rates : Rates, ∃ J : ℕ, ∀ A : ℝ, 3 ≤ A →
    ∃ K : ℕ, K = endpointExponent A J ∧ 0 < K ∧ ∀ s : ℕ, ∀ᶠ H : ℕ in atTop,
      ∀ Q : ℝ, (log H)^A ≤ Q → Q ≤ (log H)^(2*A) → Dyad rates J K A s H Q := by
  obtain ⟨c₂,hc₂,allP⟩ := all_rows hs
  obtain ⟨J,c₁,hc₁,C,hC,allE⟩ := physical_column_endpoints_log.{0}
  refine ⟨⟨c₁,c₂,C,hc₁,hc₂,hC⟩,J, fun A hA => ?_⟩
  have hA₀ : 0 < A := by linarith
  obtain ⟨K,hK,hpos,hend⟩ := allE A hA₀
  obtain ⟨Q₀,hQ₀⟩ := allP (4*A) (by linarith)
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp hQ₀
  refine ⟨K,hK,hpos, fun s => ?_⟩
  filter_upwards [hend,RowScales11.eventually_envelope_nat A 1 s hA zero_le_one (Nat.cast_nonneg s),
    ((tendsto_rpow_atTop (by norm_num : 0 < (0.37:ℝ))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop R₀,
    (((tendsto_rpow_atTop hA₀).comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Q₀]
    with H hE envelope hRR hQQ
  intro Q hlow hhigh
  refine ⟨hE Q hlow hhigh, fun R hlo hhi => ?_⟩
  have e := envelope R Q hlo hhi hlow hhigh
  obtain ⟨hS,hlt,hm⟩ := hR₀ R (hRR.trans hlo) Q (hQQ.trans hlow) e.Q_le_log_rpow e.log_sq_le
  exact ⟨e,hS,hlt,hm⟩

end
end Erdos970.GraphSupply
