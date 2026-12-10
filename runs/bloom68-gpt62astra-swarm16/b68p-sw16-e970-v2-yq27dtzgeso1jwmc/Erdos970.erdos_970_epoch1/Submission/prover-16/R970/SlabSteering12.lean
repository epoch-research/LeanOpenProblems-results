import Submission.R970.SlabDefs12
import Submission.R970.SteeringCharge2

/-! # From distinct macro products to distinct routed products

The steering pairs use the same prime logs and the same height update as the
physical flow. Append them to the *original* marked witness using `Macro.route`.
The only multiplicity cost is the factor four in `Steer2.physical_products`.
-/
namespace Slab12
open Real Filter MarkedBox12 Forced12 LowerFlow12 Erdos970

/-- The strict p2 cube test gives both upper endpoints in `Flow6.choices`. -/
lemma admits_physical {y t : ℝ} {v : List Forced12.Pair} (h : Steer2.Admits y t v) :
    Physical y t v := by
  induction v generalizing y t with
  | nil => trivial
  | cons e v ih =>
    obtain ⟨p, q⟩ := e
    obtain ⟨hp, hq, ht, hpq, hcube, hv⟩ := h
    refine ⟨Flow6.mem_choices.mpr ⟨Flow6.mem_band.mpr ⟨hp, ht, ?_⟩,
      Flow6.mem_band.mpr ⟨hq, hpq, ?_⟩⟩, ih hv⟩
    · change log (p : ℝ) ≤ y
      linarith only [hpq, hcube]
    · change log (q : ℝ) ≤ (y + log p) / 2
      linarith only [hcube]

/-- Height is additive over the actual flattened steering word. -/
lemma steer_height (y : ℝ) (v : List Forced12.Pair) :
    Steer2.height y v = y + PhysicalRosser.ell (Pairs.primes v) := by
  induction v generalizing y with
  | nil => simp [Steer2.height, Pairs.primes]
  | cons e v ih =>
    obtain ⟨p, q⟩ := e
    simp [Steer2.height, Pairs.primes, ih, PhysicalRosser.b, add_assoc]

private lemma product_append_steer (a v : List Forced12.Pair) :
    Pairs.product (a ++ v) = Pairs.product a * Steer2.val v := by
  have hflat : Pairs.primes v = Steer2.flat v := by
    induction v with
    | nil => rfl
    | cons e v ih =>
      obtain ⟨p, q⟩ := e
      simp only [Pairs.primes, Steer2.flat, ih]
  rw [Pairs.product, flatten_append, List.prod_append, hflat, Steer2.flat_prod]
  rfl

/-- Extend a macro without changing its root, marked block, or initial cutoff. -/
lemma Macro.finish {B : Config} {cut y t : ℝ} {d : ℕ} (hd : Macro B cut d y t)
    {v : List Forced12.Pair} (hv : Steer2.Admits y t v)
    (hl : (59/100)*B.L ≤ Steer2.height y v) (hu : Steer2.height y v ≤ (61/100)*B.L) :
    B.Routed actualC_nn actualC_error cut (d * Steer2.val v) := by
  obtain ⟨x, i, w, t₀, hprod, hm, hi, hy, hcut, cont⟩ := hd.route
  refine ⟨x, i, w, v, t₀, ?_, hm, hi, cont v (admits_physical hv), ?_, hcut⟩
  · rw [← List.append_assoc, product_append_steer, hprod]
  · unfold Config.Steered Config.height
    rw [← List.append_assoc, flatten_append, ell_append, ← add_assoc, ← hy, ← steer_height]
    exact ⟨hl, hu⟩

/-- A fixed reciprocal mass per unit of macro mass, including overlap. -/
noncomputable def steeringGain : ℝ := (1/10000 : ℝ)^10 / 4

lemma steeringGain_pos : 0 < steeringGain := by unfold steeringGain; positivity

/-- The absolute threshold is in `H` alone, even before `B` is chosen. -/
theorem eventually_steer : ∀ᶠ H : ℕ in atTop, ∀ B : Config, B.D = H →
    ∀ (cut M : ℝ) (I : Finset ℕ) (y t : ℕ → ℝ), M ≤ harmonic I →
    (∀ d ∈ I, Macro B cut d (y d) (t d)) → ∃ U : Finset ℕ,
    steeringGain*M ≤ harmonic U ∧ ∀ d ∈ U, B.Routed actualC_nn actualC_error cut d := by
  obtain ⟨L₀, h₀, products⟩ := Steer2.physical_products
  have hlarge : ∀ᶠ H : ℕ in atTop, L₀ ≤ log (H : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L₀
  filter_upwards [hlarge] with H hH
  intro B hD cut M I y t hM hI
  have hL : L₀ ≤ B.L := by simpa only [Config.L, hD] using hH
  obtain ⟨U, hmass, witness⟩ := products hL I y t (fun d hd =>
    let m := hI d hd
    ⟨m.positive.ne', m.last_bound, m.lo, m.hi, m.regular⟩)
  refine ⟨U, ?_, ?_⟩
  · have hU : (1/10000 : ℝ)^10 * harmonic I ≤ 4 * harmonic U := by
      simpa only [MarkedBox12.harmonic, one_div] using hmass
    rw [steeringGain, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 4),
      mul_comm (harmonic U)]
    exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans hU
  · intro u hu
    obtain ⟨d, hd, v, rfl, _, _, _, hv, hlo, hhi, _⟩ := witness u hu
    exact (hI d hd).finish hv (by linarith only [hlo, h₀, hL]) (by linarith only [hhi])

/-- Existential interface for callers that do not need the explicit gain. -/
theorem steering_mass : ∃ g > (0 : ℝ), ∀ᶠ H : ℕ in atTop, ∀ B : Config, B.D = H →
    ∀ (cut M : ℝ) (I : Finset ℕ) (y t : ℕ → ℝ), M ≤ harmonic I →
    (∀ d ∈ I, Macro B cut d (y d) (t d)) → ∃ U : Finset ℕ,
    g*M ≤ harmonic U ∧ ∀ d ∈ U, B.Routed actualC_nn actualC_error cut d :=
  ⟨steeringGain, steeringGain_pos, eventually_steer⟩

end Slab12
