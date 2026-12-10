import Submission.E66WorldLaw
import Submission.RawNearBox

/-!
# Near-box estimates for the canonical optional-palette world

The schedule controls the product of the actual slot palette cardinalities. The
world samples one vector from that product when its coordinate is active. Thus
`W.q` (not the single-colour `W.marginal`) is the mass to sum in a low residue
class. The threshold for `dyadic` works uniformly for all larger integer cuts.
-/

namespace Erdos66.WorldNearBox
open Filter Finset Real Window Schedule ScheduleNear
open scoped Erdos66.Sampler
noncomputable section

variable {C : ℝ} {G : Geometry C} {W : World} {N cut : ℕ}

/-- Identities of period and both cut indices; no probabilistic or size assumptions. -/
structure Align (G : Geometry C) (W : World) : Prop where
  period_eq (i : ℕ) : W.P i = period G.p i
  lo_eq (i : ℕ) : W.lo i = G.lo i
  hi_eq (i : ℕ) : W.hi i = G.hi i

lemma Align.matches (a : Align G W) : RawNearBox.Matches W.layout G :=
  RawNearBox.Matches.of_cuts a.period_eq a.lo_eq a.hi_eq

abbrev slotK (W : World) (k : ℕ) : ℕ := (W.D k).K

lemma Align.card_palette (a : Align G W) (v : Raw) :
    Fintype.card (W.Palette v) = palette G (slotK W) v.era := by
  rw [W.card_palette, World.activeSlots, a.lo_eq, a.hi_eq]
  rfl

/-- This identity is internal to `W`: period alignment does not have to be
strengthened to a separate equality of all radices or of all window products. -/
lemma scale_eq_sqrt (W : World) (i : ℕ) :
    (W.scale i : ℝ) = sqrt ((W.U i : ℝ) / W.L i) := by
  have hl : (0 : ℝ) < W.L i := by exact_mod_cast W.radix.width_pos 0 (W.lo i)
  have h : (W.U i : ℝ) / W.L i = (W.scale i : ℝ)^2 := by
    rw [div_eq_iff hl.ne', mul_comm]
    exact_mod_cast (W.mul_scale_sq i).symm
  rw [h, sqrt_sq (Nat.cast_nonneg _)]

lemma arcsine_mul_sqrt_le_one (x : ℕ) : Density.arcsine x * sqrt x ≤ 1 := by
  calc
    _ ≤ Density.arcsine x * sqrt ((x : ℝ)+1) := mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)) (Density.arcsine_pos x).le
    _ ≤ 1 := (le_div_iff₀ (by positivity)).mp (Density.arcsine_le x)

lemma Align.uncapped_eq (a : Align G W) (v : Raw) : W.uncapped v =
    NearBox.rawMass Density.arcsine (palette G (slotK W) v.era) (W.L v.era) (W.U v.era) v.top := by
  rw [World.uncapped, a.card_palette, World.wanted, scale_eq_sqrt, NearBox.rawMass]
  exact (mul_assoc ..).symm

lemma Align.q_eq (a : Align G W) (v : Raw) : W.q v =
    NearBox.activation Density.arcsine (palette G (slotK W) v.era) (W.L v.era) (W.U v.era) v.top :=
  congrArg (min 1) (a.uncapped_eq v)

/-- Estimates on the actual world vertices. Neither the cutoff nor the residue
is fixed when the common dyadic threshold is chosen. -/
structure Slab (G : Geometry C) (W : World) (N cut : ℕ) : Prop where
  large : 64 ≤ F G N
  modulus_pos : 0 < D G N
  modulus_le : (D G N : ℝ) ≤ exp (65*F G N/64)
  divisor {v : Raw} (hv : v ∈ W.layout.nearContexts N cut) : D G N ∣ W.L v.era
  card : ((W.layout.nearContexts N cut).card : ℝ) ≤ exp (67*F G N/64)
  mass (r : ℕ) : ∑ v ∈ (W.layout.nearContexts N cut).filter (fun v ↦ v.low % D G N = r),
    W.q v ≤ exp (-F G N/3)
  uncapped {v : Raw} (hv : v ∈ W.layout.nearContexts N cut) : W.uncapped v ≤ exp (-(7*F G N)/16)

namespace Slab
variable (s : Slab G W N cut) {v w : Raw}
include s

lemma uncapped_lt_one (hv : v ∈ W.layout.nearContexts N cut) : W.uncapped v < 1 :=
  (s.uncapped hv).trans_lt (exp_lt_one_iff.mpr (by linarith [s.large]))

lemma cap_inactive (hv : v ∈ W.layout.nearContexts N cut) : W.q v = W.uncapped v :=
  min_eq_right (s.uncapped_lt_one hv).le

lemma q_small (hv : v ∈ W.layout.nearContexts N cut) : W.q v ≤ exp (-(7*F G N)/16) :=
  (W.q_le_uncapped v).trans (s.uncapped hv)

lemma marginal (hv : v ∈ W.layout.nearContexts N cut) : W.marginal v = W.wanted v :=
  W.marginal_eq_of_uncapped (s.uncapped_lt_one hv).le

lemma atom (hv : v ∈ W.layout.nearContexts N cut) (k : W.Palette v) :
    W.μ.real {ω | ω v = some k} = W.wanted v := (W.μ_some v k).trans (s.marginal hv)

lemma atom_pair (hv : v ∈ W.layout.nearContexts N cut) (hw : w ∈ W.layout.nearContexts N cut)
    (hvw : v ≠ w) (k : W.Palette v) (l : W.Palette w) :
    W.μ.real {ω | ω v = some k ∧ ω w = some l} = W.wanted v * W.wanted w := by
  rw [W.μ_pair hvw, s.marginal hv, s.marginal hw]

/-- Direct `Fin`-valued class interface for the clipping gate. -/
lemma mass_fin (l : Fin (D G N)) :
    ∑ v ∈ (W.layout.nearContexts N cut).filter (fun v ↦
      (⟨v.low % D G N, Nat.mod_lt _ s.modulus_pos⟩ : Fin (D G N)) = l), W.q v ≤ exp (-F G N/3) := by
  simpa only [Fin.ext_iff] using s.mass l.val

lemma clip_factor : (D G N : ℝ) * exp (-F G N/3)^40 ≤ exp (-12*F G N) :=
  NearBox.clip_overflow_le (by linarith [s.large]) s.modulus_le (exp_nonneg _) le_rfl

end Slab

/-- Specialized finite-slab theorem, useful for callers already holding a
`ScheduleNear.Certificate`. It automatically supplies the arcsine estimate. -/
theorem Align.slab (a : Align G W) (H : Certificate G (slotK W) N)
    (hc : ⌊(N:ℝ) ^ (1-G.κ (J G N))⌋₊ ≤ cut) : Slab G W N cut := by
  have m := a.matches
  have b := H.toEnvelope.budget G
  have he := eligible_J G H.pos
  have hl : 0 < lowP G (J G N) := period_pos (fun k ↦ (G.prime k).two_le) _
  have hd : D G N ≤ Lmax G N := (Nat.le_of_dvd hl (D_dvd G H.pos he)).trans
    (le_sup' (lowP G) ((mem_eras G H.pos).mpr he))
  have hm := m.card_mass H arcsine_mul_sqrt_le_one hc
  refine ⟨H.large, period_pos (fun k ↦ (G.prime k).two_le) _,
    (Nat.cast_le.mpr hd).trans b.low, fun hv ↦ m.modulus_dvd H.pos hc hv, hm.1, ?_, ?_⟩
  · intro r
    simpa only [← a.q_eq] using hm.2 r
  · intro v hv
    rw [a.uncapped_eq]
    exact (m.activation H arcsine_mul_sqrt_le_one hc hv).2

variable (G W)

theorem dyadic_of_slotBudget (a : Align G W) (hC : 0 ≤ C)
    (hg : ∀ᶠ k in atTop, G.growthBudget k ≤ k) (hK : SlotBudget G (slotK W)) :
    ∀ᶠ b : ℕ in atTop, let N : ℕ := 2^b
      ∀ cut : ℕ, ⌊(N:ℝ) ^ (1-G.κ (J G N))⌋₊ ≤ cut → Slab G W N cut := by
  filter_upwards [dyadic_master G hC hg hK] with b H
  exact fun _ hc ↦ a.slab H hc

/-- The run's tag-weighted charge alone pays for the palette; no independent
activation law, marginal bound, or bound on the product palette is an input. -/
theorem dyadic (a : Align G W) (hC : 0 ≤ C) (hg : ∀ᶠ k in atTop, G.growthBudget k ≤ k)
    {M : ℝ} (hM : 0 ≤ M) (ht : ∀ᶠ k in atTop,
      ((W.D k).t : ℝ) * (1 + log (W.D k).K) ≤ M * G.rate 1 k * log (G.p k)) :
    ∀ᶠ b : ℕ in atTop, let N : ℕ := 2^b
      ∀ cut : ℕ, ⌊(N:ℝ) ^ (1-G.κ (J G N))⌋₊ ≤ cut → Slab G W N cut := by
  apply dyadic_of_slotBudget G W a hC hg
  apply slotBudget_of_tag_charge G (t := fun k ↦ (W.D k).t) (ε := fun k ↦ M * G.rate 1 k) hM
  filter_upwards [ht] with k hk
  exact ⟨(W.D k).ht, hk, le_rfl⟩

end
end Erdos66.WorldNearBox
