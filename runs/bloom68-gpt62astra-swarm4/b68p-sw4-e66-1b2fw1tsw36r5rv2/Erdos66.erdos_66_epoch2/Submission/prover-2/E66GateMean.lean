import Submission.E66GateBase
import Submission.E66Weight
import Submission.E66Window

/-!
# Exact row means for the shift-table gate

The random variables are the actual `SitePlan.Row` coordinates, and the test is
`SitePlan.PassAt`. Only physical links in the layout are counted. An active link
with nonzero denominator accepts exactly one shift; an inactive link contributes
a deterministic test at shift zero. No periodicity of the shift table is assumed.

* `integral_gateAt`, `measureReal_passAt`: exact full-row integral / event probability.
  `integral_gateAt_replace` integrates just a specified subrow, with every other shift fixed.
* `integral_price_mul_gate`, `integral_price_gate_pair`, `integral_sum_price_gate`: the original
  price/gate variables and antidiagonal pairs. `PriceAt` prescribes the actual price only
  at sites used. `withModelPrices` implements it on all macros where the model price is ≤ 1.
* `normalizedMask_periodic`, `massOn_normalizedMasks`, `integral_poolMass_window`,
  `integral_windowScore_estimate_buffer`: the deterministic window functional, including
  its identification with the expected realized `Host.mass` on a fixed-era ordered interval.
-/

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped Classical

namespace E66Layout
namespace SitePlan

/-- The one-link congruence occurring in `PassAt`, with a specified offset. -/
def LinkPass (P : SitePlan) (t a : ℕ) (e : Link) (s : ℕ) : Prop :=
  P.denom e (P.tag t a) * P.dat e.ys a ≡
    (P.dat e.xs a)^2 + P.denom e (P.tag t a) * s [MOD P.prime e.bits]

/-- No subset requirement on `P.active t`: entries outside the layout are irrelevant. -/
def activeLinks (P : SitePlan) (t : ℕ) := (P.layout t).links ∩ P.active t

def inactiveLinks (P : SitePlan) (t : ℕ) := (P.layout t).links \ P.active t

def InactivePass (P : SitePlan) (t a : ℕ) : Prop :=
  ∀ e ∈ P.inactiveLinks t, P.LinkPass t a e 0

def inactiveMask (P : SitePlan) (t a : ℕ) : ℝ := if P.InactivePass t a then 1 else 0

def primeProduct (P : SitePlan) (S : Finset Link) : ℝ := ∏ e ∈ S, (P.prime e.bits : ℝ)

theorem primeProduct_pos (P : SitePlan) (S : Finset Link) : 0 < P.primeProduct S :=
  prod_pos fun e _ ↦ Nat.cast_pos.mpr (P.isPrime e.bits).pos

/-- Denominators need only be units at the single tag of this site and on `S`. -/
def DenomsNonzero (P : SitePlan) (t a : ℕ) (S : Finset Link) : Prop :=
  ∀ e ∈ S, P.denom e (P.tag t a) % P.prime e.bits ≠ 0

/-- The real indicator of the literal gate at any fixed era, not necessarily `P.era a`. -/
def gateAt (P : SitePlan) (t a : ℕ) (r : P.Row (P.addrAt t a)) : ℝ :=
  if P.PassAt t a r then 1 else 0

@[simp] theorem gateAt_era (P : SitePlan) (a : ℕ) (r : P.Row (P.addr a)) :
    P.gateAt (P.era a) a r = P.gate a r := rfl

/-- A nonzero slope over the prime field admits precisely one of the actual `Fin p` shifts. -/
theorem existsUnique_link_shift {p d x y : ℕ} (hp : p.Prime) (hd : d % p ≠ 0) :
    ∃! s : Fin p, d * y ≡ x^2 + d * s.val [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hD : (d : ZMod p) ≠ 0 := fun h ↦ hd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp h))
  let u : ZMod p := ((d : ZMod p) * y - (x : ZMod p)^2) / d
  have he (s : Fin p) : d * y ≡ x^2 + d * s.val [MOD p] ↔ (s.val : ZMod p) = u := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow]
    rw [eq_div_iff hD, mul_comm (s.val : ZMod p), eq_sub_iff_add_eq, add_comm]
    exact eq_comm
  refine ⟨⟨u.val, u.val_lt⟩, (he _).2 (ZMod.natCast_zmod_val u), fun s hs ↦ ?_⟩
  exact Fin.ext (by simpa only [ZMod.val_natCast_of_lt s.isLt] using congrArg ZMod.val ((he s).mp hs))

private theorem integral_uniform_prod {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (f : (i : ι) → β i → ℝ) :
    (∫ r : (i : ι) → β i, ∏ i, f i (r i) ∂uniformOn Set.univ) =
      ∏ i, (∑ z, f i z) / Fintype.card (β i) := by
  classical
  rw [integral_fintype Integrable.of_finite, prod_div_distrib, Fintype.prod_sum]
  simp [measureReal_def, uniformOn_univ, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [← sum_mul, mul_comm]

/-- Finite uniform draws on `D`, with a single acceptable value at each tested coordinate
in `D ∩ S`. Coordinates in `D \\ S` are genuinely free. -/
private theorem integral_tested {α : Type*} [DecidableEq α] (D S : Finset α) (p : α → ℕ) (hp : ∀ i, 0 < p i)
    (A : (i : α) → Fin (p i) → Prop) (hA : ∀ i ∈ D ∩ S, ∃! z, A i z) :
    (∫ u : (i : D) → Fin (p i), if ∀ i : D, i.val ∈ S → A i (u i) then (1 : ℝ) else 0
      ∂uniformOn Set.univ) = (∏ i ∈ D ∩ S, (p i : ℝ))⁻¹ := by
  classical
  let (i : D) : Nonempty (Fin (p i)) := ⟨⟨0, hp _⟩⟩
  let f (i : D) (z : Fin (p i)) : ℝ := if i.val ∈ S → A i z then 1 else 0
  have he (i : D) : (∑ z, f i z) / Fintype.card (Fin (p i)) =
      if i.val ∈ S then (p i : ℝ)⁻¹ else 1 := by
    by_cases h : i.val ∈ S
    · obtain ⟨z, hz, hu⟩ := hA i (mem_inter.mpr ⟨i.2, h⟩)
      have hz' (y) : A i y ↔ y = z := ⟨hu y, fun hy ↦ hy ▸ hz⟩
      simp [f, h, hz']
    · simp [f, h, (hp i).ne']
  calc
    _ = ∫ u : (i : D) → Fin (p i), ∏ i, f i (u i) ∂uniformOn Set.univ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u ↦ (Fintype.prod_boole (p := fun i : D ↦ i.val ∈ S → A i (u i))).symm
    _ = _ := by
      rw [integral_uniform_prod]
      simp_rw [he]
      rw [prod_coe_sort D (fun i ↦ if i ∈ S then (p i : ℝ)⁻¹ else 1), prod_ite_mem, prod_inv_distrib]

private theorem passAt_iff_split (P : SitePlan) (t a : ℕ) (r : P.Row (P.addrAt t a)) :
    P.PassAt t a r ↔ P.InactivePass t a ∧
      ∀ e : (P.layout t).links, e.val ∈ P.active t → P.LinkPass t a e (r e).val := by
  change (∀ e : (P.layout t).links, P.LinkPass t a e (if e.val ∈ P.active t then (r e).val else 0)) ↔ _
  constructor
  · intro H
    refine ⟨fun e he ↦ ?_, fun e ha ↦ by simpa only [if_pos ha] using H e⟩
    obtain ⟨hl, ha⟩ := mem_sdiff.mp he
    simpa only [if_neg ha] using H ⟨e, hl⟩
  · rintro ⟨hi, hv⟩ e
    split_ifs with ha
    · exact hv e ha
    · exact hi e (mem_sdiff.mpr ⟨e.2, ha⟩)

/-- Exact mean of `PassAt` on the uniform full row. Off-layout active links are not counted. -/
theorem integral_gateAt (P : SitePlan) (t a : ℕ) (hd : P.DenomsNonzero t a (P.activeLinks t)) :
    (∫ r, P.gateAt t a r ∂P.rowLaw (P.addrAt t a)) =
      P.inactiveMask t a * (P.primeProduct (P.activeLinks t))⁻¹ := by
  by_cases hi : P.InactivePass t a
  · simp only [inactiveMask, if_pos hi, one_mul]
    convert integral_tested (P.layout t).links (P.active t) (fun e ↦ P.prime e.bits)
      (fun e ↦ (P.isPrime e.bits).pos) (fun e z ↦ P.LinkPass t a e z.val)
      (fun e he ↦ existsUnique_link_shift (P.isPrime e.bits) (hd e he)) using 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun r ↦ by simp only [gateAt, passAt_iff_split, hi, true_and]
    rfl
  · simp [gateAt, passAt_iff_split, hi, inactiveMask]

/-- Same identity for the pre-existing gate with its actual site address. -/
theorem integral_gate (P : SitePlan) (a : ℕ) (hd : P.DenomsNonzero (P.era a) a (P.activeLinks (P.era a))) :
    (∫ r, P.gate a r ∂P.rowLaw (P.addr a)) =
      P.inactiveMask (P.era a) a * (P.primeProduct (P.activeLinks (P.era a)))⁻¹ :=
  P.integral_gateAt (P.era a) a hd

/-- The corresponding real probability of the literal `PassAt` event. -/
theorem measureReal_passAt (P : SitePlan) (t a : ℕ) (hd : P.DenomsNonzero t a (P.activeLinks t)) :
    (P.rowLaw (P.addrAt t a)).real {r | P.PassAt t a r} =
      P.inactiveMask t a * (P.primeProduct (P.activeLinks t))⁻¹ := by
  rw [← integral_indicator_one (Set.toFinite _).measurableSet]
  exact P.integral_gateAt t a hd

/-- The smaller table that is genuinely integrated out when the shifts on `D` are deleted. -/
abbrev MonitorRow (P : SitePlan) (D : Finset Link) := (e : D) → Fin (P.prime e.val.bits)

instance monitorRow_nonempty (P : SitePlan) (D : Finset Link) : Nonempty (P.MonitorRow D) :=
  ⟨fun e ↦ ⟨0, (P.isPrime e.val.bits).pos⟩⟩

def replaceRow (P : SitePlan) (t a : ℕ) (D : Finset Link) (r : P.Row (P.addrAt t a))
    (u : P.MonitorRow D) : P.Row (P.addrAt t a) :=
  fun e ↦ if h : e.val ∈ D then u ⟨e, h⟩ else r e

/-- Tests still required of the frozen coordinates. Inactive links, even those named
in `D`, always use zero offset as in `PassAt`. -/
def FrozenPass (P : SitePlan) (t a : ℕ) (D : Finset Link) (r : P.Row (P.addrAt t a)) : Prop :=
  ∀ e : (P.layout t).links, e.val ∉ D ∩ P.active t →
    P.LinkPass t a e (if e.val ∈ P.active t then (r e).val else 0)

private theorem passAt_replace_iff (P : SitePlan) (t a : ℕ) (D : Finset Link)
    (r : P.Row (P.addrAt t a)) (u : P.MonitorRow D) :
    P.PassAt t a (P.replaceRow t a D r u) ↔ P.FrozenPass t a D r ∧
      ∀ e : D, e.val ∈ P.activeLinks t → P.LinkPass t a e (u e).val := by
  change (∀ e : (P.layout t).links, P.LinkPass t a e
    (if e.val ∈ P.active t then (P.replaceRow t a D r u e).val else 0)) ↔ _
  constructor
  · intro H
    constructor
    · intro e he
      by_cases ha : e.val ∈ P.active t
      · have hg : e.val ∉ D := fun h ↦ he (mem_inter.mpr ⟨h, ha⟩)
        simpa only [if_pos ha, replaceRow, dif_neg hg] using H e
      · simpa only [if_neg ha] using H e
    · intro e he
      obtain ⟨hl, ha⟩ := mem_inter.mp he
      simpa only [if_pos ha, replaceRow, dif_pos e.2] using H ⟨e, hl⟩
  · rintro ⟨hf, hv⟩ e
    by_cases ha : e.val ∈ P.active t
    · by_cases hg : e.val ∈ D
      · simpa only [if_pos ha, replaceRow, dif_pos hg] using hv ⟨e, hg⟩ (mem_inter.mpr ⟨e.2, ha⟩)
      · simpa only [if_pos ha, replaceRow, dif_neg hg] using hf e (fun h ↦ hg (mem_inter.mp h).1)
    · simpa only [if_neg ha] using hf e (fun h ↦ ha (mem_inter.mp h).2)

/-- Exact partial row mean, for **each** frozen assignment. Neither `D ⊆ active` nor
`D ⊆ links` is needed. Nonvanishing is required only on the refreshed active physical
links; the denominators on the frozen links need not be units. -/
theorem integral_gateAt_replace (P : SitePlan) (t a : ℕ) (D : Finset Link)
    (r : P.Row (P.addrAt t a)) (hd : P.DenomsNonzero t a (D ∩ P.activeLinks t)) :
    (∫ u : P.MonitorRow D, P.gateAt t a (P.replaceRow t a D r u) ∂uniformOn Set.univ) =
      (if P.FrozenPass t a D r then 1 else 0) * (P.primeProduct (D ∩ P.activeLinks t))⁻¹ := by
  by_cases hf : P.FrozenPass t a D r
  · simp only [if_pos hf, one_mul]
    calc
      _ = ∫ u : P.MonitorRow D, if ∀ e : D, e.val ∈ P.activeLinks t → P.LinkPass t a e (u e).val
          then (1 : ℝ) else 0 ∂uniformOn Set.univ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun u ↦ by simp only [gateAt, passAt_replace_iff, hf, true_and]
      _ = _ := integral_tested D (P.activeLinks t) (fun e ↦ P.prime e.bits)
        (fun e ↦ (P.isPrime e.bits).pos) (fun e z ↦ P.LinkPass t a e z.val)
        (fun e he ↦ existsUnique_link_shift (P.isPrime e.bits) (hd e he))
  · simp [gateAt, passAt_replace_iff, hf]

/-- The normalized deterministic mask left after paying for every physical prime. -/
def normalizedMask (P : SitePlan) (t a : ℕ) : ℝ :=
  P.inactiveMask t a * P.primeProduct (P.inactiveLinks t)

theorem normalizedMask_nonneg (P : SitePlan) (t a : ℕ) : 0 ≤ P.normalizedMask t a := by
  unfold normalizedMask inactiveMask
  split_ifs <;> simp [le_of_lt (P.primeProduct_pos _)]

/-- Strictly round to the next macro boundary, including when `a` is already aligned. -/
def roundedWeight (P : SitePlan) (t a : ℕ) : ℝ :=
  E66Weight.w ((P.idx t a + 1) * (P.layout t).period)

/-- Local price equation. `SitePlan.chance` takes values in `[0,1]`; we do not require
an infeasible global price prescription at small sites. -/
def PriceAt (P : SitePlan) (t a : ℕ) : Prop :=
  (P.chance t (P.idx t a) : ℝ) = P.roundedWeight t a * P.primeProduct (P.layout t).links

theorem priceAt_era_iff (P : SitePlan) (a : ℕ) : P.PriceAt (P.era a) a ↔
    P.price a = E66Weight.w ((P.idx (P.era a) a + 1) * (P.layout (P.era a)).period) *
      ∏ e ∈ (P.layout (P.era a)).links, (P.prime e.bits : ℝ) := Iff.rfl

/-- Real-valued price prescribed at macro `(t,j)`, before imposing the `[0,1]` bound. -/
def macroPrice (P : SitePlan) (t j : ℕ) : ℝ :=
  E66Weight.w ((j+1) * (P.layout t).period) * P.primeProduct (P.layout t).links

/-- An actual plan implementing the price prescription on every feasible macro. This
changes only `chance`, leaving the literal row law, shifts, and `PassAt` unchanged. -/
def withModelPrices (P : SitePlan) : SitePlan :=
  { P with chance := fun t j ↦ ⟨min (P.macroPrice t j) 1,
      le_min (mul_nonneg (E66Weight.w_pos _).le (P.primeProduct_pos _).le) zero_le_one, min_le_right ..⟩ }

theorem withModelPrices_priceAt (P : SitePlan) {t a : ℕ} (h : P.macroPrice t (P.idx t a) ≤ 1) :
    P.withModelPrices.PriceAt t a := min_eq_left h

@[simp] theorem withModelPrices_price (P : SitePlan) (a : ℕ) :
    P.withModelPrices.price a = min (P.macroPrice (P.era a) (P.idx (P.era a) a)) 1 := rfl

theorem primeProduct_split (P : SitePlan) (t : ℕ) :
    P.primeProduct (P.activeLinks t) * P.primeProduct (P.inactiveLinks t) = P.primeProduct (P.layout t).links :=
  prod_inter_mul_prod_sdiff ..

/-- For the prescribed real weight, the cancellation needs no probability-valued price hypothesis. -/
theorem integral_macroPrice_mul_gateAt (P : SitePlan) (t a : ℕ) (hd : P.DenomsNonzero t a (P.activeLinks t)) :
    (∫ r, P.macroPrice t (P.idx t a) * P.gateAt t a r ∂P.rowLaw (P.addrAt t a)) =
      P.roundedWeight t a * P.normalizedMask t a := by
  change (∫ r, (P.roundedWeight t a * P.primeProduct (P.layout t).links) * P.gateAt t a r ∂_) = _
  rw [integral_const_mul, P.integral_gateAt t a hd, ← P.primeProduct_split, normalizedMask]
  field_simp [(P.primeProduct_pos _).ne']

/-- One-site priced row mean: all and only the active-prime factors cancel. -/
theorem integral_priced_rowAt (P : SitePlan) (t a : ℕ) (hd : P.DenomsNonzero t a (P.activeLinks t))
    (hp : P.PriceAt t a) :
    (∫ r, (P.chance t (P.idx t a) : ℝ) * P.gateAt t a r ∂P.rowLaw (P.addrAt t a)) =
      P.roundedWeight t a * P.normalizedMask t a := by
  rw [show _ = _ from hp]
  exact P.integral_macroPrice_mul_gateAt t a hd

/-- The literal price and gate from `E66GateBase`. -/
theorem integral_price_mul_gate (P : SitePlan) (a : ℕ)
    (hd : P.DenomsNonzero (P.era a) a (P.activeLinks (P.era a))) (hp : P.PriceAt (P.era a) a) :
    (∫ r, P.price a * P.gate a r ∂P.rowLaw (P.addr a)) =
      P.roundedWeight (P.era a) a * P.normalizedMask (P.era a) a :=
  P.integral_priced_rowAt (P.era a) a hd hp

/-- Priced gate pulled back to the single master shift table. -/
def pricedGateAt (P : SitePlan) (t a : ℕ) (x : P.Master) : ℝ :=
  (P.chance t (P.idx t a) : ℝ) * P.gateAt t a (x (P.addrAt t a))

@[simp] theorem pricedGateAt_era (P : SitePlan) (a : ℕ) (x : P.Master) :
    P.pricedGateAt (P.era a) a x = P.price a * P.gate a (x (P.addr a)) := rfl

@[fun_prop] theorem measurable_pricedGateAt (P : SitePlan) (t a : ℕ) : Measurable (P.pricedGateAt t a) :=
  (measurable_of_finite (fun r : P.Row (P.addrAt t a) ↦ (P.chance t (P.idx t a) : ℝ) * P.gateAt t a r)).comp
    (measurable_pi_apply (P.addrAt t a))

theorem pricedGateAt_mem_Icc (P : SitePlan) (t a : ℕ) (x : P.Master) : P.pricedGateAt t a x ∈ Set.Icc 0 1 := by
  by_cases h : P.PassAt t a (x (P.addrAt t a))
  · simpa only [pricedGateAt, gateAt, if_pos h, mul_one] using (P.chance t (P.idx t a)).property
  · simp [pricedGateAt, gateAt, h]

theorem integrable_pricedGateAt_pair (P : SitePlan) (s t a b : ℕ) :
    Integrable (fun x ↦ P.pricedGateAt s a x * P.pricedGateAt t b x) P.tableLaw := by
  apply Integrable.of_mem_Icc 0 1 ((P.measurable_pricedGateAt s a).mul (P.measurable_pricedGateAt t b)).aemeasurable
  refine ae_of_all _ fun x ↦ ?_
  have h₀ := P.pricedGateAt_mem_Icc s a x
  have h₁ := P.pricedGateAt_mem_Icc t b x
  exact ⟨mul_nonneg h₀.1 h₁.1, (mul_le_of_le_one_right h₀.1 h₁.2).trans h₀.2⟩

theorem integral_pricedGateAt (P : SitePlan) (t a : ℕ) (hd : P.DenomsNonzero t a (P.activeLinks t))
    (hp : P.PriceAt t a) :
    (∫ x, P.pricedGateAt t a x ∂P.tableLaw) = P.roundedWeight t a * P.normalizedMask t a :=
  ((measurePreserving_eval_infinitePi P.rowLaw (P.addrAt t a)).hasLaw.integral_comp
    (f := fun r ↦ (P.chance t (P.idx t a) : ℝ) * P.gateAt t a r) (measurable_of_finite _).aestronglyMeasurable).trans
      (P.integral_priced_rowAt t a hd hp)

/-- The rows read at two distinct addresses of the same master table have product law. -/
theorem measurePreserving_rowPair (P : SitePlan) {d e : Address} (h : d ≠ e) :
    MeasurePreserving (fun x : P.Master ↦ (x d, x e)) P.tableLaw ((P.rowLaw d).prod (P.rowLaw e)) :=
  ⟨(measurable_pi_apply d).prodMk (measurable_pi_apply e), Measure.infinitePi_map_eval_prod h⟩

/-- Distinct `(era, macro, tag)` addresses suffice, even in the same era or macro. -/
theorem integral_pricedGateAt_pair (P : SitePlan) {s t a b : ℕ} (h : P.addrAt s a ≠ P.addrAt t b)
    (ha : P.DenomsNonzero s a (P.activeLinks s)) (hb : P.DenomsNonzero t b (P.activeLinks t))
    (hpa : P.PriceAt s a) (hpb : P.PriceAt t b) :
    (∫ x, P.pricedGateAt s a x * P.pricedGateAt t b x ∂P.tableLaw) =
      (P.normalizedMask s a * P.normalizedMask t b) * (P.roundedWeight s a * P.roundedWeight t b) := by
  let f (r : P.Row (P.addrAt s a)) := (P.chance s (P.idx s a) : ℝ) * P.gateAt s a r
  let g (r : P.Row (P.addrAt t b)) := (P.chance t (P.idx t b) : ℝ) * P.gateAt t b r
  calc
    _ = ∫ r, f r.1 * g r.2 ∂(P.rowLaw (P.addrAt s a)).prod (P.rowLaw (P.addrAt t b)) :=
      (P.measurePreserving_rowPair h).hasLaw.integral_comp (f := fun r ↦ f r.1 * g r.2)
        (measurable_of_finite _).aestronglyMeasurable
    _ = _ := by rw [integral_prod_mul, P.integral_priced_rowAt s a ha hpa, P.integral_priced_rowAt t b hb hpb]; ring

/-- Actual-era pair formula, in terms of the original `price`, `gate`, and `addr`. -/
theorem integral_price_gate_pair (P : SitePlan) {a b : ℕ} (h : P.addr a ≠ P.addr b)
    (ha : P.DenomsNonzero (P.era a) a (P.activeLinks (P.era a)))
    (hb : P.DenomsNonzero (P.era b) b (P.activeLinks (P.era b)))
    (hpa : P.PriceAt (P.era a) a) (hpb : P.PriceAt (P.era b) b) :
    (∫ x, (P.price a * P.gate a (x (P.addr a))) * (P.price b * P.gate b (x (P.addr b))) ∂P.tableLaw) =
      (P.normalizedMask (P.era a) a * P.normalizedMask (P.era b) b) *
        (P.roundedWeight (P.era a) a * P.roundedWeight (P.era b) b) :=
  P.integral_pricedGateAt_pair h ha hb hpa hpb

/-- Expected sum on **any** deterministic finite family of pairs. The pairs may share
addresses across different summands. All assumptions are local to the selected sites. -/
theorem integral_sum_pricedGateAt_pair (P : SitePlan) {ι : Type*} (S : Finset ι) (s t a b : ι → ℕ)
    (h : ∀ i ∈ S, P.addrAt (s i) (a i) ≠ P.addrAt (t i) (b i))
    (ha : ∀ i ∈ S, P.DenomsNonzero (s i) (a i) (P.activeLinks (s i)))
    (hb : ∀ i ∈ S, P.DenomsNonzero (t i) (b i) (P.activeLinks (t i)))
    (hpa : ∀ i ∈ S, P.PriceAt (s i) (a i)) (hpb : ∀ i ∈ S, P.PriceAt (t i) (b i)) :
    (∫ x, ∑ i ∈ S, P.pricedGateAt (s i) (a i) x * P.pricedGateAt (t i) (b i) x ∂P.tableLaw) =
      ∑ i ∈ S, (P.normalizedMask (s i) (a i) * P.normalizedMask (t i) (b i)) *
        (P.roundedWeight (s i) (a i) * P.roundedWeight (t i) (b i)) := by
  rw [integral_finsetSum S]
  · exact sum_congr rfl fun i hi ↦ P.integral_pricedGateAt_pair (h i hi) (ha i hi) (hb i hi) (hpa i hi) (hpb i hi)
  · exact fun i _ ↦ P.integrable_pricedGateAt_pair (s i) (t i) (a i) (b i)

/-- Antidiagonal specialization; `S` may, for example, select just the smaller endpoints. -/
theorem integral_sum_price_gate (P : SitePlan) (S : Finset ℕ) (n : ℕ)
    (h : ∀ a ∈ S, P.addr a ≠ P.addr (n-a))
    (ha : ∀ a ∈ S, P.DenomsNonzero (P.era a) a (P.activeLinks (P.era a)))
    (hb : ∀ a ∈ S, P.DenomsNonzero (P.era (n-a)) (n-a) (P.activeLinks (P.era (n-a))))
    (hpa : ∀ a ∈ S, P.PriceAt (P.era a) a) (hpb : ∀ a ∈ S, P.PriceAt (P.era (n-a)) (n-a)) :
    (∫ x, ∑ a ∈ S, (P.price a * P.gate a (x (P.addr a))) *
        (P.price (n-a) * P.gate (n-a) (x (P.addr (n-a)))) ∂P.tableLaw) =
      ∑ a ∈ S, (P.normalizedMask (P.era a) a * P.normalizedMask (P.era (n-a)) (n-a)) *
        (P.roundedWeight (P.era a) a * P.roundedWeight (P.era (n-a)) (n-a)) :=
  P.integral_sum_pricedGateAt_pair S P.era (fun a ↦ P.era (n-a)) id (n-·) h ha hb hpa hpb

/-- Factorized version for counting the inactive residue table link-by-link. -/
theorem normalizedMask_eq_prod (P : SitePlan) (t a : ℕ) :
    P.normalizedMask t a = ∏ e ∈ P.inactiveLinks t,
      if P.LinkPass t a e 0 then (P.prime e.bits : ℝ) else 0 := by
  rw [prod_ite_zero]
  unfold normalizedMask inactiveMask InactivePass primeProduct
  by_cases h : ∀ e ∈ P.inactiveLinks t, P.LinkPass t a e 0
  · simp only [if_pos h, one_mul]
  · simp only [if_neg h, zero_mul]

/-- Mild fit hypothesis: only slots on **inactive** physical links need fit below the period. -/
def InactiveSlotsFit (P : SitePlan) (t : ℕ) : Prop :=
  ∀ e ∈ P.inactiveLinks t, e.xs.stop ≤ 2 * (P.layout t).half ∧ e.ys.stop ≤ 2 * (P.layout t).half

theorem inactiveSlotsFit_of_regular (P : SitePlan) (t : ℕ) (hr : (P.layout t).Regular) : P.InactiveSlotsFit t := by
  intro e he
  have hl := (mem_sdiff.mp he).1
  have hx := (hr.xpos.1 e.xs (mem_image_of_mem Link.xs hl)).2.2
  exact ⟨by omega, (hr.ypos.1 e.ys (mem_image_of_mem Link.ys hl)).2.2⟩

/-- `q` is any common multiple of this tag modulus and the inactive digit periods. -/
def MaskDivides (P : SitePlan) (t q : ℕ) : Prop := P.tagMod t ∣ q ∧
  ∀ e ∈ P.inactiveLinks t, 2^e.xs.stop ∣ q ∧ 2^e.ys.stop ∣ q

theorem maskDivides_of_slotsFit (P : SitePlan) {t q : ℕ} (ht : P.tagMod t ∣ q)
    (hs : P.InactiveSlotsFit t) (hQ : (P.layout t).period ∣ q) : P.MaskDivides t q :=
  ⟨ht, fun e he ↦ ⟨(Nat.pow_dvd_pow 2 (hs e he).1).trans hQ, (Nat.pow_dvd_pow 2 (hs e he).2).trans hQ⟩⟩

private theorem periodic_dvd {α : Type*} {f : ℕ → α} {p q : ℕ} (h : Function.Periodic f p) (hpq : p ∣ q) :
    Function.Periodic f q := by
  obtain ⟨k, rfl⟩ := hpq
  rw [Nat.mul_comm p k]
  exact h.nat_mul k

private theorem periodic_slot (s : Slot) : Function.Periodic s.value (2^s.stop) := by
  intro a
  simp [Slot.value, Slot.radix, Slot.stop, pow_add, Nat.add_mul_div_left]

theorem inactiveMask_periodic_of_dvd (P : SitePlan) {t q : ℕ} (h : P.MaskDivides t q) :
    Function.Periodic (P.inactiveMask t) q := by
  intro a
  have ht : P.tag t (a+q) = P.tag t a :=
    periodic_dvd (show Function.Periodic (P.tag t) (P.tagMod t) from fun b ↦ Nat.add_mod_right b _) h.1 a
  have he (e : Link) (hm : e ∈ P.inactiveLinks t) : P.LinkPass t (a+q) e 0 ↔ P.LinkPass t a e 0 := by
    rw [LinkPass, LinkPass, ht]
    simp only [Native.dat, periodic_dvd (periodic_slot e.xs) (h.2 e hm).1 a,
      periodic_dvd (periodic_slot e.ys) (h.2 e hm).2 a]
  have hi : P.InactivePass t (a+q) ↔ P.InactivePass t a :=
    ⟨fun H e hm ↦ (he e hm).mp (H e hm), fun H e hm ↦ (he e hm).mpr (H e hm)⟩
  simp only [inactiveMask, hi]

theorem normalizedMask_periodic_of_dvd (P : SitePlan) {t q : ℕ} (h : P.MaskDivides t q) :
    Function.Periodic (P.normalizedMask t) q :=
  fun a ↦ congrArg (· * P.primeProduct (P.inactiveLinks t)) (P.inactiveMask_periodic_of_dvd h a)

theorem inactiveMask_periodic (P : SitePlan) (t : ℕ) (ht : P.tagMod t ∣ (P.layout t).period)
    (hs : P.InactiveSlotsFit t) : Function.Periodic (P.inactiveMask t) (P.layout t).period :=
  P.inactiveMask_periodic_of_dvd (P.maskDivides_of_slotsFit ht hs dvd_rfl)

/-- The promised native layout period. No restriction at all on volatile table entries. -/
theorem normalizedMask_periodic (P : SitePlan) (t : ℕ) (ht : P.tagMod t ∣ (P.layout t).period)
    (hs : P.InactiveSlotsFit t) : Function.Periodic (P.normalizedMask t) (P.layout t).period :=
  P.normalizedMask_periodic_of_dvd (P.maskDivides_of_slotsFit ht hs dvd_rfl)

/-- Direct transfer of a single reflected residue sum to the cut-block certificate of
`E66Window`. The natural subtraction `n-a` is only used on the relevant interval. -/
theorem massOn_normalizedMasks (P : SitePlan) {s t q L U n : ℕ} {δ : ℝ} (hq : 0 < q) (hU : U ≤ n+1)
    (hs : P.MaskDivides s q) (ht : P.MaskDivides t q)
    (hm : (∑ r ∈ range q, P.normalizedMask s r * P.normalizedMask t (n-r)) ∈
      Set.Icc ((1-δ)*q) ((1+δ)*q)) :
    E66Window.MassOn q L U δ (fun a ↦ P.normalizedMask s a * P.normalizedMask t (n-a)) :=
  E66Window.massOn_reflected hq hU (P.normalizedMask_periodic_of_dvd hs) (P.normalizedMask_periodic_of_dvd ht)
    (P.normalizedMask_nonneg s) (P.normalizedMask_nonneg t) hm

/-- Sum the realized two-row contributions over a fixed-era interval of the antidiagonal. -/
def windowScore (P : SitePlan) (s t n L U : ℕ) (x : P.Master) : ℝ :=
  ∑ a ∈ Ico L U, P.pricedGateAt s a x * P.pricedGateAt t (n-a) x

@[fun_prop] theorem measurable_windowScore (P : SitePlan) (s t n L U : ℕ) :
    Measurable (P.windowScore s t n L U) :=
  Finset.measurable_fun_sum _ fun a _ ↦ (P.measurable_pricedGateAt s a).mul (P.measurable_pricedGateAt t (n-a))

/-- The actual `Host.mass` on the realized pool restricted to deterministic, strictly
ordered candidates. Shift-table gates are evaluated on their actual rows. -/
theorem poolMass_inter_eq (P : SitePlan) (n : ℕ) (S : Finset ℕ) (ho : ∀ a ∈ S, a < n-a) (x : P.Master) :
    (P.host (P.shift x)).mass n (S ∩ (P.host (P.shift x)).pool n) =
      ∑ a ∈ S, P.pricedGateAt (P.era a) a x * P.pricedGateAt (P.era (n-a)) (n-a) x := by
  unfold E66Certificate.Host.mass
  rw [← filter_mem_eq_inter, sum_filter]
  apply sum_congr rfl
  intro a ha
  have hO := ho a ha
  have hN : a < n+1 := by omega
  by_cases hA : P.PassAt (P.era a) a (x (P.addr a)) <;>
    by_cases hB : P.PassAt (P.era (n-a)) (n-a) (x (P.addr (n-a))) <;>
    simp [E66Certificate.Host.pool, host, hO, hN, gate, hA, hB]

/-- On a strictly ordered interval where the two actual eras are `s,t`, `windowScore`
is the restricted realized pool mass, not just a model for it. -/
theorem poolMass_window_eq (P : SitePlan) (s t n L U : ℕ) (ho : ∀ a ∈ Ico L U, a < n-a)
    (he : ∀ a ∈ Ico L U, P.era a = s ∧ P.era (n-a) = t) (x : P.Master) :
    (P.host (P.shift x)).mass n (Ico L U ∩ (P.host (P.shift x)).pool n) = P.windowScore s t n L U x := by
  rw [P.poolMass_inter_eq n _ ho, windowScore]
  exact sum_congr rfl fun a ha ↦ by rw [(he a ha).1, (he a ha).2]

theorem measurable_poolMass_window (P : SitePlan) (s t n L U : ℕ) (ho : ∀ a ∈ Ico L U, a < n-a)
    (he : ∀ a ∈ Ico L U, P.era a = s ∧ P.era (n-a) = t) :
    Measurable (fun x ↦ (P.host (P.shift x)).mass n (Ico L U ∩ (P.host (P.shift x)).pool n)) := by
  simp_rw [P.poolMass_window_eq s t n L U ho he]
  exact P.measurable_windowScore s t n L U

section Window
variable (P : SitePlan) (s t n L U : ℕ)
variable (haddr : ∀ a ∈ Ico L U, P.addrAt s a ≠ P.addrAt t (n-a))
  (h₀ : ∀ a ∈ Ico L U, P.DenomsNonzero s a (P.activeLinks s))
  (h₁ : ∀ a ∈ Ico L U, P.DenomsNonzero t (n-a) (P.activeLinks t))
  (hp₀ : ∀ a ∈ Ico L U, P.PriceAt s a) (hp₁ : ∀ a ∈ Ico L U, P.PriceAt t (n-a))
include haddr h₀ h₁ hp₀ hp₁

/-- Exact expected near mass in the precise `E66Window` rounded-weight functional. -/
theorem integral_windowScore :
    (∫ x, P.windowScore s t n L U x ∂P.tableLaw) =
      ∑ a ∈ Ico L U, (P.normalizedMask s a * P.normalizedMask t (n-a)) *
        E66Window.pairWeight n (E66Window.nextGrid (P.layout s).period) (E66Window.nextGrid (P.layout t).period) a :=
  P.integral_sum_pricedGateAt_pair (Ico L U) (fun _ ↦ s) (fun _ ↦ t) id (n-·) haddr h₀ h₁ hp₀ hp₁

theorem integral_poolMass_window (ho : ∀ a ∈ Ico L U, a < n-a)
    (he : ∀ a ∈ Ico L U, P.era a = s ∧ P.era (n-a) = t) :
    (∫ x, (P.host (P.shift x)).mass n (Ico L U ∩ (P.host (P.shift x)).pool n) ∂P.tableLaw) =
      ∑ a ∈ Ico L U, (P.normalizedMask s a * P.normalizedMask t (n-a)) *
        E66Window.pairWeight n (E66Window.nextGrid (P.layout s).period) (E66Window.nextGrid (P.layout t).period) a := by
  simp_rw [P.poolMass_window_eq s t n L U ho he]
  exact P.integral_windowScore s t n L U haddr h₀ h₁ hp₀ hp₁

/-- A single-period mass check gives the quantitative comparison of the **expected
realized score** with the unmasked and unrounded model. The mass check is not
asserted automatically: the deterministic inactive links can have nontrivial correlation. -/
theorem integral_windowScore_estimate_buffer {q H : ℕ} {B δ : ℝ} (hB : 0 < B) (hq : 0 < q)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hLU : L < U) (hL : H ≤ L) (hU : U+H ≤ n+1) (hbuf : B*q ≤ (H:ℝ)+1)
    (hQs : (P.layout s).period ≤ q) (hQt : (P.layout t).period ≤ q) (hs : P.MaskDivides s q) (ht : P.MaskDivides t q)
    (hm : (∑ r ∈ range q, P.normalizedMask s r * P.normalizedMask t (n-r)) ∈ Set.Icc ((1-δ)*q) ((1+δ)*q)) :
    |(∫ x, P.windowScore s t n L U x ∂P.tableLaw) - ∑ a ∈ Ico L U, E66Weight.w a * E66Weight.w (n-a)| /
        E66Weight.logShift n ≤ Real.pi * δ + (5 * Real.pi + 4) / B := by
  rw [P.integral_windowScore s t n L U haddr h₀ h₁ hp₀ hp₁]
  exact E66Window.nextGrid_estimate_buffer hB hq hδ hδ₁ hLU hL hU hbuf (P.layout s).period_pos
    (P.layout t).period_pos hQs hQt (fun a _ ↦ mul_nonneg (P.normalizedMask_nonneg s a) (P.normalizedMask_nonneg t _))
    (P.massOn_normalizedMasks hq (by omega) hs ht hm)

end Window

end SitePlan
end E66Layout
