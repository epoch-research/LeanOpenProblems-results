import Mathlib

/-!
# Description cost of a sampled mesoscopic dictionary

A description records a vertex *and its label* at each sampled position on each axis,
then **one** rank for the whole template. The decoder is arbitrary. Counting all such
inputs (including repeats, inconsistent choices at repeats, and bad grids) bounds the
cardinality of its image; in particular this count is independent of the point for which
a good, bias-preserving grid was chosen.
-/

namespace Erdos970.Grid4

open Finset Filter Asymptotics
open scoped BigOperators

noncomputable section

universe u v w z

/-! ## Vertex and trial alphabets -/

/-- A cell of positive integers with real upper endpoint `U`. Using `Ioc` avoids
charging a spurious extra vertex for zero. -/
theorem natCell_card_le_floor (S : Finset ℕ) {U : ℝ}
    (hS : ∀ p ∈ S, 0 < p ∧ (p : ℝ) ≤ U) : S.card ≤ ⌊U⌋₊ := by
  have hs : S ⊆ Ioc 0 ⌊U⌋₊ := fun p hp ↦ mem_Ioc.mpr ⟨(hS p hp).1, Nat.le_floor (hS p hp).2⟩
  simpa using card_le_card hs

/-- In particular no prime-counting estimate is needed for the description cost. -/
theorem primeCell_card_le_exp (S : Finset ℕ) {u : ℝ}
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Real.exp u) :
    (Fintype.card S : ℝ) ≤ Real.exp u := by
  rw [Fintype.card_coe]
  have h := natCell_card_le_floor S (fun p hp ↦ ⟨(hS p hp).1.pos, (hS p hp).2⟩)
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.exp_pos u).le)

/-- Counting pairs with a dependent alphabet. The hypotheses concern the *whole*
index set and all its fibres, not just the labels realized in some particular trial. -/
theorem sigma_card_le_exp {R : Type*} [Fintype R] (T : R → Type*) [∀ r, Fintype (T r)]
    {x y : ℝ} (hR : (Fintype.card R : ℝ) ≤ Real.exp x)
    (hT : ∀ r, (Fintype.card (T r) : ℝ) ≤ Real.exp y) :
    (Fintype.card (Sigma T) : ℝ) ≤ Real.exp (x + y) := by
  rw [Fintype.card_sigma, Nat.cast_sum, Real.exp_add]
  calc
    _ ≤ ∑ _ : R, Real.exp y := sum_le_sum fun r _ ↦ hT r
    _ = (Fintype.card R : ℝ) * Real.exp y := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le

/-- All `(r,c)` tests in an `r`-cell, including the zero digit, under the `.51Y`
size and modulus bounds. Use `sigma_card_le_exp` for other trial alphabets. -/
theorem trialPairs_card_le_exp {R : Type*} [Fintype R] (r : R → ℕ) [∀ i, NeZero (r i)]
    {Y : ℝ} (hR : (Fintype.card R : ℝ) ≤ Real.exp (51 / 100 * Y))
    (hr : ∀ i, (r i : ℝ) ≤ Real.exp (51 / 100 * Y)) :
    (Fintype.card (Σ i, ZMod (r i)) : ℝ) ≤ Real.exp (102 / 100 * Y) := by
  convert sigma_card_le_exp (fun i ↦ ZMod (r i)) hR (fun i ↦ by simpa using hr i) using 2; ring

/-- Discarding the zero trial, as in the simultaneous grid estimate, costs no more. -/
theorem nonzeroTrialPairs_card_le_exp {R : Type*} [Fintype R] (r : R → ℕ) [∀ i, NeZero (r i)]
    {Y : ℝ} (hR : (Fintype.card R : ℝ) ≤ Real.exp (51 / 100 * Y))
    (hr : ∀ i, (r i : ℝ) ≤ Real.exp (51 / 100 * Y)) :
    (Fintype.card (Σ i, {c : ZMod (r i) // c ≠ 0}) : ℝ) ≤ Real.exp (102 / 100 * Y) := by
  apply le_trans _ (trialPairs_card_le_exp r hR hr)
  apply Nat.cast_le.mpr
  simp only [Fintype.card_sigma]
  exact sum_le_sum fun i _ ↦ Fintype.card_subtype_le _

/-! ## Finite dictionary over all samples, labels and ranks -/

/-- All ordered draws with replacement, carrying one dependent label for each draw. -/
abbrev DescriptionWord {ι : Type u} (n : ℕ) (X : ι → Type v) (V : (a : ι) → X a → Type w) :=
  (a : ι) → Fin n → Σ p : X a, V a p

/-- One shared rank, not a separate rank per trial or per sampled vertex. -/
abbrev DescriptionCode {ι : Type u} (n B : ℕ) (X : ι → Type v) (V : (a : ι) → X a → Type w) :=
  DescriptionWord n X V × Fin B

section Finite

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {n B : ℕ}
variable {X : ι → Type v} {V : (a : ι) → X a → Type w}
variable [∀ a, Fintype (X a)] [∀ a p, Fintype (V a p)]
variable {W : Type z} [DecidableEq W]

/-- Exact count before specifying a decoder. Empty axes/alphabets and `n = 0` are allowed. -/
theorem descriptionWord_card (n : ℕ) (X : ι → Type v) (V : (a : ι) → X a → Type w)
    [∀ a, Fintype (X a)] [∀ a p, Fintype (V a p)] :
    Fintype.card (DescriptionWord n X V) = ∏ a, (∑ p : X a, Fintype.card (V a p)) ^ n := by
  unfold DescriptionWord
  rw [Fintype.card_pi]
  simp only [Fintype.card_pi_const, Fintype.card_sigma]

/-- The rank factor multiplies the exact word count. -/
theorem descriptionCode_card (n B : ℕ) (X : ι → Type v) (V : (a : ι) → X a → Type w)
    [∀ a, Fintype (X a)] [∀ a p, Fintype (V a p)] :
    Fintype.card (DescriptionCode n B X V) = Fintype.card (DescriptionWord n X V) * B := by
  simp only [DescriptionCode, Fintype.card_prod, Fintype.card_fin]

/-- Finite `exp(O_s(nY))` with explicit coefficient `(C₁+C₂) * card ι`. -/
theorem descriptionWord_card_le_exp (n : ℕ) {C₁ C₂ Y : ℝ}
    (hX : ∀ a, (Fintype.card (X a) : ℝ) ≤ Real.exp (C₁ * Y))
    (hV : ∀ a p, (Fintype.card (V a p) : ℝ) ≤ Real.exp (C₂ * Y)) :
    (Fintype.card (DescriptionWord n X V) : ℝ) ≤
      Real.exp (((C₁ + C₂) * Fintype.card ι) * (n * Y)) := by
  unfold DescriptionWord
  rw [Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_pi_const, Nat.cast_pow]
  calc
    _ ≤ ∏ _ : ι, Real.exp (C₁ * Y + C₂ * Y) ^ n := prod_le_prod (fun _ _ ↦ by positivity)
      fun a _ ↦ pow_le_pow_left₀ (by positivity) (sigma_card_le_exp (V a) (hX a) (hV a)) n
    _ = _ := by simp only [prod_const, card_univ, ← Real.exp_nat_mul]; congr 1; ring

/-- Specialization to physical residue labels in prime cells with upper log endpoint `.45Y`.
The `NeZero` instances can be obtained from the primes' `ne_zero`. -/
theorem primeDescriptionWord_card_le_exp (n : ℕ) (S : ι → Finset ℕ)
    [∀ a (p : S a), NeZero (p : ℕ)] {Y : ℝ}
    (hS : ∀ a, ∀ p ∈ S a, p.Prime ∧ (p : ℝ) ≤ Real.exp (45 / 100 * Y)) :
    (Fintype.card (DescriptionWord n (fun a ↦ ↥(S a)) (fun _ p ↦ ZMod (p : ℕ))) : ℝ) ≤
      Real.exp ((90 / 100 * Fintype.card ι) * (n * Y)) := by
  have h := descriptionWord_card_le_exp (X := fun a ↦ ↥(S a)) (V := fun _ p ↦ ZMod (p : ℕ))
    (C₁ := 45 / 100) (C₂ := 45 / 100) n (fun a ↦ primeCell_card_le_exp _ (hS a))
    (fun a p ↦ by simpa only [ZMod.card] using (hS a p p.2).2)
  convert h using 2; ring

/-- Adapter for a decoder taking the sample, its dependent labels and its one rank
as three separate inputs. No typeclass or finiteness assumption is needed for the adapter. -/
def descriptionDecoder
    (f : (x : (a : ι) → Fin n → X a) → ((a : ι) → (j : Fin n) → V a (x a j)) → Fin B → W)
    (c : DescriptionCode n B X V) : W := f (fun a j ↦ (c.1 a j).1) (fun a j ↦ (c.1 a j).2) c.2

/-- The dictionary is the actual `univ.image`, also for decoders to dependent words.
Equality on the codomain may be supplied by `classical`; its finiteness is not needed. -/
def descriptionDictionary (decode : DescriptionCode n B X V → W) : Finset W := univ.image decode

/-- Membership ranges over *all* draws, vertex values and the single rank. -/
theorem mem_descriptionDictionary_iff {decode : DescriptionCode n B X V → W} {w : W} :
    w ∈ descriptionDictionary decode ↔ ∃ (x : (a : ι) → Fin n → X a)
      (v : (a : ι) → (j : Fin n) → V a (x a j)) (b : Fin B),
      decode (fun a j ↦ ⟨x a j, v a j⟩, b) = w := by
  constructor
  · intro h
    obtain ⟨⟨z, b⟩, _, he⟩ := mem_image.mp h
    exact ⟨fun a j ↦ (z a j).1, fun a j ↦ (z a j).2, b, he⟩
  · rintro ⟨x, v, b, he⟩
    exact mem_image.mpr ⟨_, mem_univ _, he⟩

/-- No injectivity, surjectivity, or independence assumptions on decoding. -/
theorem descriptionDictionary_card_le (decode : DescriptionCode n B X V → W) :
    (descriptionDictionary decode).card ≤ Fintype.card (DescriptionCode n B X V) :=
  card_image_le.trans_eq card_univ

/-- Image cardinality charged once per word and rank (even if the decoder uses
default digits on empty trial lists). -/
theorem descriptionDictionary_card_le_mul_exp (decode : DescriptionCode n B X V → W) {C₁ C₂ Y : ℝ}
    (hX : ∀ a, (Fintype.card (X a) : ℝ) ≤ Real.exp (C₁ * Y))
    (hV : ∀ a p, (Fintype.card (V a p) : ℝ) ≤ Real.exp (C₂ * Y)) :
    ((descriptionDictionary decode).card : ℝ) ≤
      B * Real.exp (((C₁ + C₂) * Fintype.card ι) * (n * Y)) := by
  have h := descriptionDictionary_card_le decode
  rw [descriptionCode_card, Nat.mul_comm] at h
  exact (Nat.cast_le.mpr h).trans <| by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (descriptionWord_card_le_exp n hX hV) (Nat.cast_nonneg _)

/-- Union over finitely many further tests/modes, each with its own decoder. -/
theorem descriptionDictionary_biUnion_card_le {I : Type*} (modes : Finset I)
    (decode : I → DescriptionCode n B X V → W) :
    (modes.biUnion (fun i ↦ descriptionDictionary (decode i))).card ≤
      modes.card * Fintype.card (DescriptionCode n B X V) :=
  card_biUnion_le_card_mul _ _ _ fun i _ ↦ descriptionDictionary_card_le (decode i)

end Finite

/-- Optional total rank lookup for a finite trial list, with *fixed* padding. Thus any
word of trial digits may be decoded without a nonempty-list hypothesis at every trial. -/
def descriptionRankAt {T : Type*} [Inhabited T] (t : Finset T) (j : ℕ) : T :=
  if h : j < t.card then (t.equivFin.symm ⟨j, h⟩).val else default

/-- No listed digit is lost by using the padded list of length `B`. -/
theorem exists_descriptionRankAt_eq {T : Type*} [Inhabited T] {t : Finset T} {B : ℕ}
    (hB : t.card ≤ B) {v : T} (hv : v ∈ t) : ∃ j : Fin B, descriptionRankAt t j = v := by
  let i := t.equivFin ⟨v, hv⟩
  refine ⟨i.castLE hB, ?_⟩
  simp only [descriptionRankAt, Fin.val_castLE, i.isLt, dif_pos]
  exact congrArg Subtype.val (t.equivFin.symm_apply_apply ⟨v, hv⟩)

/-! ## The rounded sample size and rank -/

/-- The number of draws *per axis*. In `GridScales4` this is definitionally
`(scaleIndex L)^40`; in particular the floor precedes the 40th power. -/
def descriptionSamples (L : ℝ) : ℕ := ⌊L ^ (1 / 100 : ℝ)⌋₊ ^ 40

theorem descriptionSamples_le {L : ℝ} (hL : 0 ≤ L) :
    (descriptionSamples L : ℝ) ≤ L ^ (40 / 100 : ℝ) := by
  unfold descriptionSamples
  rw [Nat.cast_pow]
  calc
    _ ≤ (L ^ (1 / 100 : ℝ)) ^ (40 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hL _)) _
    _ = _ := by rw [← Real.rpow_mul_natCast hL]; norm_num

/-- Only the upper mesoscopic endpoint is needed to count descriptions. -/
theorem descriptionSamples_mul_le {L Y : ℝ} (hL : 0 < L) (hY : Y ≤ L ^ (8 / 100 : ℝ)) :
    (descriptionSamples L : ℝ) * Y ≤ L ^ (48 / 100 : ℝ) := calc
  _ ≤ (descriptionSamples L : ℝ) * L ^ (8 / 100 : ℝ) :=
    mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _)
  _ ≤ L ^ (40 / 100 : ℝ) * L ^ (8 / 100 : ℝ) :=
    mul_le_mul_of_nonneg_right (descriptionSamples_le hL.le) (Real.rpow_nonneg hL.le _)
  _ = _ := by rw [← Real.rpow_add hL]; norm_num

/-- Exact natural capacity supplied by the Gram floor at threshold `δ/8`, correlation
error `δ²/10000` and `δ = (L^K)⁻¹`. This file needs no Gram estimate as an axiom. -/
def descriptionGramRank (L : ℝ) (K : ℕ) : ℕ :=
  let δ := (L ^ K)⁻¹
  ⌊1 / ((δ / 8) ^ 2 - δ ^ 2 / 10000)⌋₊

theorem descriptionGramRank_eq (L : ℝ) (K : ℕ) :
    descriptionGramRank L K = ⌊(40000 / 621 : ℝ) * L ^ (2 * K)⌋₊ := by
  unfold descriptionGramRank
  dsimp only
  congr 1
  rw [Nat.mul_comm 2 K, pow_mul, div_pow, inv_pow]
  ring_nf
  simp only [inv_inv]

/-- A plain natural power budget, including the Gram constant and the floor. -/
theorem descriptionGramRank_le {L : ℝ} (hL : 65 ≤ L) (K : ℕ) :
    descriptionGramRank L K ≤ ⌊L ^ (2 * K + 1)⌋₊ := by
  rw [descriptionGramRank_eq L K, pow_succ, mul_comm (L ^ (2 * K)) L]
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith : (40000 / 621 : ℝ) ≤ L)
    (pow_nonneg (by linarith) _))

/-! ## Uniform little-o including polynomial multiplicity -/

/-- The worst-case scalar cost at the upper mesoscopic endpoint, with a natural
rank and a natural number of further modes/copies of the dictionary. -/
def descriptionCost (d K : ℕ) (A C H : ℝ) : ℝ :=
  let L := Real.log H
  (⌊A * L ^ d⌋₊ : ℝ) * (⌊L ^ K⌋₊ : ℝ) *
    Real.exp (C * ((descriptionSamples L : ℝ) * L ^ (8 / 100 : ℝ)))

private theorem description_envelope_isLittleO (d : ℕ) (C : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    (fun H : ℝ ↦ Real.exp (C * (Real.log H) ^ (48 / 100 : ℝ)) * (Real.log H) ^ d)
      =o[atTop] (fun H ↦ H ^ κ) := by
  have hsub : ∀ᶠ L : ℝ in atTop, C * L ^ (48 / 100 : ℝ) ≤ κ / 2 * L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_rpow_atTop (by norm_num :
      (0 : ℝ) < 52 / 100)).eventually_ge_atTop (C / (κ / 2))] with L hL h
    calc
      _ ≤ (L ^ (52 / 100 : ℝ) * (κ / 2)) * L ^ (48 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hκ)).mp h) (Real.rpow_nonneg hL.le _)
      _ = κ / 2 * L := by
        rw [mul_comm _ (κ / 2), mul_assoc, ← Real.rpow_add hL]; norm_num
  have hb : (fun H : ℝ ↦ Real.exp (κ / 2 * Real.log H) * (Real.log H) ^ d)
      =o[atTop] (fun H ↦ H ^ κ) := by
    refine ((isLittleO_exp_mul_rpow_of_lt (d : ℝ) (by linarith : κ / 2 < κ)).comp_tendsto
      Real.tendsto_log_atTop).congr' ?_ ?_
    · simp [Function.comp_def]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
      simp [Real.rpow_def_of_pos hH, mul_comm]
  apply IsBigO.trans_isLittleO _ hb
  apply Eventually.isBigO
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually hsub] with H hH h
  have hL := Real.log_nonneg hH
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (pow_nonneg hL _)

/-- The cost with the *actual floors* is `o(H^κ)` for **every** fixed `κ > 0`.
Here `d` is any fixed power for extra copies, `K` any fixed rank exponent. -/
theorem descriptionCost_isLittleO (d K : ℕ) {A C κ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hκ : 0 < κ) :
    descriptionCost d K A C =o[atTop] (fun H : ℝ ↦ H ^ κ) := by
  refine IsBigO.trans_isLittleO ?_ ((description_envelope_isLittleO (d + K) C hκ).const_mul_left A)
  apply Eventually.isBigO
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with H hH
  let L := Real.log H
  have hL : 0 < L := Real.log_pos hH
  unfold descriptionCost
  dsimp only
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (A * L ^ d * L ^ K) * Real.exp (C * L ^ (48 / 100 : ℝ)) := by
      exact mul_le_mul (mul_le_mul (Nat.floor_le (mul_nonneg hA (pow_nonneg hL.le _)))
        (Nat.floor_le (pow_nonneg hL.le _)) (Nat.cast_nonneg _) (mul_nonneg hA (pow_nonneg hL.le _)))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (descriptionSamples_mul_le hL le_rfl) hC))
        (Real.exp_pos _).le (by positivity)
    _ = _ := by dsimp only [L]; rw [pow_add]; ring

/-- Uniform scalar form: the large-`H` threshold does not depend on `Y`, the rank
count `B`, or the code multiplicity `m`. In particular this applies throughout
`L^(3/100) ≤ Y ≤ L^(8/100)`; no lower cutoff on `Y` is needed here. -/
theorem eventually_description_cost (d K : ℕ) {A C κ ε : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, let L := Real.log H
      ∀ Y : ℝ, Y ≤ L ^ (8 / 100 : ℝ) → ∀ m B : ℕ, m ≤ ⌊A * L ^ d⌋₊ → B ≤ ⌊L ^ K⌋₊ →
        (m : ℝ) * B * Real.exp (C * ((descriptionSamples L : ℝ) * Y)) ≤ ε * H ^ κ := by
  filter_upwards [(descriptionCost_isLittleO d K hA hC hκ).def hε, eventually_ge_atTop (0 : ℝ)]
    with H h hH
  dsimp only
  intro Y hY m B hm hB
  calc
    _ ≤ descriptionCost d K A C H := by unfold descriptionCost; dsimp only; gcongr
    _ = ‖descriptionCost d K A C H‖ := (Real.norm_of_nonneg (by unfold descriptionCost; positivity)).symm
    _ ≤ _ := by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hH κ)] using h

/-- A uniform finite budget: `m` copies of the entire code space, for *any*
`Fin s`-indexed family with the indicated alphabet bounds. The types themselves
may be chosen after the scale. `DescriptionBudget.image` applies this to a decoder. -/
structure DescriptionBudget (s n B m : ℕ) (x v U : ℝ) : Prop where
  code : ∀ {X : Fin s → Type u} [∀ a, Fintype (X a)]
    {V : (a : Fin s) → X a → Type v} [∀ a p, Fintype (V a p)],
    (∀ a, (Fintype.card (X a) : ℝ) ≤ x) → (∀ a p, (Fintype.card (V a p) : ℝ) ≤ v) →
    (m : ℝ) * Fintype.card (DescriptionCode n B X V) ≤ U

namespace DescriptionBudget

variable {s n B m : ℕ} {x v₀ U : ℝ} {X : Fin s → Type u} [∀ a, Fintype (X a)]
variable {V : (a : Fin s) → X a → Type v} [∀ a p, Fintype (V a p)] {W : Type w} [DecidableEq W]

/-- Cost of the image, even after multiplication by the entire mode count. -/
theorem image (h : DescriptionBudget.{u,v} s n B m x v₀ U)
    (hX : ∀ a, (Fintype.card (X a) : ℝ) ≤ x) (hV : ∀ a p, (Fintype.card (V a p) : ℝ) ≤ v₀)
    (decode : DescriptionCode n B X V → W) : (m : ℝ) * (descriptionDictionary decode).card ≤ U :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (descriptionDictionary_card_le decode))
    (Nat.cast_nonneg m)).trans (h.code hX hV)

/-- Distinct decoders may be used in different modes; duplicates in the union only help. -/
theorem biUnion {I : Type*} (h : DescriptionBudget.{u,v} s n B m x v₀ U)
    (hX : ∀ a, (Fintype.card (X a) : ℝ) ≤ x) (hV : ∀ a p, (Fintype.card (V a p) : ℝ) ≤ v₀)
    (modes : Finset I) (hm : modes.card ≤ m) (decode : I → DescriptionCode n B X V → W) :
    ((modes.biUnion (fun i ↦ descriptionDictionary (decode i))).card : ℝ) ≤ U := by
  apply le_trans _ (h.code hX hV)
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr ((descriptionDictionary_biUnion_card_le modes decode).trans
    (Nat.mul_le_mul_right _ hm))

end DescriptionBudget

/-- Uniform dictionary bound, with *natural* sample count, rank bound and mode
multiplicity. The coefficient `ε` is arbitrary, i.e. this is a uniform little-o,
not just an eventual `O(H^κ)` bound. Supply `Nat.le_floor` for real input budgets. -/
theorem eventually_description_budget (s d K : ℕ) {C₁ C₂ A κ ε : ℝ} (hC : 0 ≤ C₁ + C₂)
    (hA : 0 ≤ A) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, let L := Real.log H
      ∀ Y : ℝ, Y ≤ L ^ (8 / 100 : ℝ) → ∀ m B : ℕ, m ≤ ⌊A * L ^ d⌋₊ → B ≤ ⌊L ^ K⌋₊ →
        DescriptionBudget.{u,v} s (descriptionSamples L) B m
          (Real.exp (C₁ * Y)) (Real.exp (C₂ * Y)) (ε * H ^ κ) := by
  filter_upwards [eventually_description_cost d K hA (mul_nonneg hC (Nat.cast_nonneg s)) hκ hε]
    with H h
  intro L Y hY m B hm hB
  constructor
  intro X _ V _ hX hV
  have hc := descriptionWord_card_le_exp (descriptionSamples L) hX hV
  simp only [Fintype.card_fin] at hc
  calc
    _ = (m : ℝ) * B * Fintype.card (DescriptionWord (descriptionSamples L) X V) := by
      rw [descriptionCode_card, Nat.cast_mul]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (m : ℝ) * B)).trans (h Y hY m B hm hB)

/-- The specific floor from `largeMeanTrials_card_le_floor`, with the same uniformity.
In particular `Y` and all code data may vary over the full `.03`–`.08` window. -/
theorem eventually_description_gram_budget (s d K : ℕ) {C₁ C₂ A κ ε : ℝ} (hC : 0 ≤ C₁ + C₂)
    (hA : 0 ≤ A) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, let L := Real.log H
      ∀ Y : ℝ, Y ≤ L ^ (8 / 100 : ℝ) → ∀ m : ℕ, m ≤ ⌊A * L ^ d⌋₊ →
        DescriptionBudget.{u,v} s (descriptionSamples L) (descriptionGramRank L K) m
          (Real.exp (C₁ * Y)) (Real.exp (C₂ * Y)) (ε * H ^ κ) := by
  filter_upwards [eventually_description_budget.{u,v} s d (2 * K + 1) hC hA hκ hε,
    Real.tendsto_log_atTop.eventually_ge_atTop 65] with H h hL
  intro L Y hY m hm
  exact h Y hY m _ hm (descriptionGramRank_le hL K)

end

end Erdos970.Grid4
