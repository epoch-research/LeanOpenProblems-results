import Mathlib.Analysis.Fourier.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

/-! # Normalized Fourier coefficients of products of periodic tables

Analysis uses the negative exponential and synthesis the positive exponential.
The common grid is `period s = Finset.univ.lcm s`. No pairwise coprimality of
the input periods is assumed; `[(i : ι) → NeZero (s i)]` asserts their positivity.

* `fourTable_expansion` gives the integer exponential expansion and its coefficient bound.
* `fourTable_expansion_conj` also allows independent conjugations after shifting.
* `fourTable_coeff_le` bounds the normalized DFT of the actual product.
* `freqSum_fiber_card` and `norm_coeff_shiftedProduct_le` work for any finite family.
-/

namespace Erdos773.FlatTableFourier
noncomputable section
open Finset
open scoped ComplexConjugate

section Fourier
variable {n : ℕ} [NeZero n]

/-- Normalized Fourier coefficient, with Mathlib's (negative) analysis sign. -/
def coeff (f : ZMod n → ℂ) (k : ZMod n) : ℂ := (n : ℂ)⁻¹ * ZMod.dft f k

theorem coeff_apply (f : ZMod n → ℂ) (k : ZMod n) :
    coeff f k = (n : ℂ)⁻¹ * ∑ j, f j * ZMod.stdAddChar (-(j * k)) := by
  simp only [coeff, ZMod.dft_apply, smul_eq_mul, mul_comm (ZMod.stdAddChar _) (f _)]

/-- Fourier inversion, with the normalization entirely in `coeff`. -/
theorem reconstruct (f : ZMod n → ℂ) (x : ZMod n) :
    f x = ∑ k, coeff f k * ZMod.stdAddChar (k * x) := by
  calc
    _ = ZMod.dft.symm (ZMod.dft f) x := by simp
    _ = _ := by
      rw [ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum]
      apply sum_congr rfl; intro k _
      rw [coeff, smul_eq_mul]; ring

/-- Synthesis on integer inputs, including negative ones. -/
theorem reconstruct_int (f : ZMod n → ℂ) (x : ℤ) :
    f (x : ZMod n) = ∑ k, coeff f k * (ZMod.stdAddChar k : ℂ) ^ x := by
  simpa only [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_comm (x : ZMod n)]
    using reconstruct f (x : ZMod n)

/-- Conversely the coefficients in any positive-sign synthesis are the normalized DFT. -/
theorem coeff_of_synthesis (a : ZMod n → ℂ) :
    coeff (fun x ↦ ∑ k, a k * ZMod.stdAddChar (k * x)) = a := by
  have h : (fun x ↦ ∑ k, a k * ZMod.stdAddChar (k * x)) = (n : ℂ) • ZMod.dft.symm a := by
    funext x
    simp only [Pi.smul_apply, ZMod.invDFT_apply, smul_eq_mul,
      mul_inv_cancel_left₀ (NeZero.ne (n : ℂ))]
    apply sum_congr rfl; intro k _; apply mul_comm
  funext k
  simp only [h, coeff, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul,
    inv_mul_cancel_left₀ (NeZero.ne (n : ℂ))]

/-- Translating by `b` multiplies each coefficient by a unit phase. -/
theorem coeff_translate (f : ZMod n → ℂ) (b k : ZMod n) :
    coeff (fun x ↦ f (x + b)) k = coeff f k * ZMod.stdAddChar (k * b) := by
  have h (x : ZMod n) : f (x + b) =
      ∑ j, (coeff f j * ZMod.stdAddChar (j * b)) * ZMod.stdAddChar (j * x) := by
    rw [reconstruct f (x + b)]
    apply sum_congr rfl; intro j _
    rw [mul_add, AddChar.map_add_eq_mul]; ring
  rw [funext h, coeff_of_synthesis]

/-- Complex conjugation reflects frequency and conjugates its coefficient. -/
theorem coeff_conj (f : ZMod n → ℂ) (k : ZMod n) :
    coeff (fun x ↦ conj (f x)) k = conj (coeff f (-k)) := by
  simp only [coeff_apply, map_mul, map_inv₀, map_natCast, map_sum, mul_neg, neg_neg,
    ← AddChar.map_neg_eq_conj]

/-- Reflection of the argument reflects frequency. -/
theorem coeff_reflect (f : ZMod n → ℂ) (k : ZMod n) :
    coeff (fun x ↦ f (-x)) k = coeff f (-k) := by
  simp only [coeff, ZMod.dft_comp_neg]

/-- A constant scalar sign or phase acts on the coefficient by the same scalar. -/
theorem coeff_const_mul (z : ℂ) (f : ZMod n → ℂ) (k : ZMod n) :
    coeff (fun x ↦ z * f x) k = z * coeff f k := by
  rw [coeff, ZMod.dft_const_mul, coeff]; ring

end Fourier

section Embed
variable {m L : ℕ} [NeZero m] [NeZero L]

private theorem char_scale_val (h : m ∣ L) (k : ZMod m) :
    ZMod.stdAddChar ((k.val * (L / m) : ℕ) : ZMod L) = ZMod.stdAddChar k := by
  have hd : (↑(L / m) : ℂ) * m = L := by exact_mod_cast Nat.div_mul_cancel h
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ZMod.stdAddChar_apply,
    ZMod.toCircle_apply, Nat.cast_mul]
  congr 1
  rw [div_eq_div_iff (NeZero.ne (L : ℂ)) (NeZero.ne (m : ℂ)), ← hd]
  ring

/-- Frequency `k/m` embedded into the `L`-grid, by multiplying by `L / m`. -/
def embedFreq (h : m ∣ L) : ZMod m →+ ZMod L where
  toFun k := ((k.val * (L / m) : ℕ) : ZMod L)
  map_zero' := by simp
  map_add' a b := by
    apply ZMod.injective_stdAddChar
    simp only [char_scale_val h, AddChar.map_add_eq_mul]

theorem char_embedFreq (h : m ∣ L) (k : ZMod m) :
    ZMod.stdAddChar (embedFreq h k) = ZMod.stdAddChar k := char_scale_val h k

theorem embedFreq_injective (h : m ∣ L) : Function.Injective (embedFreq h) := by
  intro a b hab
  apply ZMod.injective_stdAddChar
  simpa only [char_embedFreq] using congrArg ZMod.stdAddChar hab

end Embed

section FrequencyMap
variable {ι : Type*} [Fintype ι] (s : ι → ℕ)

/-- Least common period of the whole family. -/
def period : ℕ := univ.lcm s

theorem dvd_period (i : ι) : s i ∣ period s := Finset.dvd_lcm (mem_univ i)

theorem period_dvd_prod : period s ∣ ∏ i, s i := Finset.lcm_dvd fun _ hi ↦ dvd_prod_of_mem s hi

variable [(i : ι) → NeZero (s i)]

instance period_neZero : NeZero (period s) := ⟨Finset.lcm_ne_zero_iff.mpr fun i _ ↦ NeZero.ne (s i)⟩

/-- Add the input frequencies on the common grid. -/
def freqSum : ((i : ι) → ZMod (s i)) →+ ZMod (period s) where
  toFun t := ∑ i, embedFreq (dvd_period s i) (t i)
  map_zero' := by simp
  map_add' a b := by simp [sum_add_distrib]

theorem freqSum_single [DecidableEq ι] (i : ι) (a : ZMod (s i)) :
    freqSum s (Pi.single i a) = embedFreq (dvd_period s i) a := by
  change (∑ j, embedFreq (dvd_period s j) (Pi.single (M := fun j ↦ ZMod (s j)) i a j)) = _
  rw [sum_eq_single_of_mem i (mem_univ i), Pi.single_eq_same]
  intro j _ hji; simp [Pi.single_eq_of_ne hji]

/-- The range has order divisible by every `s i` (use the single-coordinate inputs).
Since it is a subgroup of the `lcm`-grid, it must be that entire grid. -/
theorem freqSum_surjective : Function.Surjective (freqSum s) := by
  classical
  apply AddMonoidHom.range_eq_top.mp
  apply AddSubgroup.eq_top_of_card_eq
  apply Nat.dvd_antisymm
  · exact AddSubgroup.card_dvd_of_injective (freqSum s).range.subtype Subtype.coe_injective
  rw [Nat.card_zmod]
  apply Finset.lcm_dvd
  intro i _
  let e : ZMod (s i) →+ (freqSum s).range := (embedFreq (dvd_period s i)).codRestrict _
    (fun a ↦ ⟨Pi.single i a, freqSum_single s i a⟩)
  have he : Function.Injective e := fun a b hab ↦
    embedFreq_injective (dvd_period s i) (congrArg Subtype.val hab)
  simpa only [Nat.card_zmod] using AddSubgroup.card_dvd_of_injective e he

theorem freqSum_fiber_card [DecidableEq ι] (k : ZMod (period s)) :
    (univ.filter fun t ↦ freqSum s t = k).card = (∏ i, s i) / period s := by
  have h (w : ZMod (period s)) : (univ.filter fun t ↦ freqSum s t = w).card =
      (univ.filter fun t ↦ freqSum s t = k).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range _ (freqSum_surjective s w) (freqSum_surjective s k)
  have hc := Finset.card_eq_sum_card_fiberwise (f := freqSum s) (s := univ) (t := univ)
    (fun _ _ ↦ mem_univ _)
  simp only [h, sum_const, card_univ, nsmul_eq_mul, Fintype.card_pi, ZMod.card, Nat.cast_id] at hc
  rw [hc, Nat.mul_div_cancel_left _ (NeZero.pos (period s))]

/-- Products of characters have precisely the frequency indexed by `freqSum`. -/
theorem char_freqSum (t : (i : ι) → ZMod (s i)) :
    ZMod.stdAddChar (freqSum s t) = ∏ i, ZMod.stdAddChar (t i) := by
  change ZMod.stdAddChar.toMonoidHom (Multiplicative.ofAdd (∑ i, _)) = _
  rw [ofAdd_sum, map_prod]
  simp only [AddChar.toMonoidHom_apply, toAdd_ofAdd, char_embedFreq]

end FrequencyMap

section Product
variable {ι : Type*} [Fintype ι] (s : ι → ℕ)
variable (c : (i : ι) → ZMod (s i) → ℂ)

/-- The product table, a function on the least common period. -/
def tableProduct (x : ZMod (period s)) : ℂ :=
  ∏ i, c i (ZMod.castHom (dvd_period s i) (ZMod (s i)) x)

@[simp] theorem tableProduct_int (x : ℤ) :
    tableProduct s c (x : ZMod (period s)) = ∏ i, c i (x : ZMod (s i)) := by
  simp only [tableProduct, map_intCast]

variable [(i : ι) → NeZero (s i)]

/-- Alias classes of frequency tuples in the product expansion. -/
def groupedCoeff [DecidableEq ι] (k : ZMod (period s)) : ℂ :=
  ∑ t : (i : ι) → ZMod (s i) with freqSum s t = k, ∏ i, coeff (c i) (t i)

theorem grouped_synthesis_int [DecidableEq ι] (x : ℤ) :
    (∏ i, c i (x : ZMod (s i))) =
      ∑ k, groupedCoeff s c k * (ZMod.stdAddChar k : ℂ) ^ x := by
  calc
    _ = ∏ i, ∑ j, coeff (c i) j * (ZMod.stdAddChar j : ℂ) ^ x :=
      prod_congr rfl fun i _ ↦ reconstruct_int _ _
    _ = ∑ t : (i : ι) → ZMod (s i), (∏ i, coeff (c i) (t i)) *
          (ZMod.stdAddChar (freqSum s t)) ^ x := by
      rw [Fintype.prod_sum]
      apply sum_congr rfl; intro t _
      rw [prod_mul_distrib, prod_zpow, char_freqSum]
    _ = ∑ k, ∑ t with freqSum s t = k, (∏ i, coeff (c i) (t i)) *
          (ZMod.stdAddChar (freqSum s t)) ^ x := (sum_fiberwise _ _ _).symm
    _ = _ := by
      apply sum_congr rfl; intro k _
      rw [groupedCoeff, sum_mul]
      apply sum_congr rfl; intro t ht
      rw [(mem_filter.mp ht).2]

/-- The grouped coefficients are the actual normalized Fourier coefficients of the
product (not just upper bounds or coefficients in a redundant expansion). -/
theorem coeff_tableProduct_eq_grouped [DecidableEq ι] :
    coeff (tableProduct s c) = groupedCoeff s c := by
  have h (x : ZMod (period s)) : tableProduct s c x =
      ∑ k, groupedCoeff s c k * ZMod.stdAddChar (k * x) := by
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
    simpa only [tableProduct_int, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul,
      mul_comm (y : ZMod (period s))] using grouped_synthesis_int s c y
  rw [funext h, coeff_of_synthesis]

/-- Exact overlap loss, for any finite family and even for different caps in the slots. -/
theorem norm_coeff_tableProduct_le {τ : ι → ℝ} (hc : ∀ i k, ‖coeff (c i) k‖ ≤ τ i)
    (k : ZMod (period s)) :
    ‖coeff (tableProduct s c) k‖ ≤ (((∏ i, s i) / period s : ℕ) : ℝ) * ∏ i, τ i := by
  classical
  rw [coeff_tableProduct_eq_grouped, groupedCoeff]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t : (i : ι) → ZMod (s i) with freqSum s t = k, ∏ i, τ i := by
      apply sum_le_sum; intro t _
      rw [norm_prod]
      exact prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hc i (t i))
    _ = _ := by rw [sum_const, nsmul_eq_mul, freqSum_fiber_card]

/-- The integer overlap multiplicity also equals the ratio in `ℝ` without rounding. -/
theorem cast_overlap : (((∏ i, s i) / period s : ℕ) : ℝ) = (∏ i, s i : ℕ) / (period s : ℝ) :=
  Nat.cast_div (period_dvd_prod s) (NeZero.ne (period s : ℝ))

end Product

section Shifted
variable {n : ℕ} [NeZero n]

/-- Translate the argument by `b` and optionally conjugate the value. -/
def shiftConj (f : ZMod n → ℂ) (b : ℤ) (e : Bool) (x : ZMod n) : ℂ :=
  if e then conj (f (x + b)) else f (x + b)

theorem norm_coeff_shiftConj_le (f : ZMod n → ℂ) (b : ℤ) (e : Bool) {τ : ℝ}
    (hf : ∀ k, ‖coeff f k‖ ≤ τ) (k : ZMod n) : ‖coeff (shiftConj f b e) k‖ ≤ τ := by
  cases e with
  | false =>
    change ‖coeff (fun x ↦ f (x + (b : ZMod n))) k‖ ≤ τ
    simpa only [coeff_translate, norm_mul, AddChar.norm_apply, mul_one] using hf k
  | true =>
    change ‖coeff (fun x ↦ conj (f (x + (b : ZMod n)))) k‖ ≤ τ
    rw [coeff_conj (fun x ↦ f (x + (b : ZMod n))), Complex.norm_conj, coeff_translate, norm_mul,
      AddChar.norm_apply, mul_one]
    exact hf (-k)

variable {ι : Type*} [Fintype ι] (s : ι → ℕ) [(i : ι) → NeZero (s i)]
variable (c : (i : ι) → ZMod (s i) → ℂ) (offset : ι → ℤ) (e : ι → Bool)

/-- The shifted, optionally conjugated product on the `lcm`-grid. -/
def shiftedProduct : ZMod (period s) → ℂ :=
  tableProduct s fun i ↦ shiftConj (c i) (offset i) (e i)

theorem shiftedProduct_expansion (x : ℤ) :
    (∏ i, if e i then conj (c i ((x + offset i : ℤ) : ZMod (s i)))
          else c i ((x + offset i : ℤ) : ZMod (s i))) =
      ∑ k, coeff (shiftedProduct s c offset e) k * (ZMod.stdAddChar k : ℂ) ^ x := by
  simpa only [shiftedProduct, tableProduct_int, shiftConj, Int.cast_add] using
    reconstruct_int (shiftedProduct s c offset e) x

theorem norm_coeff_shiftedProduct_le {τ : ι → ℝ} (hc : ∀ i k, ‖coeff (c i) k‖ ≤ τ i)
    (k : ZMod (period s)) : ‖coeff (shiftedProduct s c offset e) k‖ ≤
      (((∏ i, s i) / period s : ℕ) : ℝ) * ∏ i, τ i :=
  norm_coeff_tableProduct_le s _ (fun i ↦ norm_coeff_shiftConj_le _ _ _ (hc i)) k

end Shifted

section Four
variable (s : Fin 4 → ℕ) [(i : Fin 4) → NeZero (s i)]
variable (c : (i : Fin 4) → ZMod (s i) → ℂ) (offset : Fin 4 → ℤ) (e : Fin 4 → Bool)
variable {τ : ℝ} (hc : ∀ i k, ‖coeff (c i) k‖ ≤ τ)
include hc

/-- Four-table bound on every normalized Fourier coefficient, with the exact real ratio. -/
theorem fourTable_coeff_le (k : ZMod (period s)) : ‖coeff (shiftedProduct s c offset e) k‖ ≤
    ((∏ i, s i : ℕ) / (period s : ℝ)) * τ ^ 4 := by
  simpa only [cast_overlap, prod_const, card_univ, Fintype.card_fin] using
    norm_coeff_shiftedProduct_le s c offset e (τ := fun _ ↦ τ) hc k

/-- Ready-to-use expansion at all integer arguments, with independently optional conjugations. -/
theorem fourTable_expansion_conj : ∃ C : ZMod (period s) → ℂ,
    (∀ x : ℤ, (∏ i, if e i then conj (c i ((x + offset i : ℤ) : ZMod (s i)))
                     else c i ((x + offset i : ℤ) : ZMod (s i))) =
       ∑ k, C k * (ZMod.stdAddChar k : ℂ) ^ x) ∧
    ∀ k, ‖C k‖ ≤ ((∏ i, s i : ℕ) / (period s : ℝ)) * τ ^ 4 :=
  ⟨coeff (shiftedProduct s c offset e), shiftedProduct_expansion s c offset e,
   fourTable_coeff_le s c offset e hc⟩

/-- Offset-only form; `c` can also be supplied already reflected, conjugated, or signed. -/
theorem fourTable_expansion : ∃ C : ZMod (period s) → ℂ,
    (∀ x : ℤ, (∏ i, c i ((x + offset i : ℤ) : ZMod (s i))) =
       ∑ k, C k * (ZMod.stdAddChar k : ℂ) ^ x) ∧
    ∀ k, ‖C k‖ ≤ ((∏ i, s i : ℕ) / (period s : ℝ)) * τ ^ 4 := by
  simpa only [Bool.false_eq_true, if_false] using
    fourTable_expansion_conj s c offset (fun _ ↦ false) hc

end Four
end
end Erdos773.FlatTableFourier
