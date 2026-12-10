import Mathlib

/-! # Two complete prime axes in a digital phase

The complete character norm is exact. Restrict one variable to any injectively
labelled finite axis and use Cauchy--Schwarz. The two-axis wrapper below uses
`Finset.expect` (the same average as for tensor sample grids).
-/

namespace Erdos970.MesoBilinear
open Finset Function ZMod
open scoped BigOperators ComplexConjugate

lemma char_sum {r : ℕ} [NeZero r] (x : ZMod r) :
    ∑ y, stdAddChar (x*y) = if x=0 then (r:ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar r h)

lemma char_conj {r : ℕ} [NeZero r] (x : ZMod r) :
    conj (stdAddChar x) = stdAddChar (-x) := by
  rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Parseval for an injectively labelled set of frequencies. No primeness needed. -/
theorem char_sum_energy {r : ℕ} [NeZero r] {B : Type*} [Fintype B]
    {g : B → ZMod r} (hg : Injective g) :
    ∑ x : ZMod r, ‖∑ b, stdAddChar (g b * x)‖^2 = (r:ℝ) * Fintype.card B := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [←Complex.mul_conj', map_sum, sum_mul, mul_sum, char_conj,
    ←AddChar.map_add_eq_mul, ←sub_eq_add_neg, ←sub_mul]
  rw [sum_comm]
  simp_rw [sum_comm (s:= (univ : Finset (ZMod r))) (t:= (univ : Finset B)), char_sum]
  simp [sub_eq_zero, hg.eq_iff, mul_comm]

/-- Bilinear character test on arbitrary injectively labelled axes. -/
theorem bilinear_sq {r : ℕ} [NeZero r] {A B : Type*} [Fintype A] [Fintype B]
    {f : A → ZMod r} {g : B → ZMod r} (hf : Injective f) (hg : Injective g) :
    ‖∑ a, ∑ b, stdAddChar (g b * f a)‖^2 ≤
      (Fintype.card A : ℝ) * ((r:ℝ) * Fintype.card B) := by
  classical
  let T (x : ZMod r) := ∑ b, stdAddChar (g b * x)
  have h₁ := norm_sum_le univ (fun a => T (f a))
  have h₂ := sum_mul_sq_le_sq_mul_sq univ (fun _ : A => (1:ℝ)) (fun a => ‖T (f a)‖)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h₂
  have h₃ : ∑ a, ‖T (f a)‖ ^ 2 ≤ ∑ x, ‖T x‖ ^ 2 := by
    rw [← sum_image (f := fun x => ‖T x‖ ^ 2) (s:=univ) hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  calc
    ‖∑ a, T (f a)‖^2 ≤ (∑ a, ‖T (f a)‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    _ ≤ _ := h₂
    _ ≤ (Fintype.card A : ℝ) * ∑ x, ‖T x‖^2 := by gcongr
    _ = _ := by rw [show ∑ x, ‖T x‖^2 = (r:ℝ)*Fintype.card B from char_sum_energy hg]

/-- Probability normalization; coefficient `k≠0` can be absorbed in one axis. -/
theorem bilinear_mean {r : ℕ} [Fact r.Prime] {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {k : ZMod r} (hk : k ≠ 0)
    {f : A → ZMod r} {g : B → ZMod r} (hf : Injective f) (hg : Injective g) :
    ‖𝔼 a, 𝔼 b, stdAddChar (k * f a * g b)‖ ≤
      Real.sqrt ((r:ℝ) / (Fintype.card A * (Fintype.card B:ℝ))) := by
  classical
  have h := bilinear_sq (fun {a b} h => hf (mul_left_cancel₀ hk h)) hg
  change ‖∑ a, ∑ b, stdAddChar (g b * (k * f a))‖ ^ 2 ≤ _ at h
  simp_rw [mul_comm (g _) (k * _)] at h
  simp_rw [Fintype.expect_eq_sum_div_card, ←sum_div, norm_div, Complex.norm_natCast]
  apply Real.le_sqrt_of_sq_le
  have hA : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  have hB : 0 < (Fintype.card B:ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp
  nlinarith only [h]

/-- The phase for `k / ∏ₐ dₐ(xₐ)`.  All coordinates except the chosen pair are
arbitrary. This is in the `update (update ... i ...) j ...` form of `Grid4`. -/
theorem pair_mean_inv_product {r : ℕ} [Fact r.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (d : ∀ i, X i → ZMod r) (hd : ∀ i x, d i x ≠ 0)
    {k : ZMod r} (hk : k ≠ 0) {i j : I} (hij : i ≠ j)
    (hi : Injective (d i)) (hj : Injective (d j)) (x : ∀ i, X i) :
    ‖𝔼 a : X i, 𝔼 b : X j, stdAddChar (k / ∏ l, d l ((update (update x i a) j b) l))‖
    ≤ Real.sqrt ((r:ℝ) / (Fintype.card (X i) * (Fintype.card (X j):ℝ))) := by
  classical
  let S : Finset I := (univ.erase i).erase j
  let T : ZMod r := ∏ l ∈ S, d l (x l)
  have hT : T ≠ 0 := prod_ne_zero_iff.mpr fun l _ => hd l _
  have eqT (a : X i) (b : X j) :
      ∏ l, d l ((update (update x i a) j b) l) = d i a * (d j b * T) := by
    let f (l : I) := d l ((update (update x i a) j b) l)
    change ∏ l, f l = _
    rw [← mul_prod_erase univ f (mem_univ i),
      ← mul_prod_erase (univ.erase i) f (mem_erase.mpr ⟨hij.symm,mem_univ _⟩)]
    simp only [f, update_of_ne hij, update_self]
    congr 2
    apply prod_congr rfl
    intro l hl
    have hli := (mem_erase.mp (mem_erase.mp hl).2).1
    have hlj := (mem_erase.mp hl).1
    simp only [update_of_ne hli, update_of_ne hlj]
  simp_rw [eqT, div_eq_mul_inv, mul_inv_rev]
  have h := bilinear_mean (k := k * T⁻¹) (mul_ne_zero hk (inv_ne_zero hT))
    (f := fun a => (d i a)⁻¹) (g := fun b => (d j b)⁻¹)
    (inv_injective.comp hi) (inv_injective.comp hj)
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using h

/-- Natural labels inside `[1,r)` embed injectively as nonzero residues. In
particular this works for any nonempty finite cell of primes below `r`. -/
theorem pair_mean_inv_cell {r : ℕ} [Fact r.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (Q : I → Finset ℕ) [∀ i, Nonempty ↥(Q i)]
    (hQ : ∀ i : I, ∀ p ∈ Q i, 0 < p ∧ p < r)
    {k : ZMod r} (hk : k ≠ 0) {i j : I} (hij : i ≠ j) (x : ∀ l, ↥(Q l)) :
    ‖𝔼 a : ↥(Q i), 𝔼 b : ↥(Q j), stdAddChar (k /
      ∏ l, (((update (update x i a) j b) l).val : ZMod r))‖
    ≤ Real.sqrt ((r:ℝ) / ((Q i).card * ((Q j).card:ℝ))) := by
  let d (l : I) (p : ↥(Q l)) : ZMod r := p.val
  have hn (l : I) (p : ↥(Q l)) : d l p ≠ 0 := by
    intro h
    have hh := congrArg ZMod.val h
    simp [d,val_natCast_of_lt (hQ l _ p.prop).2] at hh
    exact (hQ l _ p.prop).1.ne' hh
  have he (l : I) : Injective (d l) := by
    intro p q hpq
    have hh := congrArg ZMod.val hpq
    simpa only [d, val_natCast_of_lt (hQ l _ p.prop).2,
      val_natCast_of_lt (hQ l _ q.prop).2, Subtype.ext_iff] using hh
  simpa [d] using pair_mean_inv_product d hn hk hij (he i) (he j) x

end Erdos970.MesoBilinear
