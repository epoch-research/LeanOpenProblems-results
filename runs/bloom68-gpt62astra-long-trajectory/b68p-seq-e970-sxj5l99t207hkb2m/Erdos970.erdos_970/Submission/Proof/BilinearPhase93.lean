import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

/-!
# Bilinear phases at a finite conductor

We use counting measure on finite *index types*: neither list of residues has to be
injective. `additiveEnergy` is the number of ordered pairs of tuples with equal sums.
`zmod_bilinear_moment_le` proves the squared form of (8) from `radial93/TwoMarks.md`,
with constant one, even for independent positive orders. `reciprocal_list_moment_le`
is the equal-order form for actual inverses of units. All moments and normalizations
use natural powers. The only orthogonality input is the finite primitive-character sum.
-/

namespace Erdos970.Research.BilinearPhase93

open Finset
open scoped ComplexConjugate

noncomputable section

section Tuples
variable {ι R : Type*} [AddCommMonoid R]

/-- Sum of the entries at the `k` positions of an ordered tuple of indices. -/
def tupleSum {k : ℕ} (x : ι → R) (t : Fin k → ι) : R := ∑ h, x (t h)

variable [Fintype ι] [DecidableEq R]

/-- Multiplicity of `z` in the `k`-fold additive convolution of the counting list `x`. -/
def tupleCount (k : ℕ) (x : ι → R) (z : R) : ℕ :=
  (univ.filter fun t : Fin k → ι => tupleSum x t = z).card

variable [Fintype R]

/-- Unnormalized `k`-th additive energy, with ordered tuples and repetitions. -/
def additiveEnergy (k : ℕ) (x : ι → R) : ℕ := ∑ z, tupleCount k x z ^ 2

/-- Group a sum on ordered tuples by the residue of the tuple sum. -/
theorem sum_tupleSum {A : Type*} [Semiring A] (k : ℕ) (x : ι → R) (f : R → A) :
    ∑ t : Fin k → ι, f (tupleSum x t) = ∑ z, (tupleCount k x z : A) * f z := by
  simpa only [tupleCount, sum_const, nsmul_eq_mul] using
    (sum_fiberwise' (univ : Finset (Fin k → ι)) (tupleSum x) f).symm

/-- Equivalently, the energy counts pairs of `k`-tuples with the same additive sum. -/
theorem additiveEnergy_eq_card (k : ℕ) (x : ι → R) :
    additiveEnergy k x = (univ.filter fun p : (Fin k → ι) × (Fin k → ι) =>
      tupleSum x p.1 = tupleSum x p.2).card := by
  calc
    _ = ∑ t : Fin k → ι, tupleCount k x (tupleSum x t) := by
      rw [sum_tupleSum k x (tupleCount k x)]; simp [additiveEnergy, sq]
    _ = ∑ p : (Fin k → ι) × (Fin k → ι),
        if tupleSum x p.1 = tupleSum x p.2 then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun t _ => by simp [tupleCount, @eq_comm R (tupleSum x t)]
    _ = _ := by simp

end Tuples

section Fourier
variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Unnormalized weighted positive-sign Fourier sum on an indexed list. -/
def fourierSum (ψ : AddChar R ℂ) (x : ι → R) (a : ι → ℂ) (z : R) : ℂ :=
  ∑ i, a i * ψ (z * x i)

private theorem char_sum {τ : Type*} (ψ : AddChar R ℂ) (s : Finset τ) (f : τ → R) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  change ψ.toMonoidHom (Multiplicative.ofAdd (∑ i ∈ s, f i)) = _
  rw [ofAdd_sum, map_prod]; rfl

/-- Raising a Fourier sum to a natural power lifts the positions to ordered tuples. -/
theorem fourierSum_pow (ψ : AddChar R ℂ) (x : ι → R) (a : ι → ℂ) (z : R) (k : ℕ) :
    fourierSum ψ x a z ^ k = ∑ t : Fin k → ι,
      (∏ h, a (t h)) * ψ (z * tupleSum x t) := by
  rw [fourierSum, Fintype.sum_pow]
  simp_rw [prod_mul_distrib, tupleSum, mul_sum, char_sum]

omit [Fintype ι] in
private theorem norm_prod_le_one {k : ℕ} {a : ι → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1)
    (t : Fin k → ι) : ‖∏ h, a (t h)‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun h _ => ha (t h))

variable [Fintype R] [DecidableEq R]

/-- Primitive character orthogonality, with **counting** measure on the frequency side. -/
theorem fourierSum_parseval (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (a : R → ℂ) :
    ∑ z, ‖fourierSum ψ id a z‖ ^ 2 = (Fintype.card R : ℝ) * ∑ u, ‖a u‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have expand (z : R) : (‖fourierSum ψ id a z‖ : ℂ) ^ 2 =
      ∑ u, ∑ v, (a u * conj (a v)) * ψ (z * (u - v)) := by
    rw [← Complex.mul_conj', fourierSum, map_sum, sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [map_mul (starRingEnd ℂ), mul_sub, sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_conj]
    simp only [id_eq]; ring
  simp_rw [expand]
  calc
    _ = ∑ u, ∑ v, (a u * conj (a v)) * ∑ z, ψ (z * (u - v)) := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]; simp_rw [mul_sum]
    _ = _ := by
      simp only [AddChar.sum_mulShift _ hψ, sub_eq_zero, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero,
        sum_ite_eq, mem_univ, if_true, Complex.mul_conj', ← sum_mul]
      ring

/-- An arbitrary signed Fourier sum has `2*k`-th moment at most the conductor
(cardinality of the ring) times the *unweighted* `k`-th additive energy. -/
theorem fourierSum_moment_le (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (k : ℕ)
    (x : ι → R) (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∑ z, ‖fourierSum ψ x a z‖ ^ (2 * k) ≤ (Fintype.card R : ℝ) * additiveEnergy k x := by
  let A (w : R) : ℂ := ∑ t : Fin k → ι with tupleSum x t = w, ∏ h, a (t h)
  have hA (w : R) : ‖A w‖ ≤ tupleCount k x w := by
    calc
      _ ≤ ∑ t : Fin k → ι with tupleSum x t = w, ‖∏ h, a (t h)‖ := norm_sum_le ..
      _ ≤ ∑ _t : Fin k → ι with tupleSum x _t = w, (1 : ℝ) :=
        sum_le_sum fun t _ => norm_prod_le_one ha t
      _ = _ := by simp [tupleCount]
  have liftPow (z : R) : fourierSum ψ x a z ^ k = fourierSum ψ id A z := by
    rw [fourierSum_pow, fourierSum, ← sum_fiberwise univ (tupleSum x)
      (fun t : Fin k → ι => (∏ h, a (t h)) * ψ (z * tupleSum x t))]
    refine sum_congr rfl fun w _ => ?_
    dsimp only [A, id_eq]; rw [sum_mul]
    exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  have power (z : R) : ‖fourierSum ψ x a z‖ ^ (2 * k) = ‖fourierSum ψ id A z‖ ^ 2 := by
    rw [← liftPow, norm_pow, ← pow_mul, Nat.mul_comm k 2]
  simp_rw [power]
  rw [fourierSum_parseval ψ hψ, additiveEnergy, Nat.cast_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sum_le_sum fun w _ => by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hA w) 2

end Fourier

section Bilinear
variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommRing R]

/-- Counting-measure bilinear sum with *separate* weights on the two index types. -/
def bilinearSum (ψ : AddChar R ℂ) (x : ι → R) (y : κ → R) (a : ι → ℂ) (b : κ → ℂ) : ℂ :=
  ∑ i, a i * fourierSum ψ y b (x i)

/-- Jensen for a uniform subprobability on an index type. The normalizer may
exceed the cardinality, and the index type can even be empty. -/
private theorem mean_pow_le {τ : Type*} [Fintype τ] (f : τ → ℝ) (hf : ∀ i, 0 ≤ f i)
    {X : ℝ} (hX : 0 < X) (hcard : (Fintype.card τ : ℝ) ≤ X) {k : ℕ} (hk : 0 < k) :
    ((∑ i, f i) / X) ^ k ≤ (∑ i, f i ^ k) / X := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [div_pow, div_le_div_iff₀ (pow_pos hX _) hX]
  have hp := pow_sum_le_card_mul_sum_pow (s := univ) (fun i _ => hf i) n
  rw [card_univ] at hp
  calc
    _ ≤ (X ^ n * ∑ i, f i ^ (n + 1)) * X := by
      apply mul_le_mul_of_nonneg_right _ hX.le
      exact hp.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard n)
        (sum_nonneg fun i _ => pow_nonneg (hf i) _))
    _ = _ := by rw [pow_succ X]; ring

/-- Linearize one absolute power by a row phase, then collect the column tuples.
Only the *column* weights enter the tuple products. -/
private theorem exists_swap (ψ : AddChar R ℂ) (x : ι → R) (y : κ → R) (b : κ → ℂ)
    (hb : ∀ j, ‖b j‖ ≤ 1) (l : ℕ) :
    ∃ θ : ι → ℂ, (∀ i, ‖θ i‖ ≤ 1) ∧ ∑ i, ‖fourierSum ψ y b (x i)‖ ^ l ≤
      ∑ t : Fin l → κ, ‖fourierSum ψ x θ (tupleSum y t)‖ := by
  let F (i : ι) := fourierSum ψ y b (x i)
  choose θ hθ heq using fun i : ι => Complex.exists_norm_eq_mul_self (F i ^ l)
  refine ⟨θ, fun i => (hθ i).le, ?_⟩
  have swap : ∑ i, θ i * F i ^ l = ∑ t : Fin l → κ,
      (∏ h, b (t h)) * fourierSum ψ x θ (tupleSum y t) := by
    simp_rw [F, fourierSum_pow, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [fourierSum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm (x i) (tupleSum y t)]; ring
  calc
    ∑ i, ‖F i‖ ^ l = ‖∑ i, θ i * F i ^ l‖ := by
      simp_rw [← heq, norm_pow, ← Complex.ofReal_sum]
      exact (Complex.norm_of_nonneg (sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)).symm
    _ = _ := congrArg norm swap
    _ ≤ ∑ t : Fin l → κ, ‖(∏ h, b (t h)) * fourierSum ψ x θ (tupleSum y t)‖ := norm_sum_le ..
    _ ≤ _ := sum_le_sum fun t _ => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_prod_le_one hb t)

variable [Fintype R] [DecidableEq R]

/-- Sample a signed Fourier moment on the sums of an *independent* list of tuples.
Cauchy–Schwarz in the residue, then primitive orthogonality, cost one factor `#R`. -/
theorem tupleSample_moment_le (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (k l : ℕ)
    (x : ι → R) (y : κ → R) (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    (∑ t : Fin l → κ, ‖fourierSum ψ x a (tupleSum y t)‖ ^ k) ^ 2 ≤
      (Fintype.card R : ℝ) * additiveEnergy k x * additiveEnergy l y := by
  rw [sum_tupleSum l y (fun z => ‖fourierSum ψ x a z‖ ^ k)]
  calc
    _ ≤ (∑ z, (tupleCount l y z : ℝ) ^ 2) * ∑ z, (‖fourierSum ψ x a z‖ ^ k) ^ 2 :=
      sum_mul_sq_le_sq_mul_sq univ _ _
    _ = (additiveEnergy l y : ℝ) * ∑ z, ‖fourierSum ψ x a z‖ ^ (2 * k) := by
      simp only [additiveEnergy, Nat.cast_sum, Nat.cast_pow, ← pow_mul, Nat.mul_comm k 2]
    _ ≤ (additiveEnergy l y : ℝ) * ((Fintype.card R : ℝ) * additiveEnergy k x) :=
      mul_le_mul_of_nonneg_left (fourierSum_moment_le ψ hψ k x a ha) (Nat.cast_nonneg _)
    _ = _ := mul_comm ..

/-- Bilinear high-moment estimate in a finite commutative ring with a primitive
additive character. The positive orders `k,l` and the two masks are independent.
`X,Y` may be the list sizes or any larger positive masses (e.g. dyad lengths). -/
theorem bilinear_moment_le (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (x : ι → R) (y : κ → R) (a : ι → ℂ) (b : κ → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hx : (Fintype.card ι : ℝ) ≤ X) (hy : (Fintype.card κ : ℝ) ≤ Y) :
    (‖bilinearSum ψ x y a b‖ / (X * Y)) ^ (2 * k * l) ≤ (Fintype.card R : ℝ) *
      ((additiveEnergy k x : ℝ) / X ^ (2 * k)) * ((additiveEnergy l y : ℝ) / Y ^ (2 * l)) := by
  obtain ⟨θ, hθ, hswap⟩ := exists_swap ψ x y b hb l
  let S := ‖bilinearSum ψ x y a b‖ / (X * Y)
  let f (t : Fin l → κ) := ‖fourierSum ψ x θ (tupleSum y t)‖
  have hS : 0 ≤ S := div_nonneg (norm_nonneg _) (mul_nonneg hX.le hY.le)
  have hrow : ‖bilinearSum ψ x y a b‖ ≤ ∑ i, ‖fourierSum ψ y b (x i)‖ := by
    refine (norm_sum_le univ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ha i)
  have first : S ^ l ≤ (∑ t, f t / X) / Y ^ l := by
    dsimp only [S]
    rw [← div_div, div_pow, ← sum_div]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hY.le _)
    calc
      _ ≤ ((∑ i, ‖fourierSum ψ y b (x i)‖) / X) ^ l :=
        pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hX.le) (div_le_div_of_nonneg_right hrow hX.le) _
      _ ≤ (∑ i, ‖fourierSum ψ y b (x i)‖ ^ l) / X :=
        mean_pow_le _ (fun _ => norm_nonneg _) hX hx hl
      _ ≤ _ := div_le_div_of_nonneg_right hswap hX.le
  have htuples : (Fintype.card (Fin l → κ) : ℝ) ≤ Y ^ l := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hy l)
  have second : (S ^ l) ^ k ≤ (∑ t, f t ^ k) / (X ^ k * Y ^ l) := by
    calc
      _ ≤ ((∑ t, f t / X) / Y ^ l) ^ k := pow_le_pow_left₀ (pow_nonneg hS _) first _
      _ ≤ (∑ t, (f t / X) ^ k) / Y ^ l :=
        mean_pow_le _ (fun _ => div_nonneg (norm_nonneg _) hX.le) (pow_pos hY _) htuples hk
      _ = _ := by simp_rw [div_pow, ← sum_div, div_div]
  calc
    S ^ (2 * k * l) = ((S ^ l) ^ k) ^ 2 := by simp only [← pow_mul]; congr 1; ring
    _ ≤ ((∑ t, f t ^ k) / (X ^ k * Y ^ l)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (pow_nonneg hS _) _) second _
    _ = (∑ t, f t ^ k) ^ 2 / (X ^ (2 * k) * Y ^ (2 * l)) := by
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k 2, Nat.mul_comm l 2]
    _ ≤ ((Fintype.card R : ℝ) * additiveEnergy k x * additiveEnergy l y) /
        (X ^ (2 * k) * Y ^ (2 * l)) :=
      div_le_div_of_nonneg_right (tupleSample_moment_le ψ hψ k l x y θ hθ)
        (mul_nonneg (pow_nonneg hX.le _) (pow_nonneg hY.le _))
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

end Bilinear

section Conductor
variable {m : ℕ} [NeZero m]

/-- Squared finite-conductor estimate (8), in two independent positive orders.
`c` must be a unit, but `m` need not be prime and the positions need not be units.
The list and weight at each slot are indexed independently of the other slot. -/
theorem zmod_bilinear_moment_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ZMod m) (hc : IsUnit c) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (x : ι → ZMod m) (y : κ → ZMod m) (a : ι → ℂ) (b : κ → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hx : (Fintype.card ι : ℝ) ≤ X) (hy : (Fintype.card κ : ℝ) ≤ Y) :
    (‖∑ i, ∑ j, a i * b j * ZMod.stdAddChar (c * x i * y j)‖ / (X * Y)) ^ (2 * k * l) ≤
      (m : ℝ) * ((additiveEnergy k x : ℝ) / X ^ (2 * k)) *
        ((additiveEnergy l y : ℝ) / Y ^ (2 * l)) := by
  have prim : (ZMod.stdAddChar.mulShift c).IsPrimitive := by
    intro z hz
    rw [AddChar.mulShift_mulShift]
    apply ZMod.isPrimitive_stdAddChar m
    exact fun h => hz (hc.mul_left_cancel (h.trans (mul_zero c).symm))
  simpa only [bilinearSum, fourierSum, AddChar.mulShift_apply, mul_sum, mul_assoc, ZMod.card]
    using bilinear_moment_le _ prim hk hl x y a b ha hb hX hY hx hy

/-- (8) for two literal lists of units, evaluated at their actual inverses in
`ZMod m`. Repeated primes/residues and different weights on repeated entries are allowed. -/
theorem reciprocal_list_moment_le (c : ZMod m) (hc : IsUnit c) {k : ℕ} (hk : 0 < k)
    (q r : List (ZMod m)ˣ) (β : Fin q.length → ℂ) (α : Fin r.length → ℂ)
    (hβ : ∀ i, ‖β i‖ ≤ 1) (hα : ∀ j, ‖α j‖ ≤ 1) {V H : ℝ} (hV : 0 < V) (hH : 0 < H)
    (hq : (q.length : ℝ) ≤ V) (hr : (r.length : ℝ) ≤ H) :
    (‖∑ i, ∑ j, β i * α j * ZMod.stdAddChar
        (c * (q.get i : ZMod m)⁻¹ * (r.get j : ZMod m)⁻¹)‖ / (V * H)) ^ (2 * k ^ 2) ≤
      (m : ℝ) * ((additiveEnergy k (fun i => (q.get i : ZMod m)⁻¹) : ℝ) / V ^ (2 * k)) *
        ((additiveEnergy k (fun j => (r.get j : ZMod m)⁻¹) : ℝ) / H ^ (2 * k)) := by
  simpa only [sq, Nat.mul_assoc] using zmod_bilinear_moment_le c hc hk hk
    (fun i => (q.get i : ZMod m)⁻¹) (fun j => (r.get j : ZMod m)⁻¹) β α hβ hα hV hH
    (by simpa only [Fintype.card_fin] using hq) (by simpa only [Fintype.card_fin] using hr)

end Conductor
end
end Erdos970.Research.BilinearPhase93
