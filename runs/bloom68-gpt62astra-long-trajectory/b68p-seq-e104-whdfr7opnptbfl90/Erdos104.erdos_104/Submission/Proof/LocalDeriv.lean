import Submission.Proof.LocalDerivRegular
import Submission.Proof.LocalDerivFiber

/-!
# Local pole and jet bounds in one fixed clock

Let `D = d/dt`, where `t` is a single transcendental element of `F`, not a
place-dependent choice. At a finite base value `u` put `e = ord_P(t-u)`; at
infinity put `e = -ord_P(t)`. For nonzero order `m`, `ord_P(D f)` is `m-e` at
a finite base value and `m+e` at infinity. On units there is an extra order of
regularity. State jet estimates with `AtLeast` so that an identically vanishing
difference satisfies *every* precision, despite `Place.ord 0 = 0`.

Specialize `t` to `clock k F` and `ht` to `clock_transcendental k F` to use
`clockDeriv k F`, the extension of differentiation in the given `RatFunc k`.
-/

namespace Audit104.LocalDeriv
noncomputable section
open Audit104.Height
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

/-- Signed change of order per derivative of a non-unit: `-e` at a finite base
value, `+e` at infinity. -/
def orderShift (t : F) : Option k → ℤ
  | some u => -(ramificationIdx P t (some u) : ℤ)
  | none => (P.pole t : ℤ)

/-- Precision for affine jet differences; zero has unlimited precision. -/
def AtLeast (n : ℤ) (f : F) : Prop := f = 0 ∨ n ≤ P.ord f

/-- On the valuation ring this is precisely the ideal used by the Height reduction API. -/
theorem atLeast_iff_mem_precisionIdeal (n : ℕ) (a : P.integers) :
    AtLeast P (n : ℤ) (a : F) ↔ a ∈ P.precisionIdeal n := by
  rcases eq_or_ne (a : F) 0 with h | h
  · rw [show a = 0 from Subtype.ext h]; simp [AtLeast]
  · simp only [AtLeast, h, false_or, P.mem_precisionIdeal h]

variable [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F]

/-- The denominator in the change of derivation has order `e-1` or `-e-1`. -/
theorem ord_localDeriv_parameter {t : F} {b : Option k} (hb : Above P t b) :
    P.ord (localDeriv k P t) = -orderShift P t b - 1 := by
  cases b with
  | some u =>
    have h := (localDeriv_ne_zero_and_ord P ((above_finite_iff P t u).mp hb).ne').2
    simp only [map_sub, Derivation.map_algebraMap, sub_zero] at h
    simpa only [orderShift, neg_neg, cast_ramificationIdx P hb, baseUniformizer] using h
  | none =>
    have ht := (above_infinity_iff P t).1 hb
    have h := (localDeriv_ne_zero_and_ord P ht.ne).2
    simp only [orderShift, Place.pole, Int.toNat_of_nonneg (neg_nonneg.mpr ht.le), neg_neg]
    exact h

variable {t : F} (ht : Transcendental k t) {b : Option k}

omit [IsAlgClosed k] in
private theorem compare_local : localDeriv k P t ≠ 0 ∧
    ∀ f : F, paramDeriv k ht f = localDeriv k P f / localDeriv k P t :=
  compare_paramDeriv k (uniformizer_transcendental P) ht

/-- Sharp signed order in the fixed clock, on both positive and negative orders. -/
theorem paramDeriv_order (hb : Above P t b) {f : F} (hm : P.ord f ≠ 0) :
    paramDeriv k ht f ≠ 0 ∧ P.ord (paramDeriv k ht f) = P.ord f + orderShift P t b := by
  obtain ⟨hd, hq⟩ := compare_local P ht
  obtain ⟨hn, he⟩ := localDeriv_ne_zero_and_ord P hm
  rw [hq f]
  refine ⟨div_ne_zero hn hd, ?_⟩
  rw [P.ord_div hn hd, he, ord_localDeriv_parameter P hb]; ring

/-- An integral function gains one relative to the crude bound for a unit.
The zero alternative is essential, e.g. a constant at infinity. -/
theorem paramDeriv_integral_order (hb : Above P t b) {f : F} (hf : f ∈ P.integers) :
    AtLeast P (1 + orderShift P t b) (paramDeriv k ht f) := by
  obtain ⟨hd, hq⟩ := compare_local P ht
  rcases eq_or_ne (localDeriv k P f) 0 with he | he
  · exact Or.inl (by rw [hq, he, zero_div])
  · apply Or.inr
    rw [hq, P.ord_div he hd, ord_localDeriv_parameter P hb]
    have := P.mem_integers_iff_ord_nonneg.mp (localDeriv_mem_integers P hf)
    omega

/-- At a pole over a finite base value differentiation adds exactly `e` pole orders. -/
theorem pole_finite_of_pole {u : k} (hb : Above P t (some u)) {f : F} (hf : P.ord f < 0) :
    P.pole (paramDeriv k ht f) = P.pole f + ramificationIdx P t (some u) := by
  have h := (paramDeriv_order P ht hb hf.ne).2
  simp only [orderShift] at h
  unfold Place.pole; omega

/-- Over a finite base value the derivative of a local integer has pole at most `e-1`. -/
theorem pole_finite_of_integral {u : k} (hb : Above P t (some u)) {f : F} (hf : f ∈ P.integers) :
    P.pole (paramDeriv k ht f) ≤ ramificationIdx P t (some u) - 1 := by
  rcases paramDeriv_integral_order P ht hb hf with he | he
  · simp [he]
  · simp only [orderShift] at he
    unfold Place.pole; omega

/-- Finite-place pole bill, distinguishing poles from finite jets (in particular at `e=1`). -/
theorem pole_finite {u : k} (hb : Above P t (some u)) (f : F) :
    P.pole (paramDeriv k ht f) ≤ P.pole f + (ramificationIdx P t (some u) - 1) +
      (if P.pole f = 0 then 0 else 1) := by
  by_cases h : P.pole f = 0
  · rw [if_pos h, h, add_zero, zero_add]
    apply pole_finite_of_integral P ht hb
    apply P.mem_integers_iff_ord_nonneg.mpr
    unfold Place.pole at h; omega
  · rw [if_neg h, pole_finite_of_pole P ht hb ((P.pole_pos_iff f).1 (Nat.pos_of_ne_zero h))]
    have := ramificationIdx_pos P hb
    omega

/-- Over infinity differentiation *removes* `e` pole orders (truncated at zero). -/
theorem pole_infinity (hb : Above P t none) (f : F) :
    P.pole (paramDeriv k ht f) = P.pole f - P.pole t := by
  by_cases h : P.ord f = 0
  · rcases paramDeriv_integral_order P ht hb (P.mem_integers_iff_ord_nonneg.mpr h.ge) with he | he
    · simp [he, Place.pole, h]
    · simp only [orderShift] at he
      unfold Place.pole at *; omega
  · have he := (paramDeriv_order P ht hb h).2
    simp only [orderShift] at he
    unfold Place.pole at *; omega

/-- One differentiation of an affine difference in the fixed parameter. -/
theorem atLeast_paramDeriv (hb : Above P t b) {n : ℤ} {f : F} (hf : AtLeast P n f) :
    AtLeast P (n + orderShift P t b) (paramDeriv k ht f) := by
  rcases hf with rfl | hn
  · exact Or.inl (map_zero _)
  · rcases eq_or_ne (P.ord f) 0 with h | h
    · rcases paramDeriv_integral_order P ht hb (P.mem_integers_iff_ord_nonneg.mpr h.ge) with he | he
      · exact Or.inl he
      · exact Or.inr (by omega)
    · exact Or.inr ((add_le_add_left hn _).trans_eq (paramDeriv_order P ht hb h).2.symm)

/-- All jet orders, including identically equal jets. The same `d/dt` is iterated
at every place, not a sequence of local-parameter derivatives. -/
theorem jet_bound (hb : Above P t b) {n : ℤ} {f g : F} (h : AtLeast P n (f - g)) (r : ℕ) :
    AtLeast P (n + (r : ℤ) * orderShift P t b)
      ((paramDeriv k ht)^[r] f - (paramDeriv k ht)^[r] g) := by
  rw [← iterate_map_sub]
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact atLeast_paramDeriv P ht hb ih

/-- Finite-base jet precision: a cost of at most `r*e`. -/
theorem jet_finite {u : k} (hb : Above P t (some u)) {n : ℤ} {f g : F}
    (h : AtLeast P n (f - g)) (r : ℕ) :
    AtLeast P (n - (r : ℤ) * ramificationIdx P t (some u))
      ((paramDeriv k ht)^[r] f - (paramDeriv k ht)^[r] g) := by
  simpa only [orderShift, mul_neg, ← sub_eq_add_neg] using jet_bound P ht hb h r

/-- Infinity jet precision: a gain of at least `r*e`. -/
theorem jet_infinity (hb : Above P t none) {n : ℤ} {f g : F}
    (h : AtLeast P n (f - g)) (r : ℕ) :
    AtLeast P (n + (r : ℤ) * P.pole t) ((paramDeriv k ht)^[r] f - (paramDeriv k ht)^[r] g) :=
  jet_bound P ht hb h r

/-- For distinct functions integral in a common chart, positive scalar contact
is differentiated with the *exact* signed order change in that clock. -/
theorem derivative_difference_of_contact (hb : Above P t b) {f g : F}
    (hf : f ∈ P.integers) (hg : g ∈ P.integers) (hc : 0 < P.contact f g) :
    paramDeriv k ht f ≠ paramDeriv k ht g ∧
    P.ord (paramDeriv k ht f - paramDeriv k ht g) = (P.contact f g : ℤ) + orderShift P t b := by
  have hfg : f ≠ g := fun he ↦ by simp [he] at hc
  have he := P.cast_contact_of_integral hfg (P.mem_integers_iff_ord_nonneg.mp hf)
    (P.mem_integers_iff_ord_nonneg.mp hg)
  have h := paramDeriv_order P ht hb (show P.ord (f-g) ≠ 0 by omega)
  rwa [map_sub, ne_eq, sub_eq_zero, ← he] at h

/-- All jet depths in the native projective contact API. Only the input pair
has to be in a common integral chart; output poles cannot weaken this bound. -/
theorem contact_jet_bound (hb : Above P t b) {f g : F} (hf : f ∈ P.integers) (hg : g ∈ P.integers)
    (r : ℕ) : (paramDeriv k ht)^[r] f = (paramDeriv k ht)^[r] g ∨
    (P.contact f g : ℤ) + (r : ℤ) * orderShift P t b ≤
      (P.contact ((paramDeriv k ht)^[r] f) ((paramDeriv k ht)^[r] g) : ℤ) := by
  rcases eq_or_ne f g with rfl | hfg
  · exact Or.inl rfl
  have h := P.cast_contact_of_integral hfg (P.mem_integers_iff_ord_nonneg.mp hf)
    (P.mem_integers_iff_ord_nonneg.mp hg)
  rcases jet_bound P ht hb (Or.inr h.le : AtLeast P (P.contact f g : ℤ) (f - g)) r with he | he
  · exact Or.inl (sub_eq_zero.mp he)
  · rcases eq_or_ne ((paramDeriv k ht)^[r] f) ((paramDeriv k ht)^[r] g) with hd | hd
    · exact Or.inl hd
    · exact Or.inr (by rw [P.cast_contact hd]; omega)

end
end Audit104.LocalDeriv
