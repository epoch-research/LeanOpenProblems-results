import Submission.Proof.SpanWallContact

/-!
# Paying for a fixed derivative denominator at scalar hits

The second coordinate can be `(d f / d t) / a` for one global `a ≠ 0` and any
transcendental `t`. If the scalar hit comes with a spare digit, differentiation
in a uniformizer spends that digit; only the positive order of `a · dₓt` can
still be lost. The correction is charged once per paying place. No assumption
that the clock is unramified, or that an arbitrary normalized differential is
a unit, is made here.
-/

namespace Audit104.SpanWall
noncomputable section
open Audit104.Height LocalDeriv
open scoped Classical
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] {t : F}

/-- The same affine second-coordinate operation throughout the table. -/
def jet (ht : Transcendental k t) (a f : F) : F := paramDeriv k ht f / a

/-- Cost beyond `spare` prepaid scalar orders. This is a formula in actual local
orders, not an unknown error constant. -/
def jetLoss (P : Place k F) (t a : F) (spare : ℕ) : ℕ :=
  (1 + P.ord (localDeriv k P t) + P.ord a - spare).toNat

omit [IsAlgClosed k] in
theorem jetLoss_one_spare (P : Place k F) (ht : Transcendental k t) {a : F} (ha : a ≠ 0) :
    jetLoss P t a 1 = P.zeroOrder (a * localDeriv k P t) := by
  have hn : localDeriv k P t ≠ 0 := (compare_paramDeriv k (uniformizer_transcendental P) ht).1
  simp only [jetLoss, Nat.cast_one, Place.zeroOrder, P.ord_mul ha hn]; congr 1; omega

theorem jetLoss_finite (P : Place k F) {u : k} (hb : Above P t (some u)) (a : F) (spare : ℕ) :
    jetLoss P t a spare = ((ramificationIdx P t (some u) : ℤ) + P.ord a - spare).toNat := by
  rw [jetLoss, ord_localDeriv_parameter P hb]; simp [orderShift]

theorem jetLoss_infinity (P : Place k F) (hb : Above P t none) (a : F) (spare : ℕ) :
    jetLoss P t a spare = (-(P.pole t : ℤ) + P.ord a - spare).toNat := by
  rw [jetLoss, ord_localDeriv_parameter P hb]; simp [orderShift]

omit [IsAlgClosed k] in
/-- Sharp denominator readout for unit-order normalized differentials: no loss
with one prepaid digit if the local differential denominator has order ≤ 0. -/
theorem jetLoss_eq_zero_of_nonpos (P : Place k F) (ht : Transcendental k t) {a : F} (ha : a ≠ 0)
    (h : P.ord (a * localDeriv k P t) ≤ 0) : jetLoss P t a 1 = 0 := by
  rw [jetLoss_one_spare P ht ha, Place.zeroOrder, Int.toNat_of_nonpos h]

/-- If the normalized local denominator is a unit or has a pole,
then the first jet of every input integral here is integral too. -/
theorem jet_mem_of_denom_order (P : Place k F) (ht : Transcendental k t) {a f : F} (ha : a ≠ 0)
    (hf : f ∈ P.integers) (h : P.ord (a * localDeriv k P t) ≤ 0) : jet ht a f ∈ P.integers := by
  obtain ⟨hn,hd⟩ := compare_paramDeriv k (uniformizer_transcendental P) ht
  change ∀ g, paramDeriv k ht g = localDeriv k P g / localDeriv k P t at hd
  change localDeriv k P t ≠ 0 at hn
  rw [jet, hd, div_div, mul_comm _ a]
  rcases eq_or_ne (localDeriv k P f) 0 with hz | hz
  · simp [hz]
  · apply P.mem_integers_iff_ord_nonneg.mpr
    rw [P.ord_div hz (mul_ne_zero ha hn)]
    have := P.mem_integers_iff_ord_nonneg.mp (localDeriv_mem_integers P hf); omega

/-- Local plane height from a scalar input: integral inputs have integral local
uniformizer derivative, and at a pole of order `m` it has pole order `m+1 ≤ 2m`. -/
theorem pointDiv_jet_le (P : Place k F) (ht : Transcendental k t) {a : F} (ha : a ≠ 0) (f : F) :
    pointDiv k f (jet ht a f) P ≤ 2*P.pole f + jetLoss P t a 1 := by
  have hlocal : P.pole (localDeriv k P f) ≤ 2*P.pole f := by
    by_cases h : 0 ≤ P.ord f
    · have hh := P.mem_integers_iff_ord_nonneg.mp
        (localDeriv_mem_integers P (P.mem_integers_iff_ord_nonneg.mpr h))
      unfold Place.pole; omega
    · have hh := (localDeriv_ne_zero_and_ord P (show P.ord f ≠ 0 by omega)).2
      unfold Place.pole; omega
  have he : jet ht a f = localDeriv k P f * (a * localDeriv k P t)⁻¹ := by
    rw [jet, (compare_paramDeriv k (uniformizer_transcendental P) ht).2, div_div, mul_comm _ a, div_eq_mul_inv]
  rw [pointDiv_apply, he, jetLoss_one_spare P ht ha]
  exact max_le (by omega) ((pole_mul_le P _ _).trans (by rw [P.pole_inv]; omega))

/-- An effective bound on the local differential denominator suffices for *both*
the plane-height input and the loss in the one-spare-digit forcing test. -/
theorem degree_pointDiv_jet_le (ht : Transcendental k t) {a : F} (ha : a ≠ 0)
    (R : Div k F) (hR : ∀ P, jetLoss P t a 1 ≤ R P) (f : F) :
    (pointDiv k f (jet ht a f)).degree ≤ 2*height k f + R.degree := by
  calc
    _ ≤ ((2:ℕ) • poleDiv k f + R).degree := Finsupp.degree_mono (fun P ↦
      (pointDiv_jet_le P ht ha f).trans (add_le_add le_rfl (hR P)))
    _ = _ := by simp

private theorem jet_prec (P : Place k F) (ht : Transcendental k t) {a : F} (ha : a ≠ 0)
    (spare : ℕ) {n : ℤ} {x u : F} (h : AtLeast P (n + spare) (x-u)) :
    AtLeast P (n-jetLoss P t a spare) (jet ht a x - jet ht a u) := by
  obtain ⟨b,hb,_⟩ := existsUnique_above P ht
  have hd := atLeast_paramDeriv P ht hb h
  rw [jet, jet, ← sub_div, ← map_sub]
  rcases hd with hz | hd
  · exact Or.inl (by rw [hz, zero_div])
  rcases eq_or_ne (paramDeriv k ht (x-u)) 0 with hz | hz
  · exact Or.inl (by rw [hz, zero_div])
  apply Or.inr
  rw [P.ord_div hz ha, jetLoss, ord_localDeriv_parameter P hb]
  omega

/-- At any prepaid depth the extra bill from the *global* differential scalar
is at most its height, independent of the number of places or witnesses. -/
theorem sum_jetLoss_le (S : Finset (Place k F)) (t a : F) (spare : ℕ) :
    ∑ P ∈ S, jetLoss P t a spare ≤ (∑ P ∈ S, jetLoss P t 1 spare) + height k a := by
  calc
    _ ≤ ∑ P ∈ S, (jetLoss P t 1 spare + P.pole a⁻¹) := Finset.sum_le_sum fun P _ ↦ by
      simp only [jetLoss, P.ord_one, add_zero, P.pole_inv, Place.zeroOrder]; omega
    _ = (∑ P ∈ S, jetLoss P t 1 spare) + ∑ P ∈ S, P.pole a⁻¹ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add_right ((sum_pole_le_height k S _).trans_eq (height_inv k a)) _

/-- An unconditional finite-fiber bound. Each distinct *base value* costs at
most `H(t)` over **all** places above it; infinity costs nothing for `a=1`.
The exact loss (e.g. `e-1` with one spare digit) can of course be much smaller. -/
theorem sum_jetLoss_le_base (S : Finset (Place k F)) (U : Finset k) (a : F) (spare : ℕ)
    (hU : ∀ P ∈ S, Above P t none ∨ ∃ u ∈ U, Above P t (some u)) :
    ∑ P ∈ S, jetLoss P t a spare ≤ U.card * height k t + height k a := by
  apply (sum_jetLoss_le S t a spare).trans
  apply add_le_add_left
  calc
    _ ≤ ∑ P ∈ S, ∑ u ∈ U, P.zeroOrder (t - algebraMap k F u) := by
      refine Finset.sum_le_sum fun P hP ↦ ?_
      rcases hU P hP with h | ⟨u,hu,h⟩
      · rw [jetLoss_infinity P h, P.ord_one, add_zero, Int.toNat_of_nonpos (by omega)]; exact Nat.zero_le _
      · rw [jetLoss_finite P h, P.ord_one, add_zero, ramificationIdx_finite]
        exact le_trans (by omega : _ ≤ P.zeroOrder (t - algebraMap k F u))
          (Finset.single_le_sum (f := fun u ↦ P.zeroOrder (t - algebraMap k F u)) (fun _ _ ↦ Nat.zero_le _) hu)
    _ = ∑ u ∈ U, ∑ P ∈ S, P.pole (t - algebraMap k F u)⁻¹ := by rw [Finset.sum_comm]; simp
    _ ≤ ∑ _u ∈ U, height k t := Finset.sum_le_sum fun u _ ↦ by
      simpa only [height_inv, height_sub_const] using sum_pole_le_height k S (t - algebraMap k F u)⁻¹
    _ = _ := by simp

/-- Scalar keys suffice for first-jet points, with no derivative contact input.
`spare=0` and `spare=1` cover raw and one-digit-enhanced scalar hits. Integrality
is required only at paying places and for partners actually used. -/
theorem force_of_scalar_jet_hits {I : Type*} {C : Div k F} {D : ℕ} {p : PlanePoly F}
    (hp : IsWall C D p) (ht : Transcendental k t) {a : F} (ha : a ≠ 0) {X : I → F}
    (hz : ∀ i, atPoint p (X i) (jet ht a (X i)) = 0) (x : F) (S : Finset (Place k F))
    (ticks : Place k F → Finset ℕ) (spare : ℕ)
    (hit : ∀ P ∈ S, ∀ j ∈ ticks P, ∃ i,
      x ∈ P.integers ∧ jet ht a x ∈ P.integers ∧ X i ∈ P.integers ∧ jet ht a (X i) ∈ P.integers ∧
      P.classKey (j/2+1+spare) x = P.classKey (j/2+1+spare) (X i))
    (bill : 2*(C.degree + D*(pointDiv k x (jet ht a x)).degree + ∑ P ∈ S, jetLoss P t a spare) <
      ∑ P ∈ S, (ticks P).card) : atPoint p x (jet ht a x) = 0 := by
  apply force_of_affine_ticks hp hz x (jet ht a x) S ticks (fun P ↦ jetLoss P t a spare) _ bill
  intro P hP j hj
  obtain ⟨i,hx,hy,hu,hv,hk⟩ := hit P hP j hj
  have h := prec_of_key hx hu (by omega) hk
  rw [Nat.cast_add (j/2+1)] at h
  refine ⟨i,hx,hy,hu,hv,?_,jet_prec P ht ha spare h⟩
  exact h.imp_right fun h ↦ by omega

end
end Audit104.SpanWall
