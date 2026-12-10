import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.QuadraticForm.Real

/-! # Signed coordinates for a real quadratic form, including its radical

`coordinates Q` is a quadratic isometry onto the product of the positive, negative and
radical coordinate blocks. It is an equivalence even for a degenerate `Q`. The standard
form and its associated pairing ignore the third block. Choices of bases and coordinate
orderings are noncanonical. No inner product or norm on the original space is required.

* `quotientCoordinates Q` gives the induced isometry on `V ⧸ Q.radical`.
* `wittChart Q hp hn` realizes `k` hyperbolic pairs with pairing `a·b' + b·a'`.
* `isGreatest_null_finrank Q` gives the attained maximum, *including* the radical.
  `finrank_le_of_null_disjoint` bounds the dimension transverse to the radical.
-/

noncomputable section

namespace Erdos1083.SignedCoords

open QuadraticMap
open scoped BigOperators

/-- Real column coordinates, including the zero-dimensional case. -/
abbrev Coord (d : ℕ) := Fin d → ℝ

/-- In order: positive, negative, radical. -/
abbrev Model (p n r : ℕ) := Coord p × Coord n × Coord r

/-- The signed dot product; no term involves the radical coordinates. -/
def pairing (p n r : ℕ) : LinearMap.BilinForm ℝ (Model p n r) :=
  let f := LinearMap.fst ℝ (Coord p) (Coord n × Coord r)
  let g := (LinearMap.fst ℝ (Coord n) (Coord r)).comp (LinearMap.snd ℝ (Coord p) _)
  (dotProductBilin ℝ ℝ).compl₁₂ f f - (dotProductBilin ℝ ℝ).compl₁₂ g g

theorem pairing_apply {p n r : ℕ} (x y : Model p n r) :
    pairing p n r x y = dotProduct x.1 y.1 - dotProduct x.2.1 y.2.1 := rfl

/-- The quadratic form `∑ xᵢ² − ∑ yⱼ²` on triples `(x,y,z)`. -/
def form (p n r : ℕ) : QuadraticForm ℝ (Model p n r) := (pairing p n r).toQuadraticMap

theorem form_apply {p n r : ℕ} (x : Model p n r) :
    form p n r x = (∑ i, x.1 i ^ 2) - ∑ j, x.2.1 j ^ 2 := by
  simp only [pow_two]; rfl

@[simp] theorem associated_form (p n r : ℕ) : associated (form p n r) = pairing p n r :=
  associated_left_inverse ℝ fun x y ↦ by
    rw [pairing_apply, pairing_apply, dotProduct_comm x.1 y.1, dotProduct_comm x.2.1 y.2.1]

/-- Partition the original index set, without discarding zero weights. -/
private def splitIndex {ι : Type*} (w : ι → ℝ) :
    {i // 0 < w i} ⊕ {i // w i < 0} ⊕ {i // w i = 0} ≃ ι where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  invFun i := if hp : 0 < w i then .inl ⟨i, hp⟩ else if hn : w i < 0 then .inr (.inl ⟨i, hn⟩)
    else .inr (.inr ⟨i, le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)⟩)
  left_inv := by
    rintro (⟨i, hp⟩ | ⟨i, hn⟩ | ⟨i, hz⟩)
    · simp [hp]
    · simp [hn, hn.not_gt]
    · simp [hz]
  right_inv i := by
    by_cases hp : 0 < w i
    · simp [hp]
    · by_cases hn : w i < 0 <;> simp [hp, hn]

/-- Reindex a diagonal form whose positive and negative weights are already normalized. -/
private def regroup {ι : Type*} [Fintype ι] {p n r : ℕ} (w : ι → ℝ)
    (d : Fin p ⊕ Fin n ⊕ Fin r ≃ ι) (hp : ∀ i, w (d (.inl i)) = 1)
    (hn : ∀ j, w (d (.inr (.inl j))) = -1) (hz : ∀ k, w (d (.inr (.inr k))) = 0) :
    (weightedSumSquares ℝ w).IsometryEquiv (form p n r) where
  toLinearEquiv := (LinearEquiv.funCongrLeft ℝ ℝ d).trans <|
    (LinearEquiv.sumArrowLequivProdArrow (Fin p) (Fin n ⊕ Fin r) ℝ ℝ).trans <|
      (LinearEquiv.refl ℝ _).prodCongr (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin r) ℝ ℝ)
  map_app' x := by
    change (∑ i, x (d (.inl i)) * x (d (.inl i))) -
      (∑ j, x (d (.inr (.inl j))) * x (d (.inr (.inl j)))) = _
    rw [weightedSumSquares_apply, ← d.sum_comp (fun i ↦ w i • (x i * x i))]
    simp only [Fintype.sum_sum_type, hp, hn, hz, one_smul, neg_smul, zero_smul,
      Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- On the model, radical membership is exactly vanishing of *both* active blocks. -/
theorem mem_radical_form_iff {p n r : ℕ} (x : Model p n r) :
    x ∈ (form p n r).radical ↔ x.1 = 0 ∧ x.2.1 = 0 := by
  rw [radical_eq_ker_associated, LinearMap.mem_ker, associated_form, LinearMap.ext_iff]
  constructor
  · intro h
    constructor
    · funext i
      simpa [pairing_apply] using h (Pi.single i 1, 0, 0)
    · funext j
      simpa [pairing_apply] using h (0, Pi.single j 1, 0)
  · rintro ⟨hp, hn⟩ y
    simp [pairing_apply, hp, hn]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Sylvester's normal form with the three cardinalities given by the intrinsic invariants. -/
theorem equivalent_form (Q : QuadraticForm ℝ V) :
    Q.Equivalent (form (sigPos Q) (sigNeg Q) (Module.finrank ℝ Q.radical)) := by
  classical
  obtain ⟨w, hw, he⟩ := Q.equivalent_one_zero_neg_one_weighted_sum_squared
  let ep : {i // 0 < w i} ≃ Fin (sigPos Q) := Finite.equivFinOfCardEq
    (QuadraticForm.sigPos_of_equiv_weightedSumSquares he).symm
  let en : {i // w i < 0} ≃ Fin (sigNeg Q) := Finite.equivFinOfCardEq
    (QuadraticForm.sigNeg_of_equiv_weightedSumSquares he).symm
  let ez : {i // w i = 0} ≃ Fin (Module.finrank ℝ Q.radical) := Finite.equivFinOfCardEq
    (QuadraticForm.finrank_radical_of_equiv_weightedSumSquares he).symm
  let d := (ep.symm.sumCongr (en.symm.sumCongr ez.symm)).trans (splitIndex w)
  refine he.trans ⟨regroup w d ?_ ?_ ?_⟩
  · intro i
    have h := (ep.symm i).property
    change w (ep.symm i) = 1
    rcases hw (ep.symm i) with h' | h' | h' <;> linarith
  · intro i
    have h := (en.symm i).property
    change w (en.symm i) = -1
    rcases hw (en.symm i) with h' | h' | h' <;> linarith
  · intro i
    exact (ez.symm i).property

/-- A chosen signed-coordinate quadratic isometry. Use `.symm` to synthesize a vector from
an arbitrary triple and `.toLinearEquiv` for the underlying linear equivalence. -/
def coordinates (Q : QuadraticForm ℝ V) :
    Q.IsometryEquiv (form (sigPos Q) (sigNeg Q) (Module.finrank ℝ Q.radical)) :=
  (equivalent_form Q).some

/-- Variant for using previously computed inertia values as the target's type indices. -/
def coordinatesOf (Q : QuadraticForm ℝ V) {p n r : ℕ} (hp : sigPos Q = p) (hn : sigNeg Q = n)
    (hr : Module.finrank ℝ Q.radical = r) : Q.IsometryEquiv (form p n r) :=
  hp ▸ hn ▸ hr ▸ coordinates Q

theorem apply_coordinates (Q : QuadraticForm ℝ V) (v : V) :
    Q v = (∑ i, (coordinates Q v).1 i ^ 2) - ∑ j, (coordinates Q v).2.1 j ^ 2 :=
  ((coordinates Q).map_app v).symm.trans (form_apply _)

theorem apply_coordinates_symm (Q : QuadraticForm ℝ V)
    (x : Coord (sigPos Q)) (y : Coord (sigNeg Q)) (z : Coord (Module.finrank ℝ Q.radical)) :
    Q ((coordinates Q).symm (x, y, z)) = (∑ i, x i ^ 2) - ∑ j, y j ^ 2 :=
  ((coordinates Q).symm.map_app _).trans (form_apply _)

/-- The pairing uses the half-polar (`associated`), not the unhalved `polarBilin`. -/
theorem associated_coordinates (Q : QuadraticForm ℝ V) (v w : V) :
    associated Q v w = dotProduct (coordinates Q v).1 (coordinates Q w).1 -
      dotProduct (coordinates Q v).2.1 (coordinates Q w).2.1 := by
  rw [← pairing_apply, ← associated_form]
  simp only [associated, associated_apply, ← map_add, IsometryEquiv.map_app]

theorem mem_radical_iff_coordinates (Q : QuadraticForm ℝ V) (v : V) :
    v ∈ Q.radical ↔ (coordinates Q v).1 = 0 ∧ (coordinates Q v).2.1 = 0 := by
  rw [← mem_radical_form_iff, ← (coordinates Q).map_radical, Submodule.mem_map_equiv]
  simp

/-- Delete the radical block. Unlike `coordinates Q`, this map need not be injective. -/
def reduce (Q : QuadraticForm ℝ V) : V →ₗ[ℝ] Coord (sigPos Q) × Coord (sigNeg Q) :=
  ((LinearMap.fst ℝ _ _).prod ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))).comp
    (coordinates Q).toLinearMap

@[simp] theorem reduce_apply (Q : QuadraticForm ℝ V) (v : V) :
    reduce Q v = ((coordinates Q v).1, (coordinates Q v).2.1) := rfl

@[simp] theorem ker_reduce (Q : QuadraticForm ℝ V) : (reduce Q).ker = Q.radical := by
  ext v
  rw [LinearMap.mem_ker, reduce_apply, Prod.ext_iff, mem_radical_iff_coordinates]
  rfl

theorem reduce_surjective (Q : QuadraticForm ℝ V) : Function.Surjective (reduce Q) := by
  rintro ⟨x, y⟩
  exact ⟨(coordinates Q).symm (x, y, 0), by simp⟩

/-- The two-block model for the quotient by the radical. -/
def reducedForm (p n : ℕ) : QuadraticForm ℝ (Coord p × Coord n) :=
  (form p n 0).comp ((LinearMap.fst ℝ _ _).prod ((LinearMap.snd ℝ _ _).prod 0))

theorem reducedForm_apply {p n : ℕ} (t : Coord p × Coord n) :
    reducedForm p n t = (∑ i, t.1 i ^ 2) - ∑ j, t.2 j ^ 2 := form_apply (t.1, t.2, (0 : Coord 0))

/-- The induced quadratic isometry of the actual quotient, with both factors kept. -/
def quotientCoordinates (Q : QuadraticForm ℝ V) :
    (Q.lift Q.radical le_rfl).IsometryEquiv (reducedForm (sigPos Q) (sigNeg Q)) where
  toLinearEquiv := (Q.radical.quotEquivOfEq _ (ker_reduce Q).symm).trans
    ((reduce Q).quotKerEquivOfSurjective (reduce_surjective Q))
  map_app' t := Submodule.Quotient.induction_on Q.radical t fun v ↦ (coordinates Q).map_app v

@[simp] theorem quotientCoordinates_mk (Q : QuadraticForm ℝ V) (v : V) :
    quotientCoordinates Q (Submodule.Quotient.mk v) = reduce Q v := rfl

/-- A convenient representative of the inverse quotient chart. -/
theorem quotientCoordinates_symm (Q : QuadraticForm ℝ V) (t : Coord (sigPos Q) × Coord (sigNeg Q)) :
    (quotientCoordinates Q).symm t = Submodule.Quotient.mk ((coordinates Q).symm (t.1, t.2, 0)) := by
  apply (quotientCoordinates Q).injective
  simp

/-! ## Totally null witnesses -/

/-- Extend by zero in the remaining coordinates. -/
def pad {k d : ℕ} (_h : k ≤ d) : Coord k →ₗ[ℝ] Coord d where
  toFun a i := if hi : i.val < k then a ⟨i.val, hi⟩ else 0
  map_add' a b := by
    funext i
    by_cases hi : i.val < k <;> simp [hi]
  map_smul' c a := by
    funext i
    by_cases hi : i.val < k <;> simp [hi]

@[simp] theorem pad_castLE {k d : ℕ} (h : k ≤ d) (a : Coord k) (i : Fin k) :
    pad h a (Fin.castLE h i) = a i := by simp [pad, i.isLt]

theorem pad_injective {k d : ℕ} (h : k ≤ d) : Function.Injective (pad h) := by
  intro a b e
  funext i
  simpa using congr_fun e (Fin.castLE h i)

@[simp] theorem dotProduct_pad {k d : ℕ} (h : k ≤ d) (a b : Coord k) :
    dotProduct (pad h a) (pad h b) = dotProduct a b := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [dotProduct, Fin.sum_univ_add]
  simp [pad, dotProduct]

variable (Q : QuadraticForm ℝ V) {k : ℕ} (hp : k ≤ sigPos Q) (hn : k ≤ sigNeg Q)

/-- A totally null chart, including *all* radical directions. -/
def nullChart : Coord k × Coord (Module.finrank ℝ Q.radical) →ₗ[ℝ] V :=
  (coordinates Q).symm.toLinearMap.comp <|
    ((pad hp).comp (LinearMap.fst ℝ _ _)).prod
      (((pad hn).comp (LinearMap.fst ℝ _ _)).prod (LinearMap.snd ℝ _ _))

@[simp] theorem coordinates_nullChart (t : Coord k × Coord (Module.finrank ℝ Q.radical)) :
    coordinates Q (nullChart Q hp hn t) = (pad hp t.1, pad hn t.1, t.2) :=
  (coordinates Q).apply_symm_apply _

theorem nullChart_injective : Function.Injective (nullChart Q hp hn) := by
  intro a b e
  have he := congrArg (coordinates Q) e
  simp only [coordinates_nullChart] at he
  exact Prod.ext (pad_injective hp (congrArg Prod.fst he)) (congrArg (fun z ↦ z.2.2) he)

@[simp] theorem nullChart_null (t : Coord k × Coord (Module.finrank ℝ Q.radical)) :
    Q (nullChart Q hp hn t) = 0 := by
  rw [← (coordinates Q).map_app, coordinates_nullChart]
  change dotProduct (pad hp t.1) (pad hp t.1) - dotProduct (pad hn t.1) (pad hn t.1) = 0
  simp

theorem finrank_nullChart_range :
    Module.finrank ℝ (nullChart Q hp hn).range = k + Module.finrank ℝ Q.radical := by
  rw [LinearMap.finrank_range_of_inj (nullChart_injective Q hp hn), Module.finrank_prod,
    Module.finrank_fin_fun, Module.finrank_fin_fun]

theorem radical_le_nullChart_range : Q.radical ≤ (nullChart Q hp hn).range := by
  intro v hv
  obtain ⟨hp₀, hn₀⟩ := (mem_radical_iff_coordinates Q v).mp hv
  refine ⟨(0, (coordinates Q v).2.2), (coordinates Q).injective ?_⟩
  change coordinates Q (nullChart Q hp hn (0, (coordinates Q v).2.2)) = coordinates Q v
  rw [coordinates_nullChart]
  simp [hp₀, hn₀, Prod.ext_iff]

@[simp] theorem nullChart_mem_radical_iff (t : Coord k × Coord (Module.finrank ℝ Q.radical)) :
    nullChart Q hp hn t ∈ Q.radical ↔ t.1 = 0 := by
  rw [mem_radical_iff_coordinates, coordinates_nullChart]
  change pad hp t.1 = 0 ∧ pad hn t.1 = 0 ↔ t.1 = 0
  exact ⟨fun h ↦ pad_injective hp (by simpa using h.1), fun h ↦ by simp [h]⟩

/-- Paired Witt coordinates `(a,b,z)`: the active blocks of the signed chart are the
zero-extensions of `a + b/2` and `a - b/2`. Thus the two coordinate axes are dual
null `k`-planes. The output is in `V`, not merely in the quotient by the radical. -/
def wittChart : Model k k (Module.finrank ℝ Q.radical) →ₗ[ℝ] V :=
  let a := LinearMap.fst ℝ (Coord k) (Coord k × Coord (Module.finrank ℝ Q.radical))
  let tail := LinearMap.snd ℝ (Coord k) (Coord k × Coord (Module.finrank ℝ Q.radical))
  let b := (LinearMap.fst ℝ _ _).comp tail
  let z := (LinearMap.snd ℝ _ _).comp tail
  let half := (1 / 2 : ℝ) • b
  (coordinates Q).symm.toLinearMap.comp <|
    ((pad hp).comp (a + half)).prod (((pad hn).comp (a - half)).prod z)

@[simp] theorem coordinates_wittChart (t : Model k k (Module.finrank ℝ Q.radical)) :
    coordinates Q (wittChart Q hp hn t) =
      (pad hp (t.1 + (1 / 2 : ℝ) • t.2.1), pad hn (t.1 - (1 / 2 : ℝ) • t.2.1), t.2.2) :=
  (coordinates Q).apply_symm_apply _

theorem wittChart_injective : Function.Injective (wittChart Q hp hn) := by
  intro t u e
  have he := congrArg (coordinates Q) e
  simp only [coordinates_wittChart] at he
  have h₁ := pad_injective hp (congrArg Prod.fst he)
  have h₂ := pad_injective hn (congrArg (fun z ↦ z.2.1) he)
  have hcoord (i : Fin k) : t.1 i = u.1 i ∧ t.2.1 i = u.2.1 i := by
    have h := congr_fun h₁ i
    have h' := congr_fun h₂ i
    change t.1 i + 1 / 2 * t.2.1 i = u.1 i + 1 / 2 * u.2.1 i at h
    change t.1 i - 1 / 2 * t.2.1 i = u.1 i - 1 / 2 * u.2.1 i at h'
    constructor <;> linarith
  exact Prod.ext (funext fun i ↦ (hcoord i).1)
    (Prod.ext (funext fun i ↦ (hcoord i).2) (congrArg (fun z ↦ z.2.2) he))

theorem associated_wittChart (t u : Model k k (Module.finrank ℝ Q.radical)) :
    associated Q (wittChart Q hp hn t) (wittChart Q hp hn u) =
      dotProduct t.1 u.2.1 + dotProduct t.2.1 u.1 := by
  rw [associated_coordinates, coordinates_wittChart, coordinates_wittChart]
  dsimp only
  simp only [dotProduct_pad, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

@[simp] theorem apply_wittChart (t : Model k k (Module.finrank ℝ Q.radical)) :
    Q (wittChart Q hp hn t) = 2 * dotProduct t.1 t.2.1 := by
  rw [← associated_eq_self_apply ℝ Q, associated_wittChart, dotProduct_comm t.2.1 t.1, two_mul]

/-- Sharp uniform upper bound for totally null subspaces, including the radical. -/
theorem finrank_le_of_null (U : Submodule ℝ V) (hU : ∀ v ∈ U, Q v = 0) :
    Module.finrank ℝ U ≤ min (sigPos Q) (sigNeg Q) + Module.finrank ℝ Q.radical := by
  have h₁ := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) (V := U)
    (fun v hv ↦ (hU v hv).le)
  have h₂ := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := U)
    (fun v hv ↦ by simp [hU v hv])
  rw [sigPos_neg] at h₂
  have hdim := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  omega

/-- Only the radical directions actually in a null subspace need be charged. -/
theorem finrank_le_of_null_inf (U : Submodule ℝ V) (hU : ∀ v ∈ U, Q v = 0) :
    Module.finrank ℝ U ≤ min (sigPos Q) (sigNeg Q) + Module.finrank ℝ ↥(U ⊓ Q.radical) := by
  have h := finrank_le_of_null Q (U ⊔ Q.radical) (by
    intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    rw [add_comm, (mem_radical_iff'.mp hb).2, hU a ha])
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U Q.radical
  omega

theorem finrank_le_of_null_disjoint (U : Submodule ℝ V) (hU : ∀ v ∈ U, Q v = 0)
    (hd : Disjoint U Q.radical) : Module.finrank ℝ U ≤ min (sigPos Q) (sigNeg Q) := by
  have h := finrank_le_of_null_inf Q U hU
  rw [hd.eq_bot, finrank_bot, add_zero] at h
  exact h

/-- The upper bound is attained, also for semidefinite, zero and nondegenerate forms. -/
theorem isGreatest_null_finrank : IsGreatest
    {d | ∃ U : Submodule ℝ V, Module.finrank ℝ U = d ∧ ∀ v ∈ U, Q v = 0}
    (min (sigPos Q) (sigNeg Q) + Module.finrank ℝ Q.radical) := by
  let hp' := min_le_left (sigPos Q) (sigNeg Q)
  let hn' := min_le_right (sigPos Q) (sigNeg Q)
  constructor
  · refine ⟨(nullChart Q hp' hn').range, finrank_nullChart_range Q hp' hn', ?_⟩
    rintro v ⟨t, rfl⟩
    exact nullChart_null Q hp' hn' t
  · rintro d ⟨U, rfl, hU⟩
    exact finrank_le_of_null Q U hU

end Erdos1083.SignedCoords
