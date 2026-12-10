import Submission.HeightCut

/-! # Ultraproducts of row fields with a logarithmic height

The row fields may be unrelated, and need not be algebraically closed. We use a
quotient of the product ring so that all ring operations are represented pointwise.
-/

open Filter
namespace Erdos104.RowField
variable {I : Type*} (U : Ultrafilter I)

/-- The eventually-zero ideal exists for an arbitrary family of commutative rings. -/
def vanish (R : I → Type*) [∀ i, CommRing (R i)] : Ideal (∀ i, R i) where
  carrier := {x | ∀ᶠ i in U, x i = 0}
  zero_mem' := Eventually.of_forall (fun _ ↦ rfl)
  add_mem' := fun {x y} hx hy ↦ hx.and hy |>.mono (fun i ⟨hi,hj⟩ ↦ by simp [hi,hj])
  smul_mem' := fun r {x} hx ↦ hx.mono (fun i hi ↦ by simp [hi])

abbrev Ring (R : I → Type*) [∀ i, CommRing (R i)] := (∀ i, R i) ⧸ vanish U R

abbrev mk {R : I → Type*} [∀ i, CommRing (R i)] : (∀ i, R i) →+* Ring U R :=
  Ideal.Quotient.mk _

lemma mk_eq {R : I → Type*} [∀ i, CommRing (R i)] {x y : ∀ i, R i} :
    mk U x = mk U y ↔ ∀ᶠ i in U, x i = y i := by
  rw [Ideal.Quotient.eq]
  change (∀ᶠ i in U, x i - y i = 0) ↔ _
  simp only [sub_eq_zero]

lemma mk_zero_iff {R : I → Type*} [∀ i, CommRing (R i)] {x : ∀ i, R i} :
    mk U x = 0 ↔ ∀ᶠ i in U, x i = 0 := Ideal.Quotient.eq_zero_iff_mem

/-- Over fields this ideal is maximal already, with no maximal-ideal choice. -/
instance maximal (K : I → Type*) [∀ i, Field (K i)] : (vanish U K).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · change ¬∀ᶠ i in U, (1:K i) = 0
    simp [Filter.NeBot.ne]
  · intro J x hJ hx hmem
    change ¬∀ᶠ i in U, x i = 0 at hx
    have h := (Ultrafilter.eventually_not.mpr hx)
    have ha : 1 - x⁻¹*x ∈ vanish U K := by
      exact h.mono fun i hi ↦ by change 1-(x i)⁻¹*x i=0; simp [hi]
    have hb := J.add_mem (hJ ha) (J.mul_mem_left x⁻¹ hmem)
    simpa only [sub_add_cancel] using hb

noncomputable instance field (K : I → Type*) [∀ i, Field (K i)] : Field (Ring U K) :=
  Ideal.Quotient.field _

variable {K : I → Type*} [∀ i, Field (K i)]

lemma mk_inv (x : ∀ i, K i) : mk U x⁻¹ = (mk U x)⁻¹ := by
  by_cases hz : mk U x = 0
  · rw [hz, inv_zero]
    exact (mk_zero_iff U).mpr (((mk_zero_iff U).mp hz).mono fun i hi ↦ by simp [hi])
  · apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← (mk U).map_one]
    apply (mk_eq U).mpr
    exact (Ultrafilter.eventually_not.mpr (mt (mk_zero_iff U).mpr hz)).mono (fun i hi ↦ by simp [hi])

instance charZero (K : I → Type*) [∀ i, Field (K i)] [∀ i, CharZero (K i)] : CharZero (Ring U K) := by
  constructor
  intro m n h
  have he : mk U (m : ∀ i,K i) = mk U (n : ∀ i,K i) := by simpa using h
  obtain ⟨i,hi⟩ := ((mk_eq U).mp he).exists
  exact_mod_cast (show (m:K i) = n from hi)

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable (h : ∀ i, K i → G)

/-- The height of any representative, in the ordered ultrapower of the height range. -/
noncomputable def height (x : Ring U K) : Germ (U : Filter I) G :=
  (fun i ↦ h i ((Ideal.Quotient.mk_surjective x).choose i) : I → G)

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] in
@[simp] lemma height_mk (x : ∀ i,K i) :
    height U h (mk U x) = (fun i ↦ h i (x i) : I → G) := by
  apply Germ.coe_eq.mpr
  apply ((mk_eq U).mp (Ideal.Quotient.mk_surjective (mk U x)).choose_spec).mono
  intro i hi
  exact congrArg (h i) hi

variable (rh : ∀ i, HeightCut.Rules (h i))

omit [IsOrderedAddMonoid G] in
include rh in
/-- Every elementary height rule is inherited by the ultrapower height. -/
theorem height_rules : HeightCut.Rules (height U h) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨x⟩
    change 0 ≤ height U h (mk U x)
    rw [height_mk]
    exact Germ.coe_le.mpr (Eventually.of_forall fun i ↦ (rh i).nonneg _)
  · rw [← (mk U).map_zero,height_mk]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ (rh i).zero_eq)
  · rw [← (mk U).map_one,height_mk]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ (rh i).one_eq)
  · rintro ⟨x⟩ ⟨y⟩
    change height U h (mk U x+mk U y) ≤ height U h (mk U x)+height U h (mk U y)
    rw [← map_add,height_mk,height_mk,height_mk]
    exact Germ.coe_le.mpr (Eventually.of_forall fun i ↦ (rh i).add_le _ _)
  · rintro ⟨x⟩ ⟨y⟩
    change height U h (mk U x*mk U y) ≤ height U h (mk U x)+height U h (mk U y)
    rw [← map_mul,height_mk,height_mk,height_mk]
    exact Germ.coe_le.mpr (Eventually.of_forall fun i ↦ (rh i).mul_le _ _)
  · rintro ⟨x⟩
    change height U h (mk U x)⁻¹ = height U h (mk U x)
    rw [← mk_inv,height_mk,height_mk]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ (rh i).inv_eq _)
  · rintro ⟨x⟩
    change height U h (-(mk U x)) = height U h (mk U x)
    rw [← map_neg,height_mk,height_mk]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ (rh i).neg_eq _)
  · rintro ⟨x⟩
    change height U h ((mk U x)^2) = 2 • height U h (mk U x)
    rw [← map_pow,height_mk,height_mk]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun i ↦ (rh i).sq_eq _)

variable (H : I → G) (hH : ∀ᶠ i in U, 0 ≤ H i)

/-- The external negligible-height subfield in the ultraproduct of the actual row fields. -/
noncomputable def small : Subfield (Ring U K) :=
  HeightCut.small (height_rules U h rh) (H : Germ (U:Filter I) G) (Germ.coe_le.mpr hH)

lemma mem_small_mk (x : ∀ i,K i) :
    mk U x ∈ small U h rh H hH ↔ ∀ n : ℕ, ∀ᶠ i in U, n • h i (x i) ≤ H i := by
  change (∀ n : ℕ, n • height U h (mk U x) ≤ _) ↔ _
  rw [height_mk]
  rfl

/-- If one fixed multiple outruns the reference height, this element is transcendental
relative to the entire negligible-height subfield. -/
theorem high_trans (x : ∀ i,K i) (n : ℕ) (high : ∀ᶠ i in U, H i < n • h i (x i)) :
    Transcendental (small U h rh H hH) (mk U x) := by
  intro halg
  have hx := HeightCut.mem_of_algebraic (height_rules U h rh) _ (Germ.coe_le.mpr hH) halg
  have hh := (mem_small_mk U h rh H hH x).mp hx n
  obtain ⟨i,hi,hi'⟩ := (high.and hh).exists
  exact (not_lt_of_ge hi') hi

end Erdos104.RowField
