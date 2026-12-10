import Submission.Proof.DiscBudgetFiber
import Submission.Proof.DiscBudgetLocal

/-! # Discriminant budget for the clock of an actual finite function field

The total excess `∑ (e_P - 1)`, **including infinity**, is bounded by twice
the degree of any common pole envelope of a field basis. The intrinsic
one-spare-digit loss of `SpanWall` sees just the finite part. No different or
canonical divisor formula is assumed.
-/

namespace Audit104.DiscBudget
open Height LocalDeriv SpanWall Module
noncomputable section
open scoped Classical
variable {k F ι : Type*} [Field k] [Field F] [IsAlgClosed k] [CharZero k] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
local notation "K₀" => RatFunc k
local notation "T₀" => clock k F

variable (k) in
/-- The part of the excess above the poles of a parameter, *not* charged by `jetLossDiv`. -/
def infinityExcessDiv (t : F) : Div k F := (poleDiv k t).mapRange (fun n ↦ n - 1) rfl

/-- The full excess of a transcendental parameter, including all of its poles. -/
def parameterExcessDiv {t : F} (ht : Transcendental k t) : Div k F :=
  jetLossDiv ht 1 + infinityExcessDiv k t

theorem parameterExcessDiv_apply {t : F} (ht : Transcendental k t) {P : Place k F} {a : Option k}
    (ha : Above P t a) : parameterExcessDiv ht P = ramificationIdx P t a - 1 := by
  rw [parameterExcessDiv, Finsupp.add_apply, jetLossDiv_apply, infinityExcessDiv,
    Finsupp.mapRange_apply, poleDiv_apply]
  cases a with
  | none => rw [jetLoss_infinity P ha, P.ord_one, ramificationIdx_infinity]; omega
  | some u =>
    have h₀ : ¬ Above P t none := by
      intro h
      have he : (none : Option k) = some u := (existsUnique_above P ht).unique h ha
      cases he
    rw [above_infinity_iff] at h₀
    rw [jetLoss_finite P ha, P.ord_one]; unfold Place.pole; omega

variable (k F) in
/-- The full excess divisor for the distinguished clock. -/
def ramificationDiv : Div k F := parameterExcessDiv (clock_transcendental k F)

theorem ramificationDiv_apply {P : Place k F} {a : Option k} (ha : Above P T₀ a) :
    ramificationDiv k F P = ramificationIdx P T₀ a - 1 := parameterExcessDiv_apply _ ha

theorem sum_ramificationDiv_fiber (a : Option k) :
    (∑ P ∈ (fiberDiv k F a).support, ramificationDiv k F P) + (fiberDiv k F a).support.card =
      finrank K₀ F := by
  let s := (fiberDiv k F a).support
  calc
    _ = ∑ P ∈ s, (ramificationDiv k F P + 1) := by simp [s, Finset.sum_add_distrib]
    _ = ∑ P ∈ s, fiberDiv k F a P := Finset.sum_congr rfl fun P hp ↦ by
      have ha := (mem_fiber k F a P).1 hp
      rw [ramificationDiv_apply ha, fiberDiv_apply, Nat.sub_add_cancel (ramificationIdx_pos P ha)]
    _ = _ := degree_fiberDiv k F a

variable [Fintype ι]

/-- The signed discriminant estimate on one whole fiber, including a possibly
ramified infinity fiber. It applies even if the discriminant has a pole. -/
theorem ramification_fiber_le (b : Basis ι K₀ F) {A : Div k F} (hb : ∀ i, b i ∈ L A) (a : Option k) :
    (∑ P ∈ (fiberDiv k F a).support, ramificationDiv k F P : ℕ) ≤
      (basePlace k a).ord (Algebra.discr K₀ b) + 2 * (∑ P ∈ (fiberDiv k F a).support, A P : ℕ) := by
  have h := local_discr_bound (basePlace k a) (ord_baseParam k a) (fiberDiv k F a).support
    (fun P ↦ by rw [map_baseParam]; exact mem_fiber k F a P) b hb
  have hs := sum_ramificationDiv_fiber (F := F) a
  rw [finrank_eq_card_basis b] at hs
  omega

/-- The full global discriminant budget. Sum over enough base values to cover
both the excess upstairs and the signed divisor of the discriminant downstairs;
the latter contributes zero by the product formula on `RatFunc k` itself. -/
theorem degree_ramificationDiv_le (b : Basis ι K₀ F) {A : Div k F} (hb : ∀ i, b i ∈ L A) :
    (ramificationDiv k F).degree ≤ 2 * A.degree := by
  let D := ramificationDiv k F
  let Δ := Algebra.discr K₀ b
  let Z := Finsupp.ofSupportFinite (fun Q : Place k K₀ ↦ Q.ord Δ) (finite_ord k Δ)
  let e := basePlaceEquiv k
  let U := D.support.image (clockValue k F) ∪ Z.support.image e.symm
  let S (a : Option k) := (fiberDiv k F a).support
  let V := U.biUnion S
  have hD : D.support ⊆ V := by
    intro P hP
    refine Finset.mem_biUnion.mpr ⟨clockValue k F P, Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hP), (mem_fiber ..).2 ((clockValue_eq_iff ..).1 rfl)⟩
  have hZ : Function.support (fun Q : Place k K₀ ↦ Q.ord Δ) ⊆ ↑(U.image e) := by
    intro Q hQ
    exact Finset.mem_image.mpr ⟨e.symm Q, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr (show Z Q ≠ 0 from hQ))), e.apply_symm_apply Q⟩
  have hzero : ∑ a ∈ U, (e a).ord Δ = 0 := calc
    _ = ∑ Q ∈ U.image e, Q.ord Δ := (Finset.sum_image e.injective.injOn).symm
    _ = ∑ᶠ Q : Place k K₀, Q.ord Δ := (finsum_eq_sum_of_support_subset _ hZ).symm
    _ = 0 := productFormula k Δ
  have hlocal (a : Option k) : ((∑ P ∈ S a, D P : ℕ) : ℤ) ≤ (e a).ord Δ + 2 * (∑ P ∈ S a, A P : ℕ) :=
    ramification_fiber_le b hb a
  have h := Finset.sum_le_sum (s := U) fun a _ ↦ hlocal a
  have hdisj := support_pairwiseDisjoint k F U
  rw [Finset.sum_add_distrib, hzero, zero_add, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    ← Finset.sum_biUnion hdisj, ← Finset.sum_biUnion hdisj] at h
  have hl : D.degree ≤ ∑ P ∈ V, D P := Finset.sum_le_sum_of_subset hD
  have hr := sum_le_degree A V
  change D.degree ≤ 2 * A.degree
  change ((∑ P ∈ V, D P : ℕ) : ℤ) ≤ 2 * (∑ P ∈ V, A P : ℕ) at h
  omega

/-- Quantitative bridge for the intrinsic one-spare-digit jet loss. -/
theorem degree_jetLossDiv_clock_le (b : Basis ι K₀ F) {A : Div k F} (hb : ∀ i, b i ∈ L A) :
    (jetLossDiv (clock_transcendental k F) 1).degree ≤ 2 * A.degree := by
  have h := degree_ramificationDiv_le b hb
  rw [ramificationDiv, parameterExcessDiv, map_add] at h; omega

/-- A global differential scalar incurs at most its height in addition. -/
theorem degree_jetLossDiv_clock_scalar_le (b : Basis ι K₀ F) {A : Div k F} (hb : ∀ i, b i ∈ L A) (a : F) :
    (jetLossDiv (clock_transcendental k F) a).degree ≤ 2 * A.degree + height k a :=
  (degree_jetLossDiv_le _ _).trans (add_le_add_left (degree_jetLossDiv_clock_le b hb) _)

/-- Independent companion estimate for the extension degree. -/
theorem finrank_le_degree_add_one (b : Basis ι K₀ F) {A : Div k F} (hb : ∀ i, b i ∈ L A) :
    finrank K₀ F ≤ A.degree + 1 := by
  have h := finrank_L_coeffDiv_ge b hb 0
  simpa [coeffDiv] using h.trans (finrank_L_le _)

end
end Audit104.DiscBudget
