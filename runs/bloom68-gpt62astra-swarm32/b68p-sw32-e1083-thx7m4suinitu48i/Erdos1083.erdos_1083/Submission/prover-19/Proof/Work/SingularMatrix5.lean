import Submission.Proof.Work.SingularAtlas
import Submission.Proof.Work.SingularPolyCalc5
import Submission.Proof.Work.SingularPolySlots5

/-! # A polynomial matrix for each chart of the singular atlas

Choose arbitrary finite bases for the parameter, small, and ambient spaces. One common
scalar clears the denominators in every row and column, for **all four** choices of poles:
`(‖zP‖² + 4) * (‖zN‖² + 4) * ‖n₀ + δn‖²`. It has degree at most 6. Each entry of the
cleared matrix has total degree at most 8 in the parameter coordinates. The coefficients
are real numbers; the bounds do not depend on their values or on the spaces' dimensions.

* `polynomialMatrix`, `denPolynomial`, `coord_eq_div`: the coordinatewise rational presentation.
* `span_columns`, `linearIndependent_columns`, `mem_ann_iff`, `mem_space_iff`: the true
  witness space, and division-free tests on each side of the incidence.
* `coefficientTuple`, `entry_eq_slotEval`, `den_eq_slotEval`: one fixed-size array of real
  coefficients. `SingularPolySlots5.eval_universal` treats the slots as polynomial variables.
* `exists_fieldColumns`: independent columns over the parameter field. The fixed base
  `coefficientField` works simultaneously for all four charts.
-/
noncomputable section
namespace Erdos1083.SingularMatrix5
open ConeAxes SingularCompressed SingularPolyCalc5 SingularPolySlots5 Submodule
open scoped RealInnerProductSpace

abbrev Ambient (K C P N : Type*) := K × BigSpace C P × BigSpace C N

/-- The same positive factor is used even on a constant pole chart. -/
def sphereFactor {V : Type*} [Norm V] (z : V) : ℝ := ‖z‖^2 + 4

theorem sphereFactor_pos {V : Type*} [Norm V] (z : V) : 0 < sphereFactor z := by
  unfold sphereFactor
  positivity

private theorem poly_sphereFactor {D δ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {x : D → δ → ℝ} {z : D → V} (hz : VectorPoly x 1 z) :
    VectorPoly x 2 (fun p ↦ sphereFactor (z p)) := hz.normSq.add (VectorPoly.const x 2 4)

/-- The stereographic numerator also describes the pole chart with the very same denominator. -/
theorem cleared_axisFormula {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u : UnitAxis V) (b : Bool) (z : (ℝ ∙ u.val)ᗮ) :
    sphereFactor z • (axisFormula u b z : V) = if b then sphereFactor z • u.val else
      (4 : ℝ) • z.val + (‖z‖^2 - 4) • u.val := by
  cases b with
  | true => rfl
  | false =>
    rw [axisFormula_eq]
    change sphereFactor z • ((sphereFactor z)⁻¹ • _) = _
    rw [smul_smul,mul_inv_cancel₀ (sphereFactor_pos z).ne',one_smul]
    rfl

private theorem poly_axisFormula {D δ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {x : D → δ → ℝ} (u : UnitAxis V) (b : Bool)
    {z : D → (ℝ ∙ u.val)ᗮ} (hz : VectorPoly x 1 z) :
    VectorPoly x 2 (fun p ↦ sphereFactor (z p) • (axisFormula u b (z p) : V)) := by
  simp_rw [cleared_axisFormula]
  cases b with
  | true => exact (poly_sphereFactor hz).smul (VectorPoly.const x 0 u.val)
  | false =>
    exact ((VectorPoly.const x 1 (4:ℝ)).smul (hz.map (ℝ ∙ u.val)ᗮ.subtype)).add
      ((hz.normSq.sub (VectorPoly.const x 2 4)).smul (VectorPoly.const x 0 u.val))

/-- Clearing the reflection is an identity even at `n = 0`. Nonvanishing is needed only
when undoing the scaling. -/
theorem cleared_reflection {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    (n e : SmallSpace C) : ‖n‖^2 • (ℝ ∙ n)ᗮ.reflection e =
      ‖n‖^2 • e - (2 * ⟪n,e⟫) • n := by
  by_cases hn : n = 0
  · simp [hn]
  · have h : ‖n‖^2 * (2 * ⟪n,e⟫ / ‖n‖^2) = 2 * ⟪n,e⟫ := by
      field_simp [norm_ne_zero_iff.mpr hn]
    rw [reflect_formula,smul_sub,smul_smul,h]

private theorem poly_reflection {D δ C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [FiniteDimensional ℝ C] {x : D → δ → ℝ} {n : D → SmallSpace C} (hn : VectorPoly x 1 n)
    (e : SmallSpace C) : VectorPoly x 2 (fun p ↦ ‖n p‖^2 • (ℝ ∙ n p)ᗮ.reflection e) := by
  simp_rw [cleared_reflection]
  exact (hn.normSq.smul (VectorPoly.const x 0 e)).sub
    (((VectorPoly.const x 0 (2:ℝ)).mul (hn.map ((innerₗ _).flip e))).smul hn)

/-- Assemble the two components of an axis embedding. The source and the unit axis may
have *different* denominators: the scaled tail is the product of their scaled tails. -/
private theorem poly_axis {D δ C V : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : D → δ → ℝ} {m n : ℕ}
    {d k : D → ℝ} {s : D → UnitAxis V} {a : D → SmallSpace C}
    (hd : VectorPoly x m d) (hs : VectorPoly x m (fun p ↦ d p • (s p).val))
    (ha : VectorPoly x n (fun p ↦ k p • a p)) :
    VectorPoly x (m+n) (fun p ↦ (d p * k p) • axis C (s p).val (s p).property (a p)) := by
  have he (p : D) : (d p * k p) • axis C (s p).val (s p).property (a p) =
      WithLp.toLp 2 (d p • (k p • a p).fst, (k p • a p).snd • (d p • (s p).val)) := by
    apply (WithLp.ext_iff 2).mpr
    apply Prod.ext
    · exact mul_smul ..
    · change (d p * k p) • ((a p).snd • (s p).val) = (k p * (a p).snd) • (d p • (s p).val)
      rw [smul_smul,smul_smul]
      congr 1
      ring
  simp_rw [he]
  have hc := hd.smul (ha.map (WithLp.fstₗ 2 ℝ C ℝ))
  have ht := ((ha.map (WithLp.sndₗ 2 ℝ C ℝ)).smul hs).mono (Nat.add_comm n m).le
  exact (hc.prod ht).map (WithLp.linearEquiv 2 ℝ (C × V)).symm.toLinearMap

/-- Evaluate all the entries at the same tuple of parameters. -/
def evalMatrix {δ r c : Type*} (M : Matrix r c (MvPolynomial δ ℝ)) (x : δ → ℝ) : Matrix r c ℝ :=
  M.map (MvPolynomial.eval x)

/-- Fixed slots for one common denominator and the matrices for all four charts. -/
abbrev CoeffIndex (δ κ α : Type*) := Slot δ 6 ⊕ ((Bool × Bool) × κ × α × Slot δ 8)

open Classical in
theorem card_coeffIndex (δ κ α : Type*) [Fintype δ] [Fintype κ] [Fintype α] :
    Fintype.card (CoeffIndex δ κ α) = 7 ^ Fintype.card δ +
      4 * Fintype.card κ * Fintype.card α * 9 ^ Fintype.card δ := by
  simp only [CoeffIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,card_slot]
  ring

section Atlas
variable {K C P N : Type*} [AddCommGroup K] [Module ℝ K]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    {uP : UnitAxis P} {uN : UnitAxis N} {ν : Module.Dual ℝ (SmallSpace C)} {lam : Module.Dual ℝ K}

/-- The common multiplier, as a real-valued function on `Dom`. It does not use `bits`,
`T`, `L`, `β₀`, the choice of bases, or a matrix index. -/
def denValue (n₀ : SmallSpace C) (p : Dom uP uN ν lam) : ℝ :=
  sphereFactor p.1 * (sphereFactor p.2.1 * ‖n₀ + p.2.2.1.val‖^2)

/-- Only normalization of the reflection normal is needed; the condition on `lam β₀`
from the atlas is harmless and is not needed for any denominator. -/
theorem denValue_pos (n₀ : SmallSpace C) (hn₀ : ν n₀ = 1) (p : Dom uP uN ν lam) :
    0 < denValue n₀ p := by
  have h : ν (n₀ + p.2.2.1.val) = 1 := by simp [hn₀,LinearMap.mem_ker.mp p.2.2.1.property]
  have hn : n₀ + p.2.2.1.val ≠ 0 := by intro he; simp [he] at h
  exact mul_pos (sphereFactor_pos _) (mul_pos (sphereFactor_pos _) (sq_pos_of_pos (norm_pos_iff.mpr hn)))

variable [FiniteDimensional ℝ C] [FiniteDimensional ℝ P] [FiniteDimensional ℝ N]
    {δ : Type*} [Fintype δ]

private theorem poly_denValue (n₀ : SmallSpace C) (B : Module.Basis δ ℝ (Dom uP uN ν lam)) :
    VectorPoly B.equivFun 6 (denValue (uP := uP) (uN := uN) (lam := lam) (ν := ν) n₀) := by
  have h := VectorPoly.id B
  have hn := (VectorPoly.const B.equivFun 1 n₀).add (h.snd.snd.fst.map ν.ker.subtype)
  exact (poly_sphereFactor h.fst).mul ((poly_sphereFactor h.snd.fst).mul hn.normSq)

variable (T : SmallSpace C ≃ₗᵢ[ℝ] SmallSpace C) (L : SmallSpace C →ₗ[ℝ] K)

/-- The actual denominator-cleared graph, tested by *any* fixed covector, has degree ≤ 8. -/
theorem poly_scaledGraph (n₀ : SmallSpace C) (β₀ : K) (bits : Bool × Bool)
    (B : Module.Basis δ ℝ (Dom uP uN ν lam)) (e : SmallSpace C) :
    VectorPoly B.equivFun 8 (fun p ↦ denValue n₀ p • graphMap T L (atlas uP uN ν lam n₀ β₀ bits p) e) := by
  let dp (p : Dom uP uN ν lam) := sphereFactor p.1
  let dn (p : Dom uP uN ν lam) := sphereFactor p.2.1
  let n (p : Dom uP uN ν lam) := n₀ + p.2.2.1.val
  let dr (p : Dom uP uN ν lam) := ‖n p‖^2
  let s (p : Dom uP uN ν lam) := axisFormula uP bits.1 p.1
  let t (p : Dom uP uN ν lam) := axisFormula uN bits.2 p.2.1
  have h := VectorPoly.id B
  have hp : VectorPoly B.equivFun 2 dp := poly_sphereFactor h.fst
  have hN : VectorPoly B.equivFun 2 dn := poly_sphereFactor h.snd.fst
  have hn : VectorPoly B.equivFun 1 n := (VectorPoly.const _ 1 n₀).add (h.snd.snd.fst.map ν.ker.subtype)
  have hr : VectorPoly B.equivFun 2 dr := hn.normSq
  have hb := (VectorPoly.const B.equivFun 1 β₀).add (h.snd.snd.snd.fst.map lam.ker.subtype)
  have hw := h.snd.snd.snd.snd.map (Module.Dual.eval ℝ (SmallSpace C) e)
  have hk := (poly_denValue n₀ B).smul ((hw.smul hb).sub (VectorPoly.const _ 2 (L (T.symm e))))
  have ha : VectorPoly B.equivFun 0 (fun _ ↦ (1:ℝ) • T.symm e) := VectorPoly.const _ 0 _
  have hp' : VectorPoly B.equivFun 2 (fun p ↦ dp p • axis C (s p).val (s p).property (T.symm e)) := by
    simpa only [mul_one] using poly_axis (k := fun _ ↦ (1:ℝ)) (s := s) (a := fun _ ↦ T.symm e)
      hp (poly_axisFormula uP bits.1 h.fst) ha
  have hn' := poly_axis (s := t) (d := dn) (k := dr) (a := fun p ↦ (ℝ ∙ n p)ᗮ.reflection e)
    hN (poly_axisFormula uN bits.2 h.snd.fst) (poly_reflection hn e)
  have hpos : VectorPoly B.equivFun 8 (fun p ↦ denValue n₀ p • axis C (s p).val (s p).property (T.symm e)) := by
    have he (p : Dom uP uN ν lam) : denValue n₀ p = (dn p * dr p) * dp p := mul_comm ..
    simp_rw [he]
    simpa only [smul_smul] using ((hN.mul hr).smul hp').mono (by decide : 6 ≤ 8)
  have hneg : VectorPoly B.equivFun 8 (fun p ↦ denValue n₀ p •
      axis C (t p).val (t p).property ((ℝ ∙ n p)ᗮ.reflection e)) := by
    simpa only [smul_smul,denValue,dp,dn,dr,n] using (hp.smul hn').mono (by decide : 6 ≤ 8)
  exact hk.prod (hpos.prod hneg)

variable (n₀ : SmallSpace C) (β₀ : K) (bits : Bool × Bool) (B : Module.Basis δ ℝ (Dom uP uN ν lam))

/-- In any parameter basis, a single polynomial denominator shared even across pole choices. -/
def denPolynomial : MvPolynomial δ ℝ := (poly_denValue n₀ B).scalar.choose

theorem totalDegree_denPolynomial : (denPolynomial n₀ B).totalDegree ≤ 6 :=
  (poly_denValue n₀ B).scalar.choose_spec.1

theorem eval_denPolynomial (p : Dom uP uN ν lam) :
    MvPolynomial.eval (B.equivFun p) (denPolynomial n₀ B) = denValue n₀ p :=
  (poly_denValue n₀ B).scalar.choose_spec.2 p

/-- Positivity on **all of coordinate space**, not just on a restricted chart domain. -/
theorem denPolynomial_pos (hn₀ : ν n₀ = 1) (x : δ → ℝ) :
    0 < MvPolynomial.eval x (denPolynomial n₀ B) := by
  obtain ⟨p,rfl⟩ := B.equivFun.surjective x
  rw [eval_denPolynomial]
  exact denValue_pos n₀ hn₀ p

variable {α κ : Type*} (S : Module.Basis α ℝ (SmallSpace C)) (A : Module.Basis κ ℝ (Ambient K C P N))

/-- Rows are ambient coordinates, columns are small basis vectors. There are no divisions
in any entry. No orthonormality or adapted-basis condition is imposed. -/
def polynomialMatrix : Matrix κ α (MvPolynomial δ ℝ) :=
  Matrix.of fun i j ↦ (poly_scaledGraph T L n₀ β₀ bits B (S j) (A.coord i)).choose

local notation "Φ" => polynomialMatrix T L n₀ β₀ bits B S A
local notation "χ" => SingularCompressed.atlas uP uN ν lam n₀ β₀ bits

theorem totalDegree_polynomialMatrix (i : κ) (j : α) : (Φ i j).totalDegree ≤ 8 :=
  (poly_scaledGraph T L n₀ β₀ bits B (S j) (A.coord i)).choose_spec.1

/-- The polynomial entries evaluated at `p` are the actual graph coordinates, all scaled
by the same real multiplier. This multiplication identity does not assume normalization. -/
theorem eval_polynomialMatrix (p : Dom uP uN ν lam) (i : κ) (j : α) :
    evalMatrix Φ (B.equivFun p) i j = denValue n₀ p * A.repr (graphMap T L (χ p) (S j)) i := by
  refine ((poly_scaledGraph T L n₀ β₀ bits B (S j) (A.coord i)).choose_spec.2 p).trans ?_
  exact (A.coord i).map_smul (denValue n₀ p) _

/-- A pole-free rational expression for every coordinate of every original generator. -/
theorem coord_eq_div (hn₀ : ν n₀ = 1) (p : Dom uP uN ν lam) (i : κ) (j : α) :
    A.repr (graphMap T L (χ p) (S j)) i =
      evalMatrix Φ (B.equivFun p) i j / MvPolynomial.eval (B.equivFun p) (denPolynomial n₀ B) := by
  rw [eval_polynomialMatrix,eval_denPolynomial]
  field_simp [(denValue_pos n₀ hn₀ p).ne']

/-- A single, fixed-length tuple of real constants for the denominator and all four charts.
In particular no field-of-definition restriction is made on the chart data. -/
def coefficientTuple : CoeffIndex δ κ α → ℝ :=
  Sum.elim (coeffSlots 6 (denPolynomial n₀ B)) fun z ↦
    coeffSlots 8 (polynomialMatrix T L n₀ β₀ z.1 B S A z.2.1 z.2.2.1) z.2.2.2

local notation "θ" => coefficientTuple T L n₀ β₀ B S A

theorem den_eq_slotEval (x : δ → ℝ) :
    MvPolynomial.eval x (denPolynomial n₀ B) = slotEval (fun s ↦ θ (.inl s)) x :=
  eval_eq_slotEval _ (totalDegree_denPolynomial n₀ B) _

theorem entry_eq_slotEval (x : δ → ℝ) (i : κ) (j : α) :
    evalMatrix Φ x i j = slotEval (fun s ↦ θ (.inr (bits,i,j,s))) x :=
  eval_eq_slotEval _ (totalDegree_polynomialMatrix T L n₀ β₀ bits B S A i j) _

/-- The concrete base field generated by the stored coefficients, independent of the
witness point and of the selected chart. A larger base field may be used instead. -/
def coefficientField : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range θ)

private theorem slotEval_mem_adjoin {F : Type*} [Field F] [Algebra F ℝ] {d : ℕ}
    {c : Slot δ d → ℝ} (hc : ∀ s, c s ∈ Set.range (algebraMap F ℝ)) (x : δ → ℝ) :
    slotEval c x ∈ IntermediateField.adjoin F (Set.range x) := by
  apply slotEval_mem _ (fun i ↦ IntermediateField.subset_adjoin F _ (Set.mem_range_self i))
  intro s
  obtain ⟨a,ha⟩ := hc s
  exact ha ▸ (IntermediateField.adjoin F (Set.range x)).algebraMap_mem a

/-- The entries lie in the field of the parameter tuple over any field containing the
fixed coefficient table. There is no claim that the coefficients themselves are rational. -/
theorem entry_mem_adjoin (F : Type*) [Field F] [Algebra F ℝ] (hc : ∀ k, θ k ∈ Set.range (algebraMap F ℝ))
    (x : δ → ℝ) (i : κ) (j : α) : evalMatrix Φ x i j ∈ IntermediateField.adjoin F (Set.range x) := by
  rw [entry_eq_slotEval]
  exact slotEval_mem_adjoin (fun s ↦ hc (.inr (bits,i,j,s))) x

/-- The same field contains even the unscaled, rational graph coordinates. -/
theorem coord_mem_adjoin (F : Type*) [Field F] [Algebra F ℝ] (hc : ∀ k, θ k ∈ Set.range (algebraMap F ℝ))
    (hn₀ : ν n₀ = 1) (p : Dom uP uN ν lam) (i : κ) (j : α) :
    A.repr (graphMap T L (χ p) (S j)) i ∈ IntermediateField.adjoin F (Set.range (B.equivFun p)) := by
  rw [coord_eq_div T L n₀ β₀ bits B S A hn₀,den_eq_slotEval T L n₀ β₀ B S A]
  exact div_mem (entry_mem_adjoin T L n₀ β₀ bits B S A F hc _ i j)
    (slotEval_mem_adjoin (fun s ↦ hc (.inl s)) _)

variable [Fintype κ]

theorem columns_eq (p : Dom uP uN ν lam) :
    (evalMatrix Φ (B.equivFun p)).col = fun j ↦ denValue n₀ p • A.equivFun (graphMap T L (χ p) (S j)) := by
  funext j i
  exact eval_polynomialMatrix T L n₀ β₀ bits B S A p i j

/-- The evaluated polynomial columns are independent over the reals, everywhere. -/
theorem linearIndependent_columns (hn₀ : ν n₀ = 1) (p : Dom uP uN ν lam) :
    LinearIndependent ℝ (evalMatrix Φ (B.equivFun p)).col := by
  rw [columns_eq]
  let f := graphMap T L (χ p)
  have hf := S.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr (graphMap_injective T L _))
  have hi := hf.map' A.equivFun.toLinearMap (LinearMap.ker_eq_bot.mpr A.equivFun.injective)
  exact hi.units_smul (fun _ ↦ Units.mk0 (denValue n₀ p) (denValue_pos n₀ hn₀ p).ne')

/-- The column space in ambient coordinates is exactly the atlas witness space. -/
theorem span_columns (hn₀ : ν n₀ = 1) (p : Dom uP uN ν lam) :
    span ℝ (Set.range (evalMatrix Φ (B.equivFun p)).col) =
      (space T L (χ p)).map A.equivFun.toLinearMap := by
  rw [columns_eq,Set.range_smul,span_smul_eq_of_isUnit _ _ (denValue_pos n₀ hn₀ p).ne'.isUnit]
  let F := A.equivFun.toLinearMap.comp (graphMap T L (χ p))
  change span ℝ (Set.range (F ∘ S)) = _
  rw [Set.range_comp,← Submodule.map_span,S.span_eq,Submodule.map_top]
  exact LinearMap.range_comp ..

/-- The red test contains no divisions and uses only matrix entries and covector values. -/
theorem mem_ann_iff (hn₀ : ν n₀ = 1) (p : Dom uP uN ν lam) (q : Module.Dual ℝ (Ambient K C P N)) :
    q ∈ (space T L (χ p)).dualAnnihilator ↔ ∀ j, ∑ i, evalMatrix Φ (B.equivFun p) i j * q (A i) = 0 := by
  rw [ann_iff_basis T L S]
  have h (j : α) : ∑ i, evalMatrix Φ (B.equivFun p) i j * q (A i) =
      denValue n₀ p * q (graphMap T L (χ p) (S j)) := by
    simp only [eval_polynomialMatrix,mul_assoc,← Finset.mul_sum]
    congr 1
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg q (A.sum_repr (graphMap T L (χ p) (S j)))
  simp only [h,mul_eq_zero,(denValue_pos n₀ hn₀ p).ne',false_or]

/-- The blue test is solvability of a finite system of polynomial equations. -/
theorem mem_space_iff [Fintype α] (hn₀ : ν n₀ = 1) (p : Dom uP uN ν lam) (v : Ambient K C P N) :
    v ∈ space T L (χ p) ↔ ∃ c : α → ℝ, ∀ i, A.repr v i = ∑ j, evalMatrix Φ (B.equivFun p) i j * c j := by
  have hm : v ∈ space T L (χ p) ↔ A.equivFun v ∈ span ℝ (Set.range (evalMatrix Φ (B.equivFun p)).col) := by
    rw [span_columns T L n₀ β₀ bits B S A hn₀,mem_map_equiv,LinearEquiv.symm_apply_apply]
  rw [hm,mem_span_range_iff_exists_fun]
  refine exists_congr fun c ↦ ?_
  have h (i : κ) : (∑ j, c j • (evalMatrix Φ (B.equivFun p)).col j) i =
      ∑ j, evalMatrix Φ (B.equivFun p) i j * c j := by
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm ..
  exact ⟨fun he i ↦ ((congrFun he i).symm.trans (h i)),fun he ↦ funext fun i ↦ (h i).trans (he i).symm⟩

theorem rank_evalMatrix [Fintype α] (hn₀ : ν n₀ = 1) (p : Dom uP uN ν lam) :
    (evalMatrix Φ (B.equivFun p)).rank = Fintype.card α := by
  rw [Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card (linearIndependent_columns T L n₀ β₀ bits B S A hn₀ p)]

/-- Column-first order for the rank lemmas: real independence descends to independence
of the actual field-valued columns. No infrastructure about algebraic independence is needed. -/
theorem exists_fieldColumns (F : Type*) [Field F] [Algebra F ℝ] (hc : ∀ k, θ k ∈ Set.range (algebraMap F ℝ))
    (hn₀ : ν n₀ = 1) (p : Dom uP uN ν lam) :
    let H := IntermediateField.adjoin F (Set.range (B.equivFun p))
    ∃ v : α → κ → H, LinearIndependent H v ∧ ∀ j i, (v j i : ℝ) = evalMatrix Φ (B.equivFun p) i j := by
  let H := IntermediateField.adjoin F (Set.range (B.equivFun p))
  let v (j : α) (i : κ) : H := ⟨_,entry_mem_adjoin T L n₀ β₀ bits B S A F hc (B.equivFun p) i j⟩
  refine ⟨v,?_,fun _ _ ↦ rfl⟩
  let inc : (κ → H) →ₗ[H] (κ → ℝ) := LinearMap.pi fun i ↦ (Algebra.linearMap H ℝ).comp (LinearMap.proj i)
  exact LinearIndependent.of_comp inc ((linearIndependent_columns T L n₀ β₀ bits B S A hn₀ p).restrict_scalars' H)

/-- Unconditional choice of coefficient field for `exists_fieldColumns`. Only the `δ`
coordinates of `p` need be adjoined after this single fixed base is chosen. -/
theorem exists_coefficientFieldColumns (hn₀ : ν n₀ = 1) (p : Dom uP uN ν lam) :
    let F := coefficientField T L n₀ β₀ B S A
    let H := IntermediateField.adjoin F (Set.range (B.equivFun p))
    ∃ v : α → κ → H, LinearIndependent H v ∧ ∀ j i, (v j i : ℝ) = evalMatrix Φ (B.equivFun p) i j := by
  let F := coefficientField T L n₀ β₀ B S A
  have h (k : CoeffIndex δ κ α) : θ k ∈ F := IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self k)
  exact exists_fieldColumns T L n₀ β₀ bits B S A F (fun k ↦ ⟨⟨θ k,h k⟩,rfl⟩) hn₀ p

end Atlas
end Erdos1083.SingularMatrix5
