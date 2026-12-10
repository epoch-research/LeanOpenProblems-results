import Submission.DiscriminantBudget
import Submission.TC.FieldTheory.FunctionField.Place.Extension.Fundamental
import Submission.TC.FieldTheory.FunctionField.Place.Extension.Degree
import Submission.TC.FieldTheory.FunctionField.Place.Approximation
import Submission.TC.FieldTheory.FunctionField.Divisor.ProductFormula

/-! # Total ramification bounded by the poles of a single field basis

Over an algebraically closed constant field the local trace bound and the
product formula sum up to a common linear budget. Tested places are arbitrary.
-/

open TauCeti Module Finset
namespace Erdos104.PlaceBudget

variable {k F K : Type*} [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K]
  [Algebra F K] [IsScalarTower k F K] [FiniteDimensional F K]

noncomputable def placesOver (K : Type*) [Field K] [Algebra k K] [Algebra F K]
    [IsScalarTower k F K] [FiniteDimensional F K] (p : Place k F) : Finset (Place k K) :=
  (Place.finite_setOf_restrict_eq (k':=k) (F':=K) k F p).toFinset

lemma mem_placesOver (p : Place k F) (w : Place k K) :
    w ∈ placesOver K p ↔ Place.restrict k F w = p := by
  rw [placesOver,Set.Finite.mem_toFinset]; rfl

private lemma place_ord {L : Type*} [Field L] [Algebra k L] (p : Place k L) (x : L) :
    ord p.valuation x = p.ord x := (Place.ord_def p x).symm

variable [IsAlgClosed k] [Algebra.IsSeparable F K]

theorem place_discriminant_bound (hF : IsFunctionField k F) (hK : IsFunctionField k K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι F K) (E : Place k K→ℤ)
    (hb : ∀w j, - E w ≤ w.ord (b j)) (p : Place k F) :
    ∑w ∈ placesOver K p, ((Place.ramificationIdx F w:ℤ)-1) ≤
      p.ord (Algebra.discr F b) + 2*(∑w ∈ placesOver K p,E w) := by
  classical
  let s := placesOver K p
  have hrel (w : Place k K) : Place.relativeDegree k F w=1 := by
    have h := Place.degree_eq_degree_restrict_mul_relativeDegree k F w
    rwa [Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hK,
      Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hF, one_mul, eq_comm] at h
  have hfib : Fiber p.valuation (fun w : s ↦ w.val.valuation)
      (fun w : s ↦ Place.ramificationIdx F w.val) := by
    refine ⟨fun w ↦ Place.ramificationIdx_pos _ _,?_,?_,?_⟩
    · intro w y
      rw [place_ord, place_ord, Place.ord_algebraMap_restrict k F w.val,
        (mem_placesOver p _).mp w.property]
    · intro m
      obtain ⟨u, hu, hw⟩ := Place.exists_ne_zero_forall_ord_eq (P:=fun w : s ↦ w.val)
        Subtype.val_injective m
      exact ⟨u,hu,fun w ↦ (place_ord _ _).trans (hw w)⟩
    · rw [← Finset.sum_subtype s (fun _ ↦ Iff.rfl) (fun w ↦ Place.ramificationIdx F w)]
      simpa only [hrel,mul_one] using
        Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable (k':=k) (F':=K) k F p (mem_placesOver p)
  have h := hfib.discriminant_bound b (fun w : s ↦ E w.val) (fun w j ↦ by
    simpa only [place_ord] using hb w.val j)
  rw [Finset.sum_subtype s (fun _ ↦ Iff.rfl) (fun w ↦ (Place.ramificationIdx F w:ℤ)-1),
    Finset.sum_subtype s (fun _ ↦ Iff.rfl) E]
  simpa only [place_ord] using h

/-- For any finite family of tested places, the total ramification is at most
twice the joint pole allowance of a single field basis. No bound on extension
degree or uniform ramification index is needed. -/
theorem ramification_budget (hF : IsFunctionField k F) (hK : IsFunctionField k K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι F K) (E : Divisor k K)
    (hb : ∀w j, - E w ≤ w.ord (b j)) (S : Finset (Place k K)) :
    ∑w ∈ S, ((Place.ramificationIdx F w:ℤ)-1) ≤ 2 * Divisor.degree E := by
  classical
  let z := Units.mk0 (Algebra.discr F b) (Algebra.discr_not_zero_of_basis F b)
  let D := Divisor.principal hF z
  let Q := D.support ∪ (S ∪ E.support).image (fun w : Place k K ↦ Place.restrict k F w)
  let U := Q.biUnion (placesOver K)
  have hd p : D p = p.ord (Algebra.discr F b) := Divisor.coeff_principal hF z p
  have hu : S ∪ E.support ⊆ U := by
    intro w hw
    apply Finset.mem_biUnion.mpr
    exact ⟨_,mem_union_right _ (mem_image_of_mem _ hw),(mem_placesOver _ w).mpr rfl⟩
  have hdis : (↑Q : Set (Place k F)).PairwiseDisjoint (placesOver K) := by
    intro x _ y _ hxy
    exact Finset.disjoint_left.mpr fun {w} hw hw' ↦ hxy (((mem_placesOver x w).mp hw).symm.trans
      ((mem_placesOver y w).mp hw'))
  have h0 : ∑p∈Q,D p=0 := by
    calc
      _ = ∑p∈D.support,D p := (Finset.sum_subset (Finset.subset_union_left (s₂:=_))
        (fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx)).symm
      _ = _ := (Divisor.degree_apply_of_isAlgClosed hF D).symm.trans (Divisor.degree_principal hF z)
  have hE : ∑w∈U,E w=Divisor.degree E := by
    rw [Divisor.degree_apply_of_isAlgClosed hK E]
    exact (Finset.sum_subset (Finset.subset_union_right.trans hu)
      (fun w _ hw ↦ Finsupp.notMem_support_iff.mp hw)).symm
  have hsum := Finset.sum_le_sum (s:=Q) (fun p _ ↦ place_discriminant_bound hF hK b E hb p)
  rw [← Finset.sum_biUnion hdis, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_biUnion hdis] at hsum
  simp only [← hd] at hsum
  rw [h0,zero_add] at hsum
  have hp (w : Place k K) : 0 ≤ (Place.ramificationIdx F w:ℤ)-1 := by
    have := Place.ramificationIdx_pos F w
    omega
  rw [← hE]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left.trans hu)
    (fun i _ _ ↦ hp i)).trans hsum

end Erdos104.PlaceBudget
