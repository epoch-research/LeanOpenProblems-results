import Submission.GPY.SingularDistinct

/-!
# Ordered distinct tuples versus unordered subsets

Every `k`-element subset has exactly `k!` enumerations by `Fin k`.  We prove
this in a form valid for arbitrary real weights on subsets.  It supplies the
factorial normalization in the subset version of GPY and Gallagher; it has
no analytic assumptions.
-/

open Finset
open scoped BigOperators

namespace GPY.SubsetCounting

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The image set of an ordered tuple. -/
noncomputable def tupleSet {k : ℕ} (x : Fin k → α) : Finset α :=
  Finset.univ.image x

/-- The ordered injective tuples enumerating a fixed set. -/
noncomputable def enumerations (k : ℕ) (S : Finset α) : Finset (Fin k → α) :=
  (Finset.univ.filter Function.Injective).filter (fun x => tupleSet x = S)

/-- The image of an injective `k`-tuple is a `k`-element subset. -/
theorem tupleSet_mem_powersetCard {k : ℕ} (x : Fin k → α) (hx : Function.Injective x) :
    tupleSet x ∈ (Finset.univ : Finset α).powersetCard k := by
  apply Finset.mem_powersetCard.mpr
  constructor
  · exact Finset.subset_univ _
  · simp [tupleSet, Finset.card_image_of_injective _ hx]

/-- A tuple enumerating `S` is equivalently a bijection `Fin k ≃ S`. -/
noncomputable def enumerationEquiv (k : ℕ) (S : Finset α) :
    {x : Fin k → α // x ∈ enumerations k S} ≃ (Fin k ≃ S) := by
  classical
  let toFun (x : {x : Fin k → α // x ∈ enumerations k S}) : Fin k ≃ S := by
    have hx : Function.Injective x.val := (Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).2
    have hrange : tupleSet x.val = S := (Finset.mem_filter.mp x.property).2
    let f : Fin k → S := fun i => ⟨x.val i, by
      have hi : x.val i ∈ tupleSet x.val := by simp [tupleSet]
      simpa only [hrange] using hi⟩
    apply Equiv.ofBijective f
    constructor
    · intro i j hij
      exact hx (congrArg Subtype.val hij)
    · intro y
      have hy : y.val ∈ tupleSet x.val := by rw [hrange]; exact y.property
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hy
      exact ⟨i, Subtype.ext heq⟩
  let invFun (e : Fin k ≃ S) : {x : Fin k → α // x ∈ enumerations k S} := by
    let f : Fin k → α := fun i => (e i).val
    have hf : Function.Injective f := by
      intro i j hij
      apply e.injective
      exact Subtype.ext hij
    have hrange : tupleSet f = S := by
      ext a
      constructor
      · intro ha
        obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp ha
        rw [← hia]
        exact (e i).property
      · intro ha
        obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
        apply Finset.mem_image.mpr
        exact ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, hrange⟩⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    rfl
  · intro e
    apply Equiv.ext
    intro i
    apply Subtype.ext
    rfl

/-- Each `k`-element set has exactly `k!` ordered enumerations. -/
theorem card_enumerations (k : ℕ) (S : Finset α) (hS : S.card = k) :
    (enumerations k S).card = k.factorial := by
  classical
  have hc : Fintype.card (Fin k) = Fintype.card S := by simp [hS]
  let e : Fin k ≃ S := Fintype.equivOfCardEq hc
  calc
    _ = Fintype.card {x : Fin k → α // x ∈ enumerations k S} := (Fintype.card_coe _).symm
    _ = Fintype.card (Fin k ≃ S) := Fintype.card_congr (enumerationEquiv k S)
    _ = (Fintype.card (Fin k)).factorial := Fintype.card_equiv e
    _ = k.factorial := by simp

/-- Exact ordered-to-unordered conversion for any real set weight. -/
theorem sum_distinct_eq_factorial_sum_subsets (k : ℕ) (F : Finset α → ℝ) :
    (∑ x ∈ (Finset.univ : Finset (Fin k → α)).filter Function.Injective, F (tupleSet x)) =
      (k.factorial : ℝ) * ∑ S ∈ (Finset.univ : Finset α).powersetCard k, F S := by
  classical
  let D : Finset (Fin k → α) := Finset.univ.filter Function.Injective
  let P := (Finset.univ : Finset α).powersetCard k
  have hmaps : ∀ x ∈ D, tupleSet x ∈ P := by
    intro x hx
    exact tupleSet_mem_powersetCard x (Finset.mem_filter.mp hx).2
  have hregroup := Finset.sum_fiberwise_of_maps_to hmaps (fun x => F (tupleSet x))
  change (∑ x ∈ D, F (tupleSet x)) = (k.factorial : ℝ) * ∑ S ∈ P, F S
  calc
    _ = ∑ S ∈ P, ∑ x ∈ enumerations k S, F (tupleSet x) := hregroup.symm
    _ = ∑ S ∈ P, (k.factorial : ℝ) * F S := by
      apply Finset.sum_congr rfl
      intro S hS
      have hk : S.card = k := (Finset.mem_powersetCard.mp hS).2
      calc
        _ = ∑ _x ∈ enumerations k S, F S := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
        _ = (k.factorial : ℝ) * F S := by simp [card_enumerations k S hk]
    _ = _ := by rw [Finset.mul_sum]

/-- Embed `[0,H)` into the GPY window `{1,...,H}`. -/
def windowEmbedding (H : ℕ) : Fin H ↪ ℕ where
  toFun x := x.val + 1
  inj' := by
    intro x y h
    apply Fin.ext
    change x.val + 1 = y.val + 1 at h
    exact Nat.add_right_cancel h

theorem map_windowEmbedding_univ (H : ℕ) :
    (Finset.univ : Finset (Fin H)).map (windowEmbedding H) = Finset.Icc 1 H := by
  classical
  ext n
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨x, rfl⟩
    have hx := x.isLt
    change 1 ≤ x.val + 1 ∧ x.val + 1 ≤ H
    omega
  · rintro ⟨h1, hH⟩
    refine ⟨⟨n - 1, by omega⟩, ?_⟩
    change (n - 1) + 1 = n
    omega

/-- The GPY window-subset sum is exactly the corresponding box-subset sum. -/
theorem sum_window_subsets_eq (H k : ℕ) (F : Finset ℕ → ℝ) :
    (∑ S ∈ (Finset.Icc 1 H).powersetCard k, F S) =
      ∑ T ∈ (Finset.univ : Finset (Fin H)).powersetCard k,
        F (T.map (windowEmbedding H)) := by
  rw [← map_windowEmbedding_univ H, Finset.powersetCard_map, Finset.sum_map]
  rfl

/-- Ordered distinct tuples from `[0,H)` translate to `{1,...,H}`, with
exactly `k!` orderings for each set. -/
theorem sum_distinct_eq_factorial_sum_window (H k : ℕ) (F : Finset ℕ → ℝ) :
    (∑ x ∈ GPY.SingularDistinct.distinctTuples H k,
      F ((tupleSet x).map (windowEmbedding H))) =
      (k.factorial : ℝ) *
        ∑ S ∈ (Finset.Icc 1 H).powersetCard k, F S := by
  rw [sum_window_subsets_eq H k]
  exact sum_distinct_eq_factorial_sum_subsets k (fun T => F (T.map (windowEmbedding H)))

#print axioms enumerationEquiv
#print axioms card_enumerations
#print axioms sum_distinct_eq_factorial_sum_subsets
#print axioms map_windowEmbedding_univ
#print axioms sum_distinct_eq_factorial_sum_window

end GPY.SubsetCounting
