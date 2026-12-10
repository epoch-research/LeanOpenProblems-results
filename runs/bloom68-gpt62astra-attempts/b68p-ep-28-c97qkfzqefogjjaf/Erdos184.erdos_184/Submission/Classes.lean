import Submission.Basic
import Submission.ClassesPartition
import Submission.ClassesCodegreeReserve
import Submission.ClassesEdgeReserve

/-! # Local preprocessing: codegree classes and one joint reserve

`EG.local_preprocessing` gives a numerical cutoff followed by `∀ n ≥ cutoff,
∀ {V} [DecidableEq V], ...`. It returns `P : Finset (Finset V)` and `R : Finset V`.

* `Classes.IsClassPartition n U E X P`: the members of `P` are nonempty,
  pairwise disjoint and have union `X`. There are at most `n^.02` of them,
  and two distinct vertices of a member have codegree at least `n^.90`.
  `Classes.classOf P : V → Finset V` is the total class map (`∅` off `X`).
* `Classes.IsReserve n U E P R`: `R ⊆ U`, `|R| ≤ n^.99`, all `n^.90`-good
  pairs have at least `n^.80` common neighbors in `R`, and any two classes
  with at least `n^1.50` edges between them keep at least `n^1.26` edges in `R`.
  `edgesBetween (inside E R) C D` counts actual unordered edges with both ends in `R`.

The partition and reserve also have standalone eventual theorems,
`Classes.exists_class_partition` and `Classes.exists_reserve`.
-/

namespace EG

universe u

namespace Classes

open Filter

/-- Both reserve guarantees hold for the same vertex set. `good_pairs` even
applies across classes, and `rich_pairs` does not need a distinctness test. -/
structure IsReserve {V : Type*} [DecidableEq V] (n : ℕ) (U : Finset V) (E : ES V)
    (P : Finset (Finset V)) (R : Finset V) : Prop where
  subset : R ⊆ U
  count_le : (R.card : ℝ) ≤ (n : ℝ)^(0.99 : ℝ)
  good_pairs : ∀ x ∈ U, ∀ y ∈ U, (n : ℝ)^(0.90 : ℝ) ≤ (commonNb U E x y).card →
    (n : ℝ)^(0.80 : ℝ) ≤ (commonNb R E x y).card
  rich_pairs : ∀ C ∈ P, ∀ D ∈ P, (n : ℝ)^(1.50 : ℝ) ≤ (edgesBetween E C D).card →
    (n : ℝ)^(1.26 : ℝ) ≤ (edgesBetween (inside E R) C D).card

/-- The reserve estimate specialized to distinct members of a single class. -/
theorem IsReserve.same_class {V : Type*} [DecidableEq V] {n : ℕ} {U X R C : Finset V}
    {E : ES V} {P : Finset (Finset V)} (hR : IsReserve n U E P R)
    (hP : IsClassPartition n U E X P) (hX : X ⊆ U) (hC : C ∈ P)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    (n : ℝ)^(0.80 : ℝ) ≤ (commonNb R E x y).card := by
  have hsub := (hP.toIsPartitionOf.subset hC).trans hX
  exact hR.good_pairs x (hsub hx) y (hsub hy) (hP.codegree C hC x hx y hy hne)

/-- A joint reserve for *any given* family of at most `n^.02` subsets of `U`.
No degree assumption, prior partition construction, or randomness is needed. -/
theorem exists_reserve : ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type u} [DecidableEq V] (U : Finset V) (E : ES V) (P : Finset (Finset V)),
    U.card = n → (∀ C ∈ P, C ⊆ U) → (P.card : ℝ) ≤ (n : ℝ)^(0.02 : ℝ) →
    ∃ R, IsReserve n U E P R := by
  filter_upwards [exists_codegree_reserve.{u}, exists_edge_reserve.{u},
    eventually_mul_rpow_le 4 (show (0.95 : ℝ) < 0.99 by norm_num),
    eventually_mul_rpow_le 8 (show (0.94 : ℝ) < 0.99 by norm_num)] with n hng hne hg he
  intro V _ U E P hc hP hlen
  obtain ⟨A, hAU, hA, hgood⟩ := hng U E hc
  obtain ⟨B, hBU, hB, hrich⟩ := hne U E P hc hP hlen
  refine ⟨A ∪ B, Finset.union_subset hAU hBU, ?_, ?_, ?_⟩
  · have h : ((A ∪ B).card : ℝ) ≤ A.card + B.card := by exact_mod_cast Finset.card_union_le A B
    linarith only [h, hA, hB, hg, he]
  · intro x hx y hy hxy
    apply (hgood x hx y hy hxy).trans
    exact_mod_cast Finset.card_le_card (commonNb_mono (H := A ∪ B) Finset.subset_union_left E x y)
  · intro C hC D hD hCD
    apply (hrich C hC D hD hCD).trans
    exact_mod_cast Finset.card_le_card (edgesBetween_inside_mono E C D (H := A ∪ B) Finset.subset_union_right)

end Classes

/-- Local geometric preprocessing. The cutoff is outside the quantifier over
vertex types. No degree condition is imposed outside `X`, and in particular
`X = ∅` is allowed. -/
theorem local_preprocessing : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ {V : Type u} [DecidableEq V] (U : Finset V) (E : ES V) (X : Finset V),
    U.card = n → X ⊆ U → Good U E → (∀ x ∈ X, (n : ℝ)^(0.999 : ℝ) ≤ deg E x) →
    ∃ (P : Finset (Finset V)) (R : Finset V),
      Classes.IsClassPartition n U E X P ∧ Classes.IsReserve n U E P R := by
  apply Filter.eventually_atTop.mp
  filter_upwards [Classes.exists_class_partition.{u}, Classes.exists_reserve.{u}] with n hpart hres
  intro V _ U E X hc hX hG hd
  obtain ⟨P, hP⟩ := hpart U E X hc hX hG hd
  obtain ⟨R, hR⟩ := hres U E P hc (fun _ h => (hP.toIsPartitionOf.subset h).trans hX) hP.count_le
  exact ⟨P, R, hP, hR⟩

end EG
