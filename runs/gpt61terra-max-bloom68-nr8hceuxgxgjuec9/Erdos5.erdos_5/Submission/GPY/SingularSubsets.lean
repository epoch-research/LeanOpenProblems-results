import Submission.GPY.SubsetCounting
import Submission.GPY.DivisorExpansion

/-!
# Fixed-cutoff singular-series mean over GPY window subsets

We translate the fixed finite Euler-product mean from ordered distinct tuples
in `[0,H)` to unordered subsets of `{1,...,H}`.  The exact factor is `1/k!`.
The infinite-prime tail of Gallagher's theorem remains separate.
-/

open Finset Filter
open scoped BigOperators Topology

namespace GPY.SingularSubsets

open GPY.SingularLocal GPY.SingularBoxes GPY.SingularDistinct GPY.SubsetCounting
open GPY.DivisorExpansion

/-- Residue classes occupied by a finite set of integer shifts. -/
noncomputable def setResidues (q : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (fun h => h % q)

/-- The normalized singular-series local factor of an unordered set. -/
noncomputable def setLocalFactor (q : ℕ) (S : Finset ℕ) : ℝ :=
  (((q : ℝ) - ((setResidues q S).card : ℝ)) / (q : ℝ)) /
    (1 - 1 / (q : ℝ)) ^ S.card

/-- The finite singular-series product associated to a subset. -/
noncomputable def setEulerProduct {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (S : Finset ℕ) : ℝ := ∏ i, setLocalFactor (q i) S

/-- Translation by 1 permutes the residue classes, written as an embedding
from `Fin q` to the representatives `0,...,q-1`. -/
def rotateResidue (q : ℕ) : Fin q ↪ ℕ where
  toFun a := (a.val + 1) % q
  inj' := by
    intro a b hab
    apply Fin.ext
    change (a.val + 1) % q = (b.val + 1) % q at hab
    have h := (shifted_residue_iff (q := q) (a := b.val) (n := a.val) (h := 1) b.isLt).mp hab
    simpa [Nat.mod_eq_of_lt a.isLt] using h

/-- Translating all tuple coordinates by 1 does not change the number of
occupied residue classes. -/
theorem card_setResidues_window_tuple {q H k : ℕ} (hq : 0 < q) (x : Fin k → Fin H) :
    (setResidues q ((tupleSet x).map (windowEmbedding H))).card =
      (occupied k (fun j =>
        (⟨(x j).val % q, Nat.mod_lt _ hq⟩ : Fin q))).card := by
  classical
  let y : Fin k → Fin q := fun j => ⟨(x j).val % q, Nat.mod_lt _ hq⟩
  have heq : setResidues q ((tupleSet x).map (windowEmbedding H)) =
      (occupied k y).map (rotateResidue q) := by
    ext n
    simp only [setResidues, tupleSet, occupied, Finset.mem_image, Finset.mem_map,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, ⟨u, ⟨i, rfl⟩, rfl⟩, hv⟩
      refine ⟨y i, ⟨i, rfl⟩, ?_⟩
      change ((x i).val % q + 1) % q = n
      change ((x i).val + 1) % q = n at hv
      simpa [Nat.mod_add_mod] using hv
    · rintro ⟨v, ⟨i, rfl⟩, hv⟩
      refine ⟨windowEmbedding H (x i), ⟨x i, ⟨i, rfl⟩, rfl⟩, ?_⟩
      change ((x i).val + 1) % q = n
      change ((x i).val % q + 1) % q = n at hv
      simpa [Nat.mod_add_mod] using hv
  rw [heq, Finset.card_map]

/-- The set-factor equals the original ordered local factor for an
injective tuple, including the translated window coordinates. -/
theorem setLocalFactor_window_tuple {q H k : ℕ} (hq : 0 < q)
    (x : Fin k → Fin H) (hx : Function.Injective x) :
    setLocalFactor q ((tupleSet x).map (windowEmbedding H)) =
      localFactor k (fun j => (⟨(x j).val % q, Nat.mod_lt _ hq⟩ : Fin q)) := by
  have hcard : ((tupleSet x).map (windowEmbedding H)).card = k := by
    simp [tupleSet, Finset.card_image_of_injective _ hx]
  have hr := card_setResidues_window_tuple hq x
  simp only [setLocalFactor, localFactor, freeClasses, Fintype.card_fin, hcard, hr]

/-- At every distinct tuple, the unordered-set finite Euler product is the
ordered finite Euler product. -/
theorem setEulerProduct_window_tuple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (H k : ℕ) (x : Fin k → Fin H)
    (hx : Function.Injective x) :
    setEulerProduct q ((tupleSet x).map (windowEmbedding H)) =
      finiteEulerProduct q hq k H x := by
  classical
  unfold setEulerProduct finiteEulerProduct
  apply Finset.prod_congr rfl
  intro i hi
  exact setLocalFactor_window_tuple (by have := hq i; omega) x hx

/-- The exact finite-cutoff ordered sum is `k!` times the GPY subset sum. -/
theorem distinct_euler_sum_eq_factorial_window_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (H k : ℕ) :
    (∑ x ∈ distinctTuples H k, finiteEulerProduct q hq k H x) =
      (k.factorial : ℝ) *
        ∑ S ∈ (Finset.Icc 1 H).powersetCard k, setEulerProduct q S := by
  classical
  have h := sum_distinct_eq_factorial_sum_window H k (setEulerProduct q)
  apply Eq.trans _ h
  apply Finset.sum_congr rfl
  intro x hx
  have hxin : Function.Injective x := (Finset.mem_filter.mp hx).2
  exact (setEulerProduct_window_tuple q hq H k x hxin).symm

/-- Finite-cutoff Gallagher averaging in the GPY subset convention.  The
constant is `1/k!` and the cutoff is fixed as `H → ∞`. -/
theorem tendsto_window_subsets_finiteEulerProduct_mean
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j))) (k : ℕ) :
    Tendsto (fun H : ℕ =>
      (∑ S ∈ (Finset.Icc 1 H).powersetCard k, setEulerProduct q S) / (H : ℝ) ^ k)
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  have hlim := (tendsto_distinct_finiteEulerProduct_mean q hq hpair k).const_mul
    (1 / (k.factorial : ℝ))
  simp only [mul_one] at hlim
  apply hlim.congr'
  filter_upwards [] with H
  rw [distinct_euler_sum_eq_factorial_window_sum q hq H k]
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  field_simp

#print axioms rotateResidue
#print axioms card_setResidues_window_tuple
#print axioms setLocalFactor_window_tuple
#print axioms distinct_euler_sum_eq_factorial_window_sum
#print axioms tendsto_window_subsets_finiteEulerProduct_mean

end GPY.SingularSubsets
