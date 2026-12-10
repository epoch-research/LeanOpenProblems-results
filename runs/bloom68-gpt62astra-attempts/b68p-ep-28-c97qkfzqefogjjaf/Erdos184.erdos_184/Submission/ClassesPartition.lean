import Submission.ClassesCounting
import Submission.ClassesPeel
import Submission.ClassesBounds

/-! # The codegree partition for the high-degree vertices

`exists_class_partition` is uniform in the ambient type and does not assume
that type is finite. The witness `P : Finset (Finset V)` has exactly the
vertices of `X` in its disjoint, nonempty classes. Numerical bounds are real
powers (all decimal exponents are exact).
-/

namespace EG.Classes

open Filter

universe u

/-- The partition used by local retirement. The inherited `cover`, `nonempty`
and `disjoint` fields express partition of `X` (not of the helper vertices). -/
structure IsClassPartition {V : Type*} [DecidableEq V] (n : ℕ) (U : Finset V) (E : ES V)
    (X : Finset V) (P : Finset (Finset V)) : Prop extends IsPartitionOf X P where
  count_le : (P.card : ℝ) ≤ (n : ℝ) ^ (0.02 : ℝ)
  codegree : ∀ C ∈ P, CodegreeClass U E ((n : ℝ) ^ (0.90 : ℝ)) C

/-- For all sufficiently large `n`, uniformly in `V`, partition any prescribed
set of degree-`≥ n^.999` vertices using at most `n^.02` codegree classes. -/
theorem exists_class_partition : ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type u} [DecidableEq V] (U : Finset V) (E : ES V) (X : Finset V),
    U.card = n → X ⊆ U → Good U E → (∀ x ∈ X, (n : ℝ) ^ (0.999 : ℝ) ≤ deg E x) →
    ∃ P, IsClassPartition n U E X P := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_mul_rpow_le 2 (show (-0.2 : ℝ) < -0.012 by norm_num),
    eventually_geometric_cutoff (p := 1) (a := 0.012) (b := 0.02)
      (by norm_num) (by norm_num) (by norm_num)] with n hn hgap hcut
  intro V _ U E X hc hX hG hd
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let f := (n : ℝ) ^ (-0.012 : ℝ)/2
  have hf : f ≤ 1 := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hn' (show (-0.012 : ℝ) ≤ 0 by norm_num)
    dsimp only [f]; linarith
  have hs : (X.card : ℝ) ≤ n := by exact_mod_cast hc ▸ Finset.card_le_card hX
  let k := ⌊(n : ℝ) ^ (0.02 : ℝ)⌋₊
  have hk : (X.card : ℝ) * (1-f)^k < 1 := calc
    _ ≤ (n : ℝ) * (1-f)^k := mul_le_mul_of_nonneg_right hs (pow_nonneg (sub_nonneg.mpr hf) _)
    _ < 1 := by simpa only [Real.rpow_one] using hcut
  obtain ⟨P, hP, hQ, hlen⟩ := partition_by_extraction X
    (CodegreeClass U E ((n : ℝ) ^ (0.90 : ℝ))) hf (fun S hS hne =>
      exists_codegree_class_of_bound hn hc (hS.trans hX) hne hG (fun x hx => hd x (hS hx)) hgap) k hk
  exact ⟨P, hP, (show (P.card : ℝ) ≤ k by exact_mod_cast hlen).trans
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)), hQ⟩

end EG.Classes
