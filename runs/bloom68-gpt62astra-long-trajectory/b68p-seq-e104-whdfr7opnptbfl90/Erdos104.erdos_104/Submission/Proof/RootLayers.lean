import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card

/-! # Counting distinct roots above a multiplicity threshold

The gcd of `G` and its first `n` derivatives retains precisely the roots of
multiplicity at least `n + 1`. Taking the gcd of this layer with its own
derivative removes one copy of each of its distinct roots.
-/

namespace Audit104.PairRoots.PolynomialLayers

open Polynomial

noncomputable section

/-- Number of distinct complex roots of multiplicity at least three. -/
def highRootCount (G : ℂ[X]) : ℕ := {z : ℂ | 3 ≤ G.rootMultiplicity z}.ncard

/-- The gcd of `G`, `G'`, and `G''`. -/
def core (G : ℂ[X]) : ℂ[X] := gcd (gcd G G.derivative) G.derivative.derivative

/-- The gcd through the `n`th derivative, starting with `G` itself at `n = 0`. -/
def layer (G : ℂ[X]) : ℕ → ℂ[X]
  | 0 => G
  | n + 1 => gcd (layer G n) (derivative^[n + 1] G)

theorem layer_ne_zero {G : ℂ[X]} (hG : G ≠ 0) (n : ℕ) : layer G n ≠ 0 := by
  induction n with
  | zero => exact hG
  | succ n ih => exact gcd_ne_zero_of_left ih

theorem dvd_layer_iff {P G : ℂ[X]} (n : ℕ) :
    P ∣ layer G n ↔ ∀ i ≤ n, P ∣ derivative^[i] G := by
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    rw [layer, dvd_gcd_iff, ih]
    simpa only [Nat.lt_succ_iff] using
      (Nat.forall_lt_succ_right (n := n + 1) (p := fun i => P ∣ derivative^[i] G)).symm

/-- A root survives in layer `n` iff its original multiplicity is at least `n + 1`. -/
theorem isRoot_layer_iff {G : ℂ[X]} (hG : G ≠ 0) (n : ℕ) (z : ℂ) :
    (layer G n).IsRoot z ↔ n + 1 ≤ G.rootMultiplicity z := by
  change (layer G n).IsRoot z ↔ n < G.rootMultiplicity z
  simp only [lt_rootMultiplicity_iff_isRoot_iterate_derivative hG, ← dvd_iff_isRoot, dvd_layer_iff]

theorem core_ne_zero {G : ℂ[X]} (hG : G ≠ 0) : core G ≠ 0 := layer_ne_zero hG 2

theorem isRoot_core_iff {G : ℂ[X]} (hG : G ≠ 0) (z : ℂ) :
    (core G).IsRoot z ↔ 3 ≤ G.rootMultiplicity z := isRoot_layer_iff hG 2 z

/-- Taking the gcd with the derivative lowers each positive multiplicity by one. -/
theorem rootMultiplicity_gcd_derivative {P : ℂ[X]} (hP : P ≠ 0) (z : ℂ) :
    (gcd P P.derivative).rootMultiplicity z = P.rootMultiplicity z - 1 := by
  by_cases hz : P.IsRoot z
  · have hd : P.derivative ≠ 0 := derivative_ne_zero.mpr
      (natDegree_pos_of_eval₂_root hP (RingHom.id ℂ) hz (fun _ h => h)).ne'
    refine eq_of_forall_le_iff fun n => ?_
    rw [le_rootMultiplicity_iff (gcd_ne_zero_of_left hP), dvd_gcd_iff,
      ← le_rootMultiplicity_iff hP, ← le_rootMultiplicity_iff hd, derivative_rootMultiplicity_of_root hz]
    exact and_iff_right_of_imp fun h => h.trans (Nat.sub_le ..)
  · simpa [rootMultiplicity_eq_zero hz] using
      rootMultiplicity_le_rootMultiplicity_of_dvd hP (gcd_dvd_left P P.derivative) z

/-- The degree drop counts distinct roots, not the cardinal of the root multiset. -/
theorem ncard_isRoot_eq_degree_drop {P : ℂ[X]} (hP : P ≠ 0) :
    {z : ℂ | P.IsRoot z}.ncard = P.natDegree - (gcd P P.derivative).natDegree := by
  have hset : {z : ℂ | P.IsRoot z} = (P.roots.toFinset : Set ℂ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP]
  rw [hset, Set.ncard_coe_finset]
  change P.roots.dedup.card = _
  have hroots : P.roots.dedup = P.roots - (gcd P P.derivative).roots := by
    refine Multiset.ext.mpr fun z => ?_
    simp only [Multiset.count_dedup, ← Multiset.count_pos, Multiset.count_sub, count_roots,
      rootMultiplicity_gcd_derivative hP]
    split <;> omega
  rw [hroots, Multiset.card_sub (roots.le_of_dvd hP (gcd_dvd_left ..)),
    IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree]

/-- The degree-drop formula at every positive multiplicity threshold. -/
theorem ncard_rootMultiplicity_eq_degree_drop {G : ℂ[X]} (hG : G ≠ 0) (n : ℕ) :
    {z : ℂ | n + 1 ≤ G.rootMultiplicity z}.ncard =
      (layer G n).natDegree - (gcd (layer G n) (layer G n).derivative).natDegree := by
  simpa only [isRoot_layer_iff hG] using ncard_isRoot_eq_degree_drop (layer_ne_zero hG n)

/-- Distinct roots of multiplicity at least three are counted by the degree drop of `core G`. -/
theorem highRootCount_eq_degree_drop {G : ℂ[X]} (hG : G ≠ 0) :
    highRootCount G = (core G).natDegree - (gcd (core G) (core G).derivative).natDegree :=
  ncard_rootMultiplicity_eq_degree_drop hG 2

end

end Audit104.PairRoots.PolynomialLayers
