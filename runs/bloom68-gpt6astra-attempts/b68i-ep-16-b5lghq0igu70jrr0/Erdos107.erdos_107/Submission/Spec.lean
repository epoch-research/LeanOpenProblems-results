import FormalConjecturesUtil
import Submission.FiniteCertificate
import Submission.Existence
import Submission.LowerBound

/-!
# Erdős Problem 107

*References:*
- [erdosproblems.com/107](https://www.erdosproblems.com/107)
- [Wikipedia](https://en.wikipedia.org/wiki/Happy_ending_problem)
-/

open Filter
open EuclideanGeometry

namespace Erdos107

/-- The set of $N$ such that any $N$ points in the plane, no three on a line,
contain a convex $n$-gon. -/
def cardSet (n : ℕ) := { N | ∀ (pts : Finset ℝ²), pts.card = N → NonTrilinear (pts : Set ℝ²) →
  HasConvexNGon n pts }

/-- The function $f(n)$ specified in `erdos_107`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf (cardSet n)

/- Elementary threshold reductions and the triangular base case. -/

lemma cardSet_upward (n : ℕ) :
    ∀ N M : ℕ, N ≤ M → N ∈ cardSet n → M ∈ cardSet n := by
  intro N M hNM hN pts hpts hgen
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq (show N ≤ pts.card by omega)
  have hsub : (t : Set ℝ²) ⊆ pts := Finset.coe_subset.mpr ht
  obtain ⟨S, hS, hSt, hconv⟩ := hN t hcard (Set.Triplewise.mono hsub hgen)
  exact ⟨S, hS, hSt.trans hsub, hconv⟩

lemma f_eq_succ_iff (n k : ℕ) :
    f n = k + 1 ↔ k + 1 ∈ cardSet n ∧ k ∉ cardSet n :=
  Nat.sInf_upward_closed_eq_succ_iff (cardSet_upward n) k

lemma not_mem_cardSet_iff (n N : ℕ) :
    N ∉ cardSet n ↔ ∃ pts : Finset ℝ²,
      pts.card = N ∧ NonTrilinear (pts : Set ℝ²) ∧ ¬ HasConvexNGon n pts := by
  classical
  simp only [cardSet, Set.mem_ofPred_eq, not_forall, exists_prop]

lemma f_sharp_iff (n : ℕ) :
    f n = 2 ^ (n - 2) + 1 ↔
      (2 ^ (n - 2) + 1 ∈ cardSet n) ∧
      ∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) ∧
        NonTrilinear (pts : Set ℝ²) ∧ ¬ HasConvexNGon n pts := by
  rw [f_eq_succ_iff, not_mem_cardSet_iff]

lemma refutes_sharp_bound_of_counterexample {n : ℕ} (hn : 3 ≤ n)
    (pts : Finset ℝ²) (hcard : pts.card = 2 ^ (n - 2) + 1)
    (hgen : NonTrilinear (pts : Set ℝ²)) (hno : ¬ HasConvexNGon n pts) :
    ¬ (∀ m ≥ 3, f m = 2 ^ (m - 2) + 1) := by
  intro h
  have hmem := ((f_eq_succ_iff n (2 ^ (n - 2))).mp (h n hn)).1
  exact hno (hmem pts hcard hgen)

lemma convexIndep_range_of_affineIndependent {ι : Type*} {p : ι → ℝ²}
    (h : AffineIndependent ℝ p) : ConvexIndep (Set.range p) := by
  have hc : ConvexIndependent ℝ p := by
    intro s i hi
    exact (h.mem_affineSpan_iff i s).mp (convexHull_subset_affineSpan (p '' s) hi)
  exact convexIndependent_set_iff_notMem_convexHull_sdiff.mp hc.range

lemma convexIndep_of_card_three (pts : Finset ℝ²) (hcard : pts.card = 3)
    (hgen : NonTrilinear (pts : Set ℝ²)) : ConvexIndep (pts : Set ℝ²) := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  have hnot : ¬ Collinear ℝ ({x, y, z} : Set ℝ²) :=
    hgen (by simp) (by simp) (by simp) hxy hyz hxz
  have ha : AffineIndependent ℝ ![x, y, z] := affineIndependent_iff_not_collinear_set.mpr hnot
  simpa only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union,
    insert_empty_eq, Finset.coe_insert, Finset.coe_singleton] using
    convexIndep_range_of_affineIndependent ha

lemma three_mem_cardSet_three : 3 ∈ cardSet 3 := by
  intro pts hcard hgen
  exact ⟨pts, hcard, Set.Subset.rfl, convexIndep_of_card_three pts hcard hgen⟩

lemma two_not_mem_cardSet_three : 2 ∉ cardSet 3 := by
  classical
  let p : ℝ² := 0
  let q : ℝ² := EuclideanSpace.single 0 1
  have hpq : p ≠ q := by
    intro h
    have heq := congrArg (fun v : ℝ² => v 0) h
    norm_num [p, q] at heq
  let pts : Finset ℝ² := {p, q}
  have hcard : pts.card = 2 := by simp [pts, hpq]
  have hgen : NonTrilinear (pts : Set ℝ²) := by
    change Set.Triplewise (pts : Set ℝ²) _
    simpa only [pts, Finset.coe_insert, Finset.coe_singleton] using (Set.triplewise_pair (x := p) (y := q)
      (fun x y z : ℝ² => ¬ Collinear ℝ {x, y, z}))
  intro h
  obtain ⟨S, hS, hsub, _⟩ := h pts hcard hgen
  have hle := Finset.card_le_card (Finset.coe_subset.mp hsub)
  omega

lemma f_three : f 3 = 3 := by
  exact (f_eq_succ_iff 3 2).mpr ⟨three_mem_cardSet_three, two_not_mem_cardSet_three⟩

lemma refutes_sharp_bound_of_integer_certificate {n N : ℕ} (hn : 3 ≤ n)
    (hN : N = 2 ^ (n - 2) + 1) (P : Fin N → ℤ × ℤ)
    (hP : Function.Injective P) (hgen : Certificate.GeneralPosition P)
    (hno : Certificate.NoNGonCertificate P n) :
    ¬ (∀ m ≥ 3, f m = 2 ^ (m - 2) + 1) := by
  obtain ⟨hcard, hposition, hgon⟩ := Certificate.certified_configuration hP hgen hno
  exact refutes_sharp_bound_of_counterexample hn (Certificate.points P)
    (hcard.trans hN) hposition hgon

lemma eight_not_mem_cardSet_five : 8 ∉ cardSet 5 := by
  intro h
  obtain ⟨hcard, hgen, hno⟩ := Certificate.eight_verified
  exact hno (h (Certificate.points Certificate.eight) hcard hgen)

lemma f_five_eq_nine_iff : f 5 = 9 ↔ 9 ∈ cardSet 5 := by
  simpa [eight_not_mem_cardSet_five] using f_eq_succ_iff 5 8

lemma cardSet_nonempty (n : ℕ) : (cardSet n).Nonempty :=
  exists_convex_ngon_threshold n

lemma f_mem_cardSet (n : ℕ) : f n ∈ cardSet n :=
  Nat.sInf_mem (cardSet_nonempty n)

lemma sharp_lower_bound (n : ℕ) (hn : 3 ≤ n) : 2 ^ (n - 2) + 1 ≤ f n := by
  have hnot : 2 ^ (n - 2) ∉ cardSet n :=
    (not_mem_cardSet_iff n (2 ^ (n - 2))).mpr (exists_convex_ngon_lower_witness n hn)
  by_contra h
  exact hnot (cardSet_upward n (f n) (2 ^ (n - 2)) (by omega) (f_mem_cardSet n))

lemma f_sharp_iff_upper (n : ℕ) (hn : 3 ≤ n) :
    f n = 2 ^ (n - 2) + 1 ↔ 2 ^ (n - 2) + 1 ∈ cardSet n := by
  rw [f_sharp_iff]
  exact and_iff_left (exists_convex_ngon_lower_witness n hn)

lemma sharp_conjecture_iff_upper :
    (∀ n ≥ 3, f n = 2 ^ (n - 2) + 1) ↔
      ∀ n ≥ 3, 2 ^ (n - 2) + 1 ∈ cardSet n := by
  exact forall_congr' fun n => forall_congr' fun hn => f_sharp_iff_upper n hn

lemma sharp_conjecture_negation_iff_counterexample :
    ¬ (∀ n ≥ 3, f n = 2 ^ (n - 2) + 1) ↔
      ∃ n, 3 ≤ n ∧ ∃ pts : Finset ℝ²,
        pts.card = 2 ^ (n - 2) + 1 ∧ NonTrilinear (pts : Set ℝ²) ∧
        ¬ HasConvexNGon n pts := by
  rw [sharp_conjecture_iff_upper]
  simp only [not_forall, exists_prop, not_mem_cardSet_iff]

/--
Let $f(n)$ be minimal such that any $f(n)$ points in $ℝ^2$, no three on a line,
contain $n$ points which form the vertices of a convex $n$-gon.
Prove that $f(n) = 2^{n-2} + 1$.
-/
theorem erdos_107 : ∀ n ≥ 3, f n = 2^(n - 2) + 1 := by
  sorry

namespace variants

end Erdos107.variants

theorem Erdos107.erdos_107.disproof : ¬ (type_of% @Erdos107.erdos_107) := sorry
