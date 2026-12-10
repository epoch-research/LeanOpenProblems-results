import FormalConjecturesUtil
import Submission.Quad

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

/- Elementary geometric facts and the exact threshold reduction. -/

theorem nonTrilinear_iff_three_subsets (P : Set ℝ²) :
    NonTrilinear P ↔ ∀ T ⊆ P, T.ncard = 3 → ¬ Collinear ℝ T := by
  exact Set.triplewise_set_pred_iff (S := P) (P := fun T => ¬ Collinear ℝ T)

theorem convexIndep_iff_mathlib (P : Set ℝ²) :
    ConvexIndep P ↔ ConvexIndependent ℝ ((↑) : P → ℝ²) :=
  convexIndependent_set_iff_notMem_convexHull_sdiff.symm

theorem hasConvexNGon_card_le {n : ℕ} {pts : Finset ℝ²}
    (h : HasConvexNGon n pts) : n ≤ pts.card := by
  obtain ⟨S, hcard, hsub, _⟩ := h
  rw [← hcard]
  exact Finset.card_le_card (Finset.coe_subset.mp hsub)

theorem hasConvexNGon_mono {n : ℕ} {P Q : Set ℝ²} (hPQ : P ⊆ Q)
    (h : HasConvexNGon n P) : HasConvexNGon n Q := by
  obtain ⟨S, hcard, hsub, hconvex⟩ := h
  exact ⟨S, hcard, hsub.trans hPQ, hconvex⟩

theorem cardSet_upward (n : ℕ) :
    ∀ a b : ℕ, a ≤ b → a ∈ cardSet n → b ∈ cardSet n := by
  intro a b hab ha pts hcard hnt
  obtain ⟨S, hsub, hScard⟩ := Finset.exists_subset_card_eq (hcard ▸ hab)
  have hsub' : (S : Set ℝ²) ⊆ (pts : Set ℝ²) := Finset.coe_subset.mpr hsub
  exact hasConvexNGon_mono hsub' (ha S hScard (hnt.mono hsub'))

theorem f_eq_succ_iff (n k : ℕ) :
    f n = k + 1 ↔ k + 1 ∈ cardSet n ∧ k ∉ cardSet n := by
  exact Nat.sInf_upward_closed_eq_succ_iff (cardSet_upward n) k

theorem f_eq_conjectured_iff (n : ℕ) :
    f n = 2^(n - 2) + 1 ↔
      (∀ pts : Finset ℝ², pts.card = 2^(n - 2) + 1 →
        NonTrilinear (pts : Set ℝ²) → HasConvexNGon n pts) ∧
      ∃ pts : Finset ℝ², pts.card = 2^(n - 2) ∧
        NonTrilinear (pts : Set ℝ²) ∧ ¬HasConvexNGon n pts := by
  rw [f_eq_succ_iff]
  simp only [cardSet, Set.mem_ofPred_eq, not_forall, exists_prop]

def parabola (t : ℝ) : ℝ² := !₂[t, t^2]

theorem parabola_injective : Function.Injective parabola := by
  intro a b h
  simpa [parabola] using congrArg (fun p : ℝ² => p 0) h

theorem parabola_not_collinear {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬Collinear ℝ ({parabola a, parabola b, parabola c} : Set ℝ²) := by
  intro hc
  have hm := hc.mem_affineSpan_of_mem_of_ne
    (by simp : parabola a ∈ ({parabola a, parabola b, parabola c} : Set ℝ²))
    (by simp : parabola b ∈ ({parabola a, parabola b, parabola c} : Set ℝ²))
    (by simp : parabola c ∈ ({parabola a, parabola b, parabola c} : Set ℝ²))
    (parabola_injective.ne hab)
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  have h0 := congrArg (fun p : ℝ² => p 0) hr
  have h1 := congrArg (fun p : ℝ² => p 1) hr
  simp [AffineMap.lineMap_apply, parabola] at h0 h1
  have h0' := congrArg (fun x : ℝ => x * (a + b)) h0
  have hz : (c - a) * (c - b) = 0 := by nlinarith [h0']
  exact mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbc.symm) hz

theorem parabola_nonTrilinear : NonTrilinear (Set.range parabola) := by
  rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩ z ⟨c, rfl⟩ hxy hyz hxz
  exact parabola_not_collinear (fun h => hxy (congrArg parabola h))
    (fun h => hxz (congrArg parabola h)) (fun h => hyz (congrArg parabola h))

theorem exists_nonTrilinear_card (N : ℕ) :
    ∃ pts : Finset ℝ², pts.card = N ∧ NonTrilinear (pts : Set ℝ²) := by
  classical
  let pts := (Finset.range N).image (fun n : ℕ => parabola n)
  refine ⟨pts, ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · exact Finset.card_range N
    · exact parabola_injective.comp Nat.cast_injective
  · apply parabola_nonTrilinear.mono
    intro p hp
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hp
    exact Set.mem_range_self _

theorem le_of_mem_cardSet {n N : ℕ} (h : N ∈ cardSet n) : n ≤ N := by
  obtain ⟨pts, hcard, hnt⟩ := exists_nonTrilinear_card N
  simpa only [hcard] using hasConvexNGon_card_le (h pts hcard hnt)

theorem f_eq_zero_or_ge (n : ℕ) : f n = 0 ∨ n ≤ f n := by
  by_cases h : f n = 0
  · exact Or.inl h
  · exact Or.inr (le_of_mem_cardSet
      (Nat.sInf_mem (Nat.nonempty_of_pos_sInf (Nat.pos_of_ne_zero h))))

theorem zero_not_mem_cardSet {n : ℕ} (hn : 0 < n) : 0 ∉ cardSet n := by
  intro h
  have hnt : NonTrilinear (∅ : Set ℝ²) := Set.triplewise_empty _
  have hgon := h ∅ (by simp) (by simpa using hnt)
  have := hasConvexNGon_card_le hgon
  simpa using (not_le_of_gt hn) (by simpa using this)

theorem f_zero_iff_empty {n : ℕ} (hn : 0 < n) :
    f n = 0 ↔ cardSet n = ∅ := by
  simp only [f, Nat.sInf_eq_zero, zero_not_mem_cardSet hn, false_or]

theorem affineIndependent_convexIndependent {ι : Type*} {p : ι → ℝ²}
    (hp : AffineIndependent ℝ p) : ConvexIndependent ℝ p := by
  intro s x hx
  exact (hp.mem_affineSpan_iff x s).mp (convexHull_subset_affineSpan _ hx)

theorem three_mem_cardSet : 3 ∈ cardSet 3 := by
  classical
  intro pts hcard hnt
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  refine ⟨{a, b, c}, by simp [hab, hac, hbc], Set.Subset.rfl, ?_⟩
  have hnc : ¬Collinear ℝ ({a, b, c} : Set ℝ²) :=
    hnt (by simp) (by simp) (by simp) hab hbc hac
  have ha : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hnc
  have hc := (affineIndependent_convexIndependent ha).range
  have hr : Set.range ![a, b, c] = ({a, b, c} : Set ℝ²) := by
    simp only [Matrix.range_cons, Matrix.range_empty]
    aesop
  have hc' : ConvexIndep (Set.range ![a, b, c]) := (convexIndep_iff_mathlib _).mpr hc
  simpa only [hr, Finset.coe_insert, Finset.coe_singleton] using hc'

theorem two_not_mem_cardSet_three : 2 ∉ cardSet 3 := by
  classical
  intro h
  let p : ℝ² := 0
  let q : ℝ² := EuclideanSpace.single 0 1
  have hpq : p ≠ q := by
    intro h
    have hh := congrArg (fun x : ℝ² => x 0) h
    simp [p, q] at hh
  have hcard : ({p, q} : Finset ℝ²).card = 2 := by simp [hpq]
  have hnt : NonTrilinear (({p, q} : Finset ℝ²) : Set ℝ²) := by
    simpa only [NonTrilinear, Finset.coe_insert, Finset.coe_singleton] using
      (Set.triplewise_pair (x := p) (y := q) (fun x y z => ¬Collinear ℝ {x, y, z}))
  have := hasConvexNGon_card_le (h _ hcard hnt)
  rw [hcard] at this
  omega

theorem f_three : f 3 = 3 :=
  (f_eq_succ_iff 3 2).mpr ⟨three_mem_cardSet, two_not_mem_cardSet_three⟩

theorem five_mem_cardSet_four : 5 ∈ cardSet 4 := Quad.five_points

theorem four_not_mem_cardSet_four : 4 ∉ cardSet 4 := by
  intro h
  obtain ⟨pts, hcard, hnt, hno⟩ := Quad.four_point_counterexample
  exact hno (h pts hcard hnt)

theorem f_four : f 4 = 5 :=
  (f_eq_succ_iff 4 4).mpr ⟨five_mem_cardSet_four, four_not_mem_cardSet_four⟩

/-- A sufficient geometric selection principle. This is an explicit hypothesis,
not an asserted theorem: from a set avoiding a convex `(k + 1)`-gon, retain at
least half its points while avoiding a convex `k`-gon. -/
def HalfSelection : Prop :=
  ∀ k ≥ 3, ∀ pts : Finset ℝ², NonTrilinear (pts : Set ℝ²) →
    ¬HasConvexNGon (k + 1) pts →
    ∃ sub : Finset ℝ², sub ⊆ pts ∧ pts.card ≤ 2 * sub.card ∧ ¬HasConvexNGon k sub

theorem card_le_two_of_no_triangle (pts : Finset ℝ²)
    (hnt : NonTrilinear (pts : Set ℝ²)) (hno : ¬HasConvexNGon 3 pts) :
    pts.card ≤ 2 := by
  by_contra hcard
  have hthree : 3 ≤ pts.card := by omega
  exact hno ((cardSet_upward 3 3 pts.card hthree three_mem_cardSet) pts rfl hnt)

/-- The selection principle gives the conjectured upper bound by induction. -/
theorem avoiding_bound_of_halfSelection (hsel : HalfSelection) :
    ∀ n ≥ 3, ∀ pts : Finset ℝ², NonTrilinear (pts : Set ℝ²) →
      ¬HasConvexNGon n pts → pts.card ≤ 2 ^ (n - 2) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
      intro pts hnt hno
      simpa using card_le_two_of_no_triangle pts hnt hno
  | succ n hn ih =>
      intro pts hnt hno
      obtain ⟨sub, hsub, hhalf, havoid⟩ := hsel n hn pts hnt hno
      have hnt' : NonTrilinear (sub : Set ℝ²) := hnt.mono (Finset.coe_subset.mpr hsub)
      have hbound := ih sub hnt' havoid
      calc
        pts.card ≤ 2 * sub.card := hhalf
        _ ≤ 2 * 2 ^ (n - 2) := Nat.mul_le_mul_left 2 hbound
        _ = 2 ^ (n + 1 - 2) := by
          have hexp : n + 1 - 2 = (n - 2) + 1 := by omega
          rw [hexp, Nat.pow_succ, Nat.mul_comm]

theorem sharp_upper_of_halfSelection (hsel : HalfSelection) {n : ℕ} (hn : 3 ≤ n) :
    2 ^ (n - 2) + 1 ∈ cardSet n := by
  intro pts hcard hnt
  by_contra hno
  have hbound := avoiding_bound_of_halfSelection hsel n hn pts hnt hno
  omega

/-- Conditional reduction only: both geometric hypotheses remain explicit. -/
theorem exact_bound_of_halfSelection (hsel : HalfSelection)
    (hlower : ∀ n ≥ 3, ∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) ∧
      NonTrilinear (pts : Set ℝ²) ∧ ¬HasConvexNGon n pts) :
    ∀ n ≥ 3, f n = 2 ^ (n - 2) + 1 := by
  intro n hn
  exact (f_eq_conjectured_iff n).mpr
    ⟨sharp_upper_of_halfSelection hsel hn, hlower n hn⟩

/-- An actual planar avoiding configuration above the proposed threshold would
refute the conjecture. This lemma does not assume or reference `erdos_107`. -/
theorem not_conjecture_of_configuration {n : ℕ} (hn : 3 ≤ n)
    (pts : Finset ℝ²) (hcard : 2 ^ (n - 2) + 1 ≤ pts.card)
    (hnt : NonTrilinear (pts : Set ℝ²)) (hno : ¬HasConvexNGon n pts) :
    ¬(∀ n ≥ 3, f n = 2 ^ (n - 2) + 1) := by
  intro h
  have hmem := ((f_eq_succ_iff n (2 ^ (n - 2))).mp (h n hn)).1
  exact hno ((cardSet_upward n _ _ hcard hmem) pts rfl hnt)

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
