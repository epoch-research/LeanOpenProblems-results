import FormalConjecturesUtil

/-!
# The Erdős--Szekeres lower construction

For every `n ≥ 3`, construct `2^(n-2)` real planar points in general position
with no convex `n`-gon. The main theorem is `Erdos107LowerBound.exists_lower_bound`.

This file uses the actual definitions of `NonTrilinear`, `ConvexIndep`, and
`HasConvexNGon` from `FormalConjecturesUtil`; it does not import `Submission.Spec`.

The proof has three parts:
* Determinant barycentric coordinates give a four-point obstruction to convex
  independence, and hence the capacity recurrences for homogeneous binary joins.
* Explicit affine maps `(x,y) ↦ (8*x+h,y+8*s*x)` realize those joins while keeping
  all pair slopes bounded by two. The finite horizontal translation `joinGap`
  makes all cross slopes smaller than one quarter in absolute value.
* `+-` joins construct Pascal blocks of size `choose (a+b) a`. Accumulating the
  blocks of binomial row `m` using `-+` joins yields `2^m` points with convex
  capacity at most `m+1`.

Only the lower bound is proved here; no sharp upper bound or disproof is asserted.
-/

open EuclideanGeometry

namespace Erdos107LowerBound

noncomputable section

/-- Signed twice-area of an ordered triple of points. -/
def orient (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

@[simp] theorem orient_self_left (a b : ℝ²) : orient a a b = 0 := by
  simp [orient]

@[simp] theorem orient_self_right (a b : ℝ²) : orient a b b = 0 := by
  unfold orient
  ring

@[simp] theorem orient_self_outer (a b : ℝ²) : orient a b a = 0 := by
  simp [orient]

theorem orient_swap_left (a b c : ℝ²) : orient b a c = -orient a b c := by
  unfold orient
  ring

theorem orient_swap_right (a b c : ℝ²) : orient a c b = -orient a b c := by
  unfold orient
  ring

theorem orient_rotate (a b c : ℝ²) : orient b c a = orient a b c := by
  unfold orient
  ring

/-- Collinearity implies vanishing of the coordinate determinant. -/
theorem orient_eq_zero_of_collinear {a b c : ℝ²}
    (h : Collinear ℝ ({a, b, c} : Set ℝ²)) : orient a b c = 0 := by
  by_cases hab : a = b
  · subst b
    simp
  have hm := h.mem_affineSpan_of_mem_of_ne (p₁ := a) (p₂ := b) (p₃ := c)
    (by simp) (by simp) (by simp) hab
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  rw [← ht]
  simp [orient, AffineMap.lineMap_apply_module']
  ring

/-- For a nonvertical first pair, zero determinant gives collinearity. -/
theorem collinear_of_orient_eq_zero {a b c : ℝ²} (hab : a 0 ≠ b 0)
    (h : orient a b c = 0) : Collinear ℝ ({a, b, c} : Set ℝ²) := by
  have hd : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab.symm
  have hm : c ∈ affineSpan ℝ ({a, b} : Set ℝ²) := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply_module']
      field_simp
      ring
    · simp [AffineMap.lineMap_apply_module']
      field_simp [hd]
      unfold orient at h
      nlinarith [h]
  have hc := collinear_insert_of_mem_affineSpan_pair hm
  convert hc using 1
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- A determinant certificate proves general position in the library's sense. -/
theorem nonTrilinear_of_orient_ne_zero {S : Set ℝ²}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a ≠ b → b ≠ c → a ≠ c → orient a b c ≠ 0) : NonTrilinear S := by
  intro a ha b hb c hc hab hbc hac hcol
  exact h a ha b hb c hc hab hbc hac (orient_eq_zero_of_collinear hcol)

/-- Barycentric determinant identity. -/
theorem barycentric_sum (a b c p : ℝ²) :
    orient p b c + orient a p c + orient a b p = orient a b c := by
  unfold orient
  ring

/-- Coordinate form of the barycentric determinant identity. -/
theorem barycentric_coord (a b c p : ℝ²) (i : Fin 2) :
    orient p b c * a i + orient a p c * b i + orient a b p * c i =
      orient a b c * p i := by
  fin_cases i <;> simp [orient] <;> ring

/-- Nonnegative barycentric area ratios put a point in the actual convex hull. -/
theorem mem_triangle_of_orient_ratios {a b c p : ℝ²} (h : orient a b c ≠ 0)
    (ha : 0 ≤ orient p b c / orient a b c)
    (hb : 0 ≤ orient a p c / orient a b c)
    (hc : 0 ≤ orient a b p / orient a b c) :
    p ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := by
  apply mem_convexHull_of_exists_fintype
    (![orient p b c / orient a b c, orient a p c / orient a b c,
      orient a b p / orient a b c] : Fin 3 → ℝ) (![a, b, c] : Fin 3 → ℝ²)
  · intro i
    fin_cases i <;> simp [ha, hb, hc]
  · rw [Fin.sum_univ_three]
    change orient p b c / orient a b c + orient a p c / orient a b c +
      orient a b p / orient a b c = 1
    rw [← add_div, ← add_div, barycentric_sum, div_self h]
  · intro i
    fin_cases i <;> simp
  · ext i
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    change (orient p b c / orient a b c) * a i +
      (orient a p c / orient a b c) * b i +
      (orient a b p / orient a b c) * c i = p i
    field_simp
    nlinarith [barycentric_coord a b c p i]

/-- Positive orientation and three nonnegative oriented subareas give triangle membership. -/
theorem mem_triangle_of_orient_nonneg {a b c p : ℝ²} (h : 0 < orient a b c)
    (ha : 0 ≤ orient p b c) (hb : 0 ≤ orient a p c) (hc : 0 ≤ orient a b p) :
    p ∈ convexHull ℝ ({a, b, c} : Set ℝ²) :=
  mem_triangle_of_orient_ratios (ne_of_gt h)
    (div_nonneg ha h.le) (div_nonneg hb h.le) (div_nonneg hc h.le)

/-- Reversing an ordered triple reverses its orientation. -/
theorem orient_reverse (a b c : ℝ²) : orient c b a = -orient a b c := by
  unfold orient
  ring

private theorem div_nonneg_of_signed {s x y : ℝ} (hy : 0 < s * y)
    (hx : 0 ≤ s * x) : 0 ≤ x / y := by
  rw [← mul_div_mul_left x y (left_ne_zero_of_mul (ne_of_gt hy))]
  exact div_nonneg hx hy.le

/-- The barycentric triangle test works with either choice of orientation. -/
theorem mem_triangle_of_signed_orient {a b c p : ℝ²} {s : ℝ}
    (h : 0 < s * orient a b c) (ha : 0 ≤ s * orient p b c)
    (hb : 0 ≤ s * orient a p c) (hc : 0 ≤ s * orient a b p) :
    p ∈ convexHull ℝ ({a, b, c} : Set ℝ²) :=
  mem_triangle_of_orient_ratios (right_ne_zero_of_mul (ne_of_gt h))
    (div_nonneg_of_signed h ha) (div_nonneg_of_signed h hb) (div_nonneg_of_signed h hc)

/-- A point of a convex-independent set cannot lie in a triangle of other points. -/
theorem not_mem_triangle {S : Set ℝ²} (hS : ConvexIndep S)
    {a b c p : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hp : p ∈ S)
    (hpa : p ≠ a) (hpb : p ≠ b) (hpc : p ≠ c) :
    p ∉ convexHull ℝ ({a, b, c} : Set ℝ²) := by
  apply fun h => hS p hp (convexHull_mono (s := ({a, b, c} : Set ℝ²)) ?_ h)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨ha, hpa.symm⟩
  · exact ⟨hb, hpb.symm⟩
  · exact ⟨hc, hpc.symm⟩

/-- The key four-point bridge for the left child of a homogeneous join.
If all three lines from pairs of `a,b,c` have the same signed turn toward `d`,
convex independence forces that same signed turn on `a,b,c`.
No general-position hypothesis or unformalized polygon notion is used. -/
theorem convexIndep_orient_left {S : Set ℝ²} (hS : ConvexIndep S)
    {a b c d : ℝ²} {s : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (habd : 0 < s * orient a b d) (hacd : 0 < s * orient a c d)
    (hbcd : 0 < s * orient b c d) : 0 < s * orient a b c := by
  by_contra hn
  have hbad : 0 ≤ s * orient a c b := by
    rw [orient_swap_right]
    nlinarith [le_of_not_gt hn]
  have hm := mem_triangle_of_signed_orient hacd hbcd.le habd.le hbad
  apply not_mem_triangle hS ha hc hd hb (p := b) ?_ ?_ ?_ hm
  · intro he
    subst b
    simp at habd
  · intro he
    subst b
    simp at hbcd
  · intro he
    subst b
    simp at habd

/-- The symmetric four-point bridge for the right child. -/
theorem convexIndep_orient_right {S : Set ℝ²} (hS : ConvexIndep S)
    {a b c d : ℝ²} {s : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (habc : 0 < s * orient a b c) (habd : 0 < s * orient a b d)
    (hacd : 0 < s * orient a c d) : 0 < s * orient b c d := by
  have h := convexIndep_orient_left hS hd hc hb ha (s := -s)
    (by simpa [orient_reverse a c d] using hacd)
    (by simpa [orient_reverse a b d] using habd)
    (by simpa [orient_reverse a b c] using habc)
  simpa [orient_reverse b c d] using h

/-- A cup when `s = 1`, and a cap when `s = -1`.
The definition tests all triples in increasing x-order. -/
def IsChain (s : ℝ) (S : Set ℝ²) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a 0 < b 0 → b 0 < c 0 → 0 < s * orient a b c

theorem IsChain.mono {s : ℝ} {S T : Set ℝ²} (h : IsChain s T)
    (hST : S ⊆ T) : IsChain s S := by
  intro a ha b hb c hc hab hbc
  exact h a (hST ha) b (hST hb) c (hST hc) hab hbc

/-- All convex-independent finite subsets have at most `k` points. -/
def ConvexBound (k : ℕ) (S : Set ℝ²) : Prop :=
  ∀ T : Finset ℝ², (T : Set ℝ²) ⊆ S → ConvexIndep (T : Set ℝ²) → T.card ≤ k

/-- All signed chains have at most `k` points. -/
def ChainBound (s : ℝ) (k : ℕ) (S : Set ℝ²) : Prop :=
  ∀ T : Finset ℝ², (T : Set ℝ²) ⊆ S → IsChain s (T : Set ℝ²) → T.card ≤ k

/-- The two prescribed signs of a homogeneous, x-separated binary join. -/
structure HomogeneousJoin (s t : ℝ) (L R : Set ℝ²) : Prop where
  left_right : ∀ a ∈ L, ∀ b ∈ R, a 0 < b 0
  left_turn : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ R, a 0 < b 0 → 0 < s * orient a b c
  right_turn : ∀ a ∈ L, ∀ b ∈ R, ∀ c ∈ R, b 0 < c 0 → 0 < t * orient a b c

/-- The part of a mixed convex subset in the left child is an `s`-chain. -/
theorem HomogeneousJoin.left_chain {s t : ℝ} {L R S : Set ℝ²}
    (h : HomogeneousJoin s t L R) (hS : ConvexIndep S) (hR : (S ∩ R).Nonempty) :
    IsChain s (S ∩ L) := by
  obtain ⟨d, hdS, hdR⟩ := hR
  intro a ha b hb c hc hab hbc
  exact convexIndep_orient_left hS ha.1 hb.1 hc.1 hdS
    (h.left_turn a ha.2 b hb.2 d hdR hab)
    (h.left_turn a ha.2 c hc.2 d hdR (hab.trans hbc))
    (h.left_turn b hb.2 c hc.2 d hdR hbc)

/-- The part of a mixed convex subset in the right child is a `t`-chain. -/
theorem HomogeneousJoin.right_chain {s t : ℝ} {L R S : Set ℝ²}
    (h : HomogeneousJoin s t L R) (hS : ConvexIndep S) (hL : (S ∩ L).Nonempty) :
    IsChain t (S ∩ R) := by
  obtain ⟨a, haS, haL⟩ := hL
  intro b hb c hc d hd hbc hcd
  exact convexIndep_orient_right hS haS hb.1 hc.1 hd.1
    (h.right_turn a haL b hb.2 c hc.2 hbc)
    (h.right_turn a haL b hb.2 d hd.2 (hbc.trans hcd))
    (h.right_turn a haL c hc.2 d hd.2 hcd)

/-- The convex-capacity upper recurrence, valid for all four join sign choices. -/
theorem HomogeneousJoin.convexBound {s t : ℝ} {L R : Set ℝ²}
    {cL cR u d : ℕ} (h : HomogeneousJoin s t L R)
    (hcL : ConvexBound cL L) (hcR : ConvexBound cR R)
    (hu : ChainBound s u L) (hd : ChainBound t d R) :
    ConvexBound (max (max cL cR) (u + d)) (L ∪ R) := by
  classical
  intro T hT hconv
  by_cases hTL : (T : Set ℝ²) ⊆ L
  · exact (hcL T hTL hconv).trans ((le_max_left _ _).trans (le_max_left _ _))
  by_cases hTR : (T : Set ℝ²) ⊆ R
  · exact (hcR T hTR hconv).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hL : ((T : Set ℝ²) ∩ L).Nonempty := by
    obtain ⟨p, hp, hnp⟩ := Set.not_subset.mp hTR
    exact ⟨p, hp, (hT hp).resolve_right hnp⟩
  have hR : ((T : Set ℝ²) ∩ R).Nonempty := by
    obtain ⟨p, hp, hnp⟩ := Set.not_subset.mp hTL
    exact ⟨p, hp, (hT hp).resolve_left hnp⟩
  have hleft := h.left_chain hconv hR
  have hright := h.right_chain hconv hL
  have hlu : (T.filter (· ∈ L)).card ≤ u := by
    apply hu
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · apply hleft.mono
      intro p hp
      exact Finset.mem_filter.mp hp
  have hrd : (T.filter (· ∉ L)).card ≤ d := by
    have hsub : ((T.filter (· ∉ L) : Finset ℝ²) : Set ℝ²) ⊆ (T : Set ℝ²) ∩ R := by
      intro p hp
      obtain ⟨hp, hnp⟩ := Finset.mem_filter.mp hp
      exact ⟨hp, (hT hp).resolve_left hnp⟩
    exact hd _ (fun _ hp => (hsub hp).2) (hright.mono hsub)
  have heq := Finset.card_filter_add_card_filter_not (s := T) (· ∈ L)
  exact (by omega : T.card ≤ u + d).trans (le_max_right _ _)

/-- A capacity bound excludes the corresponding larger polygon in the actual definition. -/
theorem ConvexBound.not_hasConvexNGon {k n : ℕ} {S : Set ℝ²}
    (h : ConvexBound k S) (hkn : k < n) : ¬ HasConvexNGon n S := by
  rintro ⟨T, hcard, hsub, hconv⟩
  have := h T hsub hconv
  omega

/-- Distinct points have distinct horizontal coordinates. -/
def DistinctX (S : Set ℝ²) : Prop := Set.InjOn (fun p : ℝ² => p 0) S

theorem ConvexBound.weaken {a b : ℕ} {S : Set ℝ²} (h : ConvexBound a S)
    (hab : a ≤ b) : ConvexBound b S := fun T hT hc => (h T hT hc).trans hab

theorem ChainBound.weaken {s : ℝ} {a b : ℕ} {S : Set ℝ²} (h : ChainBound s a S)
    (hab : a ≤ b) : ChainBound s b S := fun T hT hc => (h T hT hc).trans hab

/-- The cup recurrence for a mixed-sign join (or the cap recurrence after reflection). -/
theorem HomogeneousJoin.chainBound_left {s : ℝ} {L R : Set ℝ²} {u v : ℕ}
    (h : HomogeneousJoin s (-s) L R) (hxR : DistinctX R)
    (hu : ChainBound s u L) (hv : ChainBound s v R) :
    ChainBound s (max (u + 1) v) (L ∪ R) := by
  classical
  intro T hT hc
  by_cases hTR : (T : Set ℝ²) ⊆ R
  · exact (hv T hTR hc).trans (le_max_right _ _)
  obtain ⟨p, hp, hnp⟩ := Set.not_subset.mp hTR
  have hpL := (hT hp).resolve_right hnp
  have hlu : (T.filter (· ∈ L)).card ≤ u :=
    hu _ (fun _ hx => (Finset.mem_filter.mp hx).2)
      (hc.mono (fun _ hx => (Finset.mem_filter.mp hx).1))
  have hr1 : (T.filter (· ∉ L)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨haT, haL⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbT, hbL⟩ := Finset.mem_filter.mp hb
    have haR := (hT haT).resolve_left haL
    have hbR := (hT hbT).resolve_left hbL
    by_contra hab
    rcases lt_or_gt_of_ne (hxR.ne haR hbR hab) with habx | hbax
    · have hpos := hc p hp a haT b hbT (h.left_right p hpL a haR) habx
      have hneg := h.right_turn p hpL a haR b hbR habx
      nlinarith
    · have hpos := hc p hp b hbT a haT (h.left_right p hpL b hbR) hbax
      have hneg := h.right_turn p hpL b hbR a haR hbax
      nlinarith
  have heq := Finset.card_filter_add_card_filter_not (s := T) (· ∈ L)
  exact (by omega : T.card ≤ u + 1).trans (le_max_left _ _)

/-- The cap recurrence for a mixed-sign join (or the cup recurrence after reflection). -/
theorem HomogeneousJoin.chainBound_right {s : ℝ} {L R : Set ℝ²} {d e : ℕ}
    (h : HomogeneousJoin s (-s) L R) (hxL : DistinctX L)
    (hd : ChainBound (-s) d L) (he : ChainBound (-s) e R) :
    ChainBound (-s) (max d (e + 1)) (L ∪ R) := by
  classical
  intro T hT hc
  by_cases hTL : (T : Set ℝ²) ⊆ L
  · exact (hd T hTL hc).trans (le_max_left _ _)
  obtain ⟨p, hp, hnp⟩ := Set.not_subset.mp hTL
  have hpR := (hT hp).resolve_left hnp
  have hl1 : (T.filter (· ∈ L)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨haT, haL⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbT, hbL⟩ := Finset.mem_filter.mp hb
    by_contra hab
    rcases lt_or_gt_of_ne (hxL.ne haL hbL hab) with habx | hbax
    · have hneg := hc a haT b hbT p hp habx (h.left_right b hbL p hpR)
      have hpos := h.left_turn a haL b hbL p hpR habx
      nlinarith
    · have hneg := hc b hbT a haT p hp hbax (h.left_right a haL p hpR)
      have hpos := h.left_turn b hbL a haL p hpR hbax
      nlinarith
  have hre : (T.filter (· ∉ L)).card ≤ e := by
    apply he
    · intro a ha
      obtain ⟨haT, haL⟩ := Finset.mem_filter.mp ha
      exact (hT haT).resolve_left haL
    · exact hc.mono (fun _ hx => (Finset.mem_filter.mp hx).1)
  have heq := Finset.card_filter_add_card_filter_not (s := T) (· ∈ L)
  exact (by omega : T.card ≤ e + 1).trans (le_max_right _ _)

/-- Horizontal separation makes the two children disjoint. -/
theorem HomogeneousJoin.disjoint {s t : ℝ} {L R : Set ℝ²}
    (h : HomogeneousJoin s t L R) : Disjoint L R := by
  rw [Set.disjoint_left]
  intro p hpL hpR
  exact lt_irrefl _ (h.left_right p hpL p hpR)

/-- Horizontal injectivity is preserved by a homogeneous join. -/
theorem HomogeneousJoin.distinctX {s t : ℝ} {L R : Set ℝ²}
    (h : HomogeneousJoin s t L R) (hL : DistinctX L) (hR : DistinctX R) :
    DistinctX (L ∪ R) := by
  intro a ha b hb heq
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hL ha hb heq
  · exact (ne_of_lt (h.left_right a ha b hb) heq).elim
  · exact (ne_of_lt (h.left_right b hb a ha) heq.symm).elim
  · exact hR ha hb heq

private theorem orient_ne_zero_on {S : Set ℝ²} (h : NonTrilinear S) (hx : DistinctX S)
    {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : orient a b c ≠ 0 := by
  intro heq
  exact h ha hb hc hab hbc hac (collinear_of_orient_eq_zero (hx.ne ha hb hab) heq)

private theorem mixed_left_ne_zero {s t : ℝ} {L R : Set ℝ²}
    (h : HomogeneousJoin s t L R) (hx : DistinctX L)
    {a b c : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ R) (hab : a ≠ b) :
    orient a b c ≠ 0 := by
  rcases lt_or_gt_of_ne (hx.ne ha hb hab) with hlt | hlt
  · exact right_ne_zero_of_mul (ne_of_gt (h.left_turn a ha b hb c hc hlt))
  · have hn := right_ne_zero_of_mul (ne_of_gt (h.left_turn b hb a ha c hc hlt))
    simpa only [orient_swap_left a b c, neg_ne_zero] using hn

private theorem mixed_right_ne_zero {s t : ℝ} {L R : Set ℝ²}
    (h : HomogeneousJoin s t L R) (hx : DistinctX R)
    {a b c : ℝ²} (ha : a ∈ L) (hb : b ∈ R) (hc : c ∈ R) (hbc : b ≠ c) :
    orient a b c ≠ 0 := by
  rcases lt_or_gt_of_ne (hx.ne hb hc hbc) with hlt | hlt
  · exact right_ne_zero_of_mul (ne_of_gt (h.right_turn a ha b hb c hc hlt))
  · have hn := right_ne_zero_of_mul (ne_of_gt (h.right_turn a ha c hc b hb hlt))
    simpa only [orient_swap_right a b c, neg_ne_zero] using hn

/-- General position of both children and the prescribed mixed signs imply general
position of the union, in the actual `NonTrilinear` definition. -/
theorem HomogeneousJoin.nonTrilinear {s t : ℝ} {L R : Set ℝ²}
    (h : HomogeneousJoin s t L R) (hxL : DistinctX L) (hxR : DistinctX R)
    (hL : NonTrilinear L) (hR : NonTrilinear R) : NonTrilinear (L ∪ R) := by
  apply nonTrilinear_of_orient_ne_zero
  intro a ha b hb c hc hab hbc hac
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact orient_ne_zero_on hL hxL ha hb hc hab hbc hac
  · exact mixed_left_ne_zero h hxL ha hb hc hab
  · simpa only [orient_swap_right a b c, neg_ne_zero] using
      mixed_left_ne_zero h hxL ha hc hb hac
  · exact mixed_right_ne_zero h hxR ha hb hc hbc
  · simpa only [orient_rotate a b c] using mixed_left_ne_zero h hxL hb hc ha hbc
  · simpa only [orient_swap_left a b c, neg_ne_zero] using
      mixed_right_ne_zero h hxR hb ha hc hac
  · simpa only [orient_rotate c a b] using mixed_right_ne_zero h hxR hc ha hb hab
  · exact orient_ne_zero_on hR hxR ha hb hc hab hbc hac

/-- The linear part of the normalized integer join construction. -/
def tiltLinear (s : ℝ) : ℝ² →ₗ[ℝ] ℝ² where
  toFun p := WithLp.toLp 2 ![8 * p 0, p 1 + 8 * s * p 0]
  map_add' a b := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r a := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Stretch x by eight, shear to slope `s`, and translate horizontally by `h`. -/
def tilt (s h : ℝ) : ℝ² →ᵃ[ℝ] ℝ² :=
  (tiltLinear s).toAffineMap + AffineMap.const ℝ ℝ² (WithLp.toLp 2 ![h, 0])

@[simp] theorem tilt_x (s h : ℝ) (p : ℝ²) : tilt s h p 0 = 8 * p 0 + h := rfl

@[simp] theorem tilt_y (s h : ℝ) (p : ℝ²) : tilt s h p 1 = p 1 + 8 * s * p 0 := by
  change p 1 + 8 * s * p 0 + 0 = _
  ring

theorem tilt_injective (s h : ℝ) : Function.Injective (tilt s h) := by
  intro a b heq
  have hx := congrArg (fun p : ℝ² => p 0) heq
  have hy := congrArg (fun p : ℝ² => p 1) heq
  simp only [tilt_x, tilt_y] at hx hy
  have hx' : a 0 = b 0 := by linarith
  ext i
  fin_cases i
  · change a 0 = b 0
    exact hx'
  · change a 1 = b 1
    rw [hx'] at hy
    linarith

@[simp] theorem orient_tilt (s h : ℝ) (a b c : ℝ²) :
    orient (tilt s h a) (tilt s h b) (tilt s h c) = 8 * orient a b c := by
  simp only [orient, tilt_x, tilt_y]
  ring

theorem distinctX_tilt {S : Set ℝ²} (hS : DistinctX S) (s h : ℝ) :
    DistinctX (tilt s h '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ heq
  apply congrArg (tilt s h) (hS ha hb ?_)
  simp only [tilt_x] at heq
  linarith

theorem nonTrilinear_tilt {S : Set ℝ²} (hS : NonTrilinear S) (hx : DistinctX S)
    (s h : ℝ) : NonTrilinear (tilt s h '' S) := by
  apply nonTrilinear_of_orient_ne_zero
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hab hbc hac
  rw [orient_tilt]
  exact mul_ne_zero (by norm_num) (orient_ne_zero_on hS hx ha hb hc
    (fun he => hab (congrArg (tilt s h) he))
    (fun he => hbc (congrArg (tilt s h) he))
    (fun he => hac (congrArg (tilt s h) he)))

/-- Pull convex independence back along an injective affine map. -/
theorem convexIndep_of_affine_image (f : ℝ² →ᵃ[ℝ] ℝ²) (hf : Function.Injective f)
    {S : Set ℝ²} (hS : ConvexIndep (f '' S)) : ConvexIndep S := by
  intro p hp hm
  apply hS (f p) ⟨p, hp, rfl⟩
  rw [← Set.image_singleton, ← Set.image_sdiff hf, ← f.image_convexHull]
  exact ⟨p, hm, rfl⟩

/-- Affine injective images preserve convex-capacity bounds. -/
theorem ConvexBound.affine_image {c : ℕ} {S : Set ℝ²} (hS : ConvexBound c S)
    (f : ℝ² →ᵃ[ℝ] ℝ²) (hf : Function.Injective f) : ConvexBound c (f '' S) := by
  classical
  intro T hT hc
  let U := T.preimage f hf.injOn
  have hr : ∀ p ∈ T, p ∈ Set.range f := fun p hp =>
    let ⟨q, _, hq⟩ := hT hp
    ⟨q, hq⟩
  have him : (f '' (U : Set ℝ²)) = (T : Set ℝ²) := by
    rw [← Finset.coe_image]
    simp only [U, Finset.image_preimage, Finset.filter_true_of_mem hr]
  have hcard : U.card = T.card := by
    simp only [U, Finset.card_preimage, Finset.filter_true_of_mem hr]
  rw [← hcard]
  apply hS U
  · intro p hp
    have hpT : f p ∈ T := Finset.mem_preimage.mp hp
    obtain ⟨q, hq, heq⟩ := hT hpT
    rwa [← hf heq]
  · exact convexIndep_of_affine_image f hf (him.symm ▸ hc)

/-- Stretch/shear maps preserve signed-chain bounds. -/
theorem ChainBound.tilt {s : ℝ} {c : ℕ} {S : Set ℝ²} (hS : ChainBound s c S)
    (v h : ℝ) : ChainBound s c (tilt v h '' S) := by
  classical
  intro T hT hc
  let f := Erdos107LowerBound.tilt v h
  have hf := tilt_injective v h
  let U := T.preimage f hf.injOn
  have hr : ∀ p ∈ T, p ∈ Set.range f := fun p hp =>
    let ⟨q, _, hq⟩ := hT hp
    ⟨q, hq⟩
  have hcard : U.card = T.card := by
    simp only [U, Finset.card_preimage, Finset.filter_true_of_mem hr]
  rw [← hcard]
  apply hS U
  · intro p hp
    have hpT : f p ∈ T := Finset.mem_preimage.mp hp
    obtain ⟨q, hq, heq⟩ := hT hpT
    rwa [← hf heq]
  · intro a ha b hb c hc' hab hbc
    have hp := hc (f a) (Finset.mem_preimage.mp ha)
      (f b) (Finset.mem_preimage.mp hb) (f c) (Finset.mem_preimage.mp hc')
      (by simp only [f, tilt_x]; linarith)
      (by simp only [f, tilt_x]; linarith)
    simp only [f, orient_tilt] at hp
    nlinarith

/-- Normalization invariant: all pair slopes have absolute value at most two. -/
def Flat (S : Set ℝ²) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, |b 1 - a 1| ≤ 2 * |b 0 - a 0|

/-- Slope, used only when the two x-coordinates differ. -/
def slope (a b : ℝ²) : ℝ := (b 1 - a 1) / (b 0 - a 0)

theorem orient_pos_iff_slopes {a b c : ℝ²} (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    0 < orient a b c ↔ slope a b < slope b c := by
  rw [slope, slope, div_lt_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)]
  unfold orient
  constructor <;> intro h <;> nlinarith

theorem orient_neg_iff_slopes {a b c : ℝ²} (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    orient a b c < 0 ↔ slope b c < slope a b := by
  rw [slope, slope, div_lt_div_iff₀ (sub_pos.mpr hbc) (sub_pos.mpr hab)]
  unfold orient
  constructor <;> intro h <;> nlinarith

theorem Flat.slope_bounds {S : Set ℝ²} (hS : Flat S) {a b : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a 0 < b 0) :
    -2 ≤ slope a b ∧ slope a b ≤ 2 := by
  have hx := sub_pos.mpr hab
  have hh := hS a ha b hb
  rw [abs_of_pos hx] at hh
  rw [slope, le_div_iff₀ hx, div_le_iff₀ hx]
  have hy := abs_le.mp hh
  constructor <;> linarith

theorem slope_tilt (s h : ℝ) {a b : ℝ²} (hab : a 0 ≠ b 0) :
    slope (tilt s h a) (tilt s h b) = s + slope a b / 8 := by
  have hx : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [slope, tilt_x, tilt_y]
  have hx8 : 8 * b 0 + h - (8 * a 0 + h) = 8 * (b 0 - a 0) := by ring
  rw [hx8]
  field_simp
  ring

theorem Flat.tilt_slope_bounds {S : Set ℝ²} (hS : Flat S) (s h : ℝ) {a b : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a 0 < b 0) :
    s - 1/4 ≤ slope (tilt s h a) (tilt s h b) ∧
      slope (tilt s h a) (tilt s h b) ≤ s + 1/4 := by
  rw [slope_tilt s h (ne_of_lt hab)]
  have hh := hS.slope_bounds ha hb hab
  constructor <;> linarith [hh.1, hh.2]

/-- The elementary affine maps preserve the normalization invariant. -/
theorem Flat.tilt {S : Set ℝ²} (hS : Flat S) {s : ℝ} (hs : |s| ≤ 1) (h : ℝ) :
    Flat (tilt s h '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have hh := hS a ha b hb
  have heq : (Erdos107LowerBound.tilt s h b) 1 - (Erdos107LowerBound.tilt s h a) 1 =
      (b 1 - a 1) + 8 * s * (b 0 - a 0) := by simp; ring
  have heqx : (Erdos107LowerBound.tilt s h b) 0 - (Erdos107LowerBound.tilt s h a) 0 =
      8 * (b 0 - a 0) := by simp; ring
  rw [heq, heqx, abs_mul]
  norm_num only [abs_of_pos (show (0 : ℝ) < 8 by norm_num)]
  have hh' := abs_add_le (b 1 - a 1) (8 * s * (b 0 - a 0))
  rw [abs_mul, abs_mul] at hh'
  norm_num only [abs_of_pos (show (0 : ℝ) < 8 by norm_num)] at hh'
  have hs' := mul_le_mul_of_nonneg_right hs (abs_nonneg (b 0 - a 0))
  nlinarith [abs_nonneg (b 0 - a 0)]

/-- A finite, explicit coordinate bound; no limiting argument is needed. -/
def coordBound (S : Finset ℝ²) : ℝ := ∑ p ∈ S, (|p 0| + |p 1|)

theorem coordBound_nonneg (S : Finset ℝ²) : 0 ≤ coordBound S :=
  Finset.sum_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem abs_coord_le {S : Finset ℝ²} {p : ℝ²} (hp : p ∈ S) :
    |p 0| ≤ coordBound S ∧ |p 1| ≤ coordBound S := by
  have hh := Finset.single_le_sum (s := S) (f := fun p : ℝ² => |p 0| + |p 1|)
    (fun p _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hp
  change |p 0| + |p 1| ≤ coordBound S at hh
  constructor <;> linarith [abs_nonneg (p 0), abs_nonneg (p 1)]

/-- The explicit horizontal translation separating the normalized child copies. -/
def joinGap (L R : Finset ℝ²) : ℝ := 100 * (coordBound L + coordBound R + 1)

private theorem abs_tilt_y_le {S : Finset ℝ²} {p : ℝ²} (hp : p ∈ S)
    {s : ℝ} (hs : |s| ≤ 1) (h : ℝ) : |tilt s h p 1| ≤ 9 * coordBound S := by
  rw [tilt_y]
  have hh := abs_add_le (p 1) (8 * s * p 0)
  rw [abs_mul, abs_mul] at hh
  norm_num only [abs_of_pos (show (0 : ℝ) < 8 by norm_num)] at hh
  have hs' := mul_le_mul_of_nonneg_right hs (abs_nonneg (p 0))
  have hb := abs_coord_le hp
  linarith [hb.1, hb.2]

/-- Every cross slope has absolute value strictly less than one quarter. -/
theorem cross_flat {L R : Finset ℝ²} {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ R)
    {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    4 * |tilt t (joinGap L R) b 1 - tilt s 0 a 1| <
      tilt t (joinGap L R) b 0 - tilt s 0 a 0 := by
  have hya := abs_tilt_y_le ha hs 0
  have hyb := abs_tilt_y_le hb ht (joinGap L R)
  have hxy := abs_add_le (tilt t (joinGap L R) b 1) (-tilt s 0 a 1)
  rw [← sub_eq_add_neg, abs_neg] at hxy
  have hxa := abs_coord_le ha
  have hxb := abs_coord_le hb
  have hxa' := (abs_le.mp hxa.1).2
  have hxb' := (abs_le.mp hxb.1).1
  simp only [tilt_x, joinGap] at *
  linarith [coordBound_nonneg L, coordBound_nonneg R]

theorem cross_x_lt {L R : Finset ℝ²} {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ R)
    {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    tilt s 0 a 0 < tilt t (joinGap L R) b 0 := by
  have hh := cross_flat ha hb hs ht
  linarith [abs_nonneg (tilt t (joinGap L R) b 1 - tilt s 0 a 1)]

theorem cross_slope_bounds {L R : Finset ℝ²} {a b : ℝ²}
    (ha : a ∈ L) (hb : b ∈ R) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    -(1/4 : ℝ) < slope (tilt s 0 a) (tilt t (joinGap L R) b) ∧
      slope (tilt s 0 a) (tilt t (joinGap L R) b) < 1/4 := by
  have hx := sub_pos.mpr (cross_x_lt ha hb hs ht)
  have hh := cross_flat ha hb hs ht
  rw [slope, lt_div_iff₀ hx, div_lt_iff₀ hx]
  have hy' := le_abs_self (tilt t (joinGap L R) b 1 - tilt s 0 a 1)
  have hy'' := neg_le_abs (tilt t (joinGap L R) b 1 - tilt s 0 a 1)
  constructor <;> linarith

/-- The explicit coordinate construction realizes every prescribed homogeneous sign pair. -/
theorem homogeneousJoin_tilt {L R : Finset ℝ²} (hL : Flat (L : Set ℝ²))
    (hR : Flat (R : Set ℝ²)) {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    HomogeneousJoin s t (tilt (-s) 0 '' (L : Set ℝ²))
      (tilt t (joinGap L R) '' (R : Set ℝ²)) := by
  have hsabs : |-s| ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  have htabs : |t| ≤ 1 := by rcases ht with rfl | rfl <;> norm_num
  constructor
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact cross_x_lt ha hb hsabs htabs
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hab
    have hab' : a 0 < b 0 := by
      simp only [tilt_x] at hab
      linarith
    have hint := hL.tilt_slope_bounds (-s) 0 ha hb hab'
    have hcross := cross_slope_bounds hb hc hsabs htabs
    have hbc := cross_x_lt hb hc hsabs htabs
    rcases hs with rfl | rfl
    · simp only [one_mul]
      exact (orient_pos_iff_slopes hab hbc).mpr (by linarith [hint.2, hcross.1])
    · simp only [neg_one_mul, neg_neg] at *
      norm_num at hint hcross
      have hh := (orient_neg_iff_slopes hab hbc).mpr (by linarith [hint.1, hcross.2])
      linarith
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hbc
    have hbc' : b 0 < c 0 := by
      simp only [tilt_x] at hbc
      linarith
    have hint := hR.tilt_slope_bounds t (joinGap L R) hb hc hbc'
    have hcross := cross_slope_bounds ha hb hsabs htabs
    have hab := cross_x_lt ha hb hsabs htabs
    rcases ht with rfl | rfl
    · simp only [one_mul]
      exact (orient_pos_iff_slopes hab hbc).mpr (by linarith [hcross.2, hint.1])
    · simp only [neg_one_mul]
      have hh := (orient_neg_iff_slopes hab hbc).mpr (by linarith [hcross.1, hint.2])
      linarith

/-- Normalization is preserved by the explicit join construction. -/
theorem flat_join {L R : Finset ℝ²} (hL : Flat (L : Set ℝ²))
    (hR : Flat (R : Set ℝ²)) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    Flat ((tilt s 0 '' (L : Set ℝ²)) ∪ (tilt t (joinGap L R) '' (R : Set ℝ²))) := by
  have hcross : ∀ a ∈ L, ∀ b ∈ R,
      |tilt t (joinGap L R) b 1 - tilt s 0 a 1| ≤
        2 * |tilt t (joinGap L R) b 0 - tilt s 0 a 0| := by
    intro a ha b hb
    have hh := cross_flat ha hb hs ht
    have hx := sub_pos.mpr (cross_x_lt ha hb hs ht)
    rw [abs_of_pos hx]
    nlinarith [abs_nonneg (tilt t (joinGap L R) b 1 - tilt s 0 a 1)]
  intro a ha b hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hL.tilt hs 0) a ha b hb
  · obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    exact hcross a ha b hb
  · obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    simpa only [abs_sub_comm] using hcross b hb a ha
  · exact (hR.tilt ht (joinGap L R)) a ha b hb

/-- A normalized configuration with prescribed convex, cup, and cap budgets. -/
structure Configuration (S : Finset ℝ²) (c u d : ℕ) : Prop where
  distinct_x : DistinctX (S : Set ℝ²)
  general_position : NonTrilinear (S : Set ℝ²)
  flat : Flat (S : Set ℝ²)
  convex_bound : ConvexBound c (S : Set ℝ²)
  cup_bound : ChainBound 1 u (S : Set ℝ²)
  cap_bound : ChainBound (-1) d (S : Set ℝ²)

/-- Existence with both the geometric invariants and the exact cardinality. -/
def Attainable (c u d N : ℕ) : Prop :=
  ∃ S : Finset ℝ², S.card = N ∧ Configuration S c u d

theorem Configuration.tilt {S : Finset ℝ²} {c u d : ℕ}
    (hS : Configuration S c u d) {s : ℝ} (hs : |s| ≤ 1) (h : ℝ) :
    Configuration (S.image (tilt s h)) c u d := by
  classical
  constructor <;> simp only [Finset.coe_image]
  · exact distinctX_tilt hS.distinct_x s h
  · exact nonTrilinear_tilt hS.general_position hS.distinct_x s h
  · exact hS.flat.tilt hs h
  · exact hS.convex_bound.affine_image _ (tilt_injective s h)
  · exact hS.cup_bound.tilt s h
  · exact hS.cap_bound.tilt s h

theorem Attainable.weaken {c u d c' u' d' N : ℕ} (h : Attainable c u d N)
    (hc : c ≤ c') (hu : u ≤ u') (hd : d ≤ d') : Attainable c' u' d' N := by
  obtain ⟨S, hcard, hS⟩ := h
  exact ⟨S, hcard, hS.distinct_x, hS.general_position, hS.flat,
    hS.convex_bound.weaken hc, hS.cup_bound.weaken hu, hS.cap_bound.weaken hd⟩

/-- The `+-` construction, including exact size and real planar realization. -/
theorem Attainable.join_plus_minus {c u d c' u' d' N M : ℕ}
    (hL : Attainable c u d N) (hR : Attainable c' u' d' M) :
    Attainable (max (max c c') (u + d')) (max (u + 1) u') (max d (d' + 1)) (N + M) := by
  classical
  obtain ⟨L, hcardL, hL⟩ := hL
  obtain ⟨R, hcardR, hR⟩ := hR
  let L' := L.image (tilt (-1) 0)
  let R' := R.image (tilt (-1) (joinGap L R))
  have hL' : Configuration L' c u d := hL.tilt (by norm_num) 0
  have hR' : Configuration R' c' u' d' := hR.tilt (by norm_num) (joinGap L R)
  have hj : HomogeneousJoin 1 (-1) (L' : Set ℝ²) (R' : Set ℝ²) := by
    simp only [L', R', Finset.coe_image]
    exact homogeneousJoin_tilt hL.flat hR.flat (Or.inl rfl) (Or.inr rfl)
  refine ⟨L' ∪ R', ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hj.disjoint)]
    simp only [L', R', Finset.card_image_of_injective _ (tilt_injective _ _),
      hcardL, hcardR]
  · constructor <;> simp only [Finset.coe_union]
    · exact hj.distinctX hL'.distinct_x hR'.distinct_x
    · exact hj.nonTrilinear hL'.distinct_x hR'.distinct_x hL'.general_position hR'.general_position
    · simp only [L', R', Finset.coe_image]
      exact flat_join hL.flat hR.flat (by norm_num) (by norm_num)
    · exact hj.convexBound hL'.convex_bound hR'.convex_bound hL'.cup_bound hR'.cap_bound
    · exact hj.chainBound_left hR'.distinct_x hL'.cup_bound hR'.cup_bound
    · exact hj.chainBound_right hL'.distinct_x hL'.cap_bound hR'.cap_bound

/-- The `-+` construction, including exact size and real planar realization. -/
theorem Attainable.join_minus_plus {c u d c' u' d' N M : ℕ}
    (hL : Attainable c u d N) (hR : Attainable c' u' d' M) :
    Attainable (max (max c c') (d + u')) (max u (u' + 1)) (max (d + 1) d') (N + M) := by
  classical
  obtain ⟨L, hcardL, hL⟩ := hL
  obtain ⟨R, hcardR, hR⟩ := hR
  let L' := L.image (tilt 1 0)
  let R' := R.image (tilt 1 (joinGap L R))
  have hL' : Configuration L' c u d := hL.tilt (by norm_num) 0
  have hR' : Configuration R' c' u' d' := hR.tilt (by norm_num) (joinGap L R)
  have hj : HomogeneousJoin (-1) 1 (L' : Set ℝ²) (R' : Set ℝ²) := by
    simp only [L', R', Finset.coe_image]
    simpa only [neg_neg] using homogeneousJoin_tilt hL.flat hR.flat (s := -1) (t := 1)
      (Or.inr rfl) (Or.inl rfl)
  have hj' : HomogeneousJoin (-1) (-(-1)) (L' : Set ℝ²) (R' : Set ℝ²) := by
    simpa only [neg_neg] using hj
  refine ⟨L' ∪ R', ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hj.disjoint)]
    simp only [L', R', Finset.card_image_of_injective _ (tilt_injective _ _),
      hcardL, hcardR]
  · constructor <;> simp only [Finset.coe_union]
    · exact hj.distinctX hL'.distinct_x hR'.distinct_x
    · exact hj.nonTrilinear hL'.distinct_x hR'.distinct_x hL'.general_position hR'.general_position
    · simp only [L', R', Finset.coe_image]
      exact flat_join hL.flat hR.flat (by norm_num) (by norm_num)
    · exact hj.convexBound hL'.convex_bound hR'.convex_bound hL'.cap_bound hR'.cup_bound
    · simpa only [neg_neg] using hj'.chainBound_right hL'.distinct_x
        (by simpa only [neg_neg] using hL'.cup_bound)
        (by simpa only [neg_neg] using hR'.cup_bound)
    · exact hj'.chainBound_left hR'.distinct_x hL'.cap_bound hR'.cap_bound

/-- The singleton starts the normalized construction. -/
theorem attainable_one : Attainable 1 1 1 1 := by
  classical
  refine ⟨{(0 : ℝ²)}, by simp, ?_⟩
  have hcard : ∀ T : Finset ℝ², (T : Set ℝ²) ⊆ ({0} : Set ℝ²) → T.card ≤ 1 := by
    intro T hT
    have hh : T ⊆ ({0} : Finset ℝ²) :=
      Finset.coe_subset.mp (by simpa only [Finset.coe_singleton] using hT)
    simpa using Finset.card_le_card hh
  constructor <;> simp only [Finset.coe_singleton]
  · exact Set.injOn_singleton _ _
  · exact Set.triplewise_singleton _
  · simp [Flat]
  · intro T hT _
    exact hcard T hT
  · intro T hT _
    exact hcard T hT
  · intro T hT _
    exact hcard T hT

/-- Pascal blocks. The convex budget here is deliberately one larger than the
optimal nontrivial-block budget; this simplifies the boundary cases and is
still sufficient for the sharp lower construction. -/
theorem attainable_block (a b : ℕ) :
    Attainable (a + b + 1) (a + 1) (b + 1) ((a + b).choose a) := by
  induction a generalizing b with
  | zero =>
    simpa using attainable_one.weaken (c' := b + 1) (u' := 1) (d' := b + 1)
      (by omega) (by omega) (by omega)
  | succ a ih =>
    induction b with
    | zero =>
      simpa [Nat.succ_eq_add_one] using
        attainable_one.weaken (c' := a + 2) (u' := a + 2) (d' := 1)
          (by omega) (by omega) (by omega)
    | succ b ihb =>
      have h := (ih (b + 1)).join_plus_minus ihb
      have hn : ((a + 1) + (b + 1)).choose (a + 1) =
          (a + (b + 1)).choose a + ((a + 1) + b).choose (a + 1) := by
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          using Nat.choose_succ_succ (a + b + 1) a
      change Attainable ((a + 1) + (b + 1) + 1) ((a + 1) + 1) ((b + 1) + 1)
        (((a + 1) + (b + 1)).choose (a + 1))
      rw [hn]
      exact h.weaken (by omega) (by omega) (by omega)

/-- Accumulate the first `i+1` blocks of binomial row `m`, using `-+` joins.
The left cap budget and the next block's cup budget always add up to `m+1`. -/
theorem attainable_prefix (m i : ℕ) (hi : i ≤ m) :
    Attainable (m + 1) (m + 1) (i + 1)
      (∑ j ∈ Finset.range (i + 1), m.choose j) := by
  induction i with
  | zero =>
    simpa using attainable_one.weaken (c' := m + 1) (u' := m + 1) (d' := 1)
      (by omega) (by omega) (by omega)
  | succ i ih =>
    have hleft := ih (by omega)
    have hblock := attainable_block (m - (i + 1)) (i + 1)
    rw [Nat.sub_add_cancel hi, Nat.choose_symm hi] at hblock
    have h := hleft.join_minus_plus hblock
    rw [Finset.sum_range_succ]
    exact h.weaken (by omega) (by omega) (by omega)

/-- A real planar configuration with `2^m` points and convex capacity at most `m+1`. -/
theorem attainable_power (m : ℕ) : Attainable (m + 1) (m + 1) (m + 1) (2 ^ m) := by
  simpa only [Nat.sum_range_choose] using attainable_prefix m m le_rfl

/-- The classical Erdős--Szekeres lower construction, using the actual definitions
from `FormalConjecturesUtil`, with no dependency on either theorem in `Submission.Spec`. -/
theorem exists_lower_bound (n : ℕ) (hn : 3 ≤ n) :
    ∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) ∧ NonTrilinear (pts : Set ℝ²) ∧
      ¬ HasConvexNGon n pts := by
  obtain ⟨pts, hcard, hpts⟩ := attainable_power (n - 2)
  exact ⟨pts, hcard, hpts.general_position,
    hpts.convex_bound.not_hasConvexNGon (by omega)⟩

end

end Erdos107LowerBound
