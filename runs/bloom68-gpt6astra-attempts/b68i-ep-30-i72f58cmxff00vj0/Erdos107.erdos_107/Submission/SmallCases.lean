import Submission.ClassicalUpperBound

/-!
# The five-point theorem

Every five real planar points in general position contain a convex quadrilateral.
For four points, positivity of the product of their four triple determinants
certifies convex independence. On five points, the product of all five such
products is the square of the product of the ten triple determinants.

This file uses the actual `ConvexIndep` and `HasConvexNGon` definitions. It does
not import the problem specification or assert the general sharp upper bound.
-/

open EuclideanGeometry Erdos107LowerBound Erdos107FiniteExistence

namespace Erdos107SmallCases

noncomputable section

/-- The product of the four increasing-triple determinants of a quadruple. -/
def quadProduct (a b c d : ℝ²) : ℝ :=
  orient a b c * orient a b d * orient a c d * orient b c d

/-- Four homogeneous signed turns give the actual convex-independent four-point set. -/
theorem convexIndep_quad_of_signed_orient (a b c d : ℝ²) (s : ℝ)
    (h₁ : 0 < s * orient a b c) (h₂ : 0 < s * orient a b d)
    (h₃ : 0 < s * orient a c d) (h₄ : 0 < s * orient b c d) :
    ConvexIndep ({a, b, c, d} : Set ℝ²) := by
  have h := convexIndep_of_signed_orient (by decide : 3 ≤ 4)
    (![a, b, c, d] : Fin 4 → ℝ²) s (by
      intro i j k hij hjk
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
  convert h using 1
  ext p
  simp [eq_comm, or_comm, or_left_comm]

/-- A positive product of the four determinants certifies convex independence.
The two alternating sign patterns are excluded by the barycentric area identity;
the other six even sign patterns give a cyclic enumeration, in either direction. -/
theorem quad_convex_of_product_pos (a b c d : ℝ²)
    (hp : 0 < quadProduct a b c d) : ConvexIndep ({a, b, c, d} : Set ℝ²) := by
  have hid : orient a b c + orient a c d = orient a b d + orient b c d := by
    unfold orient
    ring
  have hperm₁ : ({a, b, d, c} : Set ℝ²) = {a, b, c, d} := by
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hperm₂ : ({a, c, b, d} : Set ℝ²) = {a, b, c, d} := by
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hp' : 0 < (orient a b c * orient a b d) *
      (orient a c d * orient b c d) := by
    simpa only [quadProduct, mul_assoc] using hp
  rcases mul_pos_iff.mp hp' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases mul_pos_iff.mp h₁ with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rcases mul_pos_iff.mp h₂ with ⟨hz, hw⟩ | ⟨hz, hw⟩
    · exact convexIndep_quad_of_signed_orient a b c d 1
        (by simpa) (by simpa) (by simpa) (by simpa)
    · rw [← hperm₁]
      apply convexIndep_quad_of_signed_orient a b d c 1 <;>
        simp only [one_mul, orient_swap_right a c d, orient_swap_right b c d] <;> linarith
    · rw [← hperm₁]
      apply convexIndep_quad_of_signed_orient a b d c (-1) <;>
        simp only [neg_one_mul, orient_swap_right a c d, orient_swap_right b c d] <;> linarith
    · apply convexIndep_quad_of_signed_orient a b c d (-1) <;>
        simp only [neg_one_mul] <;> linarith
  · rcases mul_neg_iff.mp h₁ with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rcases mul_neg_iff.mp h₂ with ⟨hz, hw⟩ | ⟨hz, hw⟩
    · linarith
    · rw [← hperm₂]
      apply convexIndep_quad_of_signed_orient a c b d (-1) <;>
        simp only [neg_one_mul, orient_swap_right a b c, orient_swap_left b c d] <;> linarith
    · rw [← hperm₂]
      apply convexIndep_quad_of_signed_orient a c b d 1 <;>
        simp only [one_mul, orient_swap_right a b c, orient_swap_left b c d] <;> linarith
    · linarith

/-- For a quadruple with no vanishing triple determinant, convex independence is
exactly positivity of their product. Nonvanishing of `quadProduct` is the algebraic
form of general position for the four distinct points. -/
theorem quad_convex_iff_product_pos (a b c d : ℝ²)
    (hne : quadProduct a b c d ≠ 0) :
    ConvexIndep ({a, b, c, d} : Set ℝ²) ↔ 0 < quadProduct a b c d := by
  constructor
  · intro hS
    have hR (s : ℝ) := convexIndep_orient_right hS
      (a := a) (b := b) (c := c) (d := d) (s := s)
      (by simp) (by simp) (by simp) (by simp)
    have hR' (s : ℝ) := convexIndep_orient_right hS
      (a := a) (b := b) (c := d) (d := c) (s := s)
      (by simp) (by simp) (by simp) (by simp)
    have hL (s : ℝ) := convexIndep_orient_left hS
      (a := a) (b := b) (c := c) (d := d) (s := s)
      (by simp) (by simp) (by simp) (by simp)
    have hL' (s : ℝ) := convexIndep_orient_left hS
      (a := b) (b := a) (c := c) (d := d) (s := s)
      (by simp) (by simp) (by simp) (by simp)
    simp only [orient_swap_right a c d, orient_swap_right b c d] at hR'
    simp only [orient_swap_left a b c, orient_swap_left a b d] at hL'
    by_contra hn
    have hp : quadProduct a b c d < 0 := lt_of_le_of_ne (le_of_not_gt hn) hne
    have hp' : (orient a b c * orient a b d) *
        (orient a c d * orient b c d) < 0 := by
      simpa only [quadProduct, mul_assoc] using hp
    rcases mul_neg_iff.mp hp' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rcases mul_pos_iff.mp h₁ with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rcases mul_neg_iff.mp h₂ with ⟨hz, hw⟩ | ⟨hz, hw⟩
      · have ht := hR 1 (by linarith) (by linarith) (by linarith)
        linarith
      · have ht := hR' 1 (by linarith) (by linarith) (by linarith)
        linarith
      · have ht := hR' (-1) (by linarith) (by linarith) (by linarith)
        linarith
      · have ht := hR (-1) (by linarith) (by linarith) (by linarith)
        linarith
    · rcases mul_neg_iff.mp h₁ with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rcases mul_pos_iff.mp h₂ with ⟨hz, hw⟩ | ⟨hz, hw⟩
      · have ht := hL' 1 (by linarith) (by linarith) (by linarith)
        linarith
      · have ht := hL (-1) (by linarith) (by linarith) (by linarith)
        linarith
      · have ht := hL 1 (by linarith) (by linarith) (by linarith)
        linarith
      · have ht := hL' (-1) (by linarith) (by linarith) (by linarith)
        linarith
  · exact quad_convex_of_product_pos a b c d

/-- Among the five quadruples of five points with nonzero triple determinants,
one has positive determinant product. Each triple occurs in exactly two factors. -/
theorem exists_quad_product_pos (p : Fin 5 → ℝ²)
    (hne : ∀ i j k : Fin 5, i < j → j < k → orient (p i) (p j) (p k) ≠ 0) :
    ∃ i j k l : Fin 5, i < j ∧ j < k ∧ k < l ∧
      0 < quadProduct (p i) (p j) (p k) (p l) := by
  let P := orient (p 0) (p 1) (p 2) * orient (p 0) (p 1) (p 3) *
    orient (p 0) (p 1) (p 4) * orient (p 0) (p 2) (p 3) *
    orient (p 0) (p 2) (p 4) * orient (p 0) (p 3) (p 4) *
    orient (p 1) (p 2) (p 3) * orient (p 1) (p 2) (p 4) *
    orient (p 1) (p 3) (p 4) * orient (p 2) (p 3) (p 4)
  have hP : P ≠ 0 := by
    dsimp [P]
    repeat' apply mul_ne_zero
    all_goals exact hne _ _ _ (by decide) (by decide)
  by_contra hn
  push Not at hn
  have h₁ := hn 0 1 2 3 (by decide) (by decide) (by decide)
  have h₂ := hn 0 1 2 4 (by decide) (by decide) (by decide)
  have h₃ := hn 0 1 3 4 (by decide) (by decide) (by decide)
  have h₄ := hn 0 2 3 4 (by decide) (by decide) (by decide)
  have h₅ := hn 1 2 3 4 (by decide) (by decide) (by decide)
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h₁ h₂)
      (mul_nonneg_of_nonpos_of_nonpos h₃ h₄)) h₅
  have hsq : P ^ 2 ≤ 0 := by
    convert hnonpos using 1 <;> first | rfl | (dsimp [P, quadProduct]; ring)
  exact (not_lt_of_ge hsq) (sq_pos_of_ne_zero hP)

/-- Any five real planar points in general position contain a convex quadrilateral. -/
theorem hasConvexNGon_four_of_card (pts : Finset ℝ²) (hc : pts.card = 5)
    (hg : NonTrilinear (pts : Set ℝ²)) : HasConvexNGon 4 pts := by
  classical
  let e : Fin 5 ≃ pts := (Finset.equivFinOfCardEq hc).symm
  let p : Fin 5 → ℝ² := fun i => (e i).val
  have hpinj : Function.Injective p := Subtype.val_injective.comp e.injective
  have hpmem : ∀ i, p i ∈ pts := fun i => (e i).property
  have hne {i j : Fin 5} (hij : i < j) : p i ≠ p j :=
    fun he => (ne_of_lt hij) (hpinj he)
  obtain ⟨i, j, k, l, hij, hjk, hkl, hp⟩ := exists_quad_product_pos p (by
    intro i j k hij hjk
    exact orient_ne_zero hg (hpmem i) (hpmem j) (hpmem k)
      (hne hij) (hne hjk) (hne (hij.trans hjk)))
  refine ⟨{p i, p j, p k, p l}, ?_, ?_, ?_⟩
  · simp [hne hij, hne hjk, hne hkl, hne (hij.trans hjk),
      hne (hjk.trans hkl), hne ((hij.trans hjk).trans hkl)]
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact hpmem _
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using
      quad_convex_of_product_pos (p i) (p j) (p k) (p l) hp

/-- The five-point theorem also applies to every larger finite set in general position. -/
theorem hasConvexNGon_four_of_card_ge (pts : Finset ℝ²) (hc : 5 ≤ pts.card)
    (hg : NonTrilinear (pts : Set ℝ²)) : HasConvexNGon 4 pts := by
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq hc
  have hsub : (T : Set ℝ²) ⊆ pts := Finset.coe_subset.mpr hT
  obtain ⟨U, hUcard, hUsub, hUconv⟩ :=
    hasConvexNGon_four_of_card T hcard (Set.Triplewise.mono hsub hg)
  exact ⟨U, hUcard, hUsub.trans hsub, hUconv⟩

/-- The exact numerical minimum for quadrilaterals, without importing `Submission.Spec`. -/
theorem minimum_four :
    sInf {N : ℕ | ∀ pts : Finset ℝ², pts.card = N →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon 4 pts} = 5 := by
  apply le_antisymm
  · exact Nat.sInf_le hasConvexNGon_four_of_card
  · simpa using sharp_numeric_lower_bound 4 (by decide)

/-- The exact numerical minimum for triangles, using the retained classical bound. -/
theorem minimum_three :
    sInf {N : ℕ | ∀ pts : Finset ℝ², pts.card = N →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon 3 pts} = 3 := by
  apply le_antisymm
  · simpa using Erdos107ClassicalUpperBound.classical_numeric_upper_bound 3 (by decide)
  · simpa using sharp_numeric_lower_bound 3 (by decide)

end

end Erdos107SmallCases
