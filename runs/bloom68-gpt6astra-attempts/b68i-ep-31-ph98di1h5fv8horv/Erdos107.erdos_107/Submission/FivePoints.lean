import Submission.GeometryReduction

/-!
# Five points contain a convex quadrilateral

For four points in general position, failure of convex independence makes the product
of their four triple determinants negative. This follows from the three closed
half-planes containing a triangle. For five points, multiplying the five quadruple
products gives the square of the product of all ten triple determinants, so the five
quadruples cannot all fail convex independence.
-/

open EuclideanGeometry

namespace Erdos107.Geometry

def orient (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma orient_cyclic (a b c : ℝ²) : orient b c a = orient a b c := by
  unfold orient
  ring

private lemma orient_swap (a b c : ℝ²) : orient a c b = - orient a b c := by
  unfold orient
  ring

lemma orient_ne_zero {a b c : ℝ²}
    (h : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) : orient a b c ≠ 0 := by
  intro hz
  apply h
  by_cases hab : b = a
  · subst b
    simpa using collinear_pair ℝ a c
  have hv : ∃ r : ℝ, c = r • (b - a) + a := by
    by_cases h0 : b 0 - a 0 = 0
    · have h1 : b 1 - a 1 ≠ 0 := by
        intro h1
        apply hab
        ext i
        fin_cases i <;> simp_all <;> linarith
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · change c 0 = (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0
        unfold orient at hz
        rw [h0] at hz ⊢
        have : c 0 - a 0 = 0 := (mul_eq_zero.mp (by linarith : (b 1 - a 1) * (c 0 - a 0) = 0)).resolve_left h1
        simp only [mul_zero]
        linarith
      · change c 1 = (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1
        rw [div_mul_cancel₀ _ h1]
        ring
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · change c 0 = (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
        rw [div_mul_cancel₀ _ h0]
        ring
      · change c 1 = (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
        unfold orient at hz
        field_simp
        nlinarith
  rw [collinear_iff_of_mem (show a ∈ ({a, b, c} : Set ℝ²) by simp)]
  refine ⟨b - a, ?_⟩
  intro p hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact hv

private lemma orient_combo (a b x y : ℝ²) (u v : ℝ) (huv : u + v = 1) :
    orient a b (u • x + v • y) = u * orient a b x + v * orient a b y := by
  simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * huv

private lemma hull_side {a b c p : ℝ²} (hp : p ∈ convexHull ℝ ({a, b, c} : Set ℝ²)) :
    0 ≤ orient a b p * orient a b c := by
  apply convexHull_min (t := {x : ℝ² | 0 ≤ orient a b x * orient a b c}) ?_ ?_ hp
  · intro x hx
    change 0 ≤ orient a b x * orient a b c
    rcases hx with rfl | rfl | rfl
    · simp [orient]
    · simp [orient, mul_comm]
    · exact mul_self_nonneg _
  · intro x hx y hy u v hu hv huv
    change 0 ≤ orient a b (u • x + v • y) * orient a b c
    rw [orient_combo _ _ _ _ _ _ huv]
    nlinarith [mul_nonneg hu hx, mul_nonneg hv hy]

def quad (a b c d : ℝ²) : ℝ :=
  orient a b c * orient a b d * orient a c d * orient b c d

private lemma quad_of_mem_hull {a b c d : ℝ²}
    (h0 : orient a b c ≠ 0) (h1 : orient a b d ≠ 0)
    (h2 : orient a c d ≠ 0) (h3 : orient b c d ≠ 0)
    (hd : d ∈ convexHull ℝ ({a, b, c} : Set ℝ²)) : quad a b c d < 0 := by
  have hs1 : 0 < orient a b d * orient a b c :=
    lt_of_le_of_ne (hull_side hd) (Ne.symm (mul_ne_zero h1 h0))
  have hs2 : 0 < orient a c d * (-orient a b c) := by
    have hs := hull_side (a := a) (b := c) (c := b) (p := d)
      (by convert hd using 2; ext x; simp [or_comm])
    rw [orient_swap a b c] at hs
    exact lt_of_le_of_ne hs (Ne.symm (mul_ne_zero h2 (neg_ne_zero.mpr h0)))
  have hs3 : 0 < orient b c d * orient a b c := by
    have hs := hull_side (a := b) (b := c) (c := a) (p := d)
      (by convert hd using 2; ext x; simp [or_comm, or_left_comm])
    rw [orient_cyclic a b c] at hs
    exact lt_of_le_of_ne hs (Ne.symm (mul_ne_zero h3 h0))
  have hm := mul_pos (mul_pos hs1 hs2) hs3
  have he : (orient a b d * orient a b c * (orient a c d * -orient a b c)) *
      (orient b c d * orient a b c) = -(orient a b c)^2 * quad a b c d := by
    unfold quad
    ring
  rw [he] at hm
  exact neg_of_mul_pos_right hm (neg_nonpos.mpr (sq_nonneg _))

private lemma orient_swap_first (a b c : ℝ²) : orient b a c = -orient a b c := by
  unfold orient
  ring

private lemma quad_swap12 (a b c d : ℝ²) : quad b a c d = quad a b c d := by
  unfold quad
  rw [orient_swap_first a b c, orient_swap_first a b d]
  ring

private lemma quad_swap23 (a b c d : ℝ²) : quad a c b d = quad a b c d := by
  unfold quad
  rw [orient_swap a b c, orient_swap_first b c d]
  ring

private lemma quad_swap34 (a b c d : ℝ²) : quad a b d c = quad a b c d := by
  unfold quad
  rw [orient_swap a c d, orient_swap b c d]
  ring

lemma quad_neg_of_not_convex {a b c d : ℝ²}
    (h0 : orient a b c ≠ 0) (h1 : orient a b d ≠ 0)
    (h2 : orient a c d ≠ 0) (h3 : orient b c d ≠ 0)
    (hbad : ¬ ConvexIndep ({a, b, c, d} : Set ℝ²)) : quad a b c d < 0 := by
  obtain ⟨p, hp, hph⟩ : ∃ p ∈ ({a, b, c, d} : Set ℝ²),
      p ∈ convexHull ℝ (({a, b, c, d} : Set ℝ²) \ {p}) := by
    simpa only [ConvexIndep, not_forall, not_not, exists_prop] using hbad
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp | hp <;> subst p
  · have ha : a ∈ convexHull ℝ ({b, c, d} : Set ℝ²) := by
      apply convexHull_mono ?_ hph
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    have hh := quad_of_mem_hull h3
      (by rwa [orient_cyclic a b c])
      (by rwa [orient_cyclic a b d])
      (by rwa [orient_cyclic a c d]) ha
    rwa [quad_swap34 b c a d, quad_swap23 b a c d, quad_swap12 a b c d] at hh
  · have hb : b ∈ convexHull ℝ ({a, c, d} : Set ℝ²) := by
      apply convexHull_mono ?_ hph
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    have hh := quad_of_mem_hull h2
      (by simpa only [orient_swap a b c, neg_ne_zero] using h0)
      (by simpa only [orient_swap a b d, neg_ne_zero] using h1)
      (by rwa [orient_cyclic b c d]) hb
    rwa [quad_swap34 a c b d, quad_swap23 a b c d] at hh
  · have hc : c ∈ convexHull ℝ ({a, b, d} : Set ℝ²) := by
      apply convexHull_mono ?_ hph
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    have hh := quad_of_mem_hull h1 h0
      (by simpa only [orient_swap a c d, neg_ne_zero] using h2)
      (by simpa only [orient_swap b c d, neg_ne_zero] using h3) hc
    rwa [quad_swap34 a b c d] at hh
  · apply quad_of_mem_hull h0 h1 h2 h3
    apply convexHull_mono ?_ hph
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto

private lemma five_quad_nonneg (a b c d e : ℝ²) :
    0 ≤ quad a b c d * quad a b c e * quad a b d e * quad a c d e * quad b c d e := by
  calc
    0 ≤ (orient a b c * orient a b d * orient a b e *
      orient a c d * orient a c e * orient a d e * orient b c d *
      orient b c e * orient b d e * orient c d e)^2 := sq_nonneg _
    _ = _ := by unfold quad; ring

/-- Five points in general position in the plane contain four in convex position. -/
theorem hasConvexNGon_four {pts : Finset ℝ²} (hcard : 5 ≤ pts.card)
    (hgen : NonTrilinear (pts : Set ℝ²)) : HasConvexNGon 4 pts := by
  classical
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 5) (s := pts) (by simpa using hcard)
  by_contra havoid
  have hdet (i j k : Fin 5) (hij : i < j) (hjk : j < k) :
      orient (f i) (f j) (f k) ≠ 0 := by
    apply orient_ne_zero
    apply hgen (hf ⟨i, rfl⟩) (hf ⟨j, rfl⟩) (hf ⟨k, rfl⟩)
    all_goals exact f.injective.ne_iff.mpr (by omega)
  have hq (i j k l : Fin 5) (hij : i < j) (hjk : j < k) (hkl : k < l) :
      quad (f i) (f j) (f k) (f l) < 0 := by
    refine quad_neg_of_not_convex (hdet i j k hij hjk)
      (hdet i j l hij (hjk.trans hkl)) (hdet i k l (hij.trans hjk) hkl)
      (hdet j k l hjk hkl) ?_
    intro hc
    apply havoid
    refine ⟨{f i, f j, f k, f l}, ?_, ?_, ?_⟩
    · apply Finset.card_eq_four.mpr
      refine ⟨f i, f j, f k, f l, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      all_goals exact f.injective.ne_iff.mpr (by omega)
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact hf ⟨_, rfl⟩
    · simpa only [Finset.coe_insert, Finset.coe_singleton] using hc
  have h₁ := hq 0 1 2 3 (by decide) (by decide) (by decide)
  have h₂ := hq 0 1 2 4 (by decide) (by decide) (by decide)
  have h₃ := hq 0 1 3 4 (by decide) (by decide) (by decide)
  have h₄ := hq 0 2 3 4 (by decide) (by decide) (by decide)
  have h₅ := hq 1 2 3 4 (by decide) (by decide) (by decide)
  have hn := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h₁ h₂) h₃) h₄) h₅
  exact (not_lt_of_ge (five_quad_nonneg (f 0) (f 1) (f 2) (f 3) (f 4))) hn

end Erdos107.Geometry

