import Submission.Existence

/-!
# Five points contain a convex quadrilateral

A generic linear projection orders the five points. In the absence of a convex
quadrilateral, consecutive triples in every ordered quadruple have opposite
turn signs, while triples sharing its extreme endpoints have the same sign.
These constraints produce an impossible two-colouring of an odd cycle.

This file is independent of `Submission.Spec` and of the sharp conjecture.
-/

open EuclideanGeometry

namespace ESExistence

private lemma linear_neg {x : ℝ² → ℝ} (hx : IsLinearMap ℝ x) :
    IsLinearMap ℝ (fun p => -x p) := by
  constructor
  · intro a b
    rw [hx.map_add]
    ring
  · intro r a
    rw [hx.map_smul]
    simp [smul_eq_mul]

/-- Two consecutive positive turns give a convex four-point chain. -/
lemma convexIndep_quad_of_turn_pos (x y : ℝ² → ℝ)
    (hx : IsLinearMap ℝ x) (hy : IsLinearMap ℝ y) {a b c d : ℝ²}
    (hab : x a < x b) (hbc : x b < x c) (hcd : x c < x d)
    (h₁ : 0 < turn x y a b c) (h₂ : 0 < turn x y b c d) :
    ConvexIndep ({a, b, c, d} : Set ℝ²) := by
  obtain ⟨h₃, h₄⟩ := turn_trans x y hab hbc hcd h₁ h₂
  have hC : ConvexIndep (Set.range ![a, b, c, d]) := by
    apply convexIndep_range_of_turn _ x y hx hy
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> assumption
    · intro i j k hij hjk
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp_all [Fin.lt_def]
  have hr : Set.range ![a, b, c, d] = ({a, b, c, d} : Set ℝ²) := by
    ext z
    simp [or_comm, or_left_comm]
  rwa [hr] at hC

/-- The middle points on opposite sides of the extreme secant form a convex quad. -/
lemma convexIndep_quad_of_turn_opposite (x y : ℝ² → ℝ)
    (hx : IsLinearMap ℝ x) (hy : IsLinearMap ℝ y) {a b c d : ℝ²}
    (hab : x a < x b) (hbc : x b < x c) (hcd : x c < x d)
    (hb : 0 < turn x y a b d) (hc : turn x y a c d < 0) :
    ConvexIndep ({a, b, c, d} : Set ℝ²) := by
  let L : ℝ² → ℝ := fun p => (x d - x a) * y p - (y d - y a) * x p
  have hL : IsLinearMap ℝ L := by
    constructor
    · intro u v
      dsimp [L]
      rw [hx.map_add, hy.map_add]
      ring
    · intro r u
      dsimp [L]
      rw [hx.map_smul, hy.map_smul]
      simp only [smul_eq_mul]
      ring
  have hLa : L a = L d := by dsimp [L]; ring
  have hLb : L b < L a := by
    have he : L b - L a = -turn x y a b d := by dsimp [L, turn]; ring
    linarith
  have hLc : L a < L c := by
    have he : L c - L a = -turn x y a c d := by dsimp [L, turn]; ring
    linarith
  apply convexIndep_of_separating
  rintro p (rfl | rfl | rfl | rfl)
  · refine ⟨x, hx, ?_⟩
    rintro q (rfl | rfl | rfl | rfl) hne
    · exact (hne rfl).elim
    · exact hab
    · exact hab.trans hbc
    · exact (hab.trans hbc).trans hcd
  · refine ⟨L, hL, ?_⟩
    rintro q (rfl | rfl | rfl | rfl) hne
    · exact hLb
    · exact (hne rfl).elim
    · exact hLb.trans hLc
    · linarith
  · refine ⟨fun p => -L p, linear_neg hL, ?_⟩
    rintro q (rfl | rfl | rfl | rfl) hne
    · exact neg_lt_neg hLc
    · exact neg_lt_neg (hLb.trans hLc)
    · exact (hne rfl).elim
    · dsimp
      linarith
  · refine ⟨fun p => -x p, linear_neg hx, ?_⟩
    rintro q (rfl | rfl | rfl | rfl) hne
    · exact neg_lt_neg ((hab.trans hbc).trans hcd)
    · exact neg_lt_neg (hbc.trans hcd)
    · exact neg_lt_neg hcd
    · exact (hne rfl).elim

/-- The two sign constraints imposed by a nonconvex ordered quadruple. -/
lemma turn_signs_of_not_convexIndep_quad (x y : ℝ² → ℝ)
    (hx : IsLinearMap ℝ x) (hy : IsLinearMap ℝ y) {a b c d : ℝ²}
    (hab : x a < x b) (hbc : x b < x c) (hcd : x c < x d)
    (h₁ : turn x y a b c ≠ 0) (h₂ : turn x y b c d ≠ 0)
    (h₃ : turn x y a b d ≠ 0) (h₄ : turn x y a c d ≠ 0)
    (hC : ¬ ConvexIndep ({a, b, c, d} : Set ℝ²)) :
    ((0 < turn x y a b c) ↔ ¬ (0 < turn x y b c d)) ∧
    ((0 < turn x y a b d) ↔ (0 < turn x y a c d)) := by
  have hpp : ¬ (0 < turn x y a b c ∧ 0 < turn x y b c d) := by
    rintro ⟨h, h'⟩
    exact hC (convexIndep_quad_of_turn_pos x y hx hy hab hbc hcd h h')
  have hnn : ¬ (¬ 0 < turn x y a b c ∧ ¬ 0 < turn x y b c d) := by
    rintro ⟨h, h'⟩
    apply hC
    apply convexIndep_quad_of_turn_pos x (fun p => -y p) hx (linear_neg hy) hab hbc hcd
    · rw [turn_neg_y]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) h₁)
    · rw [turn_neg_y]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h') h₂)
  have hpn : ¬ (0 < turn x y a b d ∧ ¬ 0 < turn x y a c d) := by
    rintro ⟨h, h'⟩
    exact hC (convexIndep_quad_of_turn_opposite x y hx hy hab hbc hcd h
      (lt_of_le_of_ne (le_of_not_gt h') h₄))
  have hnp : ¬ (¬ 0 < turn x y a b d ∧ 0 < turn x y a c d) := by
    rintro ⟨h, h'⟩
    apply hC
    apply convexIndep_quad_of_turn_opposite x (fun p => -y p) hx (linear_neg hy)
      hab hbc hcd
    · rw [turn_neg_y]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) h₃)
    · rw [turn_neg_y]
      exact neg_neg_of_pos h'
  tauto

/-- The five-point argument for an already ordered configuration. -/
lemma hasConvexNGon_four_of_ordered (p : Fin 5 → ℝ²) (x y : ℝ² → ℝ)
    (hx : IsLinearMap ℝ x) (hy : IsLinearMap ℝ y)
    (hmono : StrictMono (fun i => x (p i)))
    (hne : ∀ i j k, i < j → j < k → turn x y (p i) (p j) (p k) ≠ 0) :
    HasConvexNGon 4 (Set.range p) := by
  classical
  have hp : Function.Injective p := by
    intro i j h
    exact hmono.injective (congrArg x h)
  by_contra hbad
  have hquad (i j k l : Fin 5) (hij : i < j) (hjk : j < k) (hkl : k < l) :
      ((0 < turn x y (p i) (p j) (p k)) ↔ ¬ (0 < turn x y (p j) (p k) (p l))) ∧
      ((0 < turn x y (p i) (p j) (p l)) ↔ (0 < turn x y (p i) (p k) (p l))) := by
    apply turn_signs_of_not_convexIndep_quad x y hx hy
      (hmono hij) (hmono hjk) (hmono hkl)
      (hne i j k hij hjk) (hne j k l hjk hkl)
      (hne i j l hij (hjk.trans hkl)) (hne i k l (hij.trans hjk) hkl)
    intro hC
    apply hbad
    refine ⟨{p i, p j, p k, p l}, ?_, ?_, ?_⟩
    · simp [hp.eq_iff, hij.ne, hjk.ne, hkl.ne,
        (hij.trans hjk).ne, (hjk.trans hkl).ne, ((hij.trans hjk).trans hkl).ne]
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    · simpa only [Finset.coe_insert, Finset.coe_singleton] using hC
  have h0123 := hquad 0 1 2 3 (by decide) (by decide) (by decide)
  have h1234 := hquad 1 2 3 4 (by decide) (by decide) (by decide)
  have h0234 := hquad 0 2 3 4 (by decide) (by decide) (by decide)
  have h0134 := hquad 0 1 3 4 (by decide) (by decide) (by decide)
  have h0124 := hquad 0 1 2 4 (by decide) (by decide) (by decide)
  -- The five successive-sign inequalities form an odd cycle after identifying
  -- the two pairs of triples with common extreme endpoints.
  have hAD := (h0124.1.trans (not_congr h1234.2)).trans h0134.1.symm
  have hBD := (h1234.1.trans h0234.1.symm).trans h0123.2.symm
  by_cases h : 0 < turn x y (p 1) (p 2) (p 3)
  · exact (h0123.1.mp (hAD.mpr (hBD.mp h))) h
  · exact h (hBD.mpr (hAD.mp (h0123.1.mpr h)))

/-- Every five planar points with no three collinear contain a convex quadrilateral. -/
theorem convex_ngon_four_of_card_five (pts : Finset ℝ²) (hcard : pts.card = 5)
    (hgen : NonTrilinear (pts : Set ℝ²)) : HasConvexNGon 4 (pts : Set ℝ²) := by
  classical
  obtain ⟨t, ht⟩ := exists_projection pts
  let : LinearOrder pts := LinearOrder.lift' (fun a : pts => proj t a)
    (fun a b h => Subtype.ext (ht a.property b.property h))
  let e : Fin 5 ≃o pts := Fintype.orderIsoFinOfCardEq pts (by simpa using hcard)
  let p : Fin 5 → ℝ² := fun i => e i
  have hp : Function.Injective p := Subtype.val_injective.comp e.injective
  have hmem (i : Fin 5) : p i ∈ pts := (e i).property
  have hmono : StrictMono (fun i => proj t (p i)) := by
    intro i j hij
    exact e.strictMono hij
  have hy : IsLinearMap ℝ (fun p : ℝ² => p 1) := by
    constructor <;> intros <;> rfl
  have hne (i j k : Fin 5) (hij : i < j) (hjk : j < k) :
      turn (proj t) (fun p => p 1) (p i) (p j) (p k) ≠ 0 := by
    intro hz
    rw [turn_projection] at hz
    exact hgen (hmem i) (hmem j) (hmem k) (hp.ne hij.ne) (hp.ne hjk.ne)
      (hp.ne (hij.trans hjk).ne) (collinear_of_turn_zero (hp.ne hij.ne) hz)
  obtain ⟨S, hScard, hSsub, hSconv⟩ :=
    hasConvexNGon_four_of_ordered p (proj t) (fun p => p 1) (proj_linear t) hy hmono hne
  refine ⟨S, hScard, ?_, hSconv⟩
  intro z hz
  obtain ⟨i, rfl⟩ := hSsub hz
  exact hmem i

end ESExistence
