import Submission.ESLowerBase
import Mathlib.Analysis.Convex.Caratheodory

/-! # Recovering convex independence from four-point tests

We use the sufficiency directions of the determinant and Carathéodory
criteria (cf. the `QuadParity` and `Quadruples` arguments). All determinants
are taken on the original points, even if an auxiliary chart is used to
choose their order.
-/

open EuclideanGeometry ES107Lower

namespace ES107Small

private lemma convex_side (a b c : ℝ²) :
    Convex ℝ {x : ℝ² | 0 ≤ turn a b c * turn a b x} := by
  intro p hp q hq u v hu hv huv
  change 0 ≤ turn a b c * turn a b (u • p + v • q)
  have lin : turn a b (u • p + v • q) = u * turn a b p + v * turn a b q := by
    rw [show v = 1-u by linarith]
    simp only [turn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [lin, mul_add, mul_left_comm _ u, mul_left_comm _ v]
  exact add_nonneg (mul_nonneg hu hp) (mul_nonneg hv hq)

private lemma tri_side {a b c p : ℝ²} (h : p ∈ convexHull ℝ {a,b,c}) :
    0 ≤ turn a b c * turn a b p := by
  apply convexHull_min (t := {x : ℝ² | 0 ≤ turn a b c * turn a b x}) _ (convex_side ..) h
  intro x hx
  rcases hx with rfl | rfl | hx
  · simp [turn]
  · simp [turn, mul_comm]
  · rcases Set.mem_singleton_iff.mp hx with rfl
    exact mul_self_nonneg (turn a b x)

private noncomputable def quad (a b c d : ℝ²) :=
  turn a b c * turn a b d * turn a c d * turn b c d

private lemma quad_rotate (a b c d : ℝ²) : quad b c d a = quad a b c d := by
  simp only [quad, turn_cycle a b c, turn_cycle a b d, turn_cycle a c d]
  ring

private lemma outside_triangle {a b c d : ℝ²} (hq : 0 < quad a b c d) :
    d ∉ convexHull ℝ {a,b,c} := by
  intro h
  have h₁ := tri_side h
  have h₂ : d ∈ convexHull ℝ {b,c,a} := by convert h using 2; ext x; simp; tauto
  have h₃ : d ∈ convexHull ℝ {c,a,b} := by convert h using 2; ext x; simp; tauto
  replace h₂ := tri_side h₂
  replace h₃ := tri_side h₃
  rw [turn_cycle] at h₂
  rw [turn_cycle b c a, turn_cycle a b c, ← turn_cycle c a d, turn_swap a c d] at h₃
  have hn : turn a b c ≠ 0 := fun e => by simp [quad,e] at hq
  have hp := mul_nonneg (mul_nonneg h₁ h₂) h₃
  have hh := mul_pos hq (sq_pos_of_ne_zero hn)
  unfold quad at hh
  nlinarith only [hp, hh]

/-- Paired equal strict signs, in the order `abc, abd, acd, bcd`, suffice. -/
theorem convexIndep_quad {a b c d : ℝ²} (h₁ : 0 < turn a b c * turn a b d)
    (h₂ : 0 < turn a c d * turn b c d) : ConvexIndep {a,b,c,d} := by
  have hq : 0 < quad a b c d := by simpa [quad, mul_assoc] using mul_pos h₁ h₂
  have hbcd : 0 < quad b c d a := by rwa [quad_rotate]
  have hcda : 0 < quad c d a b := by rwa [quad_rotate]
  have hdab : 0 < quad d a b c := by rwa [quad_rotate]
  intro x hx h
  rcases hx with rfl | rfl | rfl | hx
  · apply outside_triangle hbcd (convexHull_mono _ h)
    simp [Set.subset_def]
  · apply outside_triangle hcda (convexHull_mono _ h)
    simp [Set.subset_def]
  · apply outside_triangle hdab (convexHull_mono _ h)
    simp [Set.subset_def]
  · rcases Set.mem_singleton_iff.mp hx with rfl
    apply outside_triangle hq (convexHull_mono _ h)
    simp [Set.subset_def]

/-- In the plane a failure of convex independence is witnessed on at most four points. -/
theorem convexIndep_of_quadruples (P : Finset ℝ²) (hP : 4 ≤ P.card)
    (h : ∀ Q ⊆ P, Q.card = 4 → ConvexIndep (Q : Set ℝ²)) : ConvexIndep (P : Set ℝ²) := by
  classical
  intro a ha ham
  rw [convexHull_eq_union] at ham
  simp only [Set.mem_iUnion, exists_prop] at ham
  obtain ⟨R, hR, hAI, hmem⟩ := ham
  have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : R → ℝ²))) ≤ 2 := by
    calc
      _ ≤ Module.finrank ℝ ℝ² := Submodule.finrank_le _
      _ = 2 := finrank_euclideanSpace_fin
  have hRc : R.card ≤ 3 := by
    simpa using hAI.card_le_finrank_succ.trans (Nat.add_le_add_right hdim 1)
  have hRP : R ⊆ P := fun x hx => (hR hx).1
  have hsmall : (insert a R).card ≤ 4 := (Finset.card_insert_le ..).trans (by omega)
  obtain ⟨Q, hi, hs, hc⟩ := Finset.exists_subsuperset_card_eq (Finset.insert_subset ha hRP) hsmall hP
  apply h Q hs hc a (hi (Finset.mem_insert_self a R))
  apply convexHull_mono _ hmem
  exact fun x hx => ⟨hi (Finset.mem_insert_of_mem hx), (hR hx).2⟩

end ES107Small
