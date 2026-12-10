import FormalConjecturesUtil

/-! Geometric support for the nonsharp Erdős--Szekeres theorem. -/

open EuclideanGeometry
namespace ESExistence

noncomputable def proj (t : ℝ) (p : ℝ²) : ℝ := p 0 + t * p 1

lemma proj_linear (t : ℝ) : IsLinearMap ℝ (proj t) := by
  constructor
  · intro a b
    simp only [proj, PiLp.add_apply]
    ring
  · intro r a
    simp only [proj, PiLp.smul_apply, smul_eq_mul]
    ring

lemma exists_projection (S : Finset ℝ²) : ∃ t : ℝ, Set.InjOn (proj t) S := by
  classical
  let B := (S ×ˢ S).image (fun p : ℝ² × ℝ² => (p.2 0 - p.1 0) / (p.1 1 - p.2 1))
  obtain ⟨t, ht⟩ := B.exists_notMem
  refine ⟨t, ?_⟩
  intro a ha b hb he
  by_cases hy : a 1 = b 1
  · have hx : a 0 = b 0 := by simpa [proj, hy] using he
    ext i
    fin_cases i <;> assumption
  · have hd : a 1 - b 1 ≠ 0 := sub_ne_zero.mpr hy
    apply False.elim
    apply ht
    apply Finset.mem_image.mpr
    refine ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
    apply (div_eq_iff hd).mpr
    dsimp [proj] at he ⊢
    linarith

noncomputable def turn (x y : ℝ² → ℝ) (a b c : ℝ²) : ℝ :=
  (x b - x a) * (y c - y b) - (y b - y a) * (x c - x b)

lemma turn_cyclic (x y : ℝ² → ℝ) (a b c : ℝ²) :
    turn x y a b c = turn x y b c a := by unfold turn; ring

lemma turn_swap (x y : ℝ² → ℝ) (a b c : ℝ²) :
    turn x y a b c = - turn x y a c b := by unfold turn; ring

lemma turn_trans (x y : ℝ² → ℝ) {a b c d : ℝ²}
    (hab : x a < x b) (hbc : x b < x c) (hcd : x c < x d)
    (h1 : 0 < turn x y a b c) (h2 : 0 < turn x y b c d) :
    0 < turn x y a b d ∧ 0 < turn x y a c d := by
  have h3 : (x c - x b) * turn x y a b d =
      (x d - x b) * turn x y a b c + (x b - x a) * turn x y b c d := by
    unfold turn; ring
  have h4 : (x c - x b) * turn x y a c d =
      (x d - x c) * turn x y a b c + (x c - x a) * turn x y b c d := by
    unfold turn; ring
  have hc : 0 < x c - x b := sub_pos.mpr hbc
  constructor
  · have hp : 0 < (x c - x b) * turn x y a b d := by
      rw [h3]
      exact add_pos (mul_pos (by linarith) h1) (mul_pos (by linarith) h2)
    exact (mul_pos_iff_of_pos_left hc).mp hp
  · have hp : 0 < (x c - x b) * turn x y a c d := by
      rw [h4]
      exact add_pos (mul_pos (by linarith) h1) (mul_pos (by linarith) h2)
    exact (mul_pos_iff_of_pos_left hc).mp hp

lemma turn_projection (t : ℝ) (a b c : ℝ²) :
    turn (proj t) (fun p => p 1) a b c = turn (fun p => p 0) (fun p => p 1) a b c := by
  unfold turn proj
  ring

lemma collinear_of_turn_zero {a b c : ℝ²}
    (hab : a ≠ b) (h : turn (fun p => p 0) (fun p => p 1) a b c = 0) :
    Collinear ℝ {a, b, c} := by
  apply (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mpr
  refine ⟨a, b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp
  · subst p
    exact ⟨0, by simp⟩
  · subst p
    exact ⟨1, by simp⟩
  · subst p
    dsimp [turn] at h
    by_cases hx : b 0 - a 0 = 0
    · have hy : b 1 - a 1 ≠ 0 := by
        intro hy
        apply hab
        ext i
        fin_cases i <;> dsimp <;> linarith
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · change c 0 = (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0
        rw [hx, mul_zero, zero_add]
        have hbc : c 0 - b 0 = 0 := by
          have : (b 1 - a 1) * (c 0 - b 0) = 0 := by
            rw [hx, zero_mul, zero_sub, neg_eq_zero] at h
            exact h
          exact (mul_eq_zero.mp this).resolve_left hy
        linarith
      · change c 1 = (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1
        field_simp
        ring
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · change c 0 = (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
        field_simp
        ring
      · change c 1 = (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
        field_simp
        nlinarith

end ESExistence
