import Submission.Existence.Shear

/-! # Convex independence from consistently oriented triples -/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos107.Existence

@[simp] theorem orient_self_left (a b : ℝ²) : orient a b a = 0 := by
  simp [orient]

@[simp] theorem orient_self_right (a b : ℝ²) : orient a b b = 0 := by
  dsimp [orient]
  ring

theorem orient_rotate (a b c : ℝ²) : orient a b c = orient b c a := by
  dsimp [orient]
  ring

theorem orient_combo (a b x y : ℝ²) (u v : ℝ) (huv : u + v = 1) :
    orient a b (u • x + v • y) = u * orient a b x + v * orient a b y := by
  simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * huv

/-- An open half-plane together with one point on its boundary is convex. -/
theorem convex_orient_halfspace_with_point (a b : ℝ²) :
    Convex ℝ {x : ℝ² | x = b ∨ 0 < orient a b x} := by
  intro x hx y hy u v hu hv huv
  by_cases hu0 : u = 0
  · subst u
    have hv1 : v = 1 := by linarith
    subst v
    simpa using hy
  by_cases hv0 : v = 0
  · subst v
    have hu1 : u = 1 := by linarith
    subst u
    simpa using hx
  have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · left
    rw [← add_smul, huv, one_smul]
  · right
    rw [orient_combo _ _ _ _ _ _ huv, orient_self_right, mul_zero, zero_add]
    exact mul_pos hvp hy
  · right
    rw [orient_combo _ _ _ _ _ _ huv, orient_self_right, mul_zero, add_zero]
    exact mul_pos hup hx
  · right
    rw [orient_combo _ _ _ _ _ _ huv]
    exact add_pos (mul_pos hup hx) (mul_pos hvp hy)

/-- A supporting edge at each point certifies convex independence. -/
theorem convexIndep_of_supporting_edges {S : Set ℝ²}
    (h : ∀ a ∈ S, ∃ b : ℝ², b ≠ a ∧
      ∀ c ∈ S, c ≠ a → c ≠ b → 0 < orient a b c) :
    ConvexIndep S := by
  intro a ha haHull
  obtain ⟨b, hba, hsupport⟩ := h a ha
  have hsub : S \ {a} ⊆ {x : ℝ² | x = b ∨ 0 < orient a b x} := by
    intro c hc
    by_cases hcb : c = b
    · exact Or.inl hcb
    · exact Or.inr (hsupport c hc.1 (by simpa using hc.2) hcb)
  have htarget := (convexHull_min hsub (convex_orient_halfspace_with_point a b)) haHull
  rcases htarget with hab | hpos
  · exact hba hab.symm
  · simpa using hpos

/-- A cyclically consistently oriented finite sequence has a supporting edge at every vertex. -/
theorem supporting_edges_of_orient_pos {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℝ²)
    (hp : Function.Injective p)
    (ho : ∀ i j k : Fin m, i < j → j < k → 0 < orient (p i) (p j) (p k)) :
    ∀ a ∈ Set.range p, ∃ b : ℝ², b ≠ a ∧
      ∀ c ∈ Set.range p, c ≠ a → c ≠ b → 0 < orient a b c := by
  rintro a ⟨i, rfl⟩
  by_cases hi : i.val + 1 < m
  · let j : Fin m := ⟨i.val + 1, hi⟩
    have hjval : j.val = i.val + 1 := rfl
    have hij : i < j := by omega
    refine ⟨p j, fun h => (ne_of_gt hij) (hp h), ?_⟩
    rintro c ⟨k, rfl⟩ hki hkj
    have hki' : k ≠ i := fun heq => hki (congrArg p heq)
    have hkj' : k ≠ j := fun heq => hkj (congrArg p heq)
    by_cases hk : k < i
    · rw [orient_rotate, orient_rotate]
      exact ho k i j hk hij
    · have hjk : j < k := by omega
      exact ho i j k hij hjk
  · let j : Fin m := ⟨0, by omega⟩
    have hjval : j.val = 0 := rfl
    have hij : j < i := by omega
    refine ⟨p j, fun h => (ne_of_lt hij) (hp h), ?_⟩
    rintro c ⟨k, rfl⟩ hki hkj
    have hki' : k ≠ i := fun heq => hki (congrArg p heq)
    have hkj' : k ≠ j := fun heq => hkj (congrArg p heq)
    have hjk : j < k := by omega
    have hki'' : k < i := by omega
    rw [orient_rotate]
    exact ho j k i hjk hki''

theorem convexIndep_range_of_orient_pos {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℝ²)
    (hp : Function.Injective p)
    (ho : ∀ i j k : Fin m, i < j → j < k → 0 < orient (p i) (p j) (p k)) :
    ConvexIndep (Set.range p) :=
  convexIndep_of_supporting_edges (supporting_edges_of_orient_pos hm p hp ho)

theorem orient_swap_first_last (a b c : ℝ²) : orient c b a = -orient a b c := by
  dsimp [orient]
  ring

theorem convexIndep_range_of_orient_neg {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℝ²)
    (hp : Function.Injective p)
    (ho : ∀ i j k : Fin m, i < j → j < k → orient (p i) (p j) (p k) < 0) :
    ConvexIndep (Set.range p) := by
  have h := convexIndep_range_of_orient_pos hm (p ∘ Fin.rev) (hp.comp Fin.rev_injective) ?_
  · have hrange : Set.range (p ∘ Fin.rev) = Set.range p := by
      rw [Set.range_comp, Set.range_eq_univ.mpr Fin.rev_surjective, Set.image_univ]
    rwa [hrange] at h
  · intro i j k hij hjk
    have hh := ho k.rev j.rev i.rev (Fin.rev_lt_rev.mpr hjk) (Fin.rev_lt_rev.mpr hij)
    dsimp [Function.comp_def]
    rw [orient_swap_first_last]
    exact neg_pos.mpr hh

end Erdos107.Existence
