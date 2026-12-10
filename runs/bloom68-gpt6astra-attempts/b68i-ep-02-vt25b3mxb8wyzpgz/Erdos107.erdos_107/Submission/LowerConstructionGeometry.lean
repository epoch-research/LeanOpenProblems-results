import FormalConjecturesUtil

/-!
# Geometric tools for the Erdős–Szekeres lower construction

These results concern actual points of the Euclidean plane. In particular, the
orientation obstruction below produces membership in Mathlib's `convexHull`.
No statement of the Erdős–Szekeres conjecture is imported.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace ESLower

/-- Twice the signed area of a triangle. -/
def orient (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

@[simp] theorem orient_self_left (a c : ℝ²) : orient a a c = 0 := by
  simp [orient]

@[simp] theorem orient_self_right (a b : ℝ²) : orient a b b = 0 := by
  dsimp [orient]
  ring

@[simp] theorem orient_self_outer (a b : ℝ²) : orient a b a = 0 := by
  simp [orient]

theorem orient_swap (a b c : ℝ²) : orient a c b = -orient a b c := by
  dsimp [orient]
  ring

theorem orient_cyclic (a b c : ℝ²) : orient b c a = orient a b c := by
  dsimp [orient]
  ring

/-- Collinear Euclidean points have zero coordinate determinant. -/
theorem orient_eq_zero_of_collinear {a b c : ℝ²}
    (h : Collinear ℝ ({a, b, c} : Set ℝ²)) : orient a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mp h
  obtain ⟨s, hs⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv c (by simp)
  rw [hs, ht]
  simp [orient, PiLp.add_apply, PiLp.smul_apply, vadd_eq_add]
  ring

/-- Nonzero coordinate determinant certifies noncollinearity. -/
theorem not_collinear_of_orient_ne_zero {a b c : ℝ²} (h : orient a b c ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
  fun hc => h (orient_eq_zero_of_collinear hc)

/-- Barycentric coordinates obtained from oriented triangle areas. -/
theorem mem_convexHull_triangle_of_orient {a b c p : ℝ²}
    (h : 0 < orient a b c)
    (ha : 0 ≤ orient p b c) (hb : 0 ≤ orient a p c) (hc : 0 ≤ orient a b p) :
    p ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := by
  let w : Fin 3 → ℝ :=
    ![orient p b c / orient a b c,
      orient a p c / orient a b c,
      orient a b p / orient a b c]
  let z : Fin 3 → ℝ² := ![a, b, c]
  refine mem_convexHull_of_exists_fintype w z ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact div_nonneg ha h.le
    · exact div_nonneg hb h.le
    · exact div_nonneg hc h.le
  · dsimp [w]
    simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, Fin.sum_univ_zero,
      add_zero]
    field_simp
    dsimp [orient]
    ring
  · intro i
    fin_cases i <;> simp [z]
  · ext i
    fin_cases i <;>
      simp [w, z, Fin.sum_univ_succ, PiLp.add_apply, PiLp.smul_apply] <;>
      field_simp <;> dsimp [orient] <;> ring

/-- A triangle-hull witness contradicts the definition of convex independence. -/
theorem not_convexIndep_of_mem_triangle {S : Set ℝ²} {a b c p : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hp : p ∈ S)
    (hpa : p ≠ a) (hpb : p ≠ b) (hpc : p ≠ c)
    (h : p ∈ convexHull ℝ ({a, b, c} : Set ℝ²)) : ¬ ConvexIndep S := by
  intro hS
  apply hS p hp
  apply convexHull_mono (s := ({a, b, c} : Set ℝ²)) ?_ h
  intro q hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨ha, by simpa using hpa.symm⟩
  · exact ⟨hb, by simpa using hpb.symm⟩
  · exact ⟨hc, by simpa using hpc.symm⟩

/-- The local obstruction in a separated high join: an A-cap with a B-point. -/
theorem high_join_left_obstruction {a b c d : ℝ²}
    (habd : 0 < orient a b d) (hacd : 0 < orient a c d)
    (hbcd : 0 < orient b c d) (habc : orient a b c ≤ 0) :
    b ∈ convexHull ℝ ({a, c, d} : Set ℝ²) := by
  apply mem_convexHull_triangle_of_orient hacd hbcd.le habd.le
  rw [orient_swap]
  linarith

/-- The other local obstruction: an A-point with a B-cup. -/
theorem high_join_right_obstruction {a b c d : ℝ²}
    (habc : orient a b c < 0) (habd : orient a b d < 0)
    (hacd : orient a c d < 0) (hbcd : 0 ≤ orient b c d) :
    c ∈ convexHull ℝ ({a, d, b} : Set ℝ²) := by
  apply mem_convexHull_triangle_of_orient
  · rw [orient_swap]
    linarith
  · simpa only [orient_cyclic] using hbcd
  · rw [orient_swap]
    linarith
  · rw [orient_swap]
    linarith


/-- An x-monotone cup, expressed by all increasing triples. -/
def Cup (S : Set ℝ²) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S →
    a 0 < b 0 → b 0 < c 0 → 0 < orient a b c

/-- An x-monotone cap, expressed by all increasing triples. -/
def Cap (S : Set ℝ²) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S →
    a 0 < b 0 → b 0 < c 0 → orient a b c < 0

theorem Cup.mono {S T : Set ℝ²} (h : Cup T) (hST : S ⊆ T) : Cup S :=
  fun _ ha _ hb _ hc hab hbc => h (hST ha) (hST hb) (hST hc) hab hbc

theorem Cap.mono {S T : Set ℝ²} (h : Cap T) (hST : S ⊆ T) : Cap S :=
  fun _ ha _ hb _ hc hab hbc => h (hST ha) (hST hb) (hST hc) hab hbc

theorem convexIndep_mono {S T : Set ℝ²} (h : ConvexIndep T) (hST : S ⊆ T) :
    ConvexIndep S := by
  intro a ha hmem
  apply h a (hST ha)
  exact convexHull_mono (Set.sdiff_subset_sdiff_left hST) hmem

/-- The exact two mixed orientation conditions for a separated high join. -/
structure HighJoin (A B : Set ℝ²) : Prop where
  left_right : ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → a 0 < b 0
  aab : ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → ∀ ⦃c⦄, c ∈ B →
    a 0 < b 0 → 0 < orient a b c
  abb : ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → ∀ ⦃c⦄, c ∈ B →
    b 0 < c 0 → orient a b c < 0

/-- The left part of a crossing convex set is a cup. -/
theorem HighJoin.cup_left {A B S : Set ℝ²} (h : HighJoin A B)
    (hS : ConvexIndep S) (hne : (S ∩ B).Nonempty) : Cup (S ∩ A) := by
  obtain ⟨d, hdS, hdB⟩ := hne
  intro a ha b hb c hc hab hbc
  by_contra hn
  have hmem := high_join_left_obstruction
    (h.aab ha.2 hb.2 hdB hab) (h.aab ha.2 hc.2 hdB (hab.trans hbc))
    (h.aab hb.2 hc.2 hdB hbc) (le_of_not_gt hn)
  exact not_convexIndep_of_mem_triangle ha.1 hc.1 hdS hb.1
    (fun he => hab.ne (congrArg (fun p : ℝ² => p 0) he).symm)
    (fun he => hbc.ne (congrArg (fun p : ℝ² => p 0) he))
    (fun he => (h.left_right hb.2 hdB).ne (congrArg (fun p : ℝ² => p 0) he))
    hmem hS

/-- The right part of a crossing convex set is a cap. -/
theorem HighJoin.cap_right {A B S : Set ℝ²} (h : HighJoin A B)
    (hS : ConvexIndep S) (hne : (S ∩ A).Nonempty) : Cap (S ∩ B) := by
  obtain ⟨a, haS, haA⟩ := hne
  intro b hb c hc d hd hbc hcd
  by_contra hn
  have hmem := high_join_right_obstruction
    (h.abb haA hb.2 hc.2 hbc) (h.abb haA hb.2 hd.2 (hbc.trans hcd))
    (h.abb haA hc.2 hd.2 hcd) (le_of_not_gt hn)
  exact not_convexIndep_of_mem_triangle haS hd.1 hb.1 hc.1
    (fun he => (h.left_right haA hc.2).ne (congrArg (fun p : ℝ² => p 0) he).symm)
    (fun he => hcd.ne (congrArg (fun p : ℝ² => p 0) he))
    (fun he => hbc.ne (congrArg (fun p : ℝ² => p 0) he).symm)
    hmem hS

/-- Translation leaves oriented area unchanged. -/
@[simp] theorem orient_add (a b c v : ℝ²) :
    orient (a + v) (b + v) (c + v) = orient a b c := by
  simp only [orient, PiLp.add_apply]
  ring

/-- Convex independence pulls back along an injective affine map. -/
theorem convexIndep_of_affine_image {S : Set ℝ²} (f : ℝ² →ᵃ[ℝ] ℝ²)
    (hf : Function.Injective f) (h : ConvexIndep (f '' S)) : ConvexIndep S := by
  intro a ha hm
  apply h (f a) (Set.mem_image_of_mem f ha)
  rw [← Set.image_singleton, ← Set.image_sdiff hf, ← f.image_convexHull]
  exact Set.mem_image_of_mem f hm

/-- General position can be checked only on x-increasing triples. -/
theorem nonTrilinear_of_sorted {S : Set ℝ²}
    (hx : Set.InjOn (fun p : ℝ² => p 0) S)
    (ho : ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S →
      a 0 < b 0 → b 0 < c 0 → orient a b c ≠ 0) : NonTrilinear S := by
  intro a ha b hb c hc hab hbc hac hcol
  have habx : a 0 ≠ b 0 := fun he => hab (hx ha hb he)
  have hbcx : b 0 ≠ c 0 := fun he => hbc (hx hb hc he)
  have hacx : a 0 ≠ c 0 := fun he => hac (hx ha hc he)
  have hz := orient_eq_zero_of_collinear hcol
  rcases lt_or_gt_of_ne habx with hab' | hba'
  · rcases lt_or_gt_of_ne hbcx with hbc' | hcb'
    · exact ho ha hb hc hab' hbc' hz
    · rcases lt_or_gt_of_ne hacx with hac' | hca'
      · apply ho ha hc hb hac' hcb'
        rw [orient_swap, hz, neg_zero]
      · apply ho hc ha hb hca' hab'
        rw [orient_cyclic, orient_cyclic, hz]
  · rcases lt_or_gt_of_ne hacx with hac' | hca'
    · apply ho hb ha hc hba' hac'
      rw [← orient_cyclic, orient_swap, hz, neg_zero]
    · rcases lt_or_gt_of_ne hbcx with hbc' | hcb'
      · apply ho hb hc ha hbc' hca'
        rw [orient_cyclic, hz]
      · apply ho hc hb ha hcb' hba'
        rw [orient_swap, orient_cyclic, orient_cyclic, hz, neg_zero]

end ESLower
