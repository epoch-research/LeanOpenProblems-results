import Submission.LowerConstructionGeometry

/-!
# Supporting edges and actual convex independence

If the orientations of all increasing triples of a finite ordered family have
one strict sign, every point is a vertex of its actual Euclidean convex hull.
The order can be arbitrary: no generic projection is required.
-/

open scoped EuclideanGeometry
open EuclideanGeometry ESLower

namespace ESHappyEnding

/-- Zero coordinate determinant implies collinearity in the Euclidean plane. -/
theorem collinear_of_orient_eq_zero {a b c : ℝ²} (h : orient a b c = 0) :
    Collinear ℝ ({a, b, c} : Set ℝ²) := by
  by_cases hx : b 0 = a 0
  · by_cases hy : b 1 = a 1
    · have hba : b = a := by
        ext i
        fin_cases i
        · exact hx
        · exact hy
      subst b
      simpa using collinear_pair ℝ a c
    · apply (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mpr
      refine ⟨b - a, ?_⟩
      intro p hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [vadd_eq_add]⟩
      · refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
        ext i
        fin_cases i
        · change p 0 = (p 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0
          field_simp [sub_ne_zero.mpr hy]
          dsimp [orient] at h
          nlinarith only [h]
        · change p 1 = (p 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1
          field_simp [sub_ne_zero.mpr hy]
          ring
  · apply (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mpr
    refine ⟨b - a, ?_⟩
    intro p hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
    · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · change p 0 = (p 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
        field_simp [sub_ne_zero.mpr hx]
        ring
      · change p 1 = (p 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
        field_simp [sub_ne_zero.mpr hx]
        dsimp [orient] at h
        nlinarith only [h]

/-- Orientation is affine in its final argument. -/
theorem orient_combo (a b x y : ℝ²) (u v : ℝ) (huv : u + v = 1) :
    orient a b (u • x + v • y) = u * orient a b x + v * orient a b y := by
  simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (b 0 * a 1 - b 1 * a 0) * huv

/-- An open half-plane together with one point of its boundary is convex. -/
theorem convex_support_region (a b : ℝ²) (ε : ℝ) :
    Convex ℝ {x : ℝ² | x = b ∨ 0 < ε * orient a b x} := by
  intro x hx y hy u v hu hv huv
  by_cases hu0 : u = 0
  · have hv1 : v = 1 := by linarith
    simpa [hu0, hv1] using hy
  by_cases hv0 : v = 0
  · have hu1 : u = 1 := by linarith
    simpa [hv0, hu1] using hx
  have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  have he : ε * orient a b (u • x + v • y) =
      u * (ε * orient a b x) + v * (ε * orient a b y) := by
    rw [orient_combo _ _ _ _ _ _ huv]
    ring
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · left
    rw [← add_smul, huv, one_smul]
  · right
    rw [he]
    simpa using mul_pos hv' hy
  · right
    rw [he]
    simpa using mul_pos hu' hx
  · right
    rw [he]
    exact add_pos (mul_pos hu' hx) (mul_pos hv' hy)

/-- A supporting edge excludes its first endpoint from the hull of the other
points, even when its second endpoint belongs to that hull's generating set. -/
theorem not_mem_convexHull_of_support {S : Set ℝ²} {a b : ℝ²} {ε : ℝ}
    (hab : a ≠ b) (hS : ∀ x ∈ S, x = b ∨ 0 < ε * orient a b x) :
    a ∉ convexHull ℝ S := by
  intro ha
  have h := convexHull_min hS (convex_support_region a b ε) ha
  rcases h with h | h
  · exact hab h
  · simp at h

/-- The cyclic successor in a finite ordered set gives a supporting edge when
all increasing triples have the same strict orientation sign. -/
theorem exists_supporting_successor {α : Type*} [LinearOrder α]
    (S : Finset α) (p : α → ℝ²) (ε : ℝ)
    (hori : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a < b → b < c → 0 < ε * orient (p a) (p b) (p c))
    {a : α} (ha : a ∈ S) (hne : (S.erase a).Nonempty) :
    ∃ b ∈ S, b ≠ a ∧ ∀ c ∈ S, c ≠ a → c ≠ b →
      0 < ε * orient (p a) (p b) (p c) := by
  classical
  let T := S.filter (a < ·)
  by_cases hT : T.Nonempty
  · let b := T.min' hT
    have hbT : b ∈ T := Finset.min'_mem _ _
    have hb : b ∈ S := (Finset.mem_filter.mp hbT).1
    have hab : a < b := (Finset.mem_filter.mp hbT).2
    refine ⟨b, hb, hab.ne', ?_⟩
    intro c hc hca hcb
    rcases lt_or_gt_of_ne hca with hca | hac
    · rw [orient_cyclic]
      exact hori c hc a ha b hb hca hab
    · have hbc : b < c := lt_of_le_of_ne
        (Finset.min'_le T c (Finset.mem_filter.mpr ⟨hc, hac⟩)) (Ne.symm hcb)
      exact hori a ha b hb c hc hab hbc
  · have hmax : ∀ c ∈ S, c ≤ a := by
      intro c hc
      by_contra h
      exact hT ⟨c, Finset.mem_filter.mpr ⟨hc, lt_of_not_ge h⟩⟩
    let b := (S.erase a).min' hne
    have hb' : b ∈ S.erase a := Finset.min'_mem _ _
    have hb : b ∈ S := Finset.mem_of_mem_erase hb'
    refine ⟨b, hb, (Finset.mem_erase.mp hb').1, ?_⟩
    intro c hc hca hcb
    have hbc : b < c := lt_of_le_of_ne
      (Finset.min'_le (S.erase a) c (Finset.mem_erase.mpr ⟨hca, hc⟩)) (Ne.symm hcb)
    have hca' : c < a := lt_of_le_of_ne (hmax c hc) hca
    rw [← orient_cyclic]
    exact hori b hb c hc a ha hbc hca'

/-- Strictly homogeneous orientations imply the audited `ConvexIndep` property,
not merely an abstract polygon predicate. The scalar `ε` allows either sign. -/
theorem convexIndep_of_ordered_orient {α : Type*} [LinearOrder α]
    (S : Finset α) (p : α → ℝ²) (hp : Set.InjOn p (S : Set α)) (ε : ℝ)
    (hori : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a < b → b < c → 0 < ε * orient (p a) (p b) (p c)) :
    ConvexIndep (p '' (S : Set α)) := by
  classical
  rintro _ ⟨a, ha, rfl⟩ hmem
  by_cases hne : (S.erase a).Nonempty
  · obtain ⟨b, hb, hba, hside⟩ := exists_supporting_successor S p ε hori ha hne
    apply not_mem_convexHull_of_support (ε := ε)
      (fun h => hba (hp hb ha h.symm)) ?_ hmem
    rintro _ ⟨⟨c, hc, rfl⟩, hca⟩
    by_cases hcb : c = b
    · exact Or.inl (congrArg p hcb)
    · right
      exact hside c hc (fun h => hca (by simp [h])) hcb
  · have hempty : p '' (S : Set α) \ {p a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨⟨c, hc, rfl⟩, hca⟩
      have hca' : c ≠ a := fun h => hca (by simp [h])
      exact hne ⟨c, Finset.mem_erase.mpr ⟨hca', hc⟩⟩
    simp [hempty] at hmem

end ESHappyEnding
