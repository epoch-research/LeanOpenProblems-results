import Submission.LowerBound.Geometry

/-! Convex independence from a consistent orientation in any linear order. -/
open scoped EuclideanGeometry
open EuclideanGeometry ErdosSzekeresLower

namespace ErdosSzekeresExistence
noncomputable section

lemma turn_combo (a b x y : ℝ²) (u v : ℝ) (huv : u + v = 1) :
    turn a b (u • x + v • y) = u * turn a b x + v * turn a b y := by
  have hv : v = 1 - u := by linarith
  subst v
  simp only [turn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- An open half-plane together with one point of its boundary is convex. -/
lemma convex_turn_pos_or_eq (a b : ℝ²) :
    Convex ℝ {p : ℝ² | 0 < turn a b p ∨ p = b} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy u v hu hv huv
  change 0 < turn a b (u • x + v • y) ∨ u • x + v • y = b
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    rw [turn_combo a b x y u v huv]
    positivity
  · subst y
    left
    rw [turn_combo a b x b u v huv]
    have : turn a b b = 0 := by unfold turn; ring
    rw [this, mul_zero, add_zero]
    exact mul_pos hu hx
  · subst x
    left
    rw [turn_combo a b b y u v huv]
    have : turn a b b = 0 := by unfold turn; ring
    rw [this, mul_zero, zero_add]
    exact mul_pos hv hy
  · right
    rw [hx, hy, ← add_smul, huv, one_smul]

lemma notMem_convexHull_of_supporting_edge {S : Finset ℝ²} {a b : ℝ²}
    (hab : a ≠ b)
    (h : ∀ c ∈ S, c ≠ a → c ≠ b → 0 < turn a b c) :
    a ∉ convexHull ℝ ((S : Set ℝ²) \ {a}) := by
  intro ha
  have hsub : (S : Set ℝ²) \ {a} ⊆ {p : ℝ² | 0 < turn a b p ∨ p = b} := by
    intro p hp
    by_cases hpb : p = b
    · exact Or.inr hpb
    · exact Or.inl (h p hp.1 (by simpa using hp.2) hpb)
  have hh := convexHull_min hsub (convex_turn_pos_or_eq a b) ha
  rcases hh with hh | hh
  · have : turn a b a = 0 := by simp [turn]
    linarith
  · exact hab hh

/-- In a finite linearly ordered set, every vertex has a supporting cyclic next edge
if all increasing triples have positive orientation. The order need not be coordinate order. -/
lemma exists_supporting_edge [LinearOrder ℝ²] {S : Finset ℝ²}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → 0 < turn a b c)
    {a : ℝ²} (ha : a ∈ S) (hne : (S.erase a).Nonempty) :
    ∃ b, a ≠ b ∧ ∀ c ∈ S, c ≠ a → c ≠ b → 0 < turn a b c := by
  classical
  by_cases hright : (S.filter (fun b => a < b)).Nonempty
  · obtain ⟨b, hb, hbmin⟩ := (S.filter (fun b => a < b)).exists_min_image id hright
    obtain ⟨hbS, hab⟩ := Finset.mem_filter.mp hb
    refine ⟨b, hab.ne, ?_⟩
    intro c hc hca hcb
    rcases lt_or_gt_of_ne hca with hca | hac
    · rw [turn_cycle c a b]
      exact hS c hc a ha b hbS hca hab
    · have hbc : b < c := lt_of_le_of_ne (hbmin c (Finset.mem_filter.mpr ⟨hc, hac⟩)) hcb.symm
      exact hS a ha b hbS c hc hab hbc
  · obtain ⟨b, hb, hbmin⟩ := (S.erase a).exists_min_image id hne
    obtain ⟨hba, hbS⟩ := Finset.mem_erase.mp hb
    refine ⟨b, hba.symm, ?_⟩
    intro c hc hca hcb
    have hca' : c < a := by
      apply lt_of_le_of_ne _ hca
      by_contra! hac
      exact hright ⟨c, Finset.mem_filter.mpr ⟨hc, hac⟩⟩
    have hbc : b < c := lt_of_le_of_ne (hbmin c (Finset.mem_erase.mpr ⟨hca, hc⟩)) hcb.symm
    rw [← turn_cycle a b c]
    exact hS b hbS c hc a ha hbc hca'

/-- Constant positive orientation on increasing triples implies actual convex independence.
This includes the empty, singleton and two-point cases. -/
theorem convexIndep_of_ordered_turns [LinearOrder ℝ²] {S : Finset ℝ²}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → 0 < turn a b c) :
    ConvexIndep (S : Set ℝ²) := by
  classical
  intro a ha
  by_cases hne : (S.erase a).Nonempty
  · obtain ⟨b, hab, hb⟩ := exists_supporting_edge hS ha hne
    exact notMem_convexHull_of_supporting_edge hab hb
  · have hempty : (S : Set ℝ²) \ {a} = ∅ := by
      ext p
      simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hp hpa
      exact hne ⟨p, Finset.mem_erase.mpr ⟨hpa, hp⟩⟩
    simp [hempty]

/-- Reversing the order changes a cap into a positively oriented ordered set. -/
theorem convexIndep_of_ordered_turns_neg [LinearOrder ℝ²] {S : Finset ℝ²}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → turn a b c < 0) :
    ConvexIndep (S : Set ℝ²) := by
  apply @convexIndep_of_ordered_turns (inferInstance : LinearOrder (OrderDual ℝ²)) S
  intro a ha b hb c hc hab hbc
  have hh := hS c hc b hb a ha hbc hab
  have heq : turn a b c = -turn c b a := by unfold turn; ring
  rw [heq]
  linarith

/-- The converse determinant criterion, with just the first two points distinct. -/
lemma collinear_of_turn_eq_zero {a b c : ℝ²} (hab : a ≠ b) (h : turn a b c = 0) :
    Collinear ℝ ({a, b, c} : Set ℝ²) := by
  apply (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mpr
  refine ⟨b - a, ?_⟩
  intro p hp
  rcases hp with hp | hp | hp
  · subst p
    exact ⟨0, by simp⟩
  · subst p
    exact ⟨1, by simp⟩
  · have hp : p = c := hp
    subst p
    have hcoords : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
      by_contra! hh
      apply hab
      apply PiLp.ext
      intro i
      fin_cases i
      · exact (sub_eq_zero.mp hh.1).symm
      · exact (sub_eq_zero.mp hh.2).symm
    rcases hcoords with hx | hy
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i <;>
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      · change c 0 = ((c 0 - a 0) / (b 0 - a 0)) * (b 0 - a 0) + a 0
        field_simp [hx]
        ring
      · change c 1 = ((c 0 - a 0) / (b 0 - a 0)) * (b 1 - a 1) + a 1
        field_simp [hx]
        unfold turn at h
        nlinarith
    · refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i <;>
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      · change c 0 = ((c 1 - a 1) / (b 1 - a 1)) * (b 0 - a 0) + a 0
        field_simp [hy]
        unfold turn at h
        nlinarith
      · change c 1 = ((c 1 - a 1) / (b 1 - a 1)) * (b 1 - a 1) + a 1
        field_simp [hy]
        ring

/-- Positive orientation on all increasing triples in an arbitrary linear order. -/
def OrderedPositive [LinearOrder ℝ²] (S : Finset ℝ²) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → 0 < turn a b c

lemma orderedPositive_triple [LinearOrder ℝ²] {a b c : ℝ²}
    (hab : a < b) (hbc : b < c) (h : 0 < turn a b c) :
    OrderedPositive ({a, b, c} : Finset ℝ²) := by
  classical
  intro x hx y hy z hz hxy hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl
  all_goals first | exact h | (exfalso; order)

end
end ErdosSzekeresExistence
