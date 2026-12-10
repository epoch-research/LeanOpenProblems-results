import Submission.UpperBound
/-! Supporting-line geometry for the nine-point theorem. -/
open EuclideanGeometry
namespace Erdos107.NinePoints
open Upper

lemma orient_swap (a b c : ℝ²) : orient a c b = -orient a b c := by
  unfold orient; ring

lemma chord_support {a e u v x : ℝ²}
    (hae : a 0 < e 0) (hax : a 0 ≤ x 0) (hxe : x 0 ≤ e 0)
    (ha : 0 ≤ orient u v a) (he : 0 ≤ orient u v e)
    (hx : 0 < (v 0 - u 0) * orient a e x) : 0 < orient u v x := by
  have hid : (e 0 - a 0) * orient u v x =
      (e 0 - x 0) * orient u v a + (x 0 - a 0) * orient u v e +
        (v 0 - u 0) * orient a e x := by unfold orient; ring
  have hpos : 0 < (e 0 - a 0) * orient u v x := by
    rw [hid]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hxe) ha)
        (mul_nonneg (sub_nonneg.mpr hax) he)) hx
  exact (mul_pos_iff_of_pos_left (sub_pos.mpr hae)).mp hpos

/-- Strict support along each of the five cyclic edges gives actual convex independence. -/
lemma pentagon_of_support {a b c d e : ℝ²}
    (h₁ : 0 < orient a b c ∧ 0 < orient a b d ∧ 0 < orient a b e)
    (h₂ : 0 < orient b c a ∧ 0 < orient b c d ∧ 0 < orient b c e)
    (h₃ : 0 < orient c d a ∧ 0 < orient c d b ∧ 0 < orient c d e)
    (h₄ : 0 < orient d e a ∧ 0 < orient d e b ∧ 0 < orient d e c)
    (h₅ : 0 < orient e a b ∧ 0 < orient e a c ∧ 0 < orient e a d) :
    ConvexIndep ({a,b,c,d,e} : Set ℝ²) := by
  have hab : a ≠ b := by rintro rfl; simpa [orient] using h₁.1
  have hbc : b ≠ c := by rintro rfl; simpa [orient] using h₂.1
  have hcd : c ≠ d := by rintro rfl; simpa [orient] using h₃.1
  have hde : d ≠ e := by rintro rfl; simpa [orient] using h₄.1
  have hea : e ≠ a := by rintro rfl; simpa [orient] using h₅.1
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · apply not_mem_hull_of_edge hab
    rintro x ⟨hx, hxa⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hxa rfl)
    · exact Or.inr rfl
    · exact Or.inl h₁.1
    · exact Or.inl h₁.2.1
    · exact Or.inl h₁.2.2
  · apply not_mem_hull_of_edge hbc
    rintro x ⟨hx, hxb⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h₂.1
    · exact False.elim (hxb rfl)
    · exact Or.inr rfl
    · exact Or.inl h₂.2.1
    · exact Or.inl h₂.2.2
  · apply not_mem_hull_of_edge hcd
    rintro x ⟨hx, hxc⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h₃.1
    · exact Or.inl h₃.2.1
    · exact False.elim (hxc rfl)
    · exact Or.inr rfl
    · exact Or.inl h₃.2.2
  · apply not_mem_hull_of_edge hde
    rintro x ⟨hx, hxd⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h₄.1
    · exact Or.inl h₄.2.1
    · exact Or.inl h₄.2.2
    · exact False.elim (hxd rfl)
    · exact Or.inr rfl
  · apply not_mem_hull_of_edge hea
    rintro x ⟨hx, hxe⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl h₅.1
    · exact Or.inl h₅.2.1
    · exact Or.inl h₅.2.2
    · exact False.elim (hxe rfl)

lemma cup5_convex {a b c d e : ℝ²}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0) (hde : d 0 < e 0)
    (h₁ : 0 < orient a b c) (h₂ : 0 < orient b c d) (h₃ : 0 < orient c d e) :
    ConvexIndep ({a,b,c,d,e} : Set ℝ²) := by
  obtain ⟨habd,hacd⟩ := orient_trans hab hbc hcd h₁ h₂
  obtain ⟨hbce,hbde⟩ := orient_trans hbc hcd hde h₂ h₃
  obtain ⟨habe,hace⟩ := orient_trans hab hbc (hcd.trans hde) h₁ hbce
  have hade := (orient_trans (hab.trans hbc) hcd hde hacd h₃).2
  apply pentagon_of_support
  · exact ⟨h₁,habd,habe⟩
  · simpa only [orient_cycle] using And.intro h₁ (And.intro h₂ hbce)
  · simpa only [orient_cycle] using And.intro hacd (And.intro h₂ h₃)
  · simpa only [orient_cycle] using And.intro hade (And.intro hbde h₃)
  · simpa only [orient_cycle] using And.intro habe (And.intro hace hade)

/-- A four-vertex cup and a three-vertex cap with shared extreme endpoints
form a genuine convex pentagon. The horizontal position of `x` within the
endpoints is arbitrary. -/
lemma cup4_cap3_convex {a b c e x : ℝ²}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hce : c 0 < e 0)
    (hax : a 0 < x 0) (hxe : x 0 < e 0)
    (h₁ : 0 < orient a b c) (h₂ : 0 < orient b c e)
    (h₃ : orient a x e < 0) : ConvexIndep ({a,b,c,e,x} : Set ℝ²) := by
  obtain ⟨habe,hace⟩ := orient_trans hab hbc hce h₁ h₂
  have hae := hab.trans (hbc.trans hce)
  have haex : 0 < orient a e x := by rw [orient_swap]; linarith
  have hexa : 0 < orient e x a := by
    rw [orient_cycle]; exact haex
  have hxae : 0 < orient x a e := by rw [orient_cycle, orient_cycle]; exact haex
  have lower_support (u v : ℝ²) (huv : u 0 < v 0)
      (hu : 0 ≤ orient u v a) (hv : 0 ≤ orient u v e) : 0 < orient u v x :=
    chord_support hae hax.le hxe.le hu hv (mul_pos (sub_pos.mpr huv) haex)
  have upper_support (u v y : ℝ²) (huv : v 0 < u 0)
      (hu : 0 ≤ orient u v a) (hv : 0 ≤ orient u v e)
      (hay : a 0 < y 0) (hye : y 0 < e 0) (hy : 0 < orient a y e) :
      0 < orient u v y := by
    apply chord_support hae hay.le hye.le hu hv
    rw [orient_swap]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr huv) (neg_neg_of_pos hy)
  have habx := lower_support a b hab (by simp [orient]) habe.le
  have hbcx := lower_support b c hbc (by simpa only [orient_cycle] using h₁.le) h₂.le
  have hcex := lower_support c e hce (by simpa only [orient_cycle] using hace.le)
    (by simp [orient])
  have hexb := upper_support e x b hxe hexa.le (by simp [orient])
    hab (hbc.trans hce) habe
  have hexc := upper_support e x c hxe hexa.le (by simp [orient])
    (hab.trans hbc) hce hace
  have hxab := upper_support x a b hax (by simp [orient]) hxae.le
    hab (hbc.trans hce) habe
  have hxac := upper_support x a c hax (by simp [orient]) hxae.le
    (hab.trans hbc) hce hace
  apply pentagon_of_support
  · exact ⟨h₁,habe,habx⟩
  · exact ⟨by simpa only [orient_cycle] using h₁,h₂,hbcx⟩
  · exact ⟨by simpa only [orient_cycle] using hace,
      by simpa only [orient_cycle] using h₂,hcex⟩
  · exact ⟨hexa,hexb,hexc⟩
  · exact ⟨hxab,hxac,hxae⟩

lemma cap5_convex {a b c d e : ℝ²}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0) (hde : d 0 < e 0)
    (h₁ : orient a b c < 0) (h₂ : orient b c d < 0) (h₃ : orient c d e < 0) :
    ConvexIndep ({a,b,c,d,e} : Set ℝ²) := by
  apply convexIndep_of_image reflect.toAffineMap reflect_injective
  simp only [Set.image_insert_eq, Set.image_singleton, LinearMap.coe_toAffineMap]
  apply cup5_convex (a := reflect a) (b := reflect b) (c := reflect c)
    (d := reflect d) (e := reflect e) hab hbc hcd hde <;> rw [orient_reflect] <;> linarith

lemma cap4_cup3_convex {a b c e x : ℝ²}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hce : c 0 < e 0)
    (hax : a 0 < x 0) (hxe : x 0 < e 0)
    (h₁ : orient a b c < 0) (h₂ : orient b c e < 0)
    (h₃ : 0 < orient a x e) : ConvexIndep ({a,b,c,e,x} : Set ℝ²) := by
  apply convexIndep_of_image reflect.toAffineMap reflect_injective
  simp only [Set.image_insert_eq, Set.image_singleton, LinearMap.coe_toAffineMap]
  apply cup4_cap3_convex (a := reflect a) (b := reflect b) (c := reflect c)
    (e := reflect e) (x := reflect x) hab hbc hce hax hxe <;> rw [orient_reflect] <;> linarith

end Erdos107.NinePoints
