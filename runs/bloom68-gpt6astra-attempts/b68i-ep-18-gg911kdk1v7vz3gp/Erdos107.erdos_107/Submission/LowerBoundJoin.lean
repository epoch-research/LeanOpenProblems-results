import FormalConjecturesUtil
import Submission.LowerBoundGeometry

/-! # Finite high joins: realization and profile bounds -/

open EuclideanGeometry GeometryCertificate
open scoped BigOperators

namespace LowerBound

/-- Right block lies to the right and high above the left block. -/
structure HighJoin (L R : Finset ℝ²) : Prop where
  xsep : ∀ a ∈ L, ∀ b ∈ R, a 0 < b 0
  llr : ∀ a ∈ L, ∀ b ∈ L, ∀ d ∈ R, a 0 < b 0 → 0 < det a b d
  lrr : ∀ a ∈ L, ∀ b ∈ R, ∀ d ∈ R, b 0 < d 0 → det a b d < 0

/-- A finite family of real numbers has a strict upper bound, also when empty. -/
theorem exists_above_finset {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∃ M : ℝ, ∀ a ∈ s, f a < M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max (f a) M + 1, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with he | hb
    · subst b
      linarith [le_max_left (f a) M]
    · have hh := hM b hb
      linarith [le_max_right (f a) M]

/-- Every pair of finite configurations can be realized as a high join by
translating only the right configuration. No compactness or geometric oracle
is required: the finitely many mixed inequalities are linear in the height. -/
theorem exists_highJoin (L R : Finset ℝ²) :
    ∃ x y : ℝ, HighJoin L (R.image (shift x y)) := by
  classical
  obtain ⟨x, hx⟩ := exists_above_finset (L.product R) (fun p => p.1 0 - p.2 0)
  obtain ⟨y₁, hy₁⟩ := exists_above_finset (L.product (L.product R))
    (fun p => -det p.1 p.2.1 (shift x 0 p.2.2) / (p.2.1 0 - p.1 0))
  obtain ⟨y₂, hy₂⟩ := exists_above_finset (L.product (R.product R))
    (fun p => det p.1 (shift x 0 p.2.1) (shift x 0 p.2.2) /
      (p.2.2 0 - p.2.1 0))
  let y := max y₁ y₂
  have hy₁' : y₁ ≤ y := le_max_left _ _
  have hy₂' : y₂ ≤ y := le_max_right _ _
  refine ⟨x, y, ?_, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨b, hb0, rfl⟩ := Finset.mem_image.mp hb
    have hh := hx (a, b) (Finset.mem_product.mpr ⟨ha, hb0⟩)
    simp only [shift_zero]
    linarith
  · intro a ha b hb d hd hab
    obtain ⟨d, hd0, rfl⟩ := Finset.mem_image.mp hd
    have hh := (hy₁ (a, b, d) (Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hd0⟩⟩)).trans_le hy₁'
    have hp : 0 < b 0 - a 0 := sub_pos.mpr hab
    have hmul := (div_lt_iff₀ hp).mp hh
    have hid : det a b (shift x y d) = det a b (shift x 0 d) + (b 0 - a 0) * y := by
      simp only [det, shift_zero, shift_one]
      ring
    rw [hid]
    linarith
  · intro a ha b hb d hd hbd
    obtain ⟨b, hb0, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨d, hd0, rfl⟩ := Finset.mem_image.mp hd
    have hbd' : b 0 < d 0 := by simpa using hbd
    have hh := (hy₂ (a, b, d) (Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb0, hd0⟩⟩)).trans_le hy₂'
    have hp : 0 < d 0 - b 0 := sub_pos.mpr hbd'
    have hmul := (div_lt_iff₀ hp).mp hh
    have hid : det a (shift x y b) (shift x y d) =
        det a (shift x 0 b) (shift x 0 d) - (d 0 - b 0) * y := by
      simp only [det, shift_zero, shift_one]
      ring
    rw [hid]
    linarith

theorem HighJoin.disjoint {L R : Finset ℝ²} (hj : HighJoin L R) : Disjoint L R := by
  classical
  exact Finset.disjoint_left.mpr fun a ha hb => lt_irrefl _ (hj.xsep a ha a hb)

theorem HighJoin.card_split {L R t : Finset ℝ²} (hj : HighJoin L R) (ht : t ⊆ L ∪ R) :
    t.card = (t ∩ L).card + (t ∩ R).card := by
  classical
  have heq : t = (t ∩ L) ∪ (t ∩ R) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro ha
      rcases Finset.mem_union.mp (ht ha) with hL | hR
      · exact Or.inl ⟨ha, hL⟩
      · exact Or.inr ⟨ha, hR⟩
    · rintro (h | h) <;> exact h.1
  calc
    t.card = ((t ∩ L) ∪ (t ∩ R)).card := congrArg Finset.card heq
    _ = _ := Finset.card_union_of_disjoint (hj.disjoint.mono Finset.inter_subset_right
      Finset.inter_subset_right)

theorem HighJoin.x_inj {L R : Finset ℝ²} (hj : HighJoin L R)
    (hL : Set.InjOn (fun p : ℝ² => p 0) (L : Set ℝ²))
    (hR : Set.InjOn (fun p : ℝ² => p 0) (R : Set ℝ²)) :
    Set.InjOn (fun p : ℝ² => p 0) ((L ∪ R : Finset ℝ²) : Set ℝ²) := by
  classical
  intro a ha b hb he
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact hL ha hb he
  · exact (ne_of_lt (hj.xsep a ha b hb) he).elim
  · exact (ne_of_lt (hj.xsep b hb a ha) he.symm).elim
  · exact hR ha hb he

theorem HighJoin.general {L R : Finset ℝ²} {uL vL cL uR vR cR : ℕ}
    (hj : HighJoin L R) (hL : Profile L uL vL cL) (hR : Profile R uR vR cR) :
    ∀ a ∈ L ∪ R, ∀ b ∈ L ∪ R, ∀ c ∈ L ∪ R,
      a 0 < b 0 → b 0 < c 0 → det a b c ≠ 0 := by
  classical
  intro a ha b hb c hc hab hbc
  rcases Finset.mem_union.mp ha with ha | ha <;>
    rcases Finset.mem_union.mp hb with hb | hb <;>
    rcases Finset.mem_union.mp hc with hc | hc
  · exact hL.general a ha b hb c hc hab hbc
  · exact (hj.llr a ha b hb c hc hab).ne'
  · exact (not_lt_of_gt (hj.xsep c hc b hb) hbc).elim
  · exact (hj.lrr a ha b hb c hc hbc).ne
  · exact (not_lt_of_gt (hj.xsep b hb a ha) hab).elim
  · exact (not_lt_of_gt (hj.xsep b hb a ha) hab).elim
  · exact (not_lt_of_gt (hj.xsep c hc b hb) hbc).elim
  · exact hR.general a ha b hb c hc hab hbc

/-- A cup meeting the left block has at most one point in the right block. -/
theorem HighJoin.cup_right_le_one {L R t : Finset ℝ²} (hj : HighJoin L R)
    (hR : Set.InjOn (fun p : ℝ² => p 0) (R : Set ℝ²))
    (ht : Cup t) (hne : (t ∩ L).Nonempty) : (t ∩ R).card ≤ 1 := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨hat, haL⟩ := Finset.mem_inter.mp ha
  apply Finset.card_le_one.mpr
  intro b hb c hc
  obtain ⟨hbt, hbR⟩ := Finset.mem_inter.mp hb
  obtain ⟨hct, hcR⟩ := Finset.mem_inter.mp hc
  by_contra hne
  have hx : b 0 ≠ c 0 := fun he => hne (hR hbR hcR he)
  rcases lt_or_gt_of_ne hx with hbc | hcb
  · have hpos := ht a hat b hbt c hct (hj.xsep a haL b hbR) hbc
    have hneg := hj.lrr a haL b hbR c hcR hbc
    linarith
  · have hpos := ht a hat c hct b hbt (hj.xsep a haL c hcR) hcb
    have hneg := hj.lrr a haL c hcR b hbR hcb
    linarith

/-- Dually a cap meeting the right block has at most one point in the left. -/
theorem HighJoin.cap_left_le_one {L R t : Finset ℝ²} (hj : HighJoin L R)
    (hL : Set.InjOn (fun p : ℝ² => p 0) (L : Set ℝ²))
    (ht : Cap t) (hne : (t ∩ R).Nonempty) : (t ∩ L).card ≤ 1 := by
  classical
  obtain ⟨d, hd⟩ := hne
  obtain ⟨hdt, hdR⟩ := Finset.mem_inter.mp hd
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨hat, haL⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbt, hbL⟩ := Finset.mem_inter.mp hb
  by_contra hne
  have hx : a 0 ≠ b 0 := fun he => hne (hL haL hbL he)
  rcases lt_or_gt_of_ne hx with hab | hba
  · have hneg := ht a hat b hbt d hdt hab (hj.xsep b hbL d hdR)
    have hpos := hj.llr a haL b hbL d hdR hab
    linarith
  · have hneg := ht b hbt a hat d hdt hba (hj.xsep a haL d hdR)
    have hpos := hj.llr b hbL a haL d hdR hba
    linarith

/-- In a triangle-free crossing subset the left portion is a cup. Otherwise
its middle point lies inside the triangle made by the two others and any
point in the right portion. -/
theorem HighJoin.left_cup {L R t : Finset ℝ²} {u h c : ℕ} (hj : HighJoin L R)
    (hL : Profile L u h c) (ht : TriangleFree t) (hne : (t ∩ R).Nonempty) : Cup (t ∩ L) := by
  classical
  obtain ⟨d, hd⟩ := hne
  obtain ⟨hdt, hdR⟩ := Finset.mem_inter.mp hd
  intro a ha b hb c hc hab hbc
  obtain ⟨hat, haL⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbt, hbL⟩ := Finset.mem_inter.mp hb
  obtain ⟨hct, hcL⟩ := Finset.mem_inter.mp hc
  rcases lt_or_gt_of_ne (hL.general a haL b hbL c hcL hab hbc) with hneg | hpos
  · exfalso
    apply ht a hat c hct d hdt b hbt
    refine ⟨?_, ?_, ?_⟩
    · rw [det_swap_last]
      linarith
    · rw [det_cycle b c d]
      exact hj.llr b hbL c hcL d hdR hbc
    · rw [← det_cycle d a b]
      exact hj.llr a haL b hbL d hdR hab
  · exact hpos

/-- In a triangle-free crossing subset the right portion is a cap. -/
theorem HighJoin.right_cap {L R t : Finset ℝ²} {u h c : ℕ} (hj : HighJoin L R)
    (hR : Profile R u h c) (ht : TriangleFree t) (hne : (t ∩ L).Nonempty) : Cap (t ∩ R) := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨hat, haL⟩ := Finset.mem_inter.mp ha
  intro b hb c hc d hd hbc hcd
  obtain ⟨hbt, hbR⟩ := Finset.mem_inter.mp hb
  obtain ⟨hct, hcR⟩ := Finset.mem_inter.mp hc
  obtain ⟨hdt, hdR⟩ := Finset.mem_inter.mp hd
  rcases lt_or_gt_of_ne (hR.general b hbR c hcR d hdR hbc hcd) with hneg | hpos
  · exact hneg
  · exfalso
    apply ht.not_neg hat hbt hdt hct
    · exact hj.lrr a haL b hbR c hcR hbc
    · rw [det_swap_last]
      linarith
    · rw [← det_cycle d a c]
      exact hj.lrr a haL c hcR d hdR hcd

/-- Empty left intersection means all selected points lie on the right. -/
theorem subset_right_of_inter_left_empty {L R t : Finset ℝ²} (ht : t ⊆ L ∪ R)
    (he : ¬ (t ∩ L).Nonempty) : t ⊆ R := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (ht ha) with hL | hR
  · exact (he ⟨a, Finset.mem_inter.mpr ⟨ha, hL⟩⟩).elim
  · exact hR

theorem subset_left_of_inter_right_empty {L R t : Finset ℝ²} (ht : t ⊆ L ∪ R)
    (he : ¬ (t ∩ R).Nonempty) : t ⊆ L := by
  classical
  apply subset_right_of_inter_left_empty (L := R)
  · simpa only [Finset.union_comm] using ht
  · exact he

/-- Upper profile identities for a high join. These are sufficient for the
lower construction; no assertion of sharpness is needed. -/
theorem HighJoin.profile {L R : Finset ℝ²} {uL vL cL uR vR cR : ℕ}
    (hj : HighJoin L R) (hL : Profile L uL vL cL) (hR : Profile R uR vR cR) :
    Profile (L ∪ R) (max (uL + 1) uR) (max vL (vR + 1))
      (max (max cL cR) (uL + vR)) := by
  classical
  refine ⟨hj.x_inj hL.x_inj hR.x_inj, hj.general hL hR, ?_, ?_, ?_⟩
  · intro t ht hcup
    by_cases hne : (t ∩ L).Nonempty
    · have h₁ := hL.cup_bound (t ∩ L) Finset.inter_subset_right
        (hcup.mono Finset.inter_subset_left)
      have h₂ := hj.cup_right_le_one hR.x_inj hcup hne
      rw [hj.card_split ht]
      exact (Nat.add_le_add h₁ h₂).trans (le_max_left _ _)
    · exact (hR.cup_bound t (subset_right_of_inter_left_empty ht hne) hcup).trans
        (le_max_right _ _)
  · intro t ht hcap
    by_cases hne : (t ∩ R).Nonempty
    · have h₁ := hj.cap_left_le_one hL.x_inj hcap hne
      have h₂ := hR.cap_bound (t ∩ R) Finset.inter_subset_right
        (hcap.mono Finset.inter_subset_left)
      rw [hj.card_split ht]
      calc
        _ ≤ 1 + vR := Nat.add_le_add h₁ h₂
        _ = vR + 1 := Nat.add_comm _ _
        _ ≤ max vL (vR + 1) := le_max_right _ _
    · exact (hL.cap_bound t (subset_left_of_inter_right_empty ht hne) hcap).trans
        (le_max_left _ _)
  · intro t ht htri
    by_cases hneL : (t ∩ L).Nonempty
    · by_cases hneR : (t ∩ R).Nonempty
      · have h₁ := hL.cup_bound (t ∩ L) Finset.inter_subset_right (hj.left_cup hL htri hneR)
        have h₂ := hR.cap_bound (t ∩ R) Finset.inter_subset_right (hj.right_cap hR htri hneL)
        rw [hj.card_split ht]
        exact (Nat.add_le_add h₁ h₂).trans (le_max_right _ _)
      · exact (hL.triangle_bound t (subset_left_of_inter_right_empty ht hneR) htri).trans
          ((le_max_left cL cR).trans (le_max_left _ _))
    · exact (hR.triangle_bound t (subset_right_of_inter_left_empty ht hneL) htri).trans
        ((le_max_right cL cR).trans (le_max_left _ _))

/-- Existential high-join operation with cardinality addition and chosen bounds. -/
theorem join_profiles {L R : Finset ℝ²} {uL vL cL uR vR cR u h c : ℕ}
    (hL : Profile L uL vL cL) (hR : Profile R uR vR cR)
    (hu₁ : uL + 1 ≤ u) (hu₂ : uR ≤ u) (hh₁ : vL ≤ h) (hh₂ : vR + 1 ≤ h)
    (hc₁ : cL ≤ c) (hc₂ : cR ≤ c) (hc₃ : uL + vR ≤ c) :
    ∃ s : Finset ℝ², s.card = L.card + R.card ∧ Profile s u h c := by
  classical
  obtain ⟨x, y, hj⟩ := exists_highJoin L R
  refine ⟨L ∪ R.image (shift x y), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hj.disjoint,
      Finset.card_image_of_injective _ (shift_injective x y)]
  · exact (hj.profile hL (hR.shift x y)).mono (max_le hu₁ hu₂) (max_le hh₁ hh₂)
      (max_le (max_le hc₁ hc₂) hc₃)

end LowerBound
