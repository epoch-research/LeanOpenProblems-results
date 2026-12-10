import Submission.Research6.Dist

/-! # Good approximate left translations of a finite set

At error `u` with `2 * u < s`, approximate images of points of the `s`-separated
core `A` give a partial injection from `A` to itself. Restricting the target
of this injection to `B ⊆ A` loses at most `#A - #B` points of its domain.
-/

namespace Erdos713.Stability

open Finset

variable {G : Type*} [Group G] {D : BiDist G} {A B : Finset G}
  {s t u : ℝ} {g h w x : G}

@[simp] theorem mem_closeDom : x ∈ closeDom D A t g ↔
    x ∈ A ∧ ∃ y ∈ A, D.d (g * x) y ≤ t := by
  classical
  exact mem_filter

theorem closeDom_subset : closeDom D A t g ⊆ A := fun _ hx => (mem_closeDom.mp hx).1

/-- Choose one approximate image for every point of the close domain. Separation
ensures that two distinct source points cannot have the same chosen image. -/
theorem exists_closeDom_matching (hsep : Sep D A s) (ht : 2 * t < s) (g : G) :
    ∃ f : G → G, (∀ x ∈ closeDom D A t g, f x ∈ A ∧ D.d (g * x) (f x) ≤ t) ∧
      Set.InjOn f (closeDom D A t g) := by
  classical
  choose! f hf hd using fun x (hx : x ∈ closeDom D A t g) => (mem_closeDom.mp hx).2
  refine ⟨f, fun x hx => ⟨hf x hx, hd x hx⟩, ?_⟩
  intro x hx z hz he
  by_contra hne
  have hlow := hsep x (closeDom_subset hx) z (closeDom_subset hz) hne
  have hupp : D.d x z ≤ t + t := calc
    D.d x z = D.d (g * x) (g * z) := (D.left g x z).symm
    _ ≤ D.d (g * x) (f x) + D.d (f x) (g * z) := D.tri _ _ _
    _ = D.d (g * x) (f x) + D.d (g * z) (f z) := by rw [D.symm (f x) (g * z), he]
    _ ≤ t + t := add_le_add (hd x hx) (hd z hz)
  linarith only [hlow, hupp, ht]

/-- A finite partial injection loses at most the size of the excluded target. -/
private theorem card_restrict_match {α β : Type*} [DecidableEq β]
    {C : Finset α} {A B : Finset β} (f : α → β)
    (hf : Set.MapsTo f C A) (hi : Set.InjOn f C) (hBA : B ⊆ A) :
    (#C : ℝ) + #B ≤ (#(C.filter fun x => f x ∈ B) : ℝ) + #A := by
  have hbad : #(C.filter fun x => f x ∉ B) ≤ #(A \ B) := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hxC, hxB⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hf hxC, hxB⟩
    · intro x hx z hz he
      exact hi (mem_filter.mp hx).1 (mem_filter.mp hz).1 he
  have hsplit := card_filter_add_card_filter_not (s := C) (fun x => f x ∈ B)
  have hcompl := card_sdiff_add_card_eq_card hBA
  exact_mod_cast (show #C + #B ≤ #(C.filter fun x => f x ∈ B) + #A by omega)

/-- The identity translation is good at every nonnegative error. -/
theorem good_one (D : BiDist G) (A : Finset G) (ht : 0 ≤ t) : Good D A t 1 := by
  have heq : closeDom D A t 1 = A := by
    apply Subset.antisymm closeDom_subset
    intro x hx
    exact mem_closeDom.mpr ⟨hx, x, hx, by simpa only [one_mul, D.refl] using ht⟩
  unfold Good
  rw [heq]
  calc
    (1 - t) * (#A : ℝ) ≤ 1 * #A :=
      mul_le_mul_of_nonneg_right (by linarith only [ht]) (Nat.cast_nonneg _)
    _ = _ := one_mul _

/-- Enlarging the permitted error preserves goodness. -/
theorem good_mono (hg : Good D A t g) (htu : t ≤ u) : Good D A u g := by
  have hsub : closeDom D A t g ⊆ closeDom D A u g := by
    intro x hx
    obtain ⟨hxA, y, hyA, hy⟩ := mem_closeDom.mp hx
    exact mem_closeDom.mpr ⟨hxA, y, hyA, hy.trans htu⟩
  calc
    (1 - u) * (#A : ℝ) ≤ (1 - t) * #A :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left htu 1) (Nat.cast_nonneg _)
    _ ≤ (#(closeDom D A t g) : ℝ) := hg
    _ ≤ (#(closeDom D A u g) : ℝ) := by exact_mod_cast card_le_card hsub

/-- Reverse the close-domain matching to obtain goodness of the inverse. -/
theorem good_inv (hsep : Sep D A s) (hg : Good D A t g) (ht : 2 * t < s) :
    Good D A t g⁻¹ := by
  obtain ⟨f, hf, hi⟩ := exists_closeDom_matching hsep ht g
  have hm : Set.MapsTo f (closeDom D A t g) (closeDom D A t g⁻¹) := by
    intro x hx
    obtain ⟨hy, hd⟩ := hf x hx
    refine mem_closeDom.mpr ⟨hy, x, closeDom_subset hx, ?_⟩
    calc
      D.d (g⁻¹ * f x) x = D.d (g * (g⁻¹ * f x)) (g * x) := (D.left g _ _).symm
      _ = D.d (f x) (g * x) := by rw [mul_inv_cancel_left]
      _ = D.d (g * x) (f x) := D.symm _ _
      _ ≤ t := hd
  exact le_trans hg (by exact_mod_cast card_le_card_of_injOn f hm hi)

/-- Compose approximate translations. Only the right factor needs a matching,
so there is no separation requirement on the error `t` of the left factor. -/
theorem good_mul (hsep : Sep D A s) (hg : Good D A t g) (hh : Good D A u h)
    (hu : 2 * u < s) : Good D A (t + u) (g * h) := by
  classical
  obtain ⟨f, hf, hi⟩ := exists_closeDom_matching hsep hu h
  let P := closeDom D A u h
  let Q := closeDom D A t g
  let R := P.filter fun x => f x ∈ Q
  have hcount : (#P : ℝ) + #Q ≤ (#R : ℝ) + #A :=
    card_restrict_match f (fun x hx => (hf x hx).1) hi closeDom_subset
  have hsub : R ⊆ closeDom D A (t + u) (g * h) := by
    intro x hx
    obtain ⟨hxP, hfxQ⟩ := mem_filter.mp hx
    obtain ⟨y, hy, hd⟩ := (mem_closeDom.mp hfxQ).2
    refine mem_closeDom.mpr ⟨closeDom_subset hxP, y, hy, ?_⟩
    calc
      D.d ((g * h) * x) y = D.d (g * (h * x)) y := by rw [mul_assoc]
      _ ≤ D.d (g * (h * x)) (g * f x) + D.d (g * f x) y := D.tri _ _ _
      _ ≤ u + t := by rw [D.left]; exact add_le_add (hf x hxP).2 hd
      _ = t + u := add_comm _ _
  have hc : (#R : ℝ) ≤ #(closeDom D A (t + u) (g * h)) := by exact_mod_cast card_le_card hsub
  change _ ≤ (#Q : ℝ) at hg
  change _ ≤ (#P : ℝ) at hh
  unfold Good
  linarith only [hcount, hc, hg, hh]

/-- Two good translations have a common source point. Its approximate images
either coincide (small distance) or are separated (large distance). -/
theorem good_gap (hsep : Sep D A s) (hA : A.Nonempty) (ht : 2 * t < 1)
    (hg : Good D A t g) (hh : Good D A t h) :
    D.d g h ≤ 2 * t ∨ s - 2 * t ≤ D.d g h := by
  classical
  let P := closeDom D A t g
  let Q := closeDom D A t h
  change _ ≤ (#P : ℝ) at hg
  change _ ≤ (#Q : ℝ) at hh
  have hpos : 0 < (#A : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hsum : #A < #P + #Q := by
    have hmargin := mul_pos (sub_pos.mpr ht) hpos
    exact_mod_cast (show (#A : ℝ) < (#P : ℝ) + #Q by linarith only [hg, hh, hmargin])
  obtain ⟨x, hx⟩ := inter_nonempty_of_card_lt_card_add_card closeDom_subset closeDom_subset hsum
  obtain ⟨b, hb, hgb⟩ := (mem_closeDom.mp (mem_inter.mp hx).1).2
  obtain ⟨c, hc, hhc⟩ := (mem_closeDom.mp (mem_inter.mp hx).2).2
  by_cases hbc : b = c
  · subst c
    left
    have htri := D.tri (g * x) b (h * x)
    rw [D.right x g h, D.symm b (h * x)] at htri
    linarith only [htri, hgb, hhc]
  · right
    have hlow := hsep b hb c hc hbc
    have h₁ := D.tri b (g * x) c
    have h₂ := D.tri (g * x) (h * x) c
    rw [D.symm b (g * x)] at h₁
    rw [D.right x g h] at h₂
    linarith only [hlow, h₁, h₂, hgb, hhc]

/-- Round `w` to a quotient of elements of `B`. Restrict the matching for `w`
first at the source and then at the target. Its remaining domain has size at
least `(1 - (u + 2*t)) * #A > 0`. Only the abundance of `B` is needed; in
particular this applies when all its elements are `Good D A t`. -/
theorem good_round (hsep : Sep D A s) (hA : A.Nonempty) (hBA : B ⊆ A)
    (hB : (1 - t) * (#A : ℝ) ≤ (#B : ℝ)) (hw : Good D A u w)
    (hsmall : u + 2 * t < 1) (hu : 2 * u < s) :
    ∃ x ∈ B, ∃ y ∈ B, D.d w (y * x⁻¹) ≤ u := by
  classical
  obtain ⟨f, hf, hi⟩ := exists_closeDom_matching hsep hu w
  let P := closeDom D A u w
  let C := P.filter fun x => x ∈ B
  let R := C.filter fun x => f x ∈ B
  have hC : C ⊆ P := filter_subset _ _
  have hsrc : (#P : ℝ) + #B ≤ (#C : ℝ) + #A :=
    card_restrict_match (C := P) id (fun _ hx => closeDom_subset hx) (fun _ _ _ _ e => e) hBA
  have htgt : (#C : ℝ) + #B ≤ (#R : ℝ) + #A :=
    card_restrict_match (C := C) f (fun x hx => (hf x (hC hx)).1)
      (fun _ hx _ hz e => hi (hC hx) (hC hz) e) hBA
  change _ ≤ (#P : ℝ) at hw
  have hpos : 0 < (#A : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hR : 0 < #R := by
    have hmargin := mul_pos (sub_pos.mpr hsmall) hpos
    exact_mod_cast (show 0 < (#R : ℝ) by linarith only [hsrc, htgt, hB, hw, hmargin])
  obtain ⟨x, hx⟩ := card_pos.mp hR
  obtain ⟨hxC, hfxB⟩ := mem_filter.mp hx
  obtain ⟨hxP, hxB⟩ := mem_filter.mp hxC
  refine ⟨x, hxB, f x, hfxB, ?_⟩
  calc
    D.d w (f x * x⁻¹) = D.d (w * x) (f x * x⁻¹ * x) := (D.right x _ _).symm
    _ = D.d (w * x) (f x) := by rw [inv_mul_cancel_right]
    _ ≤ u := (hf x hxP).2

end Erdos713.Stability
