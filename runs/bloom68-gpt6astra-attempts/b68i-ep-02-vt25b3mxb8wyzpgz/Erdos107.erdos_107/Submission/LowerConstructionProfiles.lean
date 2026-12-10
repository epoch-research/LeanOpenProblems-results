import Submission.LowerConstructionJoin

/-!
# Size bounds under separated joins

The three bounds are for cups, caps, and genuinely convex-independent subsets.
The convex bound uses the triangle witnesses proved in `LowerConstructionGeometry`.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace ESLower

/-- Distinct x-coordinates and nonzero areas of x-increasing triples. -/
structure Regular (S : Set ℝ²) : Prop where
  x_inj : Set.InjOn (fun p : ℝ² => p 0) S
  area_ne_zero : ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S →
    a 0 < b 0 → b 0 < c 0 → orient a b c ≠ 0

theorem Regular.nonTrilinear {S : Set ℝ²} (h : Regular S) : NonTrilinear S :=
  nonTrilinear_of_sorted h.x_inj h.area_ne_zero

theorem Regular.add_image {S : Set ℝ²} (h : Regular S) (v : ℝ²) :
    Regular ((fun p => p + v) '' S) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ he
    have he' : a 0 = b 0 := by simpa [PiLp.add_apply] using he
    rw [h.x_inj ha hb he']
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hab hbc
    have hab' : a 0 < b 0 := by simpa [PiLp.add_apply] using hab
    have hbc' : b 0 < c 0 := by simpa [PiLp.add_apply] using hbc
    simpa only [orient_add] using h.area_ne_zero ha hb hc hab' hbc'

theorem HighJoin.regular_union {A B : Set ℝ²} (h : HighJoin A B)
    (hA : Regular A) (hB : Regular B) : Regular (A ∪ B) := by
  constructor
  · intro a ha b hb he
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hA.x_inj ha hb he
    · exact ((h.left_right ha hb).ne he).elim
    · exact ((h.left_right hb ha).ne he.symm).elim
    · exact hB.x_inj ha hb he
  · intro a ha b hb c hc hab hbc
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact hA.area_ne_zero ha hb hc hab hbc
    · exact ne_of_gt (h.aab ha hb hc hab)
    · have hh := h.left_right hc hb
      linarith
    · exact ne_of_lt (h.abb ha hb hc hbc)
    · have hh := h.left_right hb ha
      linarith
    · have hh := h.left_right hb ha
      linarith
    · have hh := h.left_right hc hb
      linarith
    · exact hB.area_ne_zero ha hb hc hab hbc

/-- Upper bounds on all cups, all caps, and all convex-independent subsets. -/
structure Profile (P : Finset ℝ²) (u d h : ℕ) : Prop where
  regular : Regular (P : Set ℝ²)
  cup_bound : ∀ T : Finset ℝ², T ⊆ P → Cup (T : Set ℝ²) → T.card ≤ u
  cap_bound : ∀ T : Finset ℝ², T ⊆ P → Cap (T : Set ℝ²) → T.card ≤ d
  convex_bound : ∀ T : Finset ℝ², T ⊆ P → ConvexIndep (T : Set ℝ²) → T.card ≤ h

theorem Profile.mono {P : Finset ℝ²} {u d h u' d' h' : ℕ}
    (hp : Profile P u d h) (hu : u ≤ u') (hd : d ≤ d') (hh : h ≤ h') :
    Profile P u' d' h' :=
  ⟨hp.regular, fun T hT hC => (hp.cup_bound T hT hC).trans hu,
    fun T hT hC => (hp.cap_bound T hT hC).trans hd,
    fun T hT hC => (hp.convex_bound T hT hC).trans hh⟩

theorem profile_singleton (p : ℝ²) : Profile {p} 1 1 1 := by
  classical
  have hb : ∀ T : Finset ℝ², T ⊆ {p} → T.card ≤ 1 := by
    intro T hT
    simpa only [Finset.card_singleton] using Finset.card_le_card hT
  refine ⟨?_, fun T hT _ => hb T hT, fun T hT _ => hb T hT,
    fun T hT _ => hb T hT⟩
  constructor
  · intro a ha b hb _
    simpa using (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  · intro a ha b hb c hc hab _
    have hab' : a = b := (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
    exact (hab.ne (congrArg (fun q : ℝ² => q 0) hab')).elim

theorem cup_of_add_image {S : Set ℝ²} {v : ℝ²}
    (h : Cup ((fun p => p + v) '' S)) : Cup S := by
  intro a ha b hb c hc hab hbc
  have hh := h (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
    (Set.mem_image_of_mem _ hc)
    (by simpa [PiLp.add_apply] using hab) (by simpa [PiLp.add_apply] using hbc)
  simpa only [orient_add] using hh

theorem cap_of_add_image {S : Set ℝ²} {v : ℝ²}
    (h : Cap ((fun p => p + v) '' S)) : Cap S := by
  intro a ha b hb c hc hab hbc
  have hh := h (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
    (Set.mem_image_of_mem _ hc)
    (by simpa [PiLp.add_apply] using hab) (by simpa [PiLp.add_apply] using hbc)
  simpa only [orient_add] using hh

theorem convexIndep_of_add_image {S : Set ℝ²} {v : ℝ²}
    (h : ConvexIndep ((fun p => p + v) '' S)) : ConvexIndep S := by
  exact convexIndep_of_affine_image (AffineEquiv.vaddConst ℝ v).toAffineMap
    (AffineEquiv.vaddConst ℝ v).injective h

theorem Profile.add_image {P : Finset ℝ²} {u d h : ℕ}
    (hp : Profile P u d h) (v : ℝ²) :
    Profile (P.image (fun p => p + v)) u d h := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Finset.coe_image] using hp.regular.add_image v
  · intro T hT hC
    obtain ⟨R, hR, rfl⟩ := Finset.subset_image_iff.mp hT
    rw [Finset.card_image_of_injective _ (add_left_injective v)]
    apply hp.cup_bound R hR
    apply cup_of_add_image (v := v)
    simpa only [Finset.coe_image] using hC
  · intro T hT hC
    obtain ⟨R, hR, rfl⟩ := Finset.subset_image_iff.mp hT
    rw [Finset.card_image_of_injective _ (add_left_injective v)]
    apply hp.cap_bound R hR
    apply cap_of_add_image (v := v)
    simpa only [Finset.coe_image] using hC
  · intro T hT hC
    obtain ⟨R, hR, rfl⟩ := Finset.subset_image_iff.mp hT
    rw [Finset.card_image_of_injective _ (add_left_injective v)]
    apply hp.convex_bound R hR
    apply convexIndep_of_add_image (v := v)
    simpa only [Finset.coe_image] using hC


/-- The parts of a high join are disjoint. -/
theorem HighJoin.disjoint {A B : Finset ℝ²} (h : HighJoin (A : Set ℝ²) B) :
    Disjoint A B := by
  classical
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact (h.left_right ha hb).false

theorem HighJoin.card_split {A B T : Finset ℝ²} (h : HighJoin (A : Set ℝ²) B)
    (hT : T ⊆ A ∪ B) : T.card = (T ∩ A).card + (T ∩ B).card := by
  classical
  have he : T = (T ∩ A) ∪ (T ∩ B) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun ha => (Finset.mem_union.mp (hT ha)).elim (fun hA => Or.inl ⟨ha, hA⟩)
      (fun hB => Or.inr ⟨ha, hB⟩), fun hh => hh.elim And.left And.left⟩
  calc
    T.card = ((T ∩ A) ∪ (T ∩ B)).card := congrArg Finset.card he
    _ = (T ∩ A).card + (T ∩ B).card := Finset.card_union_of_disjoint
      (h.disjoint.mono Finset.inter_subset_right Finset.inter_subset_right)

theorem subset_right_of_not_nonempty_inter {T A B : Finset ℝ²}
    (hT : T ⊆ A ∪ B) (hA : ¬ (T ∩ A).Nonempty) : T ⊆ B := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (hT ha) with hA' | hB'
  · exact (hA ⟨a, Finset.mem_inter.mpr ⟨ha, hA'⟩⟩).elim
  · exact hB'

/-- A crossing cup uses at most one point of the right part. -/
theorem HighJoin.cup_right_card_le_one {A B T : Finset ℝ²}
    (h : HighJoin (A : Set ℝ²) B)
    (hx : Set.InjOn (fun p : ℝ² => p 0) (B : Set ℝ²))
    (hc : Cup (T : Set ℝ²)) (hne : (T ∩ A).Nonempty) : (T ∩ B).card ≤ 1 := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨haT, haA⟩ := Finset.mem_inter.mp ha
  apply Finset.card_le_one.mpr
  intro b hb c hc'
  obtain ⟨hbT, hbB⟩ := Finset.mem_inter.mp hb
  obtain ⟨hcT, hcB⟩ := Finset.mem_inter.mp hc'
  by_contra hbc
  have hbcx : b 0 ≠ c 0 := fun he => hbc (hx hbB hcB he)
  rcases lt_or_gt_of_ne hbcx with hbc' | hcb'
  · have hh := h.abb haA hbB hcB hbc'
    have hh' := hc haT hbT hcT (h.left_right haA hbB) hbc'
    linarith
  · have hh := h.abb haA hcB hbB hcb'
    have hh' := hc haT hcT hbT (h.left_right haA hcB) hcb'
    linarith

/-- A crossing cap uses at most one point of the left part. -/
theorem HighJoin.cap_left_card_le_one {A B T : Finset ℝ²}
    (h : HighJoin (A : Set ℝ²) B)
    (hx : Set.InjOn (fun p : ℝ² => p 0) (A : Set ℝ²))
    (hc : Cap (T : Set ℝ²)) (hne : (T ∩ B).Nonempty) : (T ∩ A).card ≤ 1 := by
  classical
  obtain ⟨c, hc'⟩ := hne
  obtain ⟨hcT, hcB⟩ := Finset.mem_inter.mp hc'
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨haT, haA⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbT, hbA⟩ := Finset.mem_inter.mp hb
  by_contra hab
  have habx : a 0 ≠ b 0 := fun he => hab (hx haA hbA he)
  rcases lt_or_gt_of_ne habx with hab' | hba'
  · have hh := h.aab haA hbA hcB hab'
    have hh' := hc haT hbT hcT hab' (h.left_right hbA hcB)
    linarith
  · have hh := h.aab hbA haA hcB hba'
    have hh' := hc hbT haT hcT hba' (h.left_right haA hcB)
    linarith

/-- The high-join profile recurrence, including the actual convex-hull bound. -/
theorem HighJoin.profile_union {A B : Finset ℝ²} {uA dA hA uB dB hB : ℕ}
    (h : HighJoin (A : Set ℝ²) B) (pA : Profile A uA dA hA) (pB : Profile B uB dB hB) :
    Profile (A ∪ B) (max (uA + 1) uB) (max dA (dB + 1))
      (max (max hA hB) (uA + dB)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Finset.coe_union] using h.regular_union pA.regular pB.regular
  · intro T hT hC
    by_cases hTA : (T ∩ A).Nonempty
    · have ha : (T ∩ A).card ≤ uA := pA.cup_bound _ Finset.inter_subset_right
        (hC.mono (by intro a ha; exact (Finset.mem_inter.mp ha).1))
      have hb := h.cup_right_card_le_one pB.regular.x_inj hC hTA
      calc
        T.card = (T ∩ A).card + (T ∩ B).card := h.card_split hT
        _ ≤ uA + 1 := Nat.add_le_add ha hb
        _ ≤ max (uA + 1) uB := le_max_left _ _
    · exact (pB.cup_bound T (subset_right_of_not_nonempty_inter hT hTA) hC).trans
        (le_max_right _ _)
  · intro T hT hC
    by_cases hTB : (T ∩ B).Nonempty
    · have hb : (T ∩ B).card ≤ dB := pB.cap_bound _ Finset.inter_subset_right
        (hC.mono (by intro b hb; exact (Finset.mem_inter.mp hb).1))
      have ha := h.cap_left_card_le_one pA.regular.x_inj hC hTB
      calc
        T.card = (T ∩ A).card + (T ∩ B).card := h.card_split hT
        _ ≤ dB + 1 := by omega
        _ ≤ max dA (dB + 1) := le_max_right _ _
    · have hT' : T ⊆ B ∪ A := by simpa only [Finset.union_comm] using hT
      exact (pA.cap_bound T (subset_right_of_not_nonempty_inter hT' hTB) hC).trans
        (le_max_left _ _)
  · intro T hT hC
    by_cases hTA : (T ∩ A).Nonempty
    · by_cases hTB : (T ∩ B).Nonempty
      · have hTA' : ((T : Set ℝ²) ∩ (A : Set ℝ²)).Nonempty := by
          simpa only [← Finset.coe_inter, Finset.coe_nonempty] using hTA
        have hTB' : ((T : Set ℝ²) ∩ (B : Set ℝ²)).Nonempty := by
          simpa only [← Finset.coe_inter, Finset.coe_nonempty] using hTB
        have ha : (T ∩ A).card ≤ uA := pA.cup_bound _ Finset.inter_subset_right
          (by simpa only [Finset.coe_inter] using h.cup_left hC hTB')
        have hb : (T ∩ B).card ≤ dB := pB.cap_bound _ Finset.inter_subset_right
          (by simpa only [Finset.coe_inter] using h.cap_right hC hTA')
        calc
          T.card = (T ∩ A).card + (T ∩ B).card := h.card_split hT
          _ ≤ uA + dB := Nat.add_le_add ha hb
          _ ≤ max (max hA hB) (uA + dB) := le_max_right _ _
      · have hT' : T ⊆ B ∪ A := by simpa only [Finset.union_comm] using hT
        exact (pA.convex_bound T (subset_right_of_not_nonempty_inter hT' hTB) hC).trans
          ((le_max_left hA hB).trans (le_max_left _ _))
    · exact (pB.convex_bound T (subset_right_of_not_nonempty_inter hT hTA) hC).trans
        ((le_max_right hA hB).trans (le_max_left _ _))

/-- Realize the high-join recurrence for arbitrary finite Euclidean configurations. -/
theorem exists_profile_join {A B : Finset ℝ²} {uA dA hA uB dB hB : ℕ}
    (pA : Profile A uA dA hA) (pB : Profile B uB dB hB) :
    ∃ P : Finset ℝ², P.card = A.card + B.card ∧
      Profile P (max (uA + 1) uB) (max dA (dB + 1))
        (max (max hA hB) (uA + dB)) := by
  classical
  obtain ⟨v, hv⟩ := exists_highJoin A B
  let B' := B.image (fun p => p + v)
  have hv' : HighJoin (A : Set ℝ²) (B' : Set ℝ²) := by
    simpa only [B', Finset.coe_image] using hv
  refine ⟨A ∪ B', ?_, hv'.profile_union pA (pB.add_image v)⟩
  rw [Finset.card_union_of_disjoint hv'.disjoint]
  change A.card + (B.image (fun p => p + v)).card = A.card + B.card
  rw [Finset.card_image_of_injective _ (add_left_injective v)]

end ESLower
