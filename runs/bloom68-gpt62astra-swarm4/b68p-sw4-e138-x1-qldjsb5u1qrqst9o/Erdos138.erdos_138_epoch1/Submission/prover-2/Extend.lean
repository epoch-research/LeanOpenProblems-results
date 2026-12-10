import Submission.Mixer
import Submission.Templates
import Submission.Data

/-! Mixing on finitely many observed labels, and recovering both colors in a word. -/

namespace AP138

/-- The finite mixer only tests labels in the sets of `A` and `B`, so the ambient
label type need not be finite. -/
theorem exists_mixer' {X : Type*} (b : X → Bool) (u L K r : ℕ) (hu : 2 ≤ u)
    (A B : Finset (Finset X))
    (hA : ∀ s ∈ A, L ≤ s.card) (hB : ∀ s ∈ B, s.card ≤ K)
    (hsmall : 2 * (A.card : ℝ) * Real.exp (-(L : ℝ) / (8 * (u : ℝ)^2)) +
      (B.card : ℝ) * (2 : ℝ)^K * (1 / (u : ℝ))^r < 1) :
    ∃ g : X → Bool, (∀ s ∈ A, ∀ c : Bool, (s.card : ℝ) / (2 * (u : ℝ)) ≤
      ((s.filter (fun x ↦ g x = c)).card : ℝ)) ∧
      (∀ s ∈ B, (s.filter (fun x ↦ g x ≠ b x)).card < r) := by
  classical
  let T := A.biUnion id ∪ B.biUnion id
  let lift (s : Finset X) : Finset ↥T := s.subtype (· ∈ T)
  have hTA {s : Finset X} (hs : s ∈ A) : s ⊆ T :=
    (Finset.subset_biUnion_of_mem id hs).trans Finset.subset_union_left
  have hTB {s : Finset X} (hs : s ∈ B) : s ⊆ T :=
    (Finset.subset_biUnion_of_mem id hs).trans Finset.subset_union_right
  have hmap (s : Finset X) (hs : s ⊆ T) : (lift s).map (Function.Embedding.subtype _) = s :=
    Finset.subtype_map_of_mem (fun _ hx ↦ hs hx)
  have hcard (s : Finset X) (hs : s ⊆ T) : (lift s).card = s.card := by
    simpa only [Finset.card_map] using congrArg Finset.card (hmap s hs)
  obtain ⟨g, hgA, hgB⟩ := exists_mixer (fun x : ↥T ↦ b x) u L K r hu (A.image lift) (B.image lift)
    (by
      intro S hS
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hS
      rw [hcard s (hTA hs)]
      exact hA s hs)
    (by
      intro S hS
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hS
      rw [hcard s (hTB hs)]
      exact hB s hs)
    (by
      refine lt_of_le_of_lt ?_ hsmall
      gcongr <;> exact_mod_cast Finset.card_image_le)
  let g' (x : X) := if hx : x ∈ T then g ⟨x, hx⟩ else b x
  have hg' (x : ↥T) : g' x = g x := by simp [g', x.property]
  have hfilter (s : Finset X) (hs : s ⊆ T) (P : X → Prop) [DecidablePred P] :
      ((lift s).filter (fun x ↦ P x.val)).card = (s.filter P).card := calc
    _ = (((lift s).map (Function.Embedding.subtype _)).filter P).card := by
      rw [Finset.filter_map, Finset.card_map]
      rfl
    _ = _ := by rw [hmap s hs]
  refine ⟨g', ?_, ?_⟩
  · intro s hs c
    rw [← hcard s (hTA hs), ← hfilter s (hTA hs) (fun x ↦ g' x = c)]
    simpa only [hg'] using hgA (lift s) (Finset.mem_image_of_mem _ hs) c
  · intro s hs
    rw [← hfilter s (hTB hs) (fun x ↦ g' x ≠ b x)]
    simpa only [hg'] using hgB (lift s) (Finset.mem_image_of_mem _ hs)

/-- A huge row gets both colors directly from its true-energy template. In the
absence of a huge row, too few true labels flip to eliminate a residue color. -/
theorem final_word {Z : Type*} [Fintype Z] [DecidableEq Z] {k M H D u v : ℕ}
    (w : Fin k → Z) (e : Fin k → ℕ) (p : Z → ℕ) (g h : Z × ℕ → Bool)
    (hk : 0 < k) (hH : 2 ≤ H) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hD : 0 < D) (hDM : D < M) (he : ∀ t, e t < M) (hall : ∀ z, PolyRow w e z D)
    (hbal : (∀ z, (row w z).card < H) → ∀ b : Bool,
      k ≤ 16 * u * (Finset.univ.filter (fun t : Fin k ↦ g (w t, residue w e p t) = b)).card)
    (hreg : ∀ S ∈ trueTemplates Z k M H, ∀ b : Bool,
      (S.card : ℝ) / (2 * (v : ℝ)) ≤ ((S.filter (fun x ↦ h x = b)).card : ℝ))
    (hflips : ((observed w e).filter (fun x ↦ h x ≠ g (x.1, x.2 % p x.1))).card < k / (256 * u))
    (b : Bool) : ∃ t : Fin k, h (w t, e t) = b := by
  classical
  by_cases hh : ∃ z, H ≤ (row w z).card
  · obtain ⟨z, hz⟩ := hh
    let S := trueImage w e z
    have hS : S ∈ trueTemplates Z k M H :=
      (hall z).trueImage_mem_trueTemplates hD hDM he (max_le hz (hH.trans hz))
    have hsize := card_of_mem_trueTemplates hS
    have hnum : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
    have hden : (0 : ℝ) < 2 * v := by exact_mod_cast (show 0 < 2 * v by omega)
    have hpos : 0 < (S.filter (fun x ↦ h x = b)).card := by
      exact_mod_cast (div_pos hnum hden).trans_le (hreg S hS b)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    obtain ⟨hxS, hxb⟩ := Finset.mem_filter.mp hx
    simp only [S, trueImage, Finset.mem_image] at hxS
    obtain ⟨t, ht, rfl⟩ := hxS
    exact ⟨t, by rwa [mem_row.mp ht]⟩
  · have hnoHuge : ∀ z, (row w z).card < H := fun z ↦ lt_of_not_ge (fun hz ↦ hh ⟨z, hz⟩)
    let I := Finset.univ.filter (fun t : Fin k ↦ g (w t, residue w e p t) = b)
    let flips := (observed w e).filter (fun x ↦ h x ≠ g (x.1, x.2 % p x.1))
    change flips.card < k / (256 * u) at hflips
    by_contra! hmiss
    -- If the final color is absent, every residue hit charges a flipped true label.
    have hI : I.card ≤ 2 * flips.card := by
      apply card_le_two_mul_trueLabel_card hall hD
      intro t ht
      have hb : g (w t, residue w e p t) = b := (Finset.mem_filter.mp ht).2
      exact Finset.mem_filter.mpr ⟨pair_mem_observed w e t, fun heq ↦ hmiss t (heq.trans hb)⟩
    have hmass : k ≤ 16 * u * (2 * flips.card) :=
      (hbal hnoHuge b).trans (Nat.mul_le_mul_left _ hI)
    have h8 : 8 * k ≤ k := calc
      8 * k ≤ 8 * (16 * u * (2 * flips.card)) := Nat.mul_le_mul_left _ hmass
      _ = flips.card * (256 * u) := by ring
      _ ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < 256 * u)).mp hflips.le
    omega

end AP138
