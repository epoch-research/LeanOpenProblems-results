import Submission.Dominant
import Submission.Templates
import Submission.Data

/-! # Deterministic balance from row counts and residue labels -/

namespace AP138

/-- Count positions over a set of tags by summing their row sizes. -/
private lemma card_positions_over {Z : Type*} [DecidableEq Z] {k : ℕ}
    (w : Fin k → Z) (tags : Finset Z) :
    (Finset.univ.filter (fun t ↦ w t ∈ tags)).card = ∑ z ∈ tags, (row w z).card := by
  refine (Finset.sum_card_fiberwise_eq_card_filter Finset.univ tags w).symm.trans ?_
  refine Finset.sum_congr rfl fun z _ ↦ congrArg Finset.card ?_
  ext t
  simp

private lemma card_le_three_of_cover {α : Type*} [DecidableEq α] {s a b c : Finset α}
    (h : s ⊆ a ∪ b ∪ c) : s.card ≤ a.card + b.card + c.card :=
  (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le a b) _))

/-- Each colored label in the modular image is witnessed by a colored position of the row. -/
private lemma card_colored_modImage_le {Z : Type*} [DecidableEq Z] {k : ℕ}
    (w : Fin k → Z) (e : Fin k → ℕ) (p : Z → ℕ) (g : Z × ℕ → Bool) (b : Bool) (z : Z) :
    ((modImage w e z (p z)).filter (fun x ↦ g x = b)).card ≤
      ((Finset.univ.filter (fun t ↦ g (w t, residue w e p t) = b)).filter (fun t ↦ w t = z)).card := by
  classical
  apply Finset.card_le_card_of_surjOn (fun t ↦ (z, e t % p z))
  intro x hx
  obtain ⟨him, hb⟩ := Finset.mem_filter.mp hx
  simp only [modImage, trueImage, Finset.mem_image] at him
  obtain ⟨t, ht, rfl⟩ := him
  have hz := mem_row.mp ht
  refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hz⟩, rfl⟩
  simpa only [residue, hz] using hb

/-- A dominant tag coloring on short rows, regular residue templates on long rows, and
small budgets for bad positions and changed labels give balance in the whole word. -/
theorem residue_balance {Z : Type*} [Fintype Z] [DecidableEq Z] {k L H Q D u : ℕ}
    (w : Fin k → Z) (e : Fin k → ℕ) (p : Z → ℕ) (c : Z → Bool) (g : Z × ℕ → Bool)
    (hu : 2 ≤ u) (hall : ∀ z, PolyRow w e z D) (hp : ∀ z, (p z).Prime)
    (hkp : ∀ z, k < p z) (hQ : ∀ z, p z ≤ Q) (hnoHuge : ∀ z, (row w z).card < H)
    (hbad : 64 * H * (Finset.univ.filter (fun z ↦ p z ∣ D)).card ≤ k)
    (hdom : k ≤ 2 * (shortIndices w L).card → ∀ b : Bool,
      k ≤ 8 * ((shortIndices w L).filter (fun t ↦ c (w t) = b)).card)
    (hreg : ∀ S ∈ modTemplates Z k Q L p, ∀ b : Bool,
      (S.card : ℝ) / (2 * (u : ℝ)) ≤ ((S.filter (fun x ↦ g x = b)).card : ℝ))
    (hflips : ((observed w (residue w e p)).filter (fun x ↦ g x ≠ c x.1)).card < k / 128)
    (b : Bool) : k ≤ 16 * u * (Finset.univ.filter
      (fun t : Fin k ↦ g (w t, residue w e p t) = b)).card := by
  classical
  let label (t : Fin k) := (w t, residue w e p t)
  let hits := Finset.univ.filter (fun t ↦ g (label t) = b)
  change k ≤ 16 * u * hits.card
  let badTags := Finset.univ.filter (fun z ↦ p z ∣ D)
  let bad := Finset.univ.filter (fun t ↦ w t ∈ badTags)
  have hbadMass : 64 * bad.card ≤ k := calc
    64 * bad.card ≤ 64 * (H * badTags.card) := by
      apply Nat.mul_le_mul_left
      calc
        bad.card = ∑ z ∈ badTags, (row w z).card := card_positions_over w badTags
        _ ≤ ∑ _z ∈ badTags, H := Finset.sum_le_sum fun z _ ↦ (hnoHuge z).le
        _ = H * badTags.card := by simp [Nat.mul_comm]
    _ = 64 * H * badTags.card := (Nat.mul_assoc ..).symm
    _ ≤ k := hbad
  by_cases hs : k ≤ 2 * (shortIndices w L).card
  · -- A short position of dominant color b is a hit unless it is bad or changed.
    let flips := (observed w (residue w e p)).filter (fun x ↦ g x ≠ c x.1)
    let changed := Finset.univ.filter (fun t ↦ (¬ p (w t) ∣ D) ∧ g (label t) ≠ c (w t))
    have hchanged : changed.card ≤ 2 * flips.card := by
      apply card_le_two_mul_modLabel_card hall hp hkp
      · exact fun t ht ↦ (Finset.mem_filter.mp ht).2.1
      · intro t ht
        exact Finset.mem_filter.mpr ⟨pair_mem_observed w (residue w e p) t,
          (Finset.mem_filter.mp ht).2.2⟩
    change flips.card < k / 128 at hflips
    have hchangedMass : 64 * changed.card ≤ k := by omega
    let shortb := (shortIndices w L).filter (fun t ↦ c (w t) = b)
    have hdomMass : k ≤ 8 * shortb.card := hdom hs b
    have hcover : shortb ⊆ hits ∪ bad ∪ changed := by
      intro t ht
      have hcb : c (w t) = b := (Finset.mem_filter.mp ht).2
      by_cases hd : p (w t) ∣ D
      · simp [bad, badTags, hd]
      · by_cases hg : g (label t) = c (w t)
        · simp [hits, hg, hcb]
        · simp [changed, hd, hg]
    have hcount := card_le_three_of_cover hcover
    calc
      k ≤ 16 * hits.card := by omega
      _ ≤ 16 * u * hits.card := Nat.mul_le_mul_right _ (by omega)
  · -- The long good rows together account for at least a quarter of all positions.
    let tags := Finset.univ.filter (fun z ↦ L ≤ (row w z).card ∧ ¬ p z ∣ D)
    let longGood := Finset.univ.filter (fun t ↦ w t ∈ tags)
    have hcover : (Finset.univ : Finset (Fin k)) ⊆ shortIndices w L ∪ bad ∪ longGood := by
      intro t _
      by_cases hshort : (row w (w t)).card < L
      · simp [shortIndices, hshort]
      · by_cases hd : p (w t) ∣ D
        · simp [bad, badTags, hd]
        · simp [longGood, tags, Nat.le_of_not_gt hshort, hd]
    have hmass : k ≤ 4 * longGood.card := by
      have hcount := card_le_three_of_cover hcover
      rw [Finset.card_univ, Fintype.card_fin] at hcount
      omega
    -- Regularity is a label count. Pass to positions inside each row before summing.
    have hrow (z : Z) (hz : z ∈ tags) :
        (row w z).card ≤ 4 * u * (hits.filter (fun t ↦ w t = z)).card := by
      obtain ⟨hl, hd⟩ := (Finset.mem_filter.mp hz).2
      let S := modImage w e z (p z)
      have hmem : S ∈ modTemplates Z k Q L p :=
        (hall z).modImage_mem_modTemplates hQ (hp z) (hkp z) hd hl
      have hsize : (row w z).card ≤ 2 * S.card :=
        (hall z).card_le_two_mul_modImage (hp z) (hkp z) hd
      have hden : 0 < 2 * (u : ℝ) := by exact_mod_cast (by omega : 0 < 2 * u)
      have hreg' : S.card ≤ 2 * u * (S.filter (fun x ↦ g x = b)).card := by
        rw [Nat.mul_comm (2 * u)]
        exact_mod_cast (div_le_iff₀ hden).mp (hreg S hmem b)
      calc
        (row w z).card ≤ 2 * (2 * u * (S.filter (fun x ↦ g x = b)).card) :=
          hsize.trans (Nat.mul_le_mul_left _ hreg')
        _ = 4 * u * (S.filter (fun x ↦ g x = b)).card := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (card_colored_modImage_le w e p g b z)
    have hlong : longGood.card ≤ 4 * u * hits.card := calc
      longGood.card = ∑ z ∈ tags, (row w z).card := card_positions_over w tags
      _ ≤ ∑ z ∈ tags, 4 * u * (hits.filter (fun t ↦ w t = z)).card := Finset.sum_le_sum hrow
      _ = 4 * u * (hits.filter (fun t ↦ w t ∈ tags)).card := by
        rw [← Finset.mul_sum, Finset.sum_card_fiberwise_eq_card_filter]
      _ ≤ 4 * u * hits.card := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
    calc
      k ≤ 4 * longGood.card := hmass
      _ ≤ 4 * (4 * u * hits.card) := Nat.mul_le_mul_left _ hlong
      _ = 16 * u * hits.card := by ring

end AP138
