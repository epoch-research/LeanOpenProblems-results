import Submission.R970.F185.Consumer

/-!
# Dirty prefixes in a finite family of physical boxes

We count **distinct natural parents**, not leaves, tags, or descriptions of a prefix.
All counting goes through the image of multiplication on a product of two finsets.
No injectivity, disjointness, or local clean certificate is used to upper-bound the
mass being thrown away.  In particular, the same bad `m` is charged only once.
-/

namespace Erdos970.DirtyFamily6

open F185 Finset

/-- An integral product witness for each actual parent. -/
abbrev FactorsThrough (D M : Finset ℕ) (t : ℕ) : Prop :=
  ∀ d ∈ D, ∃ m ∈ M, ∃ v ≤ t, m * v = d

/-- Arbitrary finite sets on the prefix and cofactor axes, with arbitrary collisions. -/
theorem card_le_product {D M V : Finset ℕ}
    (h : ∀ d ∈ D, ∃ m ∈ M, ∃ v ∈ V, m * v = d) : D.card ≤ M.card * V.card := by
  have sub : D ⊆ (M ×ˢ V).image (fun z => z.1 * z.2) := by
    intro d hd
    obtain ⟨m, hm, v, hv, he⟩ := h d hd
    exact mem_image.mpr ⟨(m,v), mem_product.mpr ⟨hm,hv⟩, he⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_product M V).le)

/-- Without positivity, zero is an additional possible cofactor. -/
theorem card_le_mul_succ {D M : Finset ℕ} {t : ℕ} (h : FactorsThrough D M t) :
    D.card ≤ M.card * (t + 1) := by
  rw [← card_range (t + 1)]
  apply card_le_product
  intro d hd
  obtain ⟨m, hm, v, hv, he⟩ := h d hd
  exact ⟨m, hm, v, mem_range.mpr (Nat.lt_succ_of_le hv), he⟩

/-- Positive parents have positive cofactors, so `t` (not `t+1`) suffices. -/
theorem card_le_mul_nat {D M : Finset ℕ} {t : ℕ}
    (pos : ∀ d ∈ D, 0 < d) (h : FactorsThrough D M t) : D.card ≤ M.card * t := by
  have cover : ∀ d ∈ D, ∃ m ∈ M, ∃ v ∈ Ioc 0 t, m * v = d := by
    intro d hd
    obtain ⟨m, hm, v, hv, he⟩ := h d hd
    exact ⟨m, hm, v, mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left (he ▸ pos d hd), hv⟩, he⟩
  simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_product cover

/-- No upper endpoint or dyadic hypothesis on `D` is needed. -/
theorem mass_le_card_div {D : Finset ℕ} {X : ℝ}
    (hX : 0 < X) (lo : ∀ d ∈ D, X ≤ (d : ℝ)) : mass D ≤ D.card / X := calc
  _ ≤ ∑ _d ∈ D, 1 / X := sum_le_sum fun d hd => one_div_le_one_div_of_le hX (lo d hd)
  _ = _ := by simp [div_eq_mul_inv]

/-- Given a cover at the integer level, this also works with `D` any subfamily
of parents, or a family presented other than by boxes. -/
theorem mass_le_mul_nat {D M : Finset ℕ} {t : ℕ} {X : ℝ}
    (hX : 0 < X) (lo : ∀ d ∈ D, X ≤ (d : ℝ)) (h : FactorsThrough D M t) :
    mass D ≤ (M.card : ℝ) * t / X := by
  apply (mass_le_card_div hX lo).trans
  apply div_le_div_of_nonneg_right _ hX.le
  exact_mod_cast card_le_mul_nat (fun d hd => Nat.cast_pos.mp (hX.trans_le (lo d hd))) h

variable {ι : Type*} {P G : ι → Type*} (b : (i : ι) → Box (P i) (G i))
    (I : Finset ι) (bad : ℕ → Prop)

/-- Retain whole tags, testing only the frozen integer. No decidability assumption
on the arithmetic predicate is necessary. -/
noncomputable def cleanTags : Finset ι := by classical exact I.filter fun i => ¬ bad (b i).m

@[simp] theorem mem_cleanTags {i : ι} : i ∈ cleanTags b I bad ↔ i ∈ I ∧ ¬ bad (b i).m := by
  classical exact mem_filter

theorem cleanTags_subset : cleanTags b I bad ⊆ I := fun _ hi => ((mem_cleanTags ..).mp hi).1

@[simp] theorem mem_sdiff_cleanTags [DecidableEq ι] {i : ι} :
    i ∈ I \ cleanTags b I bad ↔ i ∈ I ∧ bad (b i).m := by
  classical
  simp only [mem_sdiff, mem_cleanTags]
  tauto

/-- A superset is enough.  Even a dirty tag need not be covered if it has no parents. -/
abbrev PrefixCover (badPrefix : Finset ℕ) : Prop :=
  ∀ i ∈ I, bad (b i).m → (b i).parents.Nonempty → (b i).m ∈ badPrefix

/-- The parent form of the cofactor hypothesis, only on dirty boxes. -/
abbrev FactorBound (T : ℝ) : Prop :=
  ∀ i ∈ I, bad (b i).m → ∀ d ∈ (b i).parents,
    ∃ v : ℕ, (v : ℝ) ≤ T ∧ (b i).m * v = d

/-- `v` is the actual product of the two variable axes. -/
theorem factorBound_of_leaves {T : ℝ}
    (h : ∀ i ∈ I, bad (b i).m → ∀ p ∈ (b i).ps, ∀ g ∈ (b i).gs,
      ((b i).pval p : ℝ) * ((b i).gval g : ℝ) ≤ T) : FactorBound b I bad T := by
  intro i hi hb d hd
  obtain ⟨p, hp, g, hg, rfl⟩ := (b i).mem_parents.mp hd
  exact ⟨(b i).pval p * (b i).gval g, by simpa only [Nat.cast_mul] using h i hi hb p hp g hg,
    (Nat.mul_assoc ..).symm⟩

variable [DecidableEq ι]

/-- Transfer a leafwise lower endpoint to *all* dirty integer parents. -/
theorem lower_of_leaves {X : ℝ}
    (h : ∀ i ∈ I, bad (b i).m → ∀ p ∈ (b i).ps, ∀ g ∈ (b i).gs,
      X ≤ ((b i).parent p g : ℝ)) :
    ∀ d ∈ Family.parents b (I \ cleanTags b I bad), X ≤ (d : ℝ) := by
  intro d hd
  obtain ⟨i, hi, p, hp, g, hg, rfl⟩ := (Family.mem_parents b).mp hd
  obtain ⟨hiI, hb⟩ := (mem_sdiff_cleanTags ..).mp hi
  exact h i hiI hb p hp g hg

variable {badPrefix : Finset ℕ} {T X : ℝ}

theorem dirty_factors (cov : PrefixCover b I bad badPrefix) (fac : FactorBound b I bad T) :
    FactorsThrough (Family.parents b (I \ cleanTags b I bad)) badPrefix ⌊T⌋₊ := by
  intro d hd
  change d ∈ (I \ cleanTags b I bad).biUnion (fun i => (b i).parents) at hd
  obtain ⟨i, hi, hd⟩ := mem_biUnion.mp hd
  obtain ⟨hiI, hb⟩ := (mem_sdiff_cleanTags ..).mp hi
  obtain ⟨v, hv, he⟩ := fac i hiI hb d hd
  exact ⟨(b i).m, cov i hiI hb ⟨d,hd⟩, v, Nat.le_floor hv, he⟩

/-- Sharp natural cardinality version, independent of the reciprocal mass. -/
theorem dirty_card_le (cov : PrefixCover b I bad badPrefix) (fac : FactorBound b I bad T)
    (pos : ∀ d ∈ Family.parents b (I \ cleanTags b I bad), 0 < d) :
    (Family.parents b (I \ cleanTags b I bad)).card ≤ badPrefix.card * ⌊T⌋₊ :=
  card_le_mul_nat pos (dirty_factors b I bad cov fac)

/-- The sharper bound; in particular no nonnegativity assumption on `T` is needed. -/
theorem dirty_mass_le_floor (cov : PrefixCover b I bad badPrefix) (fac : FactorBound b I bad T)
    (hX : 0 < X) (lo : ∀ d ∈ Family.parents b (I \ cleanTags b I bad), X ≤ (d : ℝ)) :
    mass (Family.parents b (I \ cleanTags b I bad)) ≤ (badPrefix.card : ℝ) * ⌊T⌋₊ / X :=
  mass_le_mul_nat hX lo (dirty_factors b I bad cov fac)

/-- The literal `floor(T) + 1` deletion allowance. -/
theorem dirty_mass_le_floor_add_one (cov : PrefixCover b I bad badPrefix) (fac : FactorBound b I bad T)
    (hX : 0 < X) (lo : ∀ d ∈ Family.parents b (I \ cleanTags b I bad), X ≤ (d : ℝ)) :
    mass (Family.parents b (I \ cleanTags b I bad)) ≤ (badPrefix.card : ℝ) * ((⌊T⌋₊ : ℝ) + 1) / X :=
  (dirty_mass_le_floor b I bad cov fac hX lo).trans <| div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)) hX.le

/-- Unrounded cofactor bound for use with real scale estimates. -/
theorem dirty_mass_le_real (cov : PrefixCover b I bad badPrefix) (fac : FactorBound b I bad T)
    (hX : 0 < X) (lo : ∀ d ∈ Family.parents b (I \ cleanTags b I bad), X ≤ (d : ℝ))
    (hT : 0 ≤ T) :
    mass (Family.parents b (I \ cleanTags b I bad)) ≤ (badPrefix.card : ℝ) * T / X :=
  (dirty_mass_le_floor b I bad cov fac hX lo).trans <| div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.floor_le hT) (Nat.cast_nonneg _)) hX.le

/-- Discharge the exact F185 dirty premise using an external bound `B` for the
prefix count, a pre-deletion mass lower bound `M`, and a scalar margin. `M` need
not equal the full mass. Neither `δ ≤ 1` nor `Apart b I` is needed at this step. -/
theorem dirty_fraction_of_budget {B M δ : ℝ}
    (cov : PrefixCover b I bad badPrefix) (fac : FactorBound b I bad T)
    (hX : 0 < X) (lo : ∀ d ∈ Family.parents b (I \ cleanTags b I bad), X ≤ (d : ℝ))
    (hT : 0 ≤ T) (hB : (badPrefix.card : ℝ) ≤ B) (margin : B * T / X ≤ δ * M)
    (hδ : 0 ≤ δ) (all : M ≤ mass (Family.parents b I)) :
    mass (Family.parents b (I \ cleanTags b I bad)) ≤ δ * mass (Family.parents b I) := calc
  _ ≤ (badPrefix.card : ℝ) * T / X := dirty_mass_le_real b I bad cov fac hX lo hT
  _ ≤ B * T / X := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB hT) hX.le
  _ ≤ δ * M := margin
  _ ≤ _ := mul_le_mul_of_nonneg_left all hδ

end Erdos970.DirtyFamily6
