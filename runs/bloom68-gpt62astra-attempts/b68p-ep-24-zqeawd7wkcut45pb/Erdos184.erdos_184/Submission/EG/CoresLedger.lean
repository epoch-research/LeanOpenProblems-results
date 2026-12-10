import Submission.EG.CoresAffiliation

/-! # Edge accounting at a stopping test

The shell uses all edges of the exterior graph (including high-high edges)
and all low-to-core edges. Any used supply `U` is paid with the shell, and
*all* remaining interior and high-to-core edges go to cleanup.
-/

namespace EG.Cores

@[simp] theorem mem_between_mk {E : Edges} {X Y : VSet} {x y : ℕ} :
    s(x,y) ∈ between E X Y ↔ s(x,y) ∈ E ∧ ((x ∈ X ∧ y ∈ Y) ∨ (y ∈ X ∧ x ∈ Y)) := by
  constructor
  · intro h
    obtain ⟨a, ha, hbi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨b, hbn, heq⟩ := Finset.mem_image.mp hbi
    obtain ⟨hb, he⟩ := Finset.mem_filter.mp hbn
    refine ⟨heq ▸ he, ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨ha, hb⟩
    · exact .inr ⟨ha, hb⟩
  · rintro ⟨he, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · exact mem_between he hx hy
    · rw [Sym2.eq_swap (a := x)] at he ⊢
      exact mem_between he hy hx

/-- Edges entering compression before using any supply. -/
noncomputable def shell (E : Edges) (S A H : VSet) : Edges :=
  inside E (S \ A) ∪ between E ((S \ A) \ H) A

/-- Residual graph on `A ∪ H` after compression consumes supply `U`. -/
noncomputable def cleanup (E : Edges) (A H : VSet) (U : Edges) : Edges :=
  (inside E A \ U) ∪ between E H A

/-- In the small-union branch, one may treat each individual interior
separately and keep the whole sparse remainder. This identity counts edges
with multiplicity, in the convention used by `Cover`. -/
theorem Family.partition_edges {S E h C} (hc : Family S E h C) :
    (remainder E C).val + C.val.bind (fun B => (inside E B).val) = E.val := by
  classical
  have hdi : (C : Set VSet).PairwiseDisjoint (inside E) := by
    intro A ha B hb hn
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact fun hA hB => Finset.disjoint_left.mp (hc.disj ha hb hn) (mem_inside_mk.mp hA).2.1 (mem_inside_mk.mp hB).2.1
  have hbind : C.val.bind (fun B => (inside E B).val) = (interiors E C).val :=
    congrArg Finset.val (Finset.disjiUnion_eq_biUnion C (inside E) hdi)
  rw [hbind]
  exact tsub_add_cancel_of_le (Finset.val_le_iff.mpr (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset ..)))

theorem interiors_subset_inside_support (E : Edges) (C : Finset VSet) : interiors E C ⊆ inside E (support C) := by
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro h
    obtain ⟨A, ha, he⟩ := mem_interiors.mp h
    obtain ⟨he, hx, hy⟩ := mem_inside_mk.mp he
    exact mem_inside_mk.mpr ⟨he, subset_support ha hx, subset_support ha hy⟩

/-- The initial sparse bound applies to the whole shell, with no multiplier
for the number of promotions, even when both shell endpoints were originally
outside the initial union. -/
theorem shell_subset_remainder {C₀ : Finset VSet} {E : Edges} {S A H : VSet}
    (hin : support C₀ ⊆ A) : shell E S A H ⊆ remainder E C₀ := by
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro h
    rcases Finset.mem_union.mp h with hi | hb
    · obtain ⟨he, hx, _⟩ := mem_inside_mk.mp hi
      exact mem_remainder_of_notMem_support he (fun h => (Finset.mem_sdiff.mp hx).2 (hin h))
    · obtain ⟨he, ⟨hx, _⟩ | ⟨hy, _⟩⟩ := mem_between_mk.mp hb
      · exact mem_remainder_of_notMem_support he (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 (hin h))
      · rw [Sym2.eq_swap (a := x)] at he ⊢
        exact mem_remainder_of_notMem_support he (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 (hin h))

/-- Disjoint, exhaustive allocation of the original edges, for any choice
of used interior supply. `H` need only be exterior; in particular it can be
exactly `high S E C d` with `A = support C`. -/
theorem allocation {S A H : VSet} {E U : Edges} (hg : On S E)
    (hH : H ⊆ S \ A) (hU : U ⊆ inside E A) :
    Disjoint (shell E S A H ∪ U) (cleanup E A H U) ∧
    (shell E S A H ∪ U) ∪ cleanup E A H U = E := by
  have pointwise (x y : ℕ) :
      ¬ (s(x,y) ∈ shell E S A H ∪ U ∧ s(x,y) ∈ cleanup E A H U) ∧
      (s(x,y) ∈ (shell E S A H ∪ U) ∪ cleanup E A H U ↔ s(x,y) ∈ E) := by
    have hx := fun h : x ∈ H => Finset.mem_sdiff.mp (hH h)
    have hy := fun h : y ∈ H => Finset.mem_sdiff.mp (hH h)
    have hu := fun h : s(x,y) ∈ U => mem_inside_mk.mp (hU h)
    have hs := fun h : s(x,y) ∈ E => hg h
    simp only [shell, cleanup, Finset.mem_union, Finset.mem_sdiff, mem_inside_mk, mem_between_mk]
    by_cases he : s(x,y) ∈ E <;> by_cases hxa : x ∈ A <;> by_cases hya : y ∈ A <;>
      simp_all <;> tauto
  constructor
  · apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with | _ x y => exact fun h h' => (pointwise x y).1 ⟨h, h'⟩
  · ext e
    induction e using Sym2.inductionOn with | _ x y => exact (pointwise x y).2

/-- Version of `allocation` for a supply in individual cores, using the
multiset equality required by the edge-partition API. -/
theorem allocation_val {S H : VSet} {C : Finset VSet} {E U : Edges} (hg : On S E)
    (hH : H ⊆ S \ support C) (hU : U ⊆ interiors E C) :
    (shell E S (support C) H ∪ U).val + (cleanup E (support C) H U).val = E.val := by
  obtain ⟨hd, he⟩ := allocation hg hH (hU.trans (interiors_subset_inside_support ..))
  exact congrArg Finset.val ((Finset.disjUnion_eq_union _ _ hd).trans he)

theorem cleanup_on {S A H : VSet} {E U : Edges} (hg : On S E) : On (A ∪ H) (cleanup E A H U) := by
  intro x y h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨he, hx, hy⟩ := mem_inside_mk.mp (Finset.mem_sdiff.mp h).1
    exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_left _ hy, (hg he).2.2⟩
  · obtain ⟨he, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ := mem_between_mk.mp h
    · exact ⟨Finset.mem_union_right _ hx, Finset.mem_union_left _ hy, (hg he).2.2⟩
    · exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_right _ hy, (hg he).2.2⟩

/-- Every old neighbor list of an affiliated vertex is intact in cleanup. -/
theorem cleanup_nbr {E U : Edges} {A H B : VSet} {x : ℕ} (hx : x ∈ H) (hb : B ⊆ A) :
    nbr (cleanup E A H U) x B = nbr E x B := by
  ext y
  simp only [nbr, Finset.mem_filter, cleanup, Finset.mem_union, Finset.mem_sdiff, mem_inside_mk, mem_between_mk]
  constructor
  · rintro ⟨hy, ⟨⟨he, _⟩, _⟩ | ⟨he, _⟩⟩ <;> exact ⟨hy, he⟩
  · rintro ⟨hy, he⟩
    exact ⟨hy, .inr ⟨he, .inl ⟨hx, hb hy⟩⟩⟩

/-- Expansion only depends on the supply inside the specified set. -/
theorem expands_of_local_edges {E F : Edges} {B : VSet} {h : ℝ} (he : Expands E B h)
    (hf : ∀ x ∈ B, ∀ y ∈ B, s(x,y) ∈ E → s(x,y) ∈ F) : Expands F B h := by
  intro X hx
  apply (he X hx).trans
  exact_mod_cast Finset.sum_le_sum (fun x hX => Finset.card_le_card (show nbr E x (B \ X) ⊆ nbr F x (B \ X) by
    intro y hy
    obtain ⟨hy, he⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy, hf x (hx hX) y (Finset.mem_sdiff.mp hy).1 he⟩))

/-- The induced subgraphs themselves are valid simple expanding supplies. -/
theorem Family.interior_supplies {S E C h} (hc : Family S E h C) (hg : On S E) {A : VSet} (ha : A ∈ C) :
    On A (inside E A) ∧ Expands (inside E A) A h := by
  constructor
  · intro x y he
    obtain ⟨he, hx, hy⟩ := mem_inside_mk.mp he
    exact ⟨hx, hy, (hg he).2.2⟩
  · exact expands_of_local_edges (hc.expands A ha) (fun _ hx _ hy he => mem_inside_mk.mpr ⟨he, hx, hy⟩)

/-- After the lift, saved affiliations give a partition of the cleanup graph
with expansion from the *remaining* individual supplies. No high-high edge
is needed. `U` can depend on the lifted partition. -/
theorem Affiliation.cleanup_family {S E C H d f g g' s U} (a : Affiliation S E C H d f)
    (hc : Family S E g C) (hs : 0 < s) (hS : (S.card : ℝ) ≤ s)
    (hg : 0 ≤ g') (hgs : g' ≤ s/2) (hd : 0 ≤ d) (hds : d ≤ s)
    (hrem : ∀ B ∈ C, Expands (inside E B \ U) B g') :
    Family (support C ∪ H) (cleanup E (support C) H U) (g'*d/(2*s)) (promoted C H f) := by
  let J := cleanup E (support C) H U
  have hJ : Family S J g' C := hc.with_expansion (fun B hB => expands_of_local_edges (hrem B hB) (by
    intro x hx y hy he
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem_inside_mk.mpr ⟨(mem_inside_mk.mp he).1,
      subset_support hB hx, subset_support hB hy⟩, hn⟩)))
  have haJ : Affiliation S J C H d f := a.transfer (by
    intro x hx
    rw [show nbr J x (f x) = nbr E x (f x) from cleanup_nbr hx (subset_support (a.witness x hx).1)]
    exact (a.witness x hx).2)
  rw [← a.support_promoted]
  exact (haJ.promoted_family hJ hs hS hg hgs hd hds).on_support

end EG.Cores
