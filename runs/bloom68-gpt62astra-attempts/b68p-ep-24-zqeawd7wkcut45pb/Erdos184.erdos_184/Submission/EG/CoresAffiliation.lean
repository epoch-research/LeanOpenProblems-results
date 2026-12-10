import Submission.EG.CoresEnlarge

/-! # High-contact test and simultaneous promotion

`Affiliation` records **one** old witnessing core per exterior vertex. The
choices can be retained at a stopping test and reused on another graph whose
old supplies and old attachment lists obey the requisite lower bounds.
-/

namespace EG.Cores

open scoped Classical in
/-- Exterior vertices meeting the threshold in at least one *individual* core. -/
noncomputable def high (S : VSet) (E : Edges) (C : Finset VSet) (d : ℝ) : VSet :=
  (S \ support C).filter fun x => ∃ A ∈ C, d ≤ ((nbr E x A).card : ℝ)

/-- The rest of the exterior. -/
noncomputable def low (S : VSet) (E : Edges) (C : Finset VSet) (d : ℝ) : VSet :=
  (S \ support C) \ high S E C d

@[simp] theorem mem_high {S E C d x} : x ∈ high S E C d ↔
    x ∈ S \ support C ∧ ∃ A ∈ C, d ≤ ((nbr E x A).card : ℝ) := by classical simp only [high, Finset.mem_filter]

theorem high_exterior (S E C d) : high S E C d ⊆ S \ support C := Finset.filter_subset ..

theorem high_union_low (S E C d) : high S E C d ∪ low S E C d = S \ support C :=
  Finset.union_sdiff_of_subset (high_exterior ..)

theorem low_degree {S E C d x A} (hx : x ∈ low S E C d) (ha : A ∈ C) :
    ((nbr E x A).card : ℝ) < d := by
  obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
  exact lt_of_not_ge fun h => hn (mem_high.mpr ⟨hx, A, ha, h⟩)

/-- `f x` is the saved receiving core of `x`. Values off `H` do not matter. -/
structure Affiliation (S : VSet) (E : Edges) (C : Finset VSet) (H : VSet) (d : ℝ)
    (f : ℕ → VSet) : Prop where
  exterior : H ⊆ S \ support C
  witness : ∀ x ∈ H, f x ∈ C ∧ d ≤ ((nbr E x (f x)).card : ℝ)

theorem exists_affiliation {S E C H d} (hout : H ⊆ S \ support C)
    (h : ∀ x ∈ H, ∃ A ∈ C, d ≤ ((nbr E x A).card : ℝ)) :
    ∃ f, Affiliation S E C H d f := by
  classical
  refine ⟨fun x => if hx : x ∈ H then (h x hx).choose else ∅, hout, ?_⟩
  intro x hx
  simpa only [dif_pos hx] using (h x hx).choose_spec

theorem high_affiliation (S E C d) : ∃ f, Affiliation S E C (high S E C d) d f :=
  exists_affiliation (high_exterior ..) (fun _ hx => (mem_high.mp hx).2)

/-- Keep the very same affiliation after changing supplies, provided that
its attachment lists in the new graph still meet the new threshold. -/
theorem Affiliation.transfer {S E C H d f} (a : Affiliation S E C H d f) {J : Edges} {d' : ℝ}
    (hn : ∀ x ∈ H, d' ≤ ((nbr J x (f x)).card : ℝ)) : Affiliation S J C H d' f :=
  ⟨a.exterior, fun x hx => ⟨(a.witness x hx).1, hn x hx⟩⟩

theorem Family.with_expansion {S E C h} (hc : Family S E h C) {J : Edges} {g : ℝ}
    (he : ∀ A ∈ C, Expands J A g) : Family S J g C := { hc with expands := he }

theorem Family.on_support {S E C h} (hc : Family S E h C) : Family (support C) E h C :=
  { hc with sub := fun _ hA => subset_support hA }

/-- One enlarged core, using just the fiber of its saved assignment. -/
def attached (H : VSet) (f : ℕ → VSet) (A : VSet) : VSet := A ∪ H.filter (fun x => f x = A)

/-- Enlarge all cores simultaneously. -/
def promoted (C : Finset VSet) (H : VSet) (f : ℕ → VSet) : Finset VSet := C.image (attached H f)

@[simp] theorem mem_attached {H f A x} : x ∈ attached H f A ↔ x ∈ A ∨ x ∈ H ∧ f x = A := by
  simp [attached]

theorem Affiliation.support_promoted {S E C H d f} (a : Affiliation S E C H d f) :
    support (promoted C H f) = support C ∪ H := by
  ext x
  constructor
  · intro hx
    obtain ⟨B, hB, hx⟩ := mem_support.mp hx
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    rcases mem_attached.mp hx with hx | ⟨hx, _⟩
    · exact Finset.mem_union_left _ (subset_support hA hx)
    · exact Finset.mem_union_right _ hx
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨A, hA, hx⟩ := mem_support.mp hx
      exact mem_support.mpr ⟨_, Finset.mem_image_of_mem _ hA, mem_attached.mpr (.inl hx)⟩
    · exact mem_support.mpr ⟨_, Finset.mem_image_of_mem _ (a.witness x hx).1, mem_attached.mpr (.inr ⟨hx, rfl⟩)⟩

theorem Affiliation.disjoint_support {S E C H d f} (a : Affiliation S E C H d f) : Disjoint (support C) H :=
  Finset.disjoint_sdiff.mono_right a.exterior

theorem Affiliation.card_support_promoted {S E C H d f} (a : Affiliation S E C H d f) :
    (support (promoted C H f)).card = (support C).card + H.card := by
  rw [a.support_promoted, Finset.card_union_of_disjoint a.disjoint_support]

private theorem Affiliation.disj_parts {S E C H d f h} (a : Affiliation S E C H d f)
    (hc : Family S E h C) {A B : VSet} (ha : A ∈ C) (hb : B ∈ C) (hn : A ≠ B) :
    Disjoint (attached H f A) (attached H f B) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases mem_attached.mp hx with hx | ⟨hx, hfx⟩ <;> rcases mem_attached.mp hy with hy | ⟨hy, hfy⟩
  · exact Finset.disjoint_left.mp (hc.disj ha hb hn) hx hy
  · exact Finset.disjoint_left.mp a.disjoint_support (subset_support ha hx) hy
  · exact Finset.disjoint_left.mp a.disjoint_support (subset_support hb hy) hx
  · exact hn (hfx.symm.trans hfy)

/-- No cores merge or disappear. -/
theorem Affiliation.card_promoted {S E C H d f h} (a : Affiliation S E C H d f)
    (hc : Family S E h C) : (promoted C H f).card = C.card := by
  apply Finset.card_image_of_injOn
  intro A ha B hb heq
  by_contra hn
  obtain ⟨x, hx⟩ := Finset.card_pos.mp ((by decide : 0 < 2).trans_le (hc.two_le A ha))
  have hxA : x ∈ attached H f A := mem_attached.mpr (.inl hx)
  exact Finset.disjoint_left.mp (a.disj_parts hc ha hb hn) hxA (heq ▸ hxA)

/-- The promoted family is disjoint and expands at the enlargement rate. -/
theorem Affiliation.promoted_family {S E C H d f g s} (a : Affiliation S E C H d f)
    (hc : Family S E g C) (hs : 0 < s) (hS : (S.card : ℝ) ≤ s)
    (hg : 0 ≤ g) (hgs : g ≤ s/2) (hd : 0 ≤ d) (hds : d ≤ s) :
    Family S E (g*d/(2*s)) (promoted C H f) := by
  have hsub {A} (ha : A ∈ C) : attached H f A ⊆ S := by
    intro x hx
    exact (mem_attached.mp hx).elim (fun h => hc.sub _ ha h) (fun h => (Finset.mem_sdiff.mp (a.exterior h.1)).1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    exact hsub hA
  · intro B hB B' hB' hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hB'
    exact a.disj_parts hc hA hA' (fun h => hne (congrArg _ h))
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    exact (hc.two_le _ hA).trans (Finset.card_le_card Finset.subset_union_left)
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    apply enlarge hs hg hgs hd hds ((by exact_mod_cast Finset.card_le_card (hsub hA) :
      ((attached H f A).card : ℝ) ≤ S.card).trans hS) (hc.expands A hA)
    intro x hx
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
    exact he ▸ (a.witness x hx).2

end EG.Cores
