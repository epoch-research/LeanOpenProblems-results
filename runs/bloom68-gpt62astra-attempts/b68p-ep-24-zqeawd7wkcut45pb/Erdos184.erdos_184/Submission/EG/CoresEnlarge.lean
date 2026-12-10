import Submission.EG.CoresBasic

/-! # Enlargement by attachments

Only old interior edges and edges *from a new vertex to the old set* are
used. No balancing or disjointness of the individual neighbor lists is needed.
-/

namespace EG.Cores

/-- Orient a cut so that `U` contains a minority of the old vertices. It
need *not* be the smaller side of the full cut. -/
private theorem minority_cut {E : Edges} {A T U W : VSet} {s g d : ℝ}
    (hs : 0 < s) (hg : 0 ≤ g) (hgs : g ≤ s / 2) (hd : 0 ≤ d) (hds : d ≤ s)
    (ht : (T.card : ℝ) ≤ s) (ha : A ⊆ T) (hexp : Expands E A g)
    (hn : ∀ x ∈ T \ A, d ≤ ((nbr E x A).card : ℝ))
    (hu : U ∪ W = T) (hdj : Disjoint U W) (hm : (A ∩ U).card ≤ (A ∩ W).card) :
    g * d / (2*s) * (min U.card W.card : ℕ) ≤ (cross E U W : ℝ) := by
  let u : ℝ := (min U.card W.card : ℕ)
  let z : ℝ := (A ∩ U).card
  change g*d/(2*s)*u ≤ _
  have hU : U ⊆ T := hu ▸ Finset.subset_union_left
  have hAW : A ⊆ U ∪ W := hu.symm ▸ ha
  have hcomp : A \ (A ∩ U) = A ∩ W := by
    rw [Finset.sdiff_inter_self_left]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun ⟨hx, hnot⟩ => ⟨hx, (Finset.mem_union.mp (hAW hx)).resolve_left hnot⟩,
      fun ⟨hx, hw⟩ => ⟨hx, fun h => Finset.disjoint_left.mp hdj h hw⟩⟩
  have hold : g*z ≤ (cross E U W : ℝ) := by
    have h := hexp (A ∩ U) Finset.inter_subset_left
    rw [hcomp, min_eq_left hm] at h
    exact h.trans (by
      exact_mod_cast cross_mono (E := E) (Finset.inter_subset_right (s₁ := A)) (Finset.inter_subset_right (s₁ := A)))
  by_cases hz : d*u/(2*s) ≤ z
  · calc
      _ = g*(d*u/(2*s)) := by ring
      _ ≤ g*z := mul_le_mul_of_nonneg_left hz hg
      _ ≤ _ := hold
  have hu0 : 0 ≤ u := Nat.cast_nonneg _
  have huU : u ≤ U.card := by dsimp only [u]; exact_mod_cast min_le_left U.card W.card
  have hus : u ≤ s := huU.trans ((by exact_mod_cast Finset.card_le_card hU : (U.card : ℝ) ≤ T.card).trans ht)
  have hs2 : 0 < 2*s := by positivity
  have hzu : z ≤ u/2 := (le_of_lt (lt_of_not_ge hz)).trans ((div_le_iff₀ hs2).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hds hu0]))
  have hzd : z ≤ d/2 := (le_of_lt (lt_of_not_ge hz)).trans ((div_le_iff₀ hs2).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hus hd]))
  have hnew : u/2 ≤ ((U \ A).card : ℝ) := by
    have heq := Finset.card_sdiff_add_card_inter U A
    rw [Finset.inter_comm U A] at heq
    have : ((U \ A).card : ℝ) + z = U.card := by dsimp only [z]; exact_mod_cast heq
    linarith
  have heach (x : ℕ) (hx : x ∈ U \ A) : d/2 ≤ ((nbr E x W).card : ℝ) := by
    obtain ⟨hxu, hxa⟩ := Finset.mem_sdiff.mp hx
    have hxdeg := hn x (Finset.mem_sdiff.mpr ⟨hU hxu, hxa⟩)
    have hsub : nbr E x A ⊆ (A ∩ U) ∪ nbr E x W := by
      intro y hy
      obtain ⟨hya, he⟩ := Finset.mem_filter.mp hy
      rcases Finset.mem_union.mp (hAW hya) with hyu | hyw
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hya, hyu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyw, he⟩)
    have : ((nbr E x A).card : ℝ) ≤ z + (nbr E x W).card := by
      dsimp only [z]
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
    linarith
  have hrate : g*d/(2*s) ≤ d/4 := (div_le_iff₀ hs2).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hgs hd])
  calc
    _ ≤ d/4*u := mul_le_mul_of_nonneg_right hrate hu0
    _ = u/2*(d/2) := by ring
    _ ≤ ((U \ A).card : ℝ) * (d/2) := mul_le_mul_of_nonneg_right hnew (by positivity)
    _ = ∑ _ ∈ U \ A, d/2 := by simp
    _ ≤ ∑ x ∈ U \ A, ((nbr E x W).card : ℝ) := Finset.sum_le_sum heach
    _ = (cross E (U \ A) W : ℝ) := by simp [cross]
    _ ≤ _ := by exact_mod_cast cross_mono (E := E) (Finset.sdiff_subset (t := A)) (Finset.Subset.refl W)

/-- Adding to `A` any vertices with at least `d` old neighbors gives expansion
`g*d/(2*s)` on `T`, where `s` is any positive upper bound on its order.
The graph need not be supported on `T`. -/
theorem enlarge_to {E : Edges} {A T : VSet} {s g d : ℝ}
    (hs : 0 < s) (hg : 0 ≤ g) (hgs : g ≤ s / 2) (hd : 0 ≤ d) (hds : d ≤ s)
    (ht : (T.card : ℝ) ≤ s) (ha : A ⊆ T) (hexp : Expands E A g)
    (hn : ∀ x ∈ T \ A, d ≤ ((nbr E x A).card : ℝ)) : Expands E T (g*d/(2*s)) := by
  intro X hX
  let Y := T \ X
  have hu : X ∪ Y = T := Finset.union_sdiff_of_subset hX
  rcases le_total (A ∩ X).card (A ∩ Y).card with h | h
  · exact minority_cut hs hg hgs hd hds ht ha hexp hn hu Finset.disjoint_sdiff h
  · rw [cross_comm, min_comm]
    exact minority_cut hs hg hgs hd hds ht ha hexp hn ((Finset.union_comm Y X).trans hu) Finset.sdiff_disjoint h

/-- Union form of `enlarge_to`. In particular this applies to a disjoint set
of additions; no assumption about edges between added vertices is made. -/
theorem enlarge {E : Edges} {A B : VSet} {s g d : ℝ}
    (hs : 0 < s) (hg : 0 ≤ g) (hgs : g ≤ s / 2) (hd : 0 ≤ d) (hds : d ≤ s)
    (ht : ((A ∪ B).card : ℝ) ≤ s) (hexp : Expands E A g)
    (hn : ∀ x ∈ B, d ≤ ((nbr E x A).card : ℝ)) : Expands E (A ∪ B) (g*d/(2*s)) :=
  enlarge_to hs hg hgs hd hds ht Finset.subset_union_left hexp fun x hx =>
    hn x ((Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left (Finset.mem_sdiff.mp hx).2)

end EG.Cores
