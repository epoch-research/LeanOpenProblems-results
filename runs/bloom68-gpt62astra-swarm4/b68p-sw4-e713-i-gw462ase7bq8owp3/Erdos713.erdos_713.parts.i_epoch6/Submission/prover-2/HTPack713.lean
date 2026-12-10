import Submission.HTConsensus713

/-! # Packing near-twin balls

At radius `r = u*D/10`, take a maximal family of good centers at pairwise
neighborhood distance strictly greater than `2*r`. Assign the union of their
doubled balls by nearest center, breaking ties consistently. Each inner ball
(including its labels outside the good set) is assigned to its own center.
-/

namespace HT713

open Finset
open scoped Classical

/-- Size estimates on the two balls at every good label yield almost-equal,
small-diameter, disjoint parts covering at least a `1-u` fraction of the labels.
No nonemptiness assumption on the vertex type or the good set is needed. -/
theorem exists_packing_of_balls {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ)
    (T : Finset V) {D u : ℝ} (hD : 0 < D) (hu : 0 < u) (_hu' : u < 1)
    (hT : (1 - u) * (Fintype.card V : ℝ) ≤ T.card)
    (hballs : ∀ y ∈ T, (1 - u) * (s : ℝ) ≤ (ball G (u * D / 10) y).card ∧
      ((ball G (2 * (u * D / 10)) y).card : ℝ) ≤ (1 + u) * s) :
    ∃ (I : Finset V) (part : ↥I → Finset V),
      (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧
      (∀ i, (1 - u) * (s : ℝ) ≤ (part i).card ∧ ((part i).card : ℝ) ≤ (1 + u) * s) ∧
      (1 - u) * (Fintype.card V : ℝ) ≤ (univ.biUnion part).card ∧
      ∀ i, ∀ x ∈ part i, ∀ z ∈ part i, nbDist G x z ≤ u * D := by
  let r := u * D / 10
  have hr : 0 ≤ r := by dsimp [r]; positivity
  let sep (J : Finset V) := (J : Set V).Pairwise fun i j => 2 * r < nbDist G i j
  let candidates := T.powerset.filter sep
  have hempty : (∅ : Finset V) ∈ candidates := by simp [candidates, sep]
  obtain ⟨I, hI, hmax⟩ := candidates.exists_max_image Finset.card ⟨∅, hempty⟩
  have hIT : I ⊆ T := mem_powerset.mp (mem_filter.mp hI).1
  have hsep : sep I := (mem_filter.mp hI).2
  -- If no doubled ball covers x, adjoining x strictly improves the packing.
  have hcover (x : V) (hx : x ∈ T) : ∃ i : ↥I, x ∈ ball G (2 * r) i := by
    by_contra hn
    have hfar (j : V) (hj : j ∈ I) : 2 * r < nbDist G j x :=
      lt_of_not_ge fun h => hn ⟨⟨j, hj⟩, (mem_ball G).mpr h⟩
    have hxI : x ∉ I := by
      intro hxI
      have h := hfar x hxI
      rw [nbDist_self] at h
      linarith only [hr, h]
    have hins : insert x I ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hIT), ?_⟩
      simp only [sep, coe_insert, Set.pairwise_insert]
      exact ⟨hsep, fun j hj _ => ⟨nbDist_comm G j x ▸ hfar j hj, hfar j hj⟩⟩
    have himprove := hmax _ hins
    rw [card_insert_of_notMem hxI] at himprove
    exact Nat.not_succ_le_self _ himprove
  -- Choose once per label, not once per part. On an empty index set the
  -- fallback value is never used in any part.
  have nearest (x : V) : ∃ a : V, ∀ i ∈ I,
      a ∈ I ∧ nbDist G a x ≤ nbDist G i x := by
    by_cases h : I.Nonempty
    · obtain ⟨a, ha, hm⟩ := I.exists_min_image (fun i => nbDist G i x) h
      exact ⟨a, fun i hi => ⟨ha, hm i hi⟩⟩
    · exact ⟨x, fun i hi => (h ⟨i, hi⟩).elim⟩
  choose owner howner using nearest
  let part (i : ↥I) := (ball G (2 * r) i).filter fun x => owner x = i.val
  have houter (i : ↥I) : part i ⊆ ball G (2 * r) i := filter_subset _ _
  have hinner (i : ↥I) : ball G r i ⊆ part i := by
    intro x hx
    have hix := (mem_ball G).mp hx
    refine mem_filter.mpr ⟨(mem_ball G).mpr (hix.trans (by linarith only [hr])), ?_⟩
    by_contra hne
    obtain ⟨ho, hm⟩ := howner x i i.property
    have hgt := hsep ho i.property hne
    have ht := nbDist_triangle G (owner x) x i
    rw [nbDist_comm G x i] at ht
    linarith only [hgt, ht, hix, hm]
  have hcovered : T ⊆ univ.biUnion part := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    obtain ⟨ho, hm⟩ := howner x i i.property
    exact mem_biUnion.mpr ⟨⟨owner x, ho⟩, mem_univ _,
      mem_filter.mpr ⟨(mem_ball G).mpr (hm.trans ((mem_ball G).mp hi)), rfl⟩⟩
  refine ⟨I, part, ?_, ?_, hT.trans (Nat.cast_le.mpr (card_le_card hcovered)), ?_⟩
  · intro i j hne
    exact Finset.disjoint_left.mpr fun _ hx hz =>
      hne (Subtype.ext ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hz).2))
  · intro i
    obtain ⟨hl, hh⟩ := hballs i (hIT i.property)
    exact ⟨hl.trans (Nat.cast_le.mpr (card_le_card (hinner i))),
      (Nat.cast_le.mpr (card_le_card (houter i))).trans hh⟩
  · intro i x hx z hz
    have hx' := (mem_ball G).mp (houter i hx)
    have hz' := (mem_ball G).mp (houter i hz)
    rw [nbDist_comm G (↑i) x] at hx'
    calc
      nbDist G x z ≤ 2 * r + 2 * r := (nbDist_triangle G x i z).trans (add_le_add hx' hz')
      _ ≤ u * D := by dsimp [r]; linarith only [mul_pos hu hD]

end HT713
