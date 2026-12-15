import Submission.FourExceptions

/-!
# An order-free eight-point bound

Double-count four-target sets and equicentres of their triples. No cyclic
ordering or propositional certificate is required.
-/

open EuclideanGeometry
open scoped EuclideanGeometry
open Erdos97.Portable.Equicentres Erdos97.Portable.ThreeCentres Erdos97.Portable.FourExceptions

namespace Erdos97.Portable.EightPoints

/-- If a four-set has a common equicentre, it has at most one equicentre
among ambient vertices of any of its three-subsets. -/
theorem cocentred_four_centres_card_le_one {A S : Finset ℝ²} {p : ℝ²}
    (hpS : EquicenterOn p S) :
    (centresOfThree A S).card ≤ 1 := by
  classical
  have hone (q : ℝ²) (hq : q ∈ centresOfThree A S) : q = p := by
    change q ∈ A.filter _ at hq
    obtain ⟨_, T, hT, hqT⟩ := Finset.mem_filter.mp hq
    obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hT
    rcases hpS with ⟨ρ, hp⟩
    have hpT : EquicenterOn p T := ⟨ρ, fun x hx ↦ hp x (hTS hx)⟩
    exact equicenter_unique (by omega) hqT hpT
  apply Finset.card_le_one.mpr
  intro q hq r hr
  exact (hone q hq).trans (hone r hr).symm

/-- Select exactly four targets at a common positive distance. -/
theorem four_witness_subset {A : Finset ℝ²} {p : ℝ²}
    (h : HasNEquidistantPointsAt 4 A p) :
    ∃ S ∈ A.powersetCard 4, EquicenterOn p S := by
  classical
  obtain ⟨ρ, _, hcard⟩ := h
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨?_, hScard⟩, ⟨ρ, ?_⟩⟩
  · intro x hx
    exact (Finset.mem_filter.mp (hSsub hx)).1
  · intro x hx
    exact (Finset.mem_filter.mp (hSsub hx)).2

noncomputable def quadruplesSeen (A : Finset ℝ²) (p : ℝ²) : Finset (Finset ℝ²) := by
  classical
  exact (A.powersetCard 4).filter
    (fun Q ↦ ∃ T ∈ Q.powersetCard 3, EquicenterOn p T)

/-- One common equicentre of a four-subset `S` is an equicentre of three
points of at least `1 + 4|A\S|` distinct four-subsets of `A`. -/
theorem quadruples_containing_three_lower {A S : Finset ℝ²} {p : ℝ²}
    (hSA : S ⊆ A) (hS : S.card = 4) (hpS : EquicenterOn p S) :
    1 + 4 * (A \ S).card ≤ (quadruplesSeen A p).card := by
  classical
  change 1 + 4 * (A \ S).card ≤
      ((A.powersetCard 4).filter
        (fun Q ↦ ∃ T ∈ Q.powersetCard 3, EquicenterOn p T)).card
  let E := A \ S
  let P := S.product E
  let swap (t : ℝ² × ℝ²) : Finset ℝ² := insert t.2 (S.erase t.1)
  let W := P.image swap
  have hinj : Set.InjOn swap (P : Set (ℝ² × ℝ²)) := by
    rintro ⟨s,v⟩ hsv ⟨t,w⟩ htw heq
    have hs : s ∈ S := (Finset.mem_product.mp hsv).1
    have ht : t ∈ S := (Finset.mem_product.mp htw).1
    have hv : v ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hsv).2).2
    have hw : w ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp htw).2).2
    dsimp only [swap] at heq
    have hvQ : v ∈ insert w (S.erase t) := by rw [← heq]; simp
    have hvw : v = w := by
      rcases Finset.mem_insert.mp hvQ with h | h
      · exact h
      · exact (hv (Finset.mem_erase.mp h).2).elim
    have hsnot : s ∉ insert v (S.erase s) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hv (h ▸ hs)
      · exact (Finset.mem_erase.mp h).1 rfl
    rw [heq] at hsnot
    have hst : s = t := by
      by_contra hn
      apply hsnot
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hn, hs⟩))
    exact Prod.ext hst hvw
  have hWcard : W.card = 4 * E.card := by
    dsimp only [W]
    rw [Finset.card_image_iff.mpr hinj]
    change (S.product E).card = 4 * E.card
    calc
      _ = S.card * E.card := Finset.card_product S E
      _ = 4 * E.card := by rw [hS]
  have hSnot : S ∉ W := by
    intro h
    obtain ⟨⟨s,v⟩, hsv, heq⟩ := Finset.mem_image.mp h
    have hv : v ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hsv).2).2
    have hvS : v ∈ S := by rw [← heq]; simp [swap]
    exact hv hvS
  have hext (Q T : Finset ℝ²) (hQA : Q ⊆ A) (hQcard : Q.card = 4)
      (hTQ : T ⊆ Q) (hTS : T ⊆ S) (hTcard : T.card = 3) :
      Q ∈ (A.powersetCard 4).filter
        (fun Q ↦ ∃ T ∈ Q.powersetCard 3, EquicenterOn p T) := by
    rcases hpS with ⟨ρ, hp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hQA, hQcard⟩,
      T, Finset.mem_powersetCard.mpr ⟨hTQ, hTcard⟩, ⟨ρ, fun x hx ↦ hp x (hTS hx)⟩⟩
  have hsub : insert S W ⊆ (A.powersetCard 4).filter
      (fun Q ↦ ∃ T ∈ Q.powersetCard 3, EquicenterOn p T) := by
    intro Q hQ
    rcases Finset.mem_insert.mp hQ with hQeq | hQ
    · subst Q
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      apply hext S (S.erase s) hSA hS (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      rw [Finset.card_erase_of_mem hs, hS]
    · obtain ⟨⟨s,v⟩, hsv, rfl⟩ := Finset.mem_image.mp hQ
      have hs : s ∈ S := (Finset.mem_product.mp hsv).1
      have hvA : v ∈ A := (Finset.mem_sdiff.mp (Finset.mem_product.mp hsv).2).1
      have hvS : v ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hsv).2).2
      have hvT : v ∉ S.erase s := fun h ↦ hvS (Finset.mem_erase.mp h).2
      have hTcard : (S.erase s).card = 3 := by rw [Finset.card_erase_of_mem hs, hS]
      apply hext (insert v (S.erase s)) (S.erase s) ?_ ?_
        (Finset.subset_insert _ _) (Finset.erase_subset _ _) hTcard
      · exact Finset.insert_subset hvA ((Finset.erase_subset _ _).trans hSA)
      · rw [Finset.card_insert_of_notMem hvT, hTcard]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hSnot, hWcard] at hc
  simpa only [E, Nat.add_comm] using hc

/-- General incidence inequality for the four-equidistant property.
Each vertex accounts for `1 + 4(n-4)` four-subsets, while each four-subset
has at most two centres and each selected co-circular four-subset has at most
one. -/
theorem four_property_quadruple_incidence_bound {A : Finset ℝ²}
    (hA : ConvexIndep A) (hall : HasNEquidistantProperty 4 A) :
    A.card * (1 + 4 * (A.card - 4)) + A.card ≤ 2 * Nat.choose A.card 4 := by
  classical
  let S : ℝ² → Finset ℝ² := fun p ↦
    if hp : p ∈ A then Classical.choose (four_witness_subset (hall p hp)) else ∅
  have hS (p : ℝ²) (hp : p ∈ A) : S p ∈ A.powersetCard 4 ∧ EquicenterOn p (S p) := by
    dsimp only [S]
    rw [dif_pos hp]
    exact Classical.choose_spec (four_witness_subset (hall p hp))
  let P := A.powersetCard 4
  let F := A.image S
  have hFsub : F ⊆ P := by
    intro Q hQ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hQ
    exact (hS p hp).1
  have hinj : Set.InjOn S (A : Set ℝ²) := by
    intro p hp q hq heq
    have hpS := (hS p hp).2
    have hqS := (hS q hq).2
    have hc : (S p).card = 4 := (Finset.mem_powersetCard.mp (hS p hp).1).2
    have hq' : EquicenterOn q (S p) := by simpa only [heq] using hqS
    exact equicenter_unique (by omega) hpS hq'
  have hFcard : F.card = A.card := Finset.card_image_iff.mpr hinj
  have row (p : ℝ²) (hp : p ∈ A) :
      1 + 4 * (A.card - 4) ≤ ∑ Q ∈ P,
        if ∃ T ∈ Q.powersetCard 3, EquicenterOn p T then (1 : ℕ) else 0 := by
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    change 1 + 4 * (A.card - 4) ≤ (quadruplesSeen A p).card
    obtain ⟨hSA, hScard⟩ := Finset.mem_powersetCard.mp (hS p hp).1
    have hsplit := Finset.card_sdiff_add_card_eq_card hSA
    have hE : (A \ S p).card = A.card - 4 := by omega
    rw [← hE]
    exact quadruples_containing_three_lower hSA hScard (hS p hp).2
  have hsum : A.card * (1 + 4 * (A.card - 4)) ≤
      ∑ Q ∈ P, (centresOfThree A Q).card := by
    calc
      A.card * (1 + 4 * (A.card - 4)) = ∑ _p ∈ A, (1 + 4 * (A.card - 4)) := by
        symm
        exact Finset.sum_const_nat (fun _ _ ↦ rfl)
      _ ≤ ∑ p ∈ A, ∑ Q ∈ P,
          if ∃ T ∈ Q.powersetCard 3, EquicenterOn p T then (1 : ℕ) else 0 :=
        Finset.sum_le_sum row
      _ = ∑ Q ∈ P, ∑ p ∈ A,
          if ∃ T ∈ Q.powersetCard 3, EquicenterOn p T then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = ∑ Q ∈ P, (centresOfThree A Q).card := by
        apply Finset.sum_congr rfl
        intro Q hQ
        rw [Finset.sum_boole]
        rfl
  have hfcount : (∑ Q ∈ P, if Q ∈ F then (1 : ℕ) else 0) = F.card := by
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    have heq : P.filter (· ∈ F) = F := by
      ext Q
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hFsub h, h⟩⟩
    rw [heq]
  have hupper : (∑ Q ∈ P, (centresOfThree A Q).card) + F.card ≤ P.card * 2 := by
    calc
      _ = ∑ Q ∈ P, ((centresOfThree A Q).card + if Q ∈ F then (1 : ℕ) else 0) := by
        rw [Finset.sum_add_distrib, hfcount]
      _ ≤ ∑ _Q ∈ P, (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro Q hQ
        by_cases hQF : Q ∈ F
        · simp only [if_pos hQF]
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hQF
          have h := cocentred_four_centres_card_le_one (A := A) (hS p hp).2
          omega
        · simp only [if_neg hQF, add_zero]
          obtain ⟨hQA, hQcard⟩ := Finset.mem_powersetCard.mp hQ
          exact centres_of_four_card_le_two hA hQA hQcard
      _ = P.card * 2 := Finset.sum_const_nat (fun _ _ ↦ rfl)
  have hPcard : P.card = Nat.choose A.card 4 := Finset.card_powersetCard 4 A
  rw [hFcard, hPcard] at hupper
  nlinarith

/-- Eight vertices do not suffice, without assuming a polygon enumeration. -/
theorem no_four_property_card_eq_eight {A : Finset ℝ²}
    (hA : ConvexIndep A) (hcard : A.card = 8) :
    ¬ HasNEquidistantProperty 4 A := by
  intro hall
  have h := four_property_quadruple_incidence_bound hA hall
  rw [hcard] at h
  norm_num [Nat.choose] at h

end Erdos97.Portable.EightPoints

namespace Erdos97.EightPoints

open Erdos97.Portable.EightPoints

/-- Kernel-checked Erdős 97 for all nonempty convex-independent sets of at
most eight points. -/
theorem erdos97_card_le_eight {A : Finset ℝ²} (hne : A.Nonempty)
    (hA : ConvexIndep A) (hsmall : A.card ≤ 8) :
    ¬ HasNEquidistantProperty 4 A := by
  by_cases h8 : A.card = 8
  · exact no_four_property_card_eq_eight hA h8
  · exact Erdos97.GeometryWork.erdos97_card_le_seven hne hA (by omega)

#print axioms quadruples_containing_three_lower
#print axioms cocentred_four_centres_card_le_one
#print axioms four_property_quadruple_incidence_bound
#print axioms erdos97_card_le_eight

end Erdos97.EightPoints
