import Submission.ThreeCentres
import Submission.Equicenter

/-!
# Centres of triples of a four-set

A four-set of convex-position vertices has at most two ambient vertices that
are each equidistant from some three of its members.
-/

open EuclideanGeometry
open scoped EuclideanGeometry
open Erdos97.Portable.Equicentres Erdos97.Portable.ThreeCentres

namespace Erdos97.Portable.FourExceptions

lemma triple_erase_of_four {E T : Finset ℝ²}
    (hE : E.card = 4) (hTE : T ⊆ E) (hT : T.card = 3) :
    ∃ c ∈ E, T = E.erase c := by
  classical
  have hdiff : (E \ T).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hTE
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdiff
  have hcET : c ∈ E \ T := by rw [hc]; simp
  have hcE : c ∈ E := (Finset.mem_sdiff.mp hcET).1
  have hcT : c ∉ T := (Finset.mem_sdiff.mp hcET).2
  refine ⟨c, hcE, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    exact Finset.mem_erase.mpr ⟨fun he ↦ hcT (he ▸ hy), hTE hy⟩
  · rw [Finset.card_erase_of_mem hcE, hE, hT]

/-- Three different target triples inside one four-set cannot have three
    different equicentres that are vertices of the same convex-independent set. -/
theorem no_three_centres_for_triples_of_four {A E : Finset ℝ²}
    (hA : ConvexIndep A) (hEA : E ⊆ A) (hE : E.card = 4)
    {p q r : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {S T U : Finset ℝ²}
    (hSE : S ⊆ E) (hTE : T ⊆ E) (hUE : U ⊆ E)
    (hS : S.card = 3) (hT : T.card = 3) (hU : U.card = 3)
    (hST : S ≠ T) (hSU : S ≠ U) (hTU : T ≠ U)
    (hpS : EquicenterOn p S) (hqT : EquicenterOn q T) (hrU : EquicenterOn r U) : False := by
  classical
  obtain ⟨c, hcE, hcS⟩ := triple_erase_of_four hE hSE hS
  obtain ⟨b, hbE, hbT⟩ := triple_erase_of_four hE hTE hT
  obtain ⟨a, haE, haU⟩ := triple_erase_of_four hE hUE hU
  have hcb : c ≠ b := by intro h; apply hST; rw [hcS, hbT, h]
  have hca : c ≠ a := by intro h; apply hSU; rw [hcS, haU, h]
  have hba : b ≠ a := by intro h; apply hTU; rw [hbT, haU, h]
  have hcard : ({a,b,c} : Finset ℝ²).card < E.card := by
    rw [hE]
    have h1 := Finset.card_insert_le a ({b,c} : Finset ℝ²)
    have h2 := Finset.card_insert_le b ({c} : Finset ℝ²)
    simp only [Finset.card_singleton] at h2
    omega
  obtain ⟨d, hdE, hdnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hda : d ≠ a := by intro h; apply hdnot; simp [h]
  have hdb : d ≠ b := by intro h; apply hdnot; simp [h]
  have hdc : d ≠ c := by intro h; apply hdnot; simp [h]
  have hdS : d ∈ S := by rw [hcS]; exact Finset.mem_erase.mpr ⟨hdc, hdE⟩
  have haS : a ∈ S := by rw [hcS]; exact Finset.mem_erase.mpr ⟨hca.symm, haE⟩
  have hbS : b ∈ S := by rw [hcS]; exact Finset.mem_erase.mpr ⟨hcb.symm, hbE⟩
  have hdT : d ∈ T := by rw [hbT]; exact Finset.mem_erase.mpr ⟨hdb, hdE⟩
  have haT : a ∈ T := by rw [hbT]; exact Finset.mem_erase.mpr ⟨hba.symm, haE⟩
  have hcT : c ∈ T := by rw [hbT]; exact Finset.mem_erase.mpr ⟨hcb, hcE⟩
  have hdU : d ∈ U := by rw [haU]; exact Finset.mem_erase.mpr ⟨hda, hdE⟩
  have hbU : b ∈ U := by rw [haU]; exact Finset.mem_erase.mpr ⟨hba, hbE⟩
  have hcU : c ∈ U := by rw [haU]; exact Finset.mem_erase.mpr ⟨hca, hcE⟩
  obtain ⟨sp, hpdist⟩ := hpS
  obtain ⟨sq, hqdist⟩ := hqT
  obtain ⟨sr, hrdist⟩ := hrU
  exact three_circumcentres_impossible hA (hEA hdE) (hEA haE) (hEA hbE) (hEA hcE)
    hp hq hr hda hdb hdc hba.symm hca.symm hcb.symm hpq hpr hqr
    ((hpdist d hdS).trans (hpdist a haS).symm)
    ((hpdist d hdS).trans (hpdist b hbS).symm)
    ((hqdist d hdT).trans (hqdist a haT).symm)
    ((hqdist d hdT).trans (hqdist c hcT).symm)
    ((hrdist d hdU).trans (hrdist c hcU).symm)
    ((hrdist d hdU).trans (hrdist b hbU).symm)

noncomputable def centresOfThree (A E : Finset ℝ²) : Finset ℝ² := by
  classical
  exact A.filter fun p ↦ ∃ T ∈ E.powersetCard 3, EquicenterOn p T

/-- At most two vertices of the ambient convex-independent set can each be
an equicentre of three or more members of a prescribed four-vertex set.
One centre can, of course, be an equicentre of all four targets. -/
theorem centres_of_four_card_le_two {A E : Finset ℝ²}
    (hA : ConvexIndep A) (hEA : E ⊆ A) (hE : E.card = 4) :
    (centresOfThree A E).card ≤ 2 := by
  classical
  let C := centresOfThree A E
  change C.card ≤ 2
  by_contra hn
  have h3 : 3 ≤ C.card := by omega
  obtain ⟨C3, hC3, hC3card⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨p, q, r, hpq, hpr, hqr, heq⟩ := Finset.card_eq_three.mp hC3card
  have hpC : p ∈ C := hC3 (by rw [heq]; simp)
  have hqC : q ∈ C := hC3 (by rw [heq]; simp)
  have hrC : r ∈ C := hC3 (by rw [heq]; simp)
  obtain ⟨hpA, S, hS3, hpS⟩ := Finset.mem_filter.mp hpC
  obtain ⟨hqA, T, hT3, hqT⟩ := Finset.mem_filter.mp hqC
  obtain ⟨hrA, U, hU3, hrU⟩ := Finset.mem_filter.mp hrC
  obtain ⟨hSE, hS⟩ := Finset.mem_powersetCard.mp hS3
  obtain ⟨hTE, hT⟩ := Finset.mem_powersetCard.mp hT3
  obtain ⟨hUE, hU⟩ := Finset.mem_powersetCard.mp hU3
  have hST : S ≠ T := by
    intro hst
    subst T
    exact hpq (equicenter_unique (by omega) hpS hqT)
  have hSU : S ≠ U := by
    intro hsu
    subst U
    exact hpr (equicenter_unique (by omega) hpS hrU)
  have hTU : T ≠ U := by
    intro htu
    subst U
    exact hqr (equicenter_unique (by omega) hqT hrU)
  exact no_three_centres_for_triples_of_four hA hEA hE hpA hqA hrA hpq hpr hqr
    hSE hTE hUE hS hT hU hST hSU hTU hpS hqT hrU

#print axioms centres_of_four_card_le_two

end Erdos97.Portable.FourExceptions
