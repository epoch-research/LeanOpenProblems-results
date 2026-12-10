import FormalConjecturesUtil

/-!
# Counting product-one subsets

A local product-one subset hypothesis gives a product-one subset whose complement
has fewer than `D` elements. Covering all `t`-element subsets by pairs consisting
of such a subset and its small complement then gives a quantitative counting
bound. These are sufficient-construction lemmas, not a proof of Erdős 1057.
-/

open scoped BigOperators

namespace Erdos1057.Auxiliary

variable {α G : Type*} [DecidableEq α] [CommMonoid G]

/-- A maximum-cardinality product-one subset leaves fewer than `D` elements:
otherwise the hypothesis supplies a nonempty product-one subset of the residual,
which could be added to it. -/
theorem exists_product_one_subset_card_sdiff_lt
    (P : Finset α) (g : α → G) (D : ℕ)
    (h : ∀ S ⊆ P, D ≤ S.card →
      ∃ U ⊆ S, U.Nonempty ∧ (∏ a ∈ U, g a) = 1)
    {S : Finset α} (hS : S ⊆ P) :
    ∃ U ⊆ S, (∏ a ∈ U, g a) = 1 ∧ (S \ U).card < D := by
  classical
  let A := S.powerset.filter fun U => (∏ a ∈ U, g a) = 1
  have hA : A.Nonempty := ⟨∅, by simp [A]⟩
  obtain ⟨U, hUA, hmax⟩ := A.exists_max_image Finset.card hA
  have hUS : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hUA).1
  have hUprod : (∏ a ∈ U, g a) = 1 := (Finset.mem_filter.mp hUA).2
  refine ⟨U, hUS, hUprod, ?_⟩
  by_contra hres
  obtain ⟨V, hVR, hVne, hVprod⟩ :=
    h (S \ U) (Finset.sdiff_subset.trans hS) (Nat.le_of_not_gt hres)
  have hUV : Disjoint U V :=
    Finset.disjoint_of_subset_right hVR Finset.disjoint_sdiff
  have hUVmem : U ∪ V ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · exact Finset.union_subset hUS (hVR.trans Finset.sdiff_subset)
    · rw [Finset.prod_union hUV, hUprod, hVprod, one_mul]
  have hcard := hmax (U ∪ V) hUVmem
  rw [Finset.card_union_of_disjoint hUV] at hcard
  have hpos := Finset.card_pos.mpr hVne
  omega

open scoped Classical in
/-- Quantitative product-one subset counting with the sharp residual-size sum.

The filtered powerset consists of the product-one subsets of sizes between
`t - D + 1` and `t`. Only `D ≤ t` is needed; in particular, the result applies
when `1 ≤ D`, `t ≤ P.card`, and `D + 1 ≤ t`. -/
theorem product_one_subset_count
    (P : Finset α) (g : α → G) (D t : ℕ)
    (h : ∀ S ⊆ P, D ≤ S.card →
      ∃ U ⊆ S, U.Nonempty ∧ (∏ a ∈ U, g a) = 1)
    (ht : D ≤ t) :
    Nat.choose P.card t ≤
      (P.powerset.filter fun U =>
        (∏ a ∈ U, g a) = 1 ∧ t - D + 1 ≤ U.card ∧ U.card ≤ t).card *
      (∑ j ∈ Finset.range D, Nat.choose P.card j) := by
  classical
  let good := P.powerset.filter fun U =>
    (∏ a ∈ U, g a) = 1 ∧ t - D + 1 ≤ U.card ∧ U.card ≤ t
  let small := (Finset.range D).biUnion fun j => P.powersetCard j
  have hcover : P.powersetCard t ⊆
      (good ×ˢ small).image (fun (UR : Finset α × Finset α) => UR.1 ∪ UR.2) := by
    intro S hSt
    obtain ⟨hSP, hScard⟩ := Finset.mem_powersetCard.mp hSt
    obtain ⟨U, hUS, hUprod, hRcard⟩ :=
      exists_product_one_subset_card_sdiff_lt P g D h hSP
    have hUcard : t - D + 1 ≤ U.card := by
      have hcards := Finset.card_sdiff_add_card_eq_card hUS
      omega
    have hUgood : U ∈ good := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hUS.trans hSP),
        hUprod, hUcard, (Finset.card_le_card hUS).trans_eq hScard⟩
    have hRsmall : S \ U ∈ small := by
      exact Finset.mem_biUnion.mpr ⟨(S \ U).card, Finset.mem_range.mpr hRcard,
        Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hSP, rfl⟩⟩
    exact Finset.mem_image.mpr ⟨(U, S \ U), Finset.mem_product.mpr ⟨hUgood, hRsmall⟩,
      Finset.union_sdiff_of_subset hUS⟩
  have hsmall : small.card = ∑ j ∈ Finset.range D, Nat.choose P.card j := by
    calc
      small.card = ∑ j ∈ Finset.range D, (P.powersetCard j).card :=
        Finset.card_biUnion (P.pairwise_disjoint_powersetCard.set_pairwise _)
      _ = _ := by simp only [Finset.card_powersetCard]
  calc
    Nat.choose P.card t = (P.powersetCard t).card := (Finset.card_powersetCard t P).symm
    _ ≤ ((good ×ˢ small).image
        (fun (UR : Finset α × Finset α) => UR.1 ∪ UR.2)).card :=
      Finset.card_le_card hcover
    _ ≤ (good ×ˢ small).card := Finset.card_image_le
    _ = good.card * (∑ j ∈ Finset.range D, Nat.choose P.card j) := by
      rw [Finset.card_product, hsmall]

end Erdos1057.Auxiliary
