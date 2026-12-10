import Submission.E66Certificate
import Submission.E66ProfileCode

/-! # What the certificate's profile count actually measures

Per-site real biases (or site IDs inserted into a key) can destroy *all* compression,
even if descriptions of every field, considered alone, are empty. On the positive
side one may assemble a bounded list of epoch charts by their actual key-set union.
-/
set_option autoImplicit false
noncomputable section
namespace E66ProfileLimits
open Finset E66Certificate

private theorem le_target {h : Host} {P : Parts h} {a n : ℕ} (ha : a ∈ P.good n) : a ≤ n := by
  classical
  have k := mem_range.mp (mem_filter.mp (P.good_sub n ha)).1
  omega

theorem target_eq_of_common_pair {h : Host} (P : Parts h) (hk : Function.Injective h.key)
    {n m : ℕ} {z : ℕ × ℕ} (hn : z∈(P.good n).image (h.edge n))
    (hm : z∈(P.good m).image (h.edge m)) : n=m := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
  obtain ⟨b,hb,he⟩ := mem_image.mp hm
  have h₁ : b=a := hk (congrArg Prod.fst he)
  have h₂ : m-b=n-a := hk (congrArg Prod.snd he)
  have := le_target ha
  have := le_target hb
  omega

/-- In particular any injective site bias factors through an injective key: use
`hk := hinjectiveBias.of_comp` with the actually used `h.bias ∘ h.key`. -/
theorem profiles_full_of_injective {h : Host} (P : Parts h) (hk : Function.Injective h.key)
    (t : ℕ) (he : ∀ n∈band t, (P.good n).Nonempty) : (profiles h P t).card=2^t := by
  unfold profiles
  rw [card_image_of_injOn,band,Nat.card_Ico,pow_succ]; omega
  intro n hn m _ heq
  obtain ⟨a,ha⟩ := he n hn
  have hk' := mem_image_of_mem (h.edge n) ha
  exact target_eq_of_common_pair P hk hk' (by rw [← show (P.good n).image (h.edge n) = (P.good m).image (h.edge m) from heq]; exact hk')

/-- The equality input is just the arithmetic chart-to-host correspondence. No
disjointness of chart key sets, or injectivity of their key encodings, is required. -/
theorem profiles_le_chart_product {h : Host} (P : Parts h) (t : ℕ) {I : Type*} [Fintype I]
    (chart : I → ℕ → Finset (ℕ × ℕ))
    (hs : ∀ n∈band t, (P.good n).image (h.edge n) = univ.biUnion (fun i ↦ chart i n)) :
    (profiles h P t).card ≤ ∏ i, ((band t).image (chart i)).card := by
  classical
  unfold profiles
  rw [image_congr hs]
  exact E66ProfileCode.card_combine (band t) chart (fun f ↦ univ.biUnion f)

end E66ProfileLimits
