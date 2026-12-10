import FormalConjecturesUtil

/-!
# A lower bound for nonempty product fibres

A uniform product-one threshold for arbitrary assignments to the index set
implies Olson's exponential lower bound for every represented subset product.
The threshold is a hypothesis here, not an unproved assertion about prime pools.
-/

open scoped BigOperators

namespace Erdos1057.Auxiliary

variable {α G : Type*} [DecidableEq α] [CommGroup G]

private lemma prod_flip (T U : Finset α) (g : α → G) :
    (∏ a ∈ (T \ U) ∪ (U \ T), g a) =
      (∏ a ∈ T, g a) * ∏ a ∈ U, (if a ∈ T then (g a)⁻¹ else g a) := by
  classical
  have hdisj : Disjoint (T \ U) (U \ T) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  rw [Finset.prod_union hdisj, Finset.prod_ite,
    Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff, Finset.prod_inv_distrib]
  rw [← Finset.prod_inter_mul_prod_sdiff T U g, Finset.inter_comm U T]
  rw [mul_mul_mul_comm, mul_inv_cancel, one_mul]

private lemma exists_two_product_subsets (P : Finset α) (g : α → G) (D : ℕ)
    (h : ∀ f : α → G, D ≤ P.card →
      ∃ U ⊆ P, U.Nonempty ∧ (∏ a ∈ U, f a) = 1)
    (hDP : D ≤ P.card) {t : G} (ht : ∃ T ⊆ P, (∏ a ∈ T, g a) = t) :
    ∃ a ∈ P, ∃ T ⊆ P, ∃ V ⊆ P,
      a ∉ T ∧ a ∈ V ∧ (∏ b ∈ T, g b) = t ∧ (∏ b ∈ V, g b) = t := by
  classical
  obtain ⟨T, hTP, hT⟩ := ht
  obtain ⟨U, hUP, hU, hprod⟩ := h (fun a ↦ if a ∈ T then (g a)⁻¹ else g a) hDP
  let V := (T \ U) ∪ (U \ T)
  have hVP : V ⊆ P := Finset.union_subset
    (Finset.sdiff_subset.trans hTP) (Finset.sdiff_subset.trans hUP)
  have hV : (∏ b ∈ V, g b) = t := by
    change (∏ b ∈ (T \ U) ∪ (U \ T), g b) = t
    rw [prod_flip, hprod, mul_one, hT]
  obtain ⟨a, haU⟩ := hU
  by_cases haT : a ∈ T
  · have haV : a ∉ V := by simp [V, haU, haT]
    exact ⟨a, hUP haU, V, hVP, T, hTP, haV, haT, hV, hT⟩
  · have haV : a ∈ V := by simp [V, haU, haT]
    exact ⟨a, hUP haU, T, hTP, V, hVP, haT, haV, hT, hV⟩

open scoped Classical in
private lemma product_fibre_card_insert (P : Finset α) (g : α → G) (t : G)
    {a : α} (ha : a ∉ P) :
    ((insert a P).powerset.filter fun U ↦ (∏ b ∈ U, g b) = t).card =
      (P.powerset.filter fun U ↦ (∏ b ∈ U, g b) = t).card +
      (P.powerset.filter fun U ↦ (∏ b ∈ U, g b) = (g a)⁻¹ * t).card := by
  classical
  rw [Finset.powerset_insert, Finset.filter_union]
  rw [Finset.card_union_of_disjoint]
  · congr 1
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    · congr 1
      apply Finset.filter_congr
      intro U hU
      have haU : a ∉ U := fun h ↦ ha (Finset.mem_powerset.mp hU h)
      rw [Finset.prod_insert haU]
      exact (eq_inv_mul_iff_mul_eq).symm
    · intro U hU V hV heq
      have haU : a ∉ U := fun h ↦ ha ((Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1) h)
      have haV : a ∉ V := fun h ↦ ha ((Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1) h)
      simpa [haU, haV] using congrArg (fun S : Finset α ↦ S.erase a) heq
  · apply Finset.disjoint_left.mpr
    intro U hU hV
    obtain ⟨V, hVP, hVU⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hV).1
    have haU : a ∈ U := hVU ▸ Finset.mem_insert_self a V
    exact ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 haU)

open scoped Classical in
/-- Olson's bound for any represented product. The hypothesis is uniform over
all assignments, so it applies in particular after inverting any chosen terms. -/
theorem product_fibre_count_ge_two_pow (D : ℕ)
    (h : ∀ (S : Finset α) (f : α → G), D ≤ S.card →
      ∃ U ⊆ S, U.Nonempty ∧ (∏ a ∈ U, f a) = 1)
    (P : Finset α) (g : α → G) (t : G)
    (ht : ∃ T ⊆ P, (∏ a ∈ T, g a) = t) :
    2 ^ (P.card + 1 - D) ≤
      (P.powerset.filter fun U ↦ (∏ a ∈ U, g a) = t).card := by
  classical
  induction P using Finset.strongInductionOn generalizing t with
  | _ P ih =>
      by_cases hsmall : P.card + 1 ≤ D
      · rw [Nat.sub_eq_zero_of_le hsmall, pow_zero]
        apply Nat.succ_le_of_lt
        apply Finset.card_pos.mpr
        obtain ⟨T, hTP, hT⟩ := ht
        exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTP, hT⟩⟩
      · have hDP : D ≤ P.card := by omega
        obtain ⟨a, haP, T, hTP, V, hVP, haT, haV, hT, hV⟩ :=
          exists_two_product_subsets P g D (h P) hDP ht
        have hTerase : T ⊆ P.erase a := Finset.subset_erase.mpr ⟨hTP, haT⟩
        have hVerase : V.erase a ⊆ P.erase a := Finset.erase_subset_erase a hVP
        have hVprod : (∏ b ∈ V.erase a, g b) = (g a)⁻¹ * t := by
          apply (eq_inv_mul_iff_mul_eq).mpr
          rw [mul_comm, Finset.prod_erase_mul V g haV, hV]
        have h1 := ih (P.erase a) (Finset.erase_ssubset haP) t ⟨T, hTerase, hT⟩
        have h2 := ih (P.erase a) (Finset.erase_ssubset haP) ((g a)⁻¹ * t)
          ⟨V.erase a, hVerase, hVprod⟩
        have hsplit := product_fibre_card_insert (P.erase a) g t (Finset.notMem_erase a P)
        rw [Finset.insert_erase haP] at hsplit
        have hcard := Finset.card_erase_add_one haP
        have hexp : P.card + 1 - D = ((P.erase a).card + 1 - D) + 1 := by omega
        rw [hsplit, hexp, pow_succ]
        omega

open scoped Classical in
/-- In particular, the empty subset ensures that the identity fibre is nonempty. -/
theorem product_one_subset_count_ge_two_pow (D : ℕ)
    (h : ∀ (S : Finset α) (f : α → G), D ≤ S.card →
      ∃ U ⊆ S, U.Nonempty ∧ (∏ a ∈ U, f a) = 1)
    (P : Finset α) (g : α → G) :
    2 ^ (P.card + 1 - D) ≤
      (P.powerset.filter fun U ↦ (∏ a ∈ U, g a) = 1).card := by
  exact product_fibre_count_ge_two_pow D h P g 1 ⟨∅, Finset.empty_subset _, by simp⟩

end Erdos1057.Auxiliary
