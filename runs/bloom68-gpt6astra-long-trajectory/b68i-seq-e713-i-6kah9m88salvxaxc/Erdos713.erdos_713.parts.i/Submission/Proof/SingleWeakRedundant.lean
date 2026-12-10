import Submission.Proof.WeakFinite
import Mathlib.Data.Finset.Powerset

/-! Fixed redundant-middle pigeonhole lemma. Its fallback deliberately uses
an outer port as the free middle; no S-membership conclusion is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open Finset WeakSector
open scoped Classical
namespace SingleWeak
variable {V : Type*}

lemma injective_hits_card {t : ℕ} (v : Fin t → V) (hv : Function.Injective v)
    (W : Finset V) : (univ.filter fun i => v i ∈ W).card ≤ W.card := by
  let I := univ.filter fun i => v i ∈ W
  have hsub : I.image v ⊆ W := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hx
    exact (mem_filter.1 hi).2
  simpa only [card_image_of_injective _ hv] using card_le_card hsub

lemma three_lists_good_card {t f : ℕ} (v w z : Fin t → V)
    (hv : Function.Injective v) (hw : Function.Injective w) (hz : Function.Injective z)
    (W : Finset V) (hW : W.card ≤ f) (ht : 3*f+2 ≤ t) :
    2 ≤ (univ.filter fun i => v i ∉ W ∧ w i ∉ W ∧ z i ∉ W).card := by
  let I := univ.filter fun i => v i ∈ W
  let J := univ.filter fun i => w i ∈ W
  let L := univ.filter fun i => z i ∈ W
  have hI : I.card ≤ f := (injective_hits_card v hv W).trans hW
  have hJ : J.card ≤ f := (injective_hits_card w hw W).trans hW
  have hL : L.card ≤ f := (injective_hits_card z hz W).trans hW
  have hbad : (I ∪ J ∪ L).card ≤ 3*f := by
    have h1 := card_union_le I J
    have h2 := card_union_le (I ∪ J) L
    omega
  have he : (univ.filter fun i => v i ∉ W ∧ w i ∉ W ∧ z i ∉ W) =
      univ \ (I ∪ J ∪ L) := by ext i; simp [I,J,L]
  rw [he]
  have h := card_sdiff_lower (univ : Finset (Fin t)) (I ∪ J ∪ L)
  simp only [card_univ,Fintype.card_fin] at h
  omega

/-- Direct equal-index fresh centers, or two distinct matching indices on
three outer ports. All thresholds are finite and fixed before u and n. -/
theorem redundant_middle_dichotomy (f t : ℕ) (ht : 3*f+2 ≤ t)
    (U V' W : Finset V) (hW : W.card ≤ f)
    (hU : f+2+t.choose 2 ≤ U.card) (hV : f+2+t.choose 2 ≤ V'.card)
    (B : Fin t → V) (g : V → Fin t → V) (hB : Function.Injective B)
    (hg : ∀ A ∈ U ∪ V', Function.Injective (g A)) :
    ∃ A ∈ U, A ∉ W ∧
      ((∃ C ∈ V', C ∉ W ∧ C ≠ A ∧ ∃ i,
          B i ∉ W ∧ g A i ∉ W ∧ g C i ∉ W ∧ g A i ≠ g C i) ∨
       (∃ C₀ ∈ V', ∃ C₁ ∈ V', C₀ ∉ W ∧ C₁ ∉ W ∧ C₀ ≠ A ∧ C₁ ≠ A ∧ C₀ ≠ C₁ ∧
          ∃ i j, i ≠ j ∧ g A i ∉ W ∧ g A j ∉ W ∧
            g C₀ i = g A i ∧ g C₀ j = g A j ∧ g C₁ i = g A i ∧ g C₁ j = g A j)) := by
  obtain ⟨A,hAU,hAW⟩ := exists_mem_notMem_of_card_lt_card (show W.card < U.card by omega)
  refine ⟨A,hAU,hAW,?_⟩
  by_cases hdir : ∃ C ∈ V', C ∉ W ∧ C ≠ A ∧ ∃ i,
      B i ∉ W ∧ g A i ∉ W ∧ g C i ∉ W ∧ g A i ≠ g C i
  · exact Or.inl hdir
  apply Or.inr
  let H := V' \ insert A W
  have hH : t.choose 2 < H.card := by
    dsimp [H]
    have hh := card_sdiff_lower V' (insert A W)
    have hi := card_insert_le A W
    omega
  have info (C : V) (hC : C ∈ H) : C ∈ V' ∧ C ∉ W ∧ C ≠ A := by
    obtain ⟨hCV,hnot⟩ := mem_sdiff.1 hC
    exact ⟨hCV,fun h => hnot (mem_insert_of_mem h),fun h => hnot (by simp [h])⟩
  let I (C : V) := univ.filter fun i => B i ∉ W ∧ g A i ∉ W ∧ g C i ∉ W
  have hI (C : V) (hC : C ∈ H) : 2 ≤ (I C).card :=
    three_lists_good_card B (g A) (g C) hB (hg A (mem_union_left _ hAU))
      (hg C (mem_union_right _ (info C hC).1)) W hW ht
  have agree (C : V) (hC : C ∈ H) (i : Fin t) (hi : i ∈ I C) : g C i = g A i := by
    by_contra he
    have hi' := (mem_filter.1 hi).2
    exact hdir ⟨C,(info C hC).1,(info C hC).2.1,(info C hC).2.2,i,
      hi'.1,hi'.2.1,hi'.2.2,Ne.symm he⟩
  have pick (C : V) : ∃ F : Finset (Fin t), C ∈ H → F ⊆ I C ∧ F.card = 2 := by
    by_cases hC : C ∈ H
    · obtain ⟨F,hF,hFc⟩ := exists_subset_card_eq (hI C hC)
      exact ⟨F,fun _ => ⟨hF,hFc⟩⟩
    · exact ⟨∅,fun h => (hC h).elim⟩
  choose F hF using pick
  have hcard : ((univ : Finset (Fin t)).powersetCard 2).card < H.card := by
    simpa only [card_powersetCard,card_univ,Fintype.card_fin] using hH
  obtain ⟨C₀,h₀,C₁,h₁,hne,heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (fun C hC => mem_powersetCard.2 ⟨subset_univ (F C),(hF C hC).2⟩)
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.1 (show 1 < (F C₀).card by rw [(hF C₀ h₀).2]; omega)
  have hi₀ := (hF C₀ h₀).1 hi
  have hj₀ := (hF C₀ h₀).1 hj
  have hi₁ := (hF C₁ h₁).1 (heq ▸ hi)
  have hj₁ := (hF C₁ h₁).1 (heq ▸ hj)
  exact ⟨C₀,(info C₀ h₀).1,C₁,(info C₁ h₁).1,
    (info C₀ h₀).2.1,(info C₁ h₁).2.1,(info C₀ h₀).2.2,(info C₁ h₁).2.2,hne,
    i,j,hij,(mem_filter.1 hi₀).2.2.1,(mem_filter.1 hj₀).2.2.1,
    agree C₀ h₀ i hi₀,agree C₀ h₀ j hj₀,agree C₁ h₁ i hi₁,agree C₁ h₁ j hj₁⟩

 def middleCount : ℕ := 482
 instance : NeZero middleCount := ⟨by norm_num [middleCount]⟩
 def heavyThreshold : ℕ := 116083
 theorem middleCount_eq : middleCount = 3*160+2 := by norm_num [middleCount]
 theorem heavyThreshold_eq : heavyThreshold = 160+2+middleCount.choose 2 := by
   norm_num [heavyThreshold,middleCount,Nat.choose_two_right]

end SingleWeak
