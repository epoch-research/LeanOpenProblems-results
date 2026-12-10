import Submission.Proof.SecantMotion
import Submission.Proof.SecantEmbed

/-! # Strict dependent-tuple bounds over normalized polar parameters

For a spanning projective support of dimension `j`, the bad flag test is that a hyperplane
section contains a divisorial piece which fails to span the hyperplane of the ambient span.
Picking `m` sites from such a piece forces their vector span to have rank at most `m-1`.
We bound the transcendence degree of the bad parameter by counting that tuple in two orders.
Even if the parameter is restricted to a quadric, the count gives a **strict** dimension drop.
-/
namespace Erdos1083.SecantCount
open Module Submodule LinearMap SecantField SecantPolar SecantGenericPolar SecantMotion SecantBlocks SecantEmbed
noncomputable section

variable {K A M N ι : Type*} [Field K] [Field A] [Algebra K A] [CharZero A] [Fintype M]




structure SiteData (K : Type*) [Field K] [Algebra K A] (z : ι → M → A) (T : Finset ι) (j : ℕ) : Prop where
  norm : ∀ i ∈ T, z i ∉ vSpan K (z i)
  cap : ∀ i ∈ T, coordinateDim K (z i) ≤ j
  avoids : ∀ J ⊆ T, ∀ i ∈ T, coordinateDim (siteField K z J) (z i) = j → SpansOver (siteField K z J) (z i)

omit [CharZero A] [Fintype M] in
theorem SiteData.mono {z : ι → M → A} {T J : Finset ι} {j : ℕ} (Y : SiteData K z T j) (hJT : J ⊆ T) :
    SiteData K z J j := ⟨fun i hi => Y.norm i (hJT hi), fun i hi => Y.cap i (hJT hi),
    fun S hS i hi => Y.avoids S (hS.trans hJT) i (hJT hi)⟩

omit [CharZero A] [Fintype M] in
theorem SiteData.nz {z : ι → M → A} {T : Finset ι} {j : ℕ} (Y : SiteData K z T j) :
    ∀ i ∈ T, z i ≠ 0 := by
  intro i hi h
  exact Y.norm i hi (h ▸ (vSpan K (z i)).zero_mem)

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem coordinateDim_relative_le {J : Type*} (x : M → A) (p : J → A) :
    coordinateDim (coordinateField K p) x ≤ coordinateDim K x := by
  have h := finrank_mono (relativeVSpan_le_vSpan (K:=K) x p)
  rwa [finrank_relativeVSpan_eq_trdeg, finrank_vSpan_eq_trdeg] at h

omit [DecidableEq ι] in
theorem SiteData.block_le {z : ι → M → A} {T : Finset ι} {j : ℕ} (Y : SiteData K z T j) :
    blockRank K z T ≤ T.card * j := by
  apply (blockRank_le_sum K z T).trans
  simpa only [Nat.nsmul_eq_mul] using T.sum_le_card_nsmul (fun i => coordinateDim K (z i)) j Y.cap

theorem SiteData.block_of_full {z : ι → M → A} {T : Finset ι} {j : ℕ} (Y : SiteData K z T j)
    (hfull : T.card * j ≤ blockRank K z T) {J : Finset ι} (hJT : J ⊆ T) : blockRank K z J = J.card * j := by
  apply le_antisymm (Y.mono hJT).block_le
  have hb := blockRank_le_anchor_add_card_mul K z hJT j (fun i hi _ =>
    (coordinateDim_relative_le (z i) (tuple z J)).trans (Y.cap i hi))
  have hcard := Finset.card_le_card hJT
  rw [Nat.sub_mul] at hb
  have h' := Nat.mul_le_mul_right j hcard
  omega

theorem SiteData.rank_of_full {z : ι → M → A} {T : Finset ι} {j : ℕ} (Y : SiteData K z T j)
    (hfull : T.card * j ≤ blockRank K z T) (i : ι) (hi : i ∈ T) : coordinateDim K (z i) = j := by
  have h := Y.block_of_full hfull (Finset.singleton_subset_iff.mpr hi)
  simpa only [blockRank_singleton, Finset.card_singleton, one_mul] using h

theorem SiteData.generic_of_full {z : ι → M → A} {T : Finset ι} {j : ℕ} (Y : SiteData K z T j)
    (hfull : T.card * j ≤ blockRank K z T) : GenericSpanning K z T := by
  intro J hJ i hi hiJ
  apply Y.avoids _ hJ _ hi
  have hI := Y.block_of_full hfull (Finset.insert_subset hi hJ)
  rw [blockRank_insert, Y.block_of_full hfull hJ, Finset.card_insert_of_notMem hiJ, Nat.add_mul, one_mul] at hI
  exact Nat.add_left_cancel hI

theorem SiteData.indep_of_full {z : ι → M → A} {T : Finset ι} {j : ℕ} (Y : SiteData K z T j)
    (hfull : T.card * j ≤ blockRank K z T) : IndependentDimensions K z T := by
  have h : coordinateDim K (Sigma.uncurry (fun i : T => z i)) = blockRank K z T := by
    apply coordinateDim_eq_of_range_eq K
    ext t
    constructor
    · rintro ⟨⟨i, n⟩, rfl⟩; exact ⟨(i,n),rfl⟩
    · rintro ⟨⟨i, n⟩, rfl⟩; exact ⟨⟨i,n⟩,rfl⟩
  unfold IndependentDimensions
  rw [h, Y.block_of_full hfull (Finset.Subset.rfl)]
  simp only [Y.rank_of_full hfull _ (Subtype.property _), Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, Nat.nsmul_eq_mul]

omit [CharZero A] in


theorem exists_anchor (z : ι → M → A) (T : Finset ι) :
    ∃ I ⊆ T, siteSpan A z I = siteSpan A z T ∧ I.card = finrank A (siteSpan A z T) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.rfl, rfl, by rw [siteSpan_empty,finrank_bot,Finset.card_empty]⟩
  | @insert i T hi ih =>
    obtain ⟨I,hI,hspan,hcard⟩ := ih
    rw [siteSpan_insert]
    by_cases hz : z i ∈ siteSpan A z T
    · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr hz)]
      exact ⟨I,hI.trans (Finset.subset_insert _ _),hspan,hcard⟩
    · refine ⟨insert i I, Finset.insert_subset_insert _ hI, ?_, ?_⟩
      · rw [siteSpan_insert, hspan]
      · rw [Finset.card_insert_of_notMem (fun h => hi (hI h)), finrank_sup_span_singleton hz, hcard]

omit [CharZero A] [Fintype M] [DecidableEq ι] in
theorem mem_siteSpan_of_mem {z : ι → M → A} {T : Finset ι} {i : ι} (hi : i ∈ T) :
    z i ∈ siteSpan A z T := (Finset.le_sup (f := fun t => A ∙ z t) hi) (mem_span_singleton_self _)

omit [DecidableEq ι] in


theorem SiteData.first_gain {z : ι → M → A} {T I : Finset ι} {j : ℕ} (Y : SiteData K z T j)
    (hIT : I ⊆ T) (hS : siteSpan A z I = siteSpan A z T)
    (hproper : finrank A (siteSpan A z T) < Fintype.card M) {i : ι} (hi : i ∈ T) :
    coordinateDim (siteField K z I) (z i) < j := by
  by_contra! h
  have hv := mem_siteSpan_of_mem (z:=z) hi
  rw [← hS, ← scalarExtension_priorPlane (K := K)] at hv
  have hr := Y.avoids I hIT i hi (le_antisymm ((coordinateDim_relative_le _ _).trans (Y.cap i hi)) h)
  have ht := hr (priorPlane K z I) hv
  have hd := finrank_scalarExtension A (priorPlane K z I)
  rw [scalarExtension_priorPlane, hS, ht, finrank_top, finrank_pi] at hd
  omega

private theorem add_defect (k t j r c d : ℕ) (hkj : r+d ≤ k*j) (hc : c ≤ r+t*(j-1))
    (hj : 0<j) : c+d ≤ (k+t)*(j-1)+k := by
  have he : k*j = k*(j-1)+k := by
    conv_lhs => rw [show j = j-1+1 by omega, Nat.mul_add, Nat.mul_one]
  rw [Nat.add_mul]; omega



theorem SiteData.dependent_gain {z : ι → M → A} {T : Finset ι} {j : ℕ} (Y : SiteData K z T j)
    (hj : 2 ≤ j) (hk : finrank A (siteSpan A z T) < T.card)
    (hN : finrank A (siteSpan A z T) + 2 ≤ Fintype.card M) :
    blockRank K z T + 1 ≤ T.card*(j-1) + finrank A (siteSpan A z T) := by
  obtain ⟨I,hI,hS,hr⟩ := exists_anchor z T
  let k := I.card
  let t := T.card-I.card
  have hm : k+t = T.card := Nat.add_sub_of_le (Finset.card_le_card hI)
  have ht : 1 ≤ t := by dsimp [t]; omega
  change blockRank K z T + 1 ≤ T.card * (j-1) + _
  rw [← hr]
  by_cases hfull : k*j ≤ blockRank K z I
  · let YI := Y.mono hI
    have h2 := blockRank_le_anchor_add_card_mul K z hI (j-2) (fun i hi _ => by
      change coordinateDim (siteField K z I) (z i) ≤ j-2
      have hL : z i ∈ siteSpan A z I := hS ▸ mem_siteSpan_of_mem hi
      have h := relativeDim_add_two_le (YI.generic_of_full hfull) (YI.indep_of_full hfull)
        YI.norm (YI.rank_of_full hfull) (by omega) hj hL (Y.nz i hi) (Y.cap i hi)
      omega)
    change blockRank K z T ≤ blockRank K z I + t * (j-2) at h2
    have he : t*(j-1) = t*(j-2)+t := by
      conv_lhs => rw [show j-1 = (j-2)+1 by omega, Nat.mul_add, Nat.mul_one]
    have hle := YI.block_le
    have hh := add_defect k t j (blockRank K z I) (blockRank K z T+1) 0 (by simpa [k] using hle) (by omega) (by omega)
    simpa only [hm, Nat.add_zero, k] using hh
  · have h1 := blockRank_le_anchor_add_card_mul K z hI (j-1) (fun i hi _ => by
      change coordinateDim (siteField K z I) (z i) ≤ j-1
      have := Y.first_gain hI hS (by omega) hi
      omega)
    have hh := add_defect k t j (blockRank K z I) (blockRank K z T) 1 (by omega) h1 (by omega)
    simpa only [hm,k] using hh




theorem SiteData.whollyNull_gain {z : ι → M → A} {T : Finset ι} {j : ℕ} (Y : SiteData K z T j)
    (B : LinearMap.BilinForm K (M → K)) (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hj : 3 ≤ j) (hT : T.Nonempty) (hN : finrank A (siteSpan A z T) + 2 ≤ Fintype.card M)
    (hn : ∀ v ∈ (extendForm A B).orthogonal (siteSpan A z T), extendForm A B v v = 0) :
    blockRank K z T + 2 ≤ T.card*(j-1) + finrank A (siteSpan A z T) := by
  obtain ⟨I,hI,hS,hr⟩ := exists_anchor z T
  have hIn : I.Nonempty := by
    by_contra! hh
    obtain ⟨u,hu⟩ := hT
    have hv := mem_siteSpan_of_mem (z:=z) hu
    rw [← hS, hh, siteSpan_empty, Submodule.mem_bot] at hv
    exact Y.nz _ hu hv
  have hbad := whollyNull_incompatible_every_deletion B hB hs z I (by omega) (by rw [hS]; exact hn)
  have hdel (i : ι) (hi : i ∈ I) : blockRank K z (I.erase i) < (I.card-1)*j := by
    by_contra! h
    rw [← Finset.card_erase_of_mem hi] at h
    let YJ := Y.mono ((I.erase_subset i).trans hI)
    have hsp := YJ.generic_of_full h
    exact hbad i hi ⟨hsp,endpointGrowth_of_three_le hsp (YJ.indep_of_full h) YJ.norm (fun t ht =>
      (YJ.rank_of_full h t ht).symm ▸ hj)⟩
  have hh := blockRank_add_two_le_of_every_deletion K z I hIn j hdel
  have h1 := blockRank_le_anchor_add_card_mul K z hI (j-1) (fun i hi _ => by
    change coordinateDim (siteField K z I) (z i) ≤ j-1
    have := Y.first_gain hI hS (by omega) hi; omega)
  have h := add_defect I.card (T.card-I.card) j (blockRank K z I) (blockRank K z T) 2 hh h1 (by omega)
  rwa [show I.card + (T.card-I.card) = T.card from Nat.add_sub_of_le (Finset.card_le_card hI),hr] at h




theorem null_rank_full {z : ι → M → A} {T : Finset ι} {j : ℕ} (Y : SiteData K z T j)
    (B : LinearMap.BilinForm K (M → K)) (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hj : 3 ≤ j) (hk : finrank A (siteSpan A z T) < T.card)
    (hN : finrank A (siteSpan A z T) + 2 ≤ Fintype.card M) {p : M → A} {t : M}
    (horth : ∀ i ∈ T, extendForm A B (z i) p = 0) (ht : p t = 1) (hp : extendForm A B p p = 0)
    (hfib : T.card * (j-1) ≤ coordinateDim (coordinateField K p) (tuple z T)) :
    coordinateDim K p + 3 ≤ Fintype.card M := by
  have htower := (coordinateDim_sum K p (tuple z T)).symm.trans (coordinateDim_sum_rev K p (tuple z T))
  change coordinateDim K p + _ = blockRank K z T + coordinateDim (siteField K z T) p at htower
  rcases fullSpan_polar_cost_cases B hB hs z T horth ht hp with ⟨hn,h⟩ | ⟨_,h⟩
  · have := Y.whollyNull_gain B hB hs hj (Finset.card_pos.mp (by omega)) hN hn
    omega
  · have := Y.dependent_gain (by omega) hk hN
    omega

variable [Fintype N]
















omit [DecidableEq ι] in



theorem null_rank_in_proper_plane (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    (hs : B.IsSymm) (hN : 3 ≤ Fintype.card N) {Z : Submodule K (N → K)} (hZ : Z ≠ ⊤)
    {p : N → A} {t : N} (hpZ : p ∈ scalarExtension A Z) (ht : p t = 1) (hp : extendForm A B p p = 0) :
    coordinateDim K p + 3 ≤ Fintype.card N := by
  let : CharZero K := (algebraMap K A).charZero
  have hdim := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hZ)
  rw [finrank_top,finrank_pi] at hdim
  by_cases hn : ∃ v : Z, B v.val v.val ≠ 0
  · have := coordinateDim_add_two_le_finrank B hpZ ht hn hp
    omega
  · push Not at hn
    have hle := le_orthogonal_of_whollyNull B hs (P:=Z) (fun v hv => hn ⟨v,hv⟩)
    have hsmall := finrank_mono hle
    rw [B.finrank_orthogonal hB, finrank_pi] at hsmall
    have := coordinateDim_add_one_le_finrank hpZ ht
    omega



theorem null_rank_proper {z : ι → M → A} {T : Finset ι} {j : ℕ} (Y : SiteData K z T j)
    (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate) (hs : B.IsSymm) (hN : 3 ≤ Fintype.card N)
    {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L) (hZ : L.range ≠ ⊤)
    (hj : 2 ≤ j) (hk : finrank A (siteSpan A z T) < T.card)
    (hM : finrank A (siteSpan A z T) + 2 ≤ Fintype.card M) {p : N → A} {t : N}
    (horth : ∀ i ∈ T, extendForm A B (extendMap A L (z i)) p = 0) (ht : p t = 1) (hp : extendForm A B p p = 0)
    (hfib : T.card * (j-1) ≤ coordinateDim (coordinateField K p) (tuple z T)) :
    coordinateDim K p + 3 ≤ Fintype.card N := by
  by_cases h : p ∈ scalarExtension A L.range
  · exact null_rank_in_proper_plane B hB hs hN hZ h ht hp
  · have hc := null_cost_embed_of_notMem_range B hB hs hL z T horth ht hp h
    have htower := (coordinateDim_sum K p (tuple z T)).symm.trans (coordinateDim_sum_rev K p (tuple z T))
    change coordinateDim K p + _ = blockRank K z T + coordinateDim (siteField K z T) p at htower
    have := Y.dependent_gain hj hk hM
    omega

end
end Erdos1083.SecantCount
