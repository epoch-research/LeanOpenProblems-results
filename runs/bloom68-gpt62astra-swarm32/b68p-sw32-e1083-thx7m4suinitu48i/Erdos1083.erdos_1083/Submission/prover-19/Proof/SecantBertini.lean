import Submission.Proof.SecantCount
import Submission.Proof.SecantSupport
import Submission.Proof.SecantBadFormat

/-! # Real generic null hyperplanes: strict bad-locus codimension

Work in the original ambient coordinates. The support is only required to detect proper
linear cuts at a point of full coordinate rank, as supplied by either `DenseAt` or a real
linearly clean semialgebraic piece. No regularity of the divisorial fiber is required.
-/

namespace Erdos1083.SecantBertini
open Module Submodule LinearMap RealRank SecantField SecantBlocks SecantPolar SecantEmbed
open SecantGenericPolar SecantCount SecantRealData SecantSupport SecantBad
noncomputable section

variable {K N : Type*} [Field K] [Algebra K ℝ] [Fintype N] [Countable K]

omit [Fintype N] in
private lemma sites_le {ι : Type*} (w : ι → N → ℝ) (T : Finset ι) {U : Submodule ℝ (N → ℝ)}
    (hw : ∀ i ∈ T, w i ∈ U) : siteSpan ℝ w T ≤ U := by
  exact Finset.sup_le fun i hi => (span_singleton_le_iff_mem _ _).mpr (hw i hi)




theorem point_bound (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hN : 3 ≤ Fintype.card N) {Y : Set (N → ℝ)} {j : ℕ} (hj : 3 ≤ j) (hd : Detects K Y j)
    (hyn : ∀ x ∈ Y, x ∉ vSpan K x) (Z0 : Submodule K (N → K))
    (hZ : span ℝ Y = scalarExtension ℝ Z0) {p : N → ℝ} {t : N} (ht : p t = 1)
    (hp : p ∈ bad (extendForm ℝ B) Y j) : coordinateDim K p + 3 ≤ Fintype.card N := by
  classical
  let C := extendForm ℝ B
  obtain ⟨hpp,H,hH,hβ⟩ := mem_bad.mp hp
  let S := {x | x ∈ Y ∧ x ∈ H ∧ C x p = 0}
  have hS : S.Nonempty := by
    by_contra! h
    have hdim : dim S = 0 := by
      rw [h, dim]
      have ha : active (∅ : Set (N → ℝ)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro J hJ
        have he : (interior (project ((↑) : J → N) (∅ : Set (N → ℝ)))).Nonempty := (Finset.mem_filter.mp hJ).2
        simp [project] at he
      simp [ha]
    change _ ≤ dim S at hβ
    omega
  let T := (Finset.univ : Finset (Fin (Fintype.card N)))
  obtain ⟨w,hw,hR⟩ := exists_fiber_tuple (K:=K) p (Fintype.card N) hS hβ
  have hwY : ∀ i, w i ∈ Y := fun i => (hw i).1
  have hwB : ∀ i ∈ T, C (w i) p = 0 := fun i _ => (hw i).2.2
  have hwH := sites_le w T (U:=H) (fun i _ => (hw i).2.1)
  have hwk := finrank_mono hwH
  have hcard : T.card = Fintype.card N := by simp only [T, Finset.card_univ, Fintype.card_fin]
  have hSpanN := (span ℝ Y).finrank_le
  rw [finrank_pi] at hSpanN
  let F := coordinateField K p
  have hfib : T.card*(j-1) ≤ blockRank F w T := by
    rwa [hcard, show blockRank F w T = _ from blockRank_univ F w]
  by_cases htop : span ℝ Y = ⊤
  · have hY := hd.fullSpan_of_notMem htop w T (fun i _ => hwY i) (fun i _ => hyn _ (hwY i))
    apply null_rank_full hY B hB hs hj (by omega) (by omega) hwB ht hpp hfib
  · let M := Fin (finrank K Z0)
    have hM : finrank ℝ (span ℝ Y) = Fintype.card M := by rw [hZ, finrank_scalarExtension, Fintype.card_fin]
    obtain ⟨L,hL,hrL⟩ := exists_embedding_of_finrank (M:=M) Z0 (Fintype.card_fin ..).symm
    have hW : span ℝ Y = (extendMap ℝ L).range := by rw [hZ, range_extendMap, hrL]
    obtain ⟨z,hz,_,_⟩ := exists_decode_sites hL w (fun i => by rw [← range_extendMap, ← hW]; exact subset_span (hwY i))
    have hzr := finrank_siteSpan_extendMap (A:=ℝ) hL z T
    have he : (fun i => extendMap ℝ L (z i)) = w := funext hz
    rw [he] at hzr
    have hY := hd.anchored_of_notMem hL hW z T (fun i _ => hz i ▸ hwY i) (fun i _ => hz i ▸ hyn _ (hwY i))
    have hproper : L.range ≠ ⊤ := by
      intro h
      apply htop
      apply Submodule.eq_top_of_finrank_eq
      rw [hZ, ← hrL, finrank_scalarExtension, h, finrank_top, finrank_pi, finrank_pi]
    refine null_rank_proper hY B hB hs hN hL hproper (by omega) (by omega) (by omega)
      (fun i hi => hz i ▸ hwB i hi) ht hpp ?_
    change _ ≤ blockRank F z T
    have hR' := blockRank_extendMap (A:=ℝ) (extendMap_injective F hL) z T
    simp only [extendMap_tower,he] at hR'
    exact hfib.trans_eq hR'



theorem point_bound_grade (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hN : 3 ≤ Fintype.card N) {Y : Set (N → ℝ)} {j : ℕ} (hj : 3 ≤ j) (hd : Detects K Y j)
    {b g : (N → K) →ₗ[K] K} (hb : ∀ x ∈ Y, extendGrade ℝ b x = 1) (Z0 : Submodule K (N → K))
    (hZ : span ℝ Y = scalarExtension ℝ Z0) {p : N → ℝ} (hg : extendGrade ℝ g p = 1)
    (hp : p ∈ bad (extendForm ℝ B) Y j) : coordinateDim K p + 3 ≤ Fintype.card N := by
  classical
  have hp0 : p ≠ 0 := by intro h; simp [h] at hg
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hp0
  change p t ≠ 0 at ht
  let q := (p t)⁻¹ • p
  have he : q t = 1 := inv_mul_cancel₀ ht
  have hq := point_bound B hB hs hN hj hd (fun _ hx => notMem_vSpan_of_grade b (hb _ hx)) Z0 hZ he
    (smul_mem_bad (p t)⁻¹ hp)
  let F := coordinateField K q
  have hF (i) : q i ∈ F := IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
  have hgF : extendGrade ℝ g q ∈ F := F.sum_mem (fun i _ => F.mul_mem (F.algebraMap_mem _) (hF i))
  have hcg : extendGrade ℝ g q = (p t)⁻¹ := by rw [show q = _ from rfl, map_smul, hg, smul_eq_mul, mul_one]
  have hc : p t ∈ F := by simpa only [hcg, inv_inv] using F.inv_mem hgF
  have hpc : coordinateDim K p ≤ coordinateDim K q := coordinateDim_le_of_mem (fun i => by
    have := F.mul_mem hc (hF i)
    simpa only [q, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht, one_mul] using this)
  omega

omit [Countable K] [Algebra K ℝ] [Fintype N] in
private lemma orthogonal_sup {V : Type*} [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V)
    (U Z : Submodule K V) : B.orthogonal (U ⊔ Z) = B.orthogonal U ⊓ B.orthogonal Z := by
  apply le_antisymm (le_inf (B.orthogonal_le le_sup_left) (B.orthogonal_le le_sup_right))
  rintro x ⟨hx,hx'⟩ y hy
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
  simp only [map_add, LinearMap.add_apply, hx u hu, hx' z hz, add_zero]

omit [Countable K] [Algebra K ℝ] in


theorem codim_trace (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    (hs : B.IsSymm) (U Z : Submodule K (N → K)) :
    finrank K ↥(B.orthogonal U ⊓ Z) + finrank K (U.map (B.orthogonal Z).mkQ) = finrank K Z := by
  let W := B.orthogonal Z
  have r := (W.mkQ.domRestrict U).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ker_mkQ, ← finrank_map_subtype_eq U, map_comap_subtype] at r
  have hi := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hb := B.finrank_orthogonal hB (U ⊔ W)
  have horth : B.orthogonal W = Z := B.orthogonal_orthogonal hB hs.isRefl Z
  rw [orthogonal_sup, horth] at hb
  have hw : finrank K W = finrank K (N → K) - finrank K Z := B.finrank_orthogonal hB _
  have hZ := Z.finrank_le
  have hUW := (U ⊔ W).finrank_le
  change finrank K ↥(B.orthogonal U ⊓ Z) + finrank K (U.map W.mkQ) = finrank K Z
  omega



theorem subset_bad_of_high (B : LinearMap.BilinForm ℝ (N → ℝ)) (hB : B.Nondegenerate)
    (hs : B.IsSymm) (Y : Set (N → ℝ)) (j : ℕ) (U : Submodule ℝ (N → ℝ))
    (hnull : ∀ p ∈ U, B p p = 0)
    (htrace : j - 1 ≤ dim (Y ∩ (B.orthogonal U : Set (N → ℝ))))
    (hr : 2 ≤ finrank ℝ (U.map (B.orthogonal (span ℝ Y)).mkQ)) : (U : Set _) ⊆ bad B Y j := by
  intro p hp
  have hcod := codim_trace B hB hs U (span ℝ Y)
  refine ⟨hnull p hp, B.orthogonal U ⊓ span ℝ Y, by omega,
    htrace.trans (Finset.sup_mono (active_mono (by
      intro v hv
      exact ⟨hv.1, ⟨hv.2, subset_span hv.1⟩, hs.eq_iff.mp (hv.2 p hp)⟩)))⟩

end
end Erdos1083.SecantBertini
