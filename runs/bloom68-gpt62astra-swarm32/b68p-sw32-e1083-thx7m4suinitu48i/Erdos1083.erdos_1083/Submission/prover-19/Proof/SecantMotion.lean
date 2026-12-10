import Submission.Proof.SecantGenericPolar
import Submission.Proof.SecantBlocks

/-! # Generic anchors and the relative dimension of dependent sites

We differentiate actual linear relations over a characteristic-zero field, without smoothness
or flatness assumptions on a variety. The quantitative hypothesis used for the anchors is
noncontainment in proper linear spaces over previously chosen coordinates.
-/

namespace Erdos1083.SecantMotion
open SecantField SecantPolar SecantGenericPolar SecantBlocks
open Module Submodule LinearMap KaehlerDifferential
noncomputable section

section Descent
variable {K F A N : Type*} [Field K] [Field F] [Field A] [Algebra K F] [Algebra K A] [Algebra F A]
  [IsScalarTower K F A] [Fintype N]

omit [Fintype N] in

theorem coordinateDim_map (x : N → F) : coordinateDim K (extendVec A x) = coordinateDim K x := by
  let f := IsScalarTower.toAlgHom K F A
  have hmap : (coordinateField K x).map f = coordinateField K (extendVec A x) := by
    rw [coordinateField, IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  let e := ((coordinateField K x).equivMap f).trans (IntermediateField.equivOfEq hmap)
  have he := congrArg Cardinal.toNat e.lift_trdeg_eq
  simpa only [Cardinal.toNat_lift] using he.symm




theorem vSpan_extendVec [CharZero F] [CharZero A] (x : N → F) :
    vSpan K (extendVec A x) = scalarExtension A (vSpan K x) := by
  classical
  apply Submodule.eq_of_le_of_finrank_le _
    (by rw [finrank_scalarExtension, finrank_vSpan_eq_trdeg, finrank_vSpan_eq_trdeg, ← coordinateDim];
        exact le_of_eq (coordinateDim_map (K := K) (A := A) x).symm)
  intro v hv
  obtain ⟨δ, hδ⟩ := (mem_vSpan_iff K _ _).mp hv
  let W := dSpan K x
  let b := finBasis F W
  let T := (δ.compAlgebraMap F).liftKaehlerDifferential.domRestrict W
  let u (i) : vSpan K x := ⟨evalDualDSpan K x (b.coord i), by
    rw [← range_evalDualDSpan]; exact ⟨_, rfl⟩⟩
  apply mem_scalarExtension_of_coords u (fun i => T (b i))
  intro n
  let a : W := ⟨D K F (x n), d_mem_dSpan K x n⟩
  have hTa : T a = v n := ((δ.compAlgebraMap F).liftKaehlerDifferential_comp_D (x n)).trans (hδ n)
  have h := congrArg T (b.sum_repr a)
  change v n = ∑ i, T (b i) * algebraMap F A (b.repr a i)
  simpa only [map_sum, map_smul, Algebra.smul_def, mul_comm _ (T _), hTa] using h.symm

end Descent

section Growth
variable {K A ι N : Type*} [Field K] [Field A] [Algebra K A] [CharZero A] [Fintype N] [DecidableEq ι]

omit [DecidableEq ι] in


theorem notMem_siteSpan_sup_vSpan {z : ι → N → A} {I : Finset ι} {i t : ι} (hi : i ∈ I)
    (hsp : SpansOver (siteField K z I) (z t))
    (hproper : siteSpan A z I ⊔ vSpan K (z i) ≠ ⊤) : z t ∉ siteSpan A z I ⊔ vSpan K (z i) := by
  let F := siteField K z I
  let zi (n : N) : F := ⟨z i n, IntermediateField.subset_adjoin K _ ⟨(⟨i, hi⟩, n), rfl⟩⟩
  let U := priorPlane K z I ⊔ vSpan K zi
  have he : scalarExtension A U = siteSpan A z I ⊔ vSpan K (z i) := by
    change scalarExtension A (priorPlane K z I ⊔ vSpan K zi) = _
    rw [scalarExtension_sup, scalarExtension_priorPlane, ← vSpan_extendVec]; rfl
  intro h
  have hU := hsp U (he ▸ h)
  apply hproper
  apply Submodule.eq_top_of_finrank_eq
  rw [← he, finrank_scalarExtension, hU, finrank_top, finrank_pi, finrank_pi]

omit [DecidableEq ι] [Fintype N] [CharZero A] in

theorem notMem_vSpan_of_coord_one {z : N → A} {t : N} (ht : z t = 1) : z ∉ vSpan K z := by
  intro h
  obtain ⟨δ, hδ⟩ := (mem_vSpan_iff K z z).mp h
  simpa only [ht, Derivation.map_one_eq_zero, zero_ne_one] using hδ t

private theorem finrank_siteSpan_sup_vSpan_aux {z : ι → N → A} (i : ι) (ht : z i ∉ vSpan K (z i))
    (J : Finset ι) (hi : i ∉ J) (hsp : GenericSpanning K z (insert i J)) :
    finrank A ↥(siteSpan A z (insert i J) ⊔ vSpan K (z i)) =
      min (Fintype.card N) (J.card + 1 + coordinateDim K (z i)) := by
  induction J using Finset.induction_on with
  | empty =>
    have hdim : finrank A ↥(siteSpan A z (insert i ∅) ⊔ vSpan K (z i)) = 1 + coordinateDim K (z i) := by
      rw [siteSpan_insert, siteSpan_empty, bot_sup_eq, sup_comm, finrank_sup_span_singleton
        ht, finrank_vSpan_eq_trdeg, add_comm]
    have hle := (siteSpan A z (insert i ∅) ⊔ vSpan K (z i)).finrank_le
    simp only [Finset.card_empty, zero_add, hdim, min_eq_right (by simpa only [hdim,finrank_pi] using hle)]
  | @insert t J htJ ih =>
    have hit : i ≠ t := fun h => hi (h ▸ Finset.mem_insert_self ..)
    have hiJ : i ∉ J := fun h => hi (Finset.mem_insert_of_mem h)
    have hIJ : insert i J ⊆ insert i (insert t J) := Finset.insert_subset_insert _ (Finset.subset_insert _ _)
    have hprev := ih hiJ (hsp.mono hIJ)
    let W := siteSpan A z (insert i J) ⊔ vSpan K (z i)
    have hw : siteSpan A z (insert i (insert t J)) ⊔ vSpan K (z i) = W ⊔ A ∙ z t := by
      rw [Finset.insert_comm, siteSpan_insert, sup_right_comm]
    rw [hw, Finset.card_insert_of_notMem htJ]
    change finrank A W = _ at hprev
    by_cases htop : W = ⊤
    · rw [htop,finrank_top,finrank_pi] at hprev
      rw [htop,top_sup_eq,finrank_top,finrank_pi]
      have := min_le_right (Fintype.card N) (J.card+1+coordinateDim K (z i))
      rw [← hprev] at this
      apply Eq.symm
      apply min_eq_left
      omega
    · have htW := notMem_siteSpan_sup_vSpan (Finset.mem_insert_self ..)
          (hsp _ hIJ t (by simp) (by simp [htJ, Ne.symm hit])) htop
      rw [finrank_sup_span_singleton (show z t ∉ W from htW)]
      have hle := (W ⊔ A ∙ z t).finrank_le
      rw [finrank_sup_span_singleton (show z t ∉ W from htW), finrank_pi] at hle
      change finrank A W + 1 = _
      by_cases h : Fintype.card N ≤ J.card + 1 + coordinateDim K (z i)
      · rw [min_eq_left h] at hprev; omega
      · rw [min_eq_right (le_of_not_ge h)] at hprev
        rw [min_eq_right (by omega)]
        omega



theorem finrank_siteSpan_sup_vSpan {z : ι → N → A} {I : Finset ι} {i : ι}
    (hi : i ∈ I) (hsp : GenericSpanning K z I) (ht : z i ∉ vSpan K (z i)) :
    finrank A ↥(siteSpan A z I ⊔ vSpan K (z i)) =
      min (Fintype.card N) (I.card + coordinateDim K (z i)) := by
  have he := Finset.insert_erase hi
  have h₁ : GenericSpanning K z (insert i (I.erase i)) := by rw [he]; exact hsp
  have hh := finrank_siteSpan_sup_vSpan_aux (K:=K) (z:=z) i ht (I.erase i) (Finset.notMem_erase _ _) h₁
  rwa [he, Finset.card_erase_add_one hi] at hh



theorem endpointGrowth_of_three_le {z : ι → N → A} {I : Finset ι}
    (hsp : GenericSpanning K z I) (hind : IndependentDimensions K z I)
    (hn : ∀ i ∈ I, z i ∉ vSpan K (z i)) (hj : ∀ i ∈ I, 3 ≤ coordinateDim K (z i)) :
    EndpointGrowth K z I := by
  apply endpointGrowth_of_independent_ambient_span z I hsp hind
  rintro ⟨i,hi⟩ hcard
  refine ⟨i,hi, Submodule.eq_top_of_finrank_eq ?_⟩
  rw [finrank_siteSpan_sup_vSpan hi hsp (hn i hi), finrank_pi, min_eq_left]
  have := hj i hi
  omega

end Growth

section Motion
variable {K A ι N : Type*} [Field K] [Field A] [Algebra K A] [CharZero A] [Fintype N]

omit [CharZero A] [Fintype N] in

theorem velocity_sum_smul [Fintype ι] (z : ι → N → A) (c : ι → A) (δ : Derivation K A A) :
    velocity K (∑ i, c i • z i) δ = (∑ i, δ (c i) • z i) + ∑ i, c i • velocity K (z i) δ := by
  funext n
  simp only [velocity_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz,
    Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring




theorem vSpan_le_sup_of_sum {z : ι → N → A} {I : Finset ι} (c : I → A)
    (hind : IndependentDimensions K z I) (i : I) (hc : c i ≠ 0) :
    vSpan K (z i) ≤ siteSpan A z I ⊔ vSpan K (∑ t : I, c t • z t) := by
  classical
  intro v hv
  obtain ⟨δ, hδ, hz⟩ := exists_oneSite_derivation K (fun t : I => z t) hind i hv
  let L := siteSpan A z I
  have hfix : ∑ t : I, c t • velocity K (z t) δ = c i • v := by
    rw [Finset.sum_eq_single i, show velocity K (z i) δ = v from funext hδ]
    · intro j _ hji
      rw [show velocity K (z j) δ = 0 from funext (hz j hji), smul_zero]
    · simp
  let x := ∑ t : I, c t • z t
  have hd : velocity K x δ = (∑ t : I, δ (c t) • z t) + c i • v := by
    rw [show x = _ from rfl, velocity_sum_smul, hfix]
  have h₁ : ∑ t : I, δ (c t) • z t ∈ L := by
    apply L.sum_mem
    intro t _
    exact L.smul_mem _ ((Finset.le_sup (s := I) (f := fun t => A ∙ z t) t.property) (mem_span_singleton_self _))
  have h₂ : velocity K x δ ∈ vSpan K x := ⟨δ,rfl⟩
  have h₃ : c i • v ∈ L ⊔ vSpan K x := by
    convert (L ⊔ vSpan K x).sub_mem (mem_sup_right h₂) (mem_sup_left h₁) using 1
    rw [hd, add_sub_cancel_left]
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using (L ⊔ vSpan K x).smul_mem (c i)⁻¹ h₃

omit [CharZero A] [Fintype N] in

theorem relativeVSpan_le_siteSpan {z : ι → N → A} {x : N → A} {I : Finset ι}
    (hx : x ∈ siteSpan A z I) : relativeVSpan K x (siteCoords z I) ≤ siteSpan A z I := by
  rw [relativeVSpan_eq_vSpan, ← scalarExtension_priorPlane (K:=K)]
  rintro _ ⟨δ,rfl⟩
  exact velocity_mem_scalarExtension (priorPlane K z I) ((scalarExtension_priorPlane (K:=K) z I).symm ▸ hx) δ

omit [CharZero A] [Fintype N] in
theorem relativeVSpan_le_vSpan {J : Type*} (x : N → A) (y : J → A) : relativeVSpan K x y ≤ vSpan K x := by
  intro v hv
  obtain ⟨δ,h₁,_⟩ := (mem_relativeVSpan_iff K _ _ v).mp hv
  exact (mem_vSpan_iff K _ v).mpr ⟨δ,h₁⟩

variable [DecidableEq ι]



theorem relativeDim_add_two_le {z : ι → N → A} {x : N → A} {I : Finset ι} {j : ℕ}
    (hsp : GenericSpanning K z I) (hind : IndependentDimensions K z I)
    (hn : ∀ i ∈ I, z i ∉ vSpan K (z i)) (hjr : ∀ i ∈ I, coordinateDim K (z i) = j)
    (hN : I.card + 2 ≤ Fintype.card N) (hj : 2 ≤ j)
    (hL : x ∈ siteSpan A z I) (hx : x ≠ 0) (hdx : coordinateDim K x ≤ j) :
    coordinateDim (siteField K z I) x + 2 ≤ j := by
  classical
  have hrepr := hL
  rw [siteSpan_eq_span] at hrepr
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hrepr
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hz
    exact hx (by simpa only [hz, zero_smul, Finset.sum_const_zero] using hc.symm)
  have hW := vSpan_le_sup_of_sum c hind i hi
  rw [hc] at hW
  let L := siteSpan A z I
  have hdW := Submodule.finrank_mono (sup_le (show L ≤ L ⊔ vSpan K x from le_sup_left) hW)
  have hdV := Submodule.finrank_mono (le_inf (relativeVSpan_le_siteSpan (K:=K) hL) (relativeVSpan_le_vSpan x (siteCoords z I)))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L (vSpan K x)
  have hdiff := finrank_siteSpan_sup_vSpan i.property hsp (hn i i.property)
  have hLk : finrank A L = I.card := finrank_siteSpan_eq_card z I hsp (by omega)
  change finrank A ↥(L ⊔ vSpan K (z i)) ≤ _ at hdW
  change finrank A ↥(L ⊔ vSpan K (z i)) = _ at hdiff
  change finrank A (relativeVSpan K x (siteCoords z I)) ≤ finrank A ↥(L ⊓ vSpan K x) at hdV
  rw [hdiff,hjr i i.property] at hdW
  rw [hLk,finrank_vSpan_eq_trdeg] at hsum
  rw [finrank_relativeVSpan_eq_trdeg] at hdV
  change coordinateDim (siteField K z I) x ≤ _ at hdV
  have hmin := le_min hN (Nat.add_le_add_left hj I.card)
  change _ = I.card + coordinateDim K x at hsum
  omega

end Motion
end
end Erdos1083.SecantMotion
