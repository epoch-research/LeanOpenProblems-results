import Submission.Proof.SecantGenericSpan

/-! # The sharp generic polar and the obstruction on every deletion

`polarRank B S` is the rank of the restriction of `B` to `Sᗮ`.
The endpoint uses actual coordinate derivations. In the orthogonal decomposition
`x = s + p`, the coefficients of `s` need not be constants. Its derivative
*does*, however, stay in the constant-defined prior span. Thus a null identity
for `p` forces every velocity of `x` modulo that span to be orthogonal to `p`.
-/

namespace Erdos1083.SecantGenericPolar

open Module Submodule LinearMap SecantRank SecantField SecantPolar

noncomputable section

section Differential
variable {F A N : Type*} [Field F] [Field A] [Algebra F A]




theorem velocity_mem_scalarExtension (U : Submodule F (N → F)) {x : N → A}
    (hx : x ∈ scalarExtension A U) (δ : Derivation F A A) : velocity F x δ ∈ scalarExtension A U := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    have h : velocity F (extendVec A u.val) δ = 0 := funext fun n => δ.map_algebraMap (u.val n)
    rw [h]; exact zero_mem _
  | zero =>
    have h : velocity F (0 : N → A) δ = 0 := funext fun _ => map_zero δ
    rw [h]; exact zero_mem _
  | add u v _ _ hu hv =>
    have h : velocity F (u + v) δ = velocity F u δ + velocity F v δ := funext fun n => map_add δ _ _
    rw [h]; exact add_mem hu hv
  | smul c u hu hdu =>
    have h : velocity F (c • u) δ = c • velocity F u δ + δ c • u := by
      funext n
      change δ (c * u n) = c * δ (u n) + δ c * u n
      rw [δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (u n)]
    rw [h]; exact add_mem (smul_mem _ _ hdu) (smul_mem _ _ hu)

variable [Fintype N]



theorem derivation_extendForm (B : LinearMap.BilinForm F (N → F)) (δ : Derivation F A A)
    (x y : N → A) : δ (extendForm A B x y) =
      extendForm A B (velocity F x δ) y + extendForm A B x (velocity F y δ) := by
  classical
  simp only [extendForm, Matrix.toBilin'_apply, Matrix.map_apply, map_sum, velocity_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [δ.leibniz, δ.map_algebraMap, smul_eq_mul]
  ring

variable [NeZero (2 : A)]





theorem eq_zero_of_null_orthogonal_component (B : LinearMap.BilinForm F (N → F))
    (hB : B.Nondegenerate) (hs : B.IsSymm) (U : Submodule F (N → F)) {x p : N → A}
    (hp : p ∈ (extendForm A B).orthogonal (scalarExtension A U)) (hxp : x - p ∈ scalarExtension A U)
    (hfill : (A ∙ x ⊔ vSpan F x).map (scalarExtension A U).mkQ = ⊤)
    (hn : extendForm A B p p = 0) : p = 0 := by
  let S := scalarExtension A U
  let C := extendForm A B
  have hc := extendForm_isSymm A hs
  have hS : S ≤ (C p).ker := fun u hu => hc.eq_iff.mp (hp u hu)
  have hx : C p x = 0 := by
    have h : C p (x - p) = 0 := hS hxp
    rw [map_sub, hn, sub_zero] at h
    exact h
  have hV : vSpan F x ≤ (C p).ker := by
    intro v hv
    obtain ⟨δ, hδ⟩ := (mem_vSpan_iff F x v).mp hv
    have hd := derivation_extendForm B δ p p
    rw [hn, map_zero, hc.eq (velocity F p δ) p] at hd
    have hdp : C p (velocity F p δ) = 0 :=
      (mul_eq_zero.mp (show 2 * C p (velocity F p δ) = 0 by rw [two_mul]; exact hd.symm)).resolve_left
        (NeZero.ne _)
    have hsub := velocity_mem_scalarExtension U hxp δ
    have he : velocity F (x - p) δ = v - velocity F p δ := funext fun n =>
      (map_sub δ (x n) (p n)).trans (congrArg (· - δ (p n)) (hδ n))
    have hh : C p (velocity F (x - p) δ) = 0 := hS hsub
    rwa [he, map_sub, hdp, sub_zero] at hh
  have htop : S ⊔ (A ∙ x ⊔ vSpan F x) ≤ (C p).ker :=
    sup_le hS (sup_le ((span_singleton_le_iff_mem _ _).mpr hx) hV)
  rw [(map_mkQ_eq_top _ _).mp hfill] at htop
  exact (extendForm_nondegenerate A hB).1 p fun v => htop (show v ∈ ⊤ from trivial)


theorem orthogonal_component_nonnull (B : LinearMap.BilinForm F (N → F))
    (hB : B.Nondegenerate) (hs : B.IsSymm) (U : Submodule F (N → F)) {x p : N → A}
    (hx : x ∉ scalarExtension A U) (hp : p ∈ (extendForm A B).orthogonal (scalarExtension A U))
    (hxp : x - p ∈ scalarExtension A U)
    (hfill : (A ∙ x ⊔ vSpan F x).map (scalarExtension A U).mkQ = ⊤) : extendForm A B p p ≠ 0 := by
  intro h
  have hp0 := eq_zero_of_null_orthogonal_component B hB hs U hp hxp hfill h
  exact hx (by simpa only [hp0, sub_zero] using hxp)

end Differential

section Orthogonal
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]



theorem rad_extend_eq_bot_of_orthogonal_nonnull (B : LinearMap.BilinForm K V)
    (hs : B.IsSymm) {S : Submodule K V} {p : V} (hS : rad B S = ⊥) (hp : p ∈ B.orthogonal S)
    (hn : B p p ≠ 0) : rad B (S ⊔ K ∙ p) = ⊥ := by
  apply bot_unique
  intro w hw
  obtain ⟨s, hsm, v, hv, hwv⟩ := mem_sup.mp hw.1
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hv
  have he := hw.2 p (mem_sup_right (mem_span_singleton_self p))
  rw [← hwv, map_add, map_smul, smul_eq_mul, hs.eq_iff.mp (hp s hsm), zero_add] at he
  have hc := (mul_eq_zero.mp he).resolve_right hn
  rw [hc, zero_smul, add_zero] at hwv
  have hrad : w ∈ rad B S := ⟨hwv ▸ hsm, B.orthogonal_le le_sup_left hw.2⟩
  rwa [hS] at hrad



theorem orthogonal_complement_of_rad_eq_bot [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (hs : B.IsSymm) {S : Submodule K V} (hS : rad B S = ⊥) :
    IsCompl S (B.orthogonal S) ∧ (B.restrict (B.orthogonal S)).Nondegenerate ∧
      finrank K (B.orthogonal S) = finrank K V - finrank K S := by
  refine ⟨(B.isCompl_orthogonal_iff_disjoint hs.isRefl).mpr (disjoint_iff.mpr hS),
    B.nondegenerate_restrict_of_disjoint_orthogonal hs.isRefl (disjoint_iff.mpr ?_), B.finrank_orthogonal hB S⟩
  exact (rad_orthogonal B hB hs S).trans hS

end Orthogonal

section EndpointStep
variable {F A N : Type*} [Field F] [Field A] [Algebra F A] [Fintype N] [NeZero (2 : A)]



theorem rad_extend_eq_bot_of_projected_span (B : LinearMap.BilinForm F (N → F))
    (hB : B.Nondegenerate) (hs : B.IsSymm) (U : Submodule F (N → F)) (x : N → A)
    (hS : rad (extendForm A B) (scalarExtension A U) = ⊥)
    (hfill : (A ∙ x ⊔ vSpan F x).map (scalarExtension A U).mkQ = ⊤) :
    rad (extendForm A B) (scalarExtension A U ⊔ A ∙ x) = ⊥ := by
  let C := extendForm A B
  let S := scalarExtension A U
  have hcomp := (orthogonal_complement_of_rad_eq_bot C (extendForm_nondegenerate A hB)
    (extendForm_isSymm A hs) hS).1
  by_cases hx : x ∈ S
  · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr hx)]; exact hS
  obtain ⟨s, p, hsS, hp, hsp⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hcomp.codisjoint x
  have hxp : x - p ∈ S := (eq_sub_of_add_eq hsp) ▸ hsS
  have hn := orthogonal_component_nonnull B hB hs U hx hp hxp hfill
  have he : S ⊔ A ∙ x = S ⊔ A ∙ p := by
    refine le_antisymm (sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr ?_))
      (sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr ?_))
    · exact mem_sup.mpr ⟨s, hsS, p, mem_span_singleton_self p, hsp⟩
    · exact mem_sup.mpr ⟨-s, S.neg_mem hsS, x, mem_span_singleton_self x, by rw [← hsp, neg_add_cancel_left]⟩
  change rad C (S ⊔ A ∙ x) = ⊥
  rw [he]
  exact rad_extend_eq_bot_of_orthogonal_nonnull C (extendForm_isSymm A hs) hS hp hn

end EndpointStep

section GenericTuple
variable {K A N ι : Type*} [Field K] [Field A] [Algebra K A]




def projectedSiteBlock (K : Type*) [Field K] [Algebra K A] (z : ι → N → A) (J : Finset ι) (i : ι) :
    Submodule A ((N → A) ⧸ siteSpan A z J) :=
  (A ∙ z i ⊔ relativeVSpan K (z i) (siteCoords z J)).map (siteSpan A z J).mkQ


theorem projectedSiteBlock_eq_top_iff (z : ι → N → A) (J : Finset ι) (i : ι) :
    projectedSiteBlock K z J i = ⊤ ↔
      siteSpan A z J ⊔ A ∙ z i ⊔ relativeVSpan K (z i) (siteCoords z J) = ⊤ := by
  rw [projectedSiteBlock, map_mkQ_eq_top, sup_assoc]

variable [Fintype N] [NeZero (2 : A)]



theorem rad_extend_siteSpan_eq_bot (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    (hs : B.IsSymm) (z : ι → N → A) (J : Finset ι) (i : ι) (hg : GenericSpanning K z J)
    (hx : SpansOver (siteField K z J) (z i))
    (hfill : rad (extendForm A B) (siteSpan A z J) = ⊥ → projectedSiteBlock K z J i = ⊤) :
    rad (extendForm A B) (siteSpan A z J ⊔ A ∙ z i) = ⊥ := by
  by_cases hr : rad (extendForm A B) (siteSpan A z J) = ⊥
  · let F := siteField K z J
    have h := hfill hr
    rw [projectedSiteBlock, relativeVSpan_eq_vSpan] at h
    have hh := rad_extend_eq_bot_of_projected_span (extendForm F B) (extendForm_nondegenerate F hB)
      (extendForm_isSymm F hs) (priorPlane K z J) (z i)
      (by rw [scalarExtension_priorPlane, extendForm_tower]; exact hr)
      (by rw [scalarExtension_priorPlane]; exact h)
    rw [scalarExtension_priorPlane, extendForm_tower] at hh
    exact hh
  · exact rad_extend_eq_bot_of_pairing _ (extendForm_isSymm A hs)
      (finrank_rad_siteSpan_le_one B hB hs z J hg) (exists_site_rad_pairing B hB z J i hx hr)

variable [DecidableEq ι]




def EndpointGrowth (K : Type*) [Field K] [Algebra K A] (z : ι → N → A) (I : Finset ι) : Prop :=
  I.Nonempty → I.card + 3 = Fintype.card N →
    ∃ i ∈ I, 4 ≤ finrank A (projectedSiteBlock K z (I.erase i) i)

omit [NeZero (2 : A)] in

theorem finrank_quotient_erase_eq_four (z : ι → N → A) (I : Finset ι) (hg : GenericSpanning K z I)
    (ht : I.card + 3 = Fintype.card N) {i : ι} (hi : i ∈ I) :
    finrank A ((N → A) ⧸ siteSpan A z (I.erase i)) = 4 := by
  have hc := Finset.card_erase_of_mem hi
  have hd := finrank_siteSpan_eq_card z (I.erase i) (hg.mono (I.erase_subset i)) (by omega)
  have hq := (siteSpan A z (I.erase i)).finrank_quotient_add_finrank
  rw [hd, hc, finrank_pi] at hq
  have := Finset.card_pos.mpr (show I.Nonempty from ⟨i, hi⟩)
  omega



theorem rad_siteSpan_endpoint (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    (hs : B.IsSymm) (z : ι → N → A) (I : Finset ι) (hg : GenericSpanning K z I)
    (ht : I.card + 3 = Fintype.card N) (hgrow : EndpointGrowth K z I) :
    rad (extendForm A B) (siteSpan A z I) = ⊥ := by
  by_cases hI : I.Nonempty
  · obtain ⟨i, hi, h4⟩ := hgrow hI ht
    have hq4 := finrank_quotient_erase_eq_four z I hg ht hi
    have htop : projectedSiteBlock K z (I.erase i) i = ⊤ := Submodule.eq_top_of_finrank_eq
      ((projectedSiteBlock K z (I.erase i) i).finrank_le.antisymm (hq4 ▸ h4))
    rw [← siteSpan_erase_sup z hi]
    exact rad_extend_siteSpan_eq_bot B hB hs z (I.erase i) i (hg.mono (I.erase_subset i))
      (hg _ (I.erase_subset i) i hi (Finset.notMem_erase _ _)) (fun _ => htop)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, siteSpan_empty, rad, bot_inf_eq]


theorem polarRank_eq_three_endpoint (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    (hs : B.IsSymm) (z : ι → N → A) (I : Finset ι) (hg : GenericSpanning K z I)
    (ht : I.card + 3 = Fintype.card N) (hgrow : EndpointGrowth K z I) :
    polarRank (extendForm A B) (siteSpan A z I) = 3 := by
  rw [polarRank_eq _ (extendForm_nondegenerate A hB) (extendForm_isSymm A hs),
    rad_siteSpan_endpoint B hB hs z I hg ht hgrow, finrank_siteSpan_eq_card z I hg (by omega),
    finrank_bot, finrank_pi]
  omega

omit [DecidableEq ι] [NeZero (2 : A)] in

theorem three_le_polarRank_before_endpoint (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    (hs : B.IsSymm) (z : ι → N → A) (I : Finset ι) (hg : GenericSpanning K z I)
    (ht : I.card + 4 ≤ Fintype.card N) : 3 ≤ polarRank (extendForm A B) (siteSpan A z I) := by
  have hr := finrank_rad_siteSpan_le_one B hB hs z I hg
  rw [polarRank_eq _ (extendForm_nondegenerate A hB) (extendForm_isSymm A hs),
    finrank_siteSpan_eq_card z I hg (by omega), finrank_pi]
  omega


theorem three_le_polarRank (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    (hs : B.IsSymm) (z : ι → N → A) (I : Finset ι) (hg : GenericSpanning K z I)
    (ht : I.card + 3 ≤ Fintype.card N) (hgrow : EndpointGrowth K z I) :
    3 ≤ polarRank (extendForm A B) (siteSpan A z I) := by
  by_cases he : I.card + 3 = Fintype.card N
  · rw [polarRank_eq_three_endpoint B hB hs z I hg he hgrow]
  · exact three_le_polarRank_before_endpoint B hB hs z I hg (by omega)

end GenericTuple

section Independence
variable {K A N ι : Type*} [Field K] [Field A] [Algebra K A] [Fintype N] [CharZero A] [DecidableEq ι]


def IndependentDimensions (K : Type*) [Field K] [Algebra K A] (z : ι → N → A) (I : Finset ι) : Prop :=
  coordinateDim K (Sigma.uncurry (fun i : I => z i)) = ∑ i : I, coordinateDim K (z i)




theorem relativeVSpan_erase_eq_of_independentDimensions (z : ι → N → A) (I : Finset ι)
    (hind : IndependentDimensions K z I) {i : ι} (hi : i ∈ I) :
    relativeVSpan K (z i) (siteCoords z (I.erase i)) = vSpan K (z i) := by
  refine le_antisymm ?_ ?_
  · intro v hv
    obtain ⟨δ, h, _⟩ := (mem_relativeVSpan_iff K _ _ _).mp hv
    exact (mem_vSpan_iff K _ _).mpr ⟨δ, h⟩
  · intro v hv
    obtain ⟨δ, hx, hδ⟩ := exists_oneSite_derivation K (fun i : I => z i) hind ⟨i, hi⟩ hv
    refine (mem_relativeVSpan_iff K _ _ _).mpr ⟨δ, hx, fun p => ?_⟩
    obtain ⟨hne, hpi⟩ := Finset.mem_erase.mp p.1.property
    exact hδ ⟨p.1.val, hpi⟩ (fun e => hne (congrArg Subtype.val e)) p.2




theorem endpointGrowth_of_independent_ambient_span (z : ι → N → A) (I : Finset ι)
    (hg : GenericSpanning K z I) (hind : IndependentDimensions K z I)
    (h : I.Nonempty → I.card + 3 = Fintype.card N → ∃ i ∈ I, siteSpan A z I ⊔ vSpan K (z i) = ⊤) :
    EndpointGrowth K z I := by
  intro hI ht
  obtain ⟨i, hi, htop⟩ := h hI ht
  refine ⟨i, hi, ?_⟩
  have hf : projectedSiteBlock K z (I.erase i) i = ⊤ := by
    rw [projectedSiteBlock_eq_top_iff, siteSpan_erase_sup z hi,
      relativeVSpan_erase_eq_of_independentDimensions z I hind hi]
    exact htop
  rw [hf, finrank_top, finrank_quotient_erase_eq_four z I hg ht hi]

end Independence

section Deletion
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]


theorem le_orthogonal_of_whollyNull [NeZero (2 : K)] (B : LinearMap.BilinForm K V)
    (hs : B.IsSymm) {P : Submodule K V} (hn : ∀ x ∈ P, B x x = 0) : P ≤ B.orthogonal P := by
  intro y hy x hx
  have h := hn (x + y) (P.add_mem hx hy)
  simp only [map_add, LinearMap.add_apply, hn x hx, hn y hy, ← hs.eq x y, zero_add, add_zero] at h
  exact (mul_eq_zero.mp (show 2 * B x y = 0 by rwa [two_mul])).resolve_left (NeZero.ne _)

variable [FiniteDimensional K V]



theorem polarRank_le_two_of_null_extension (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (hs : B.IsSymm) (S : Submodule K V) (x : V)
    (hn : B.orthogonal (S ⊔ K ∙ x) ≤ B.orthogonal (B.orthogonal (S ⊔ K ∙ x))) : polarRank B S ≤ 2 := by
  let T := S ⊔ K ∙ x
  have hST : S ≤ T := le_sup_left
  have hdim : finrank K T ≤ finrank K S + 1 := by
    by_cases hx : x ∈ S
    · rw [show T = S from sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr hx)]
      omega
    · exact (Submodule.finrank_sup_span_singleton hx).le
  have hb := finrank_le_rad_add_twice_codim B hB (B.orthogonal_le hST) hn
  rw [rad_orthogonal B hB hs S] at hb
  have hr := polarRank_add_rad B hB hs S
  have h₁ := B.finrank_orthogonal hB S
  have h₂ := B.finrank_orthogonal hB T
  omega



theorem polarRank_le_two_every_deletion [NeZero (2 : K)] [DecidableEq ι] (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (hs : B.IsSymm) (z : ι → V) (I : Finset ι)
    (hn : ∀ p ∈ B.orthogonal (siteSpan K z I), B p p = 0) :
    ∀ i ∈ I, polarRank B (siteSpan K z (I.erase i)) ≤ 2 := by
  intro i hi
  apply polarRank_le_two_of_null_extension B hB hs _ (z i)
  rw [siteSpan_erase_sup z hi]
  exact le_orthogonal_of_whollyNull B hs hn

end Deletion

section Incompatibility
variable {K A N ι : Type*} [Field K] [Field A] [Algebra K A] [Fintype N] [NeZero (2 : A)] [DecidableEq ι]



theorem whollyNull_incompatible_every_deletion (B : LinearMap.BilinForm K (N → K))
    (hB : B.Nondegenerate) (hs : B.IsSymm) (z : ι → N → A) (I : Finset ι)
    (hk : I.card + 2 ≤ Fintype.card N)
    (hn : ∀ p ∈ (extendForm A B).orthogonal (siteSpan A z I), extendForm A B p p = 0) :
    ∀ i ∈ I, ¬ (GenericSpanning K z (I.erase i) ∧ EndpointGrowth K z (I.erase i)) := by
  intro i hi h
  have hle := polarRank_le_two_every_deletion _ (extendForm_nondegenerate A hB) (extendForm_isSymm A hs)
    z I hn i hi
  have hpos := Finset.card_pos.mpr (show I.Nonempty from ⟨i, hi⟩)
  have hcard := Finset.card_erase_of_mem hi
  have hge := three_le_polarRank B hB hs z (I.erase i) h.1 (by omega) h.2
  omega

end Incompatibility
end
end Erdos1083.SecantGenericPolar
