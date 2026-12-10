import Submission.Proof.Work.QuadricPrime
import Submission.Proof.Work.QuadricCut

/-! # Carrier containment and proper cuts in split polarity

The order `e` of a carrier is the projective dimension of its null locus. A proper
covector cut of an order-`t` carrier yields at most two ambient carriers of orders less
than `t` that host every surviving carrier label (including whole nonnull spans).
-/

noncomputable section
namespace Erdos1083.QuadricCore
open Module LinearMap Finset Submodule MvPolynomial
open scoped BigOperators

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] {B : LinearMap.BilinForm K V} {U : Submodule K V} {e : ℕ}

/-- A canonical null flat or a full irreducible quadric section of specified order. -/
def Carrier (B : LinearMap.BilinForm K V) (e : ℕ) (U : Submodule K V) : Prop :=
  (TotallyNull B U ∧ finrank K U = e+1) ∨ (Nonempty (Good (B.restrict U)) ∧ finrank K U = e+2)

/-- The true affine null sites on the carrier (including zero). -/
def sites (B : LinearMap.BilinForm K V) (U : Submodule K V) : Set V := {x | x ∈ U ∧ B x x = 0}

omit [FiniteDimensional K V] [CharZero K] in
lemma Carrier.ne_bot (h : Carrier B e U) : U ≠ ⊥ := by
  intro hu
  rcases h with h | h <;> have ht := h.2 <;> rw [hu,finrank_bot] at ht <;> omega

omit [FiniteDimensional K V] [CharZero K] in
lemma restrict_symm (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (U : Submodule K V) :
    (B.restrict U).IsSymm := ⟨fun x y => hs.eq x.val y.val⟩

omit [FiniteDimensional K V] in
lemma Carrier.span_sites (h : Carrier B e U) (hs : B.IsSymm) : Submodule.span K (sites B U) = U := by
  apply le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1)
  intro x hx
  obtain hnull | hgood := h
  · exact Submodule.subset_span ⟨hx,hnull.1 x hx x hx⟩
  · let T := (Submodule.span K (sites B U)).comap U.subtype
    have ht : Submodule.span K (cone (B.restrict U)) ≤ T :=
      Submodule.span_le.mpr (fun u hu => Submodule.subset_span (show u.val ∈ sites B U from ⟨u.property,hu⟩))
    obtain ⟨G⟩ := hgood.1
    rw [G.span_cone (restrict_symm B hs U)] at ht
    exact @ht ⟨x,hx⟩ trivial

/-- The irreducibility-of-actual-sites certificate for use with coefficient selection,
masking and generic representatives; valid even for many-to-one linear images. -/
theorem Carrier.prime_sites {ι : Type*} (h : Carrier B e U) (hs : B.IsSymm) (A : V →ₗ[K] (ι → K)) :
    (vanishingIdeal K (A '' sites B U)).IsPrime := by
  rcases h with hn | hg
  · convert prime_linear_range (A.domRestrict U) using 2
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩; exact ⟨⟨v,hv.1⟩, rfl⟩
    · rintro ⟨v,rfl⟩; exact ⟨v.val, ⟨v.property,hn.1 _ v.property _ v.property⟩,rfl⟩
  · obtain ⟨G⟩ := hg.1
    convert G.isPrime_linear_image (restrict_symm B hs U) (A.domRestrict U) using 2
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩; exact ⟨⟨v,hv.1⟩,hv.2,rfl⟩
    · rintro ⟨v,hv,rfl⟩; exact ⟨v.val, ⟨v.property,hv⟩,rfl⟩

/-- If all null sites of a carrier are covered by a finite union of subspaces, then the
whole vector span is contained in ONE of those subspaces. No incidence caps needed. -/
theorem Carrier.contained_of_cover (h : Carrier B e U) (hs : B.IsSymm)
    (T : Finset (Submodule K V)) (hc : ∀ x ∈ sites B U, ∃ L ∈ T, x ∈ L) :
    ∃ L ∈ T, U ≤ L := by
  classical
  by_contra! hn
  have hfun (L : T) : ∃ f : V →ₗ[K] K, ¬ U ≤ f.ker ∧ L.val ≤ f.ker := by
    obtain ⟨x,hx,hxn⟩ := Set.not_subset.mp (hn L.val L.property)
    obtain ⟨f,hfx,hfk⟩ := Submodule.exists_le_ker_of_notMem hxn
    exact ⟨f,fun hu => hfx (hu hx),hfk⟩
  choose f hfn hfl using hfun
  let A : V →ₗ[K] (T → K) := LinearMap.pi f
  let I := vanishingIdeal K (A '' sites B U)
  have hp : I.IsPrime := h.prime_sites hs A
  have hprod : ∏ i : T, (X i : MvPolynomial T K) ∈ I := by
    apply mem_vanishingIdeal_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [map_prod]
    obtain ⟨L,hL,he⟩ := hc x hx
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨L,hL⟩) (by simpa [A] using hfl ⟨L,hL⟩ he)
  obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
  apply hfn i
  rw [← h.span_sites hs]
  refine Submodule.span_le.mpr (fun x hx => ?_)
  have he := mem_vanishingIdeal_iff.mp hi (A x) (Set.mem_image_of_mem _ hx)
  simpa [A] using he

omit [FiniteDimensional K V] [CharZero K] in
/-- Transport the finite rank-three certificate under a form-preserving function. -/
def Good.transfer {V' : Type*} [AddCommGroup V'] [Module K V']
    {C : LinearMap.BilinForm K V'} (G : Good B) (f : V → V')
    (hf : ∀ x y, C (f x) (f y) = B x y) : Good C where
  e := f G.e
  f := f G.f
  z := f G.z
  ee := (hf ..).trans G.ee
  ff := (hf ..).trans G.ff
  ef := (hf ..).trans G.ef
  ez := (hf ..).trans G.ez
  fz := (hf ..).trans G.fz
  zz := fun he => G.zz ((hf ..).symm.trans he)

private def Small (B : LinearMap.BilinForm K V) (t : ℕ) (L : Submodule K V) : Prop :=
  (TotallyNull B L ∧ finrank K L ≤ t) ∨ (Nonempty (Good (B.restrict L)) ∧ finrank K L ≤ t+1)

omit [CharZero K] in
private lemma small_order {L : Submodule K V} {t : ℕ} (hs : B.IsSymm) (h : Small B t L) (hne : L ≠ ⊥) :
    ∃ j<t, Carrier B j L := by
  have hr : finrank K L ≠ 0 := fun he => hne (Submodule.finrank_eq_zero.mp he)
  rcases h with ⟨hn,ht⟩ | ⟨⟨G⟩,ht⟩
  · exact ⟨finrank K L - 1,by omega,Or.inl ⟨hn,by omega⟩⟩
  · have h3 := (G.finrank_range_ge (restrict_symm B hs L)).trans (B.restrict L).finrank_range_le
    exact ⟨finrank K L - 2,by omega, Or.inr ⟨⟨G⟩,by omega⟩⟩

/-- Proper-cut API in the original ambient space. Every canonical subcarrier in the
cut (any order) lies wholly in one of at most two canonical subspaces of STRICTLY
smaller order. Empty projective pieces are excluded. -/
theorem Carrier.hyperplane_pieces {t : ℕ} {J : Submodule K V} (hJ : Carrier B t J)
    (hs : B.IsSymm) {l : V →ₗ[K] K} (hl : ¬ J ≤ l.ker) :
    ∃ T : Finset (Submodule K V), T.card ≤ 2 ∧
      (∀ L ∈ T, L ≤ J ⊓ l.ker ∧ ∃ k<t, Carrier B k L) ∧
      (∀ e (U : Submodule K V), Carrier B e U → U ≤ J ⊓ l.ker → ∃ L ∈ T, U ≤ L) := by
  classical
  let q := l.domRestrict J
  have hq : q ≠ 0 := fun hz => hl (fun x hx => LinearMap.mem_ker.mpr (DFunLike.congr_fun hz ⟨x,hx⟩))
  let C := B.restrict J
  let A := J.subtype.comp q.ker.subtype
  have hA : Function.Injective A := J.subtype_injective.comp q.ker.subtype_injective
  have rankA : finrank K A.range = finrank K q.ker := (LinearEquiv.ofInjective A hA).symm.finrank_eq
  have hrange : A.range = J ⊓ l.ker := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v.val.property,v.property⟩
    · rintro ⟨hx,hq⟩; exact ⟨⟨⟨x,hx⟩,hq⟩,rfl⟩
  have dK := ker_finrank_of_ne_zero hq
  have wh : ∃ S : Finset (Submodule K V), S.card ≤ 2 ∧
      (∀ M ∈ S, M ≤ J ⊓ l.ker ∧ Small B t M) ∧
      ∀ x : q.ker, B (A x) (A x) = 0 → ∃ M ∈ S, A x ∈ M := by
    rcases hJ with ⟨hN,hD⟩ | ⟨⟨H⟩,hD⟩
    · refine ⟨{A.range},by simp,?_,fun x _ => ⟨A.range,by simp,⟨x,rfl⟩⟩⟩
      intro M hM
      obtain rfl := Finset.mem_singleton.mp hM
      refine ⟨hrange.le,Or.inl ⟨?_,by omega⟩⟩
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      exact hN _ x.val.property _ y.val.property
    · rcases H.hyperplane_cut (restrict_symm B hs J) hq with g | cert
      · obtain ⟨G⟩ := g
        refine ⟨{A.range},by simp,?_,fun x _ => ⟨A.range,by simp,⟨x,rfl⟩⟩⟩
        intro M hM
        obtain rfl := Finset.mem_singleton.mp hM
        refine ⟨hrange.le,Or.inr ⟨⟨G.transfer A.rangeRestrict (fun _ _ => rfl)⟩,by omega⟩⟩
      · obtain ⟨S,hS,hcell,hcover⟩ := cert
        refine ⟨S.image (Submodule.map A), Finset.card_image_le.trans hS,?_,?_⟩
        · intro M hM
          obtain ⟨M',hM',rfl⟩ := Finset.mem_image.mp hM
          obtain ⟨hNull,hsize⟩ := hcell _ hM'
          refine ⟨?_,Or.inl ⟨?_,?_⟩⟩
          · rintro _ ⟨v,_,rfl⟩; exact ⟨v.val.property,v.property⟩
          · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
            exact hNull v hv w hw
          · have hm := Submodule.finrank_map_le A M'
            omega
        · intro x hx
          obtain ⟨M,hM,hm⟩ := (hcover x).mp hx
          exact ⟨M.map A,Finset.mem_image_of_mem _ hM,⟨x,hm,rfl⟩⟩
  obtain ⟨S,hsS,hsmall,hcover⟩ := wh
  use S.erase ⊥
  refine ⟨(Finset.card_le_card (Finset.erase_subset ..)).trans hsS,?_,?_⟩
  · intro L hL
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hL
    obtain ⟨hq,hr⟩ := hsmall _ hmem
    exact ⟨hq,small_order hs hr hne⟩
  · intro e U hU hu
    obtain ⟨L,hL,hUL⟩ := hU.contained_of_cover hs S (fun x hx => by
      obtain ⟨v,hv⟩ := hrange.symm ▸ hu hx.1
      exact hv ▸ hcover v (hv.symm ▸ hx.2))
    exact ⟨L, Finset.mem_erase.mpr ⟨fun h => hU.ne_bot (le_bot_iff.mp (h ▸ hUL)),hL⟩,hUL⟩

end Erdos1083.QuadricCore
