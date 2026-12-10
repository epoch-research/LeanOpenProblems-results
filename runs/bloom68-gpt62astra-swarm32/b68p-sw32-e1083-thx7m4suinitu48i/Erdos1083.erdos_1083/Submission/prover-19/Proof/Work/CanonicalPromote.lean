import Submission.Proof.Work.CanonicalCut

/-! # Order comparisons and canonical promotion of a finite carrier block -/

noncomputable section
namespace Erdos1083.QuadricCore
open Module LinearMap Submodule Finset

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable {B : LinearMap.BilinForm K V} {e f : ℕ} {U J : Submodule K V}

omit [CharZero K] in
lemma Good.not_totallyNull_restrict (G : Good (B.restrict U)) : ¬ TotallyNull B U :=
    fun h => G.zz (h G.z.val G.z.property G.z.val G.z.property)

omit [CharZero K] in
lemma Carrier.order_unique (h : Carrier B e U) (h' : Carrier B f U) : e = f := by
  rcases h with ⟨hn,dim⟩ | ⟨⟨G⟩,dim⟩ <;>
    rcases h' with ⟨hn',dim'⟩ | ⟨⟨G'⟩,dim'⟩
  · omega
  · exact (G'.not_totallyNull_restrict hn).elim
  · exact (G.not_totallyNull_restrict hn').elim
  · omega

variable [FiniteDimensional K V]

/-- A strictly larger canonical carrier has strictly larger intrinsic order, not just
weakly larger rank. -/
theorem Carrier.order_lt_of_lt (h : Carrier B e U) (h' : Carrier B f J)
    (hs : B.IsSymm) (hu : U < J) : e < f := by
  induction f using Nat.strong_induction_on generalizing J with
  | h t ih =>
    obtain ⟨v,hv,hvU⟩ := Set.not_subset.mp (not_le_of_gt hu)
    obtain ⟨l,hvl,hUl⟩ := Submodule.exists_le_ker_of_notMem hvU
    obtain ⟨T,_,hT,hcap⟩ := h'.hyperplane_pieces hs (show ¬ J ≤ l.ker from fun he => hvl (he hv))
    obtain ⟨L,hL,hUL⟩ := hcap e U h (le_inf hu.le hUl)
    obtain ⟨_,k,hk,hcar⟩ := hT _ hL
    rcases lt_or_eq_of_le hUL with hlt | rfl
    · exact (ih _ hk hcar hlt).trans hk
    · exact (h.order_unique hcar).trans_lt hk

theorem Carrier.order_le_of_le (h : Carrier B e U) (h' : Carrier B f J) (hs : B.IsSymm)
    (hu : U ≤ J) : e ≤ f := by
  rcases lt_or_eq_of_le hu with hl | rfl
  · exact (h.order_lt_of_lt h' hs hl).le
  · exact (h.order_unique h').le

theorem Carrier.eq_of_le_of_same_order (h : Carrier B e U) (h' : Carrier B e J)
    (hs : B.IsSymm) (hu : U ≤ J) : U = J := by
  rcases lt_or_eq_of_le hu with hl | rfl
  · exact (Nat.lt_irrefl _ (h.order_lt_of_lt h' hs hl)).elim
  · rfl

open Classical in
/-- Order of the entire trace, when the span is spanned by actual nulls. -/
def geomOrder (B : LinearMap.BilinForm K V) (J : Submodule K V) : ℕ :=
  if TotallyNull B J then finrank K J - 1 else finrank K J - 2

omit [CharZero K] [FiniteDimensional K V] in
lemma Carrier.geomOrder_eq (h : Carrier B e U) : geomOrder B U = e := by
  rcases h with ⟨hn,hd⟩ | ⟨⟨G⟩,hd⟩
  · simp [geomOrder,hn,hd]
  · simp [geomOrder,G.not_totallyNull_restrict,hd]

/-- If a subspace is spanned by its null points, its whole null trace is a union
of at most two canonical pieces of *one and the same* geometric order. Every contained
canonical carrier (of any order) is contained in one of the pieces. -/
theorem canonicalize_span (hs : B.IsSymm) {J : Submodule K V} (hj : J ≠ ⊥)
    (hspan : Submodule.span K (sites B J) = J) :
    ∃ T : Finset (Submodule K V), T.card ≤ 2 ∧
      (∀ L ∈ T, L ≤ J ∧ Carrier B (geomOrder B J) L) ∧
      (∀ e (U : Submodule K V), Carrier B e U → U ≤ J → ∃ L ∈ T, U ≤ L) := by
  classical
  let C := B.restrict J
  have hJdim : 0 < finrank K J := Nat.pos_of_ne_zero fun h => hj (Submodule.finrank_eq_zero.mp h)
  by_cases ht : TotallyNull B J
  · refine ⟨{J},by simp,?_,fun _ _ _ hle => ⟨J,by simp,hle⟩⟩
    rintro L hL
    obtain rfl := Finset.mem_singleton.mp hL
    refine ⟨le_rfl,Or.inl ⟨ht,?_⟩⟩
    simp only [geomOrder,if_pos ht]
    omega
  obtain hp | hP := nulls_eq_radical_or_pair C (restrict_symm B hs J)
  · exfalso
    apply ht
    rintro x hx y hy
    let L := Submodule.map J.subtype C.ker
    have hle : J ≤ L := by
      rw [← hspan]
      apply Submodule.span_le.mpr
      intro x hx
      have hv : (⟨x,hx.1⟩ : J) ∈ cone C := hx.2
      rw [hp] at hv
      exact ⟨_,hv,rfl⟩
    obtain ⟨u,hu,hu'⟩ := hle hx
    exact hu' ▸ DFunLike.congr_fun (LinearMap.mem_ker.mp hu) (⟨y,hy⟩ : J)
  obtain ⟨H⟩ := hP
  have hdim := H.kernel_finrank
  have hr : 2 ≤ finrank K J := by
    have hne : H.e ≠ 0 := by intro h; have := H.ef; simp [h] at this
    have hpos : 0 < finrank K (C H.e).ker := by
      contrapose! hne
      have ht := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hne)
      have he : H.e ∈ (C H.e).ker := H.ee
      simpa [ht] using he
    omega
  have hord : geomOrder B J + 2 = finrank K J := by simp only [geomOrder,if_neg ht]; omega
  obtain hf | hg := H.factor_or_good (restrict_symm B hs J)
  · let p := (C H.e).ker
    let q := (C H.f).ker
    let M := p.map J.subtype
    let N := q.map J.subtype
    have hker (x : J) : C x x = 0 ↔ x ∈ p ∨ x ∈ q := by
      change C x x = 0 ↔ C H.e x = 0 ∨ C H.f x = 0
      simp [hf]
    have hside (u : Submodule K J) (hu : ∀ x∈u, C x x = 0)
        (hd : finrank K u + 1 = finrank K J) :
        u.map J.subtype ≤ J ∧ Carrier B (geomOrder B J) (u.map J.subtype) := by
      have h1 := totallyNull_of_nulls (restrict_symm B hs J) hu
      have h2 := (u.equivMapOfInjective J.subtype J.subtype_injective).finrank_eq
      refine ⟨?_,Or.inl ⟨?_,by omega⟩⟩
      · rintro _ ⟨v,_,rfl⟩; exact v.property
      · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩; exact h1 _ hv _ hw
    have dm : finrank K q + 1 = finrank K J :=
      (show Pair C from ⟨H.f,H.e,H.ff,H.ee,H.fe (restrict_symm B hs J)⟩).kernel_finrank
    let S : Finset (Submodule K V) := {M,N}
    refine ⟨S,Finset.card_le_two ..,?_,?_⟩
    · intro L hL
      rcases Finset.mem_insert.mp hL with rfl | hN
      · exact hside p (fun x h => (hker x).mpr (Or.inl h)) hdim
      · obtain rfl := Finset.mem_singleton.mp hN
        exact hside q (fun x h => (hker x).mpr (Or.inr h)) dm
    · intro e U hu hUJ
      apply hu.contained_of_cover hs
      intro x hx
      let x' : J := ⟨x,hUJ hx.1⟩
      rcases (hker x').mp hx.2 with h1 | h2
      · exact ⟨M,by simp [S],⟨x',h1,rfl⟩⟩
      · exact ⟨N,by simp [S],⟨x',h2,rfl⟩⟩
  · refine ⟨{J},by simp,?_,fun _ _ _ hle => ⟨J,by simp,hle⟩⟩
    intro L hL
    obtain rfl := Finset.mem_singleton.mp hL
    exact ⟨le_rfl,Or.inr ⟨hg,hord.symm⟩⟩

omit [FiniteDimensional K V] in
/-- The sum of genuine carrier records is spanned by its null sites. -/
theorem span_sites_sup (hs : B.IsSymm) (X : Finset (Submodule K V))
    (hc : ∀ U∈X, ∃ e, Carrier B e U) :
    Submodule.span K (sites B (X.sup id)) = X.sup id := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.1)) ?_
  refine Finset.sup_le fun U hU => ?_
  obtain ⟨e,he⟩ := hc U hU
  change U ≤ _
  rw [← he.span_sites hs]
  exact Submodule.span_mono (fun x h => ⟨Finset.le_sup (f := id) hU h.1,h.2⟩)

/-- Strict promotion for any block of more than two distinct order-`e` subspaces: the
parent span pays at most two carriers, both of the SAME geometrically forced order above
`e`. Contains only geometric statements; the relevant weight sum comes from disjointness
of the calling algorithm's actual assigned records. -/
theorem promote_block (hs : B.IsSymm) (X : Finset (Submodule K V)) (hsize : 2 < X.card)
    (hc : ∀ U∈X, Carrier B e U) :
    let J := X.sup id
    e < geomOrder B J ∧ ∃ T : Finset (Submodule K V), T.card ≤ 2 ∧
      (∀ L∈T, L ≤ J ∧ Carrier B (geomOrder B J) L) ∧
      (∀ U∈X, ∃ L∈T, U ≤ L) := by
  classical
  dsimp only
  let J := X.sup id
  have hUJ (U) (h : U∈X) : U ≤ J := Finset.le_sup (f := id) h
  obtain ⟨U₀,h₀⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  have hj : J ≠ ⊥ := fun h => (hc U₀ h₀).ne_bot (eq_bot_iff.mpr (h ▸ hUJ U₀ h₀))
  have hsJ := span_sites_sup hs X (fun U h => ⟨e,hc U h⟩)
  obtain ⟨T,hT,hL,hh⟩ := canonicalize_span hs hj hsJ
  have hcover (U) (hU : U∈X) := hh e U (hc U hU) (hUJ _ hU)
  obtain ⟨L,hL',hle⟩ := hcover _ h₀
  have he := (hc U₀ h₀).order_le_of_le (hL _ hL').2 hs hle
  refine ⟨lt_of_le_of_ne he ?_,T,hT,hL,hcover⟩
  intro eq
  have hsub : X ⊆ T := by
    intro U hU
    obtain ⟨L,hL',hUL⟩ := hcover _ hU
    have := (hc U hU).eq_of_le_of_same_order (eq ▸ (hL L hL').2) hs hUL
    exact this.symm ▸ hL'
  exact hsize.not_ge ((Finset.card_le_card hsub).trans hT)

end Erdos1083.QuadricCore
