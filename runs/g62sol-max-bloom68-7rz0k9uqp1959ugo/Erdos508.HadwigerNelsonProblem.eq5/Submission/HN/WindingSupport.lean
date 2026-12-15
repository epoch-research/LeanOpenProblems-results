import Submission.HN.WindingPairCharge
import Mathlib.Topology.Separation.Profinite

/-!
# The support of a clopen charge

This module is independent of the regularity of the seam. It identifies the
exact support on which a finitely additive clopen charge lives. A clopen of
that support is measured by any of its ambient clopen extensions.
-/

open Set Topology TopologicalSpace HN.Rim

namespace HN.Winding

variable {X : Type*} [TopologicalSpace X]

/-- Finite additivity on the Boolean algebra of clopens. -/
def IsClopenCharge (μ : Clopens X → ℤ) : Prop :=
  μ ⊥ = 0 ∧ ∀ A B : Clopens X, Disjoint A B → μ (A ⊔ B) = μ A + μ B

theorem chargeOnClopens_isClopenCharge {O K : Set Plane} (ho : IsOpen O) (hK : IsCompact K)
    (hko : K ⊆ O) (f : C(↥(O \ K),Torus)) : IsClopenCharge (chargeOnClopens ho hK hko f) :=
  ⟨chargeOnClopens_bot ho hK hko f, fun _ _ ↦ chargeOnClopens_sup ho hK hko f⟩

def NullOn (μ : Clopens X → ℤ) (U : Clopens X) : Prop := ∀ V ≤ U, μ V = 0

theorem NullOn.sup {μ : Clopens X → ℤ} (hμ : IsClopenCharge μ) {U V : Clopens X}
    (hU : NullOn μ U) (hV : NullOn μ V) : NullOn μ (U ⊔ V) := by
  intro W hW
  have h₀ : W ⊓ U ≤ U := inf_le_right
  have h₁ : W \ U ≤ V := sdiff_le_iff.mpr (sup_comm U V ▸ hW)
  have he := hμ.2 (W ⊓ U) (W \ U) disjoint_inf_sdiff
  rw [sup_inf_sdiff, hU _ h₀, hV _ h₁, add_zero] at he
  exact he

theorem nullOn_finset_sup {ι : Type*} {μ : Clopens X → ℤ} (hμ : IsClopenCharge μ)
    (s : Finset ι) (U : ι → Clopens X) (hU : ∀ i ∈ s, NullOn μ (U i)) : NullOn μ (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro V hV
    have he : V = ⊥ := le_bot_iff.mp (by simpa using hV)
    exact he ▸ hμ.1
  | insert i s hi ih =>
    rw [Finset.sup_insert]
    exact (hU i (Finset.mem_insert_self _ _)).sup hμ
      (ih fun j hj ↦ hU j (Finset.mem_insert_of_mem hj))

/-- Points with a nonzero subcharge in every relative clopen neighborhood. -/
def chargeSupport (μ : Clopens X → ℤ) : Set X :=
  {x | ∀ U : Clopens X, x ∈ (U : Set X) → ∃ V ≤ U, μ V ≠ 0}

theorem notMem_chargeSupport_iff {μ : Clopens X → ℤ} {x : X} :
    x ∉ chargeSupport μ ↔ ∃ U : Clopens X, x ∈ (U : Set X) ∧ NullOn μ U := by
  change (¬ ∀ U : Clopens X, x ∈ (U : Set X) → ∃ V ≤ U, μ V ≠ 0) ↔ _
  push Not
  rfl

theorem isClosed_chargeSupport (μ : Clopens X → ℤ) : IsClosed (chargeSupport μ) := by
  apply isOpen_compl_iff.1
  have he : (chargeSupport μ)ᶜ = ⋃ U : {U // NullOn μ U}, ((U.val : Clopens X) : Set X) := by
    ext x
    simp only [mem_compl_iff, notMem_chargeSupport_iff, mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨U,hx,hU⟩ ↦ ⟨U,hU,hx⟩,fun ⟨U,hU,hx⟩ ↦ ⟨U,hx,hU⟩⟩
  rw [he]
  exact isOpen_iUnion (fun U ↦ U.val.isOpen)

theorem charge_zero_of_disjoint_support [CompactSpace X] {μ : Clopens X → ℤ} (hμ : IsClopenCharge μ)
    {C₀ : Clopens X} (hC : Disjoint (C₀ : Set X) (chargeSupport μ)) : μ C₀ = 0 := by
  classical
  choose U hUx hU using fun x : (C₀ : Set X) ↦ notMem_chargeSupport_iff.1 (Set.disjoint_left.mp hC x.2)
  have hcov : (C₀ : Set X) ⊆ ⋃ x, (U x : Set X) := fun x hx ↦ mem_iUnion.2 ⟨⟨x,hx⟩,hUx ⟨x,hx⟩⟩
  obtain ⟨s, hs⟩ := C₀.isClosed.isCompact.elim_finite_subcover _ (fun x ↦ (U x).isOpen) hcov
  have hC₀ : C₀ ≤ s.sup U := by
    intro x hx
    have h := hs hx
    change x ∈ ((s.sup U : Clopens X) : Set X)
    simpa only [Clopens.coe_finset_sup] using h
  exact nullOn_finset_sup hμ s U (fun i _ ↦ hU i) _ hC₀

theorem chargeSupport_nonempty_of_nonzero [CompactSpace X] {μ : Clopens X → ℤ} (hμ : IsClopenCharge μ)
    {C₀ : Clopens X} (hC : μ C₀ ≠ 0) : (chargeSupport μ).Nonempty := by
  by_contra! h
  exact hC (charge_zero_of_disjoint_support hμ (by rw [h]; exact disjoint_empty _))

/-- The charge depends only on the part of its own support enclosed by a clopen. -/
theorem charge_eq_of_trace_eq [CompactSpace X] {μ : Clopens X → ℤ} (hμ : IsClopenCharge μ)
    {A B : Clopens X} (htrace : (A : Set X) ∩ chargeSupport μ = (B : Set X) ∩ chargeSupport μ) :
    μ A = μ B := by
  have hA : Disjoint ((A \ B : Clopens X) : Set X) (chargeSupport μ) := by
    apply Set.disjoint_left.2
    intro x hx hs
    have h : x ∈ (B : Set X) ∩ chargeSupport μ := htrace ▸ (show x ∈ (A : Set X) ∩ chargeSupport μ from ⟨hx.1,hs⟩)
    exact hx.2 h.1
  have hB : Disjoint ((B \ A : Clopens X) : Set X) (chargeSupport μ) := by
    apply Set.disjoint_left.2
    intro x hx hs
    have h : x ∈ (A : Set X) ∩ chargeSupport μ := htrace.symm ▸ (show x ∈ (B : Set X) ∩ chargeSupport μ from ⟨hx.1,hs⟩)
    exact hx.2 h.1
  have ha := hμ.2 (A ⊓ B) (A \ B) disjoint_inf_sdiff
  have hb := hμ.2 (B ⊓ A) (B \ A) disjoint_inf_sdiff
  rw [sup_inf_sdiff, charge_zero_of_disjoint_support hμ hA, add_zero] at ha
  rw [sup_inf_sdiff, charge_zero_of_disjoint_support hμ hB, add_zero, inf_comm B A] at hb
  exact ha.trans hb.symm

/-- A clopen subgroup of the support always has a clopen extension to the
original compact totally disconnected space. -/
theorem exists_clopen_extension_on_support [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    (μ : Clopens X → ℤ) (Z : Clopens (chargeSupport μ)) :
    ∃ U : Clopens X, Subtype.val ⁻¹' (U : Set X) = (Z : Set (chargeSupport μ)) := by
  let K := chargeSupport μ
  let : CompactSpace K := isCompact_iff_compactSpace.1 (isClosed_chargeSupport μ).isCompact
  let A : Set X := Subtype.val '' (Z : Set K)
  let B : Set X := Subtype.val '' ((Z : Set K)ᶜ)
  have hA : IsClosed A := (Z.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hB : IsClosed B := (Z.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have hAB : A ⊆ Bᶜ := disjoint_left.1 (disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
  obtain ⟨U,hU,hAU,hUB⟩ := exists_clopen_of_closed_subset_open hA hB.isOpen_compl hAB
  refine ⟨⟨U,hU⟩,?_⟩
  ext x
  constructor
  · intro hx
    by_contra hz
    exact hUB hx ⟨x,hz,rfl⟩
  · exact fun hz ↦ hAU ⟨x,hz,rfl⟩

section EdgeCharge

variable {P : Paint} {O : Set ℂ}

local notation "X₀" => (O ∩ tripleSet P)

private theorem charge_congr {U C₀ C₁ : Set Plane} (f : C(U,Torus)) (he : C₀ = C₁)
    (h₀ : Chargeable U C₀) (h₁ : Chargeable U C₁) : charge f h₀ = charge f h₁ := by
  subst C₁
  rfl

private theorem edgeCharge_congr {C₀ C₁ : Set ℂ} (he : C₀ = C₁)
    (h₀ : ComplexChargeable (O \ tripleSet P) C₀) (h₁ : ComplexChargeable (O \ tripleSet P) C₁)
    {i j : Label} (h : i ≠ j) (η : ℝ) (hη : 0 < η) : edgeCharge P h₀ h η hη = edgeCharge P h₁ h η hη := by
  subst C₁
  rfl

/-- The compact clopen subtype representation of the actual triple group. -/
theorem complexChargeable_clopen (hO : IsOpen O) (hX : IsCompact X₀) (A : Clopens ↥X₀) :
    ComplexChargeable (O \ tripleSet P) (Subtype.val '' (A : Set ↥X₀)) := by
  let : CompactSpace ↥X₀ := isCompact_iff_compactSpace.1 hX
  have hAC : IsCompact (Subtype.val '' ((A : Set ↥X₀)ᶜ)) := A.isOpen.isClosed_compl.isCompact.image continuous_subtype_val
  refine ⟨A.isClosed.isCompact.image continuous_subtype_val, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩ hx
    exact hx.2 x.2.2
  · have he : (O \ tripleSet P) ∪ (Subtype.val '' (A : Set ↥X₀)) = O \ (Subtype.val '' ((A : Set ↥X₀)ᶜ)) := by
      ext x
      constructor
      · rintro (⟨hxO,hxT⟩ | ⟨y,hy,rfl⟩)
        · exact ⟨hxO, fun ⟨y,_,e⟩ ↦ hxT (e ▸ y.2.2)⟩
        · exact ⟨y.2.1, fun ⟨z,hz,e⟩ ↦ hz ((Subtype.ext e).symm ▸ hy)⟩
      · rintro ⟨hxO,hx⟩
        by_cases ht : x ∈ tripleSet P
        · refine Or.inr ⟨⟨x,hxO,ht⟩, ?_, rfl⟩
          by_contra h
          exact hx ⟨⟨x,hxO,ht⟩,h,rfl⟩
        · exact Or.inl ⟨hxO,ht⟩
    rw [he]
    exact hO.sdiff hAC.isClosed

/-- The clopen charge of one edge for a compact triple group. Parameter one
is used only for canonicity; `edgeCharge_eq_of_threshold` permits shrinking. -/
noncomputable def edgeChargeOnClopens (hO : IsOpen O) (hX : IsCompact X₀) {i j : Label} (hij : i ≠ j)
    (A : Clopens ↥X₀) : ℤ := edgeCharge P (complexChargeable_clopen hO hX A) hij 1 zero_lt_one

theorem edgeChargeOnClopens_isClopenCharge (hO : IsOpen O) (hX : IsCompact X₀) {i j : Label} (hij : i ≠ j) :
    IsClopenCharge (edgeChargeOnClopens hO hX hij) := by
  constructor
  · unfold edgeChargeOnClopens edgeCharge
    generalize (complexChargeable_clopen hO hX (⊥ : Clopens ↥X₀)).toPlane = h
    revert h
    simp only [Clopens.coe_bot, Set.image_empty, asPlane, Set.preimage_empty]
    intro h
    apply charge_empty
  · intro A B hd
    unfold edgeChargeOnClopens edgeCharge
    let AA := Subtype.val '' (A : Set ↥X₀)
    let BB := Subtype.val '' (B : Set ↥X₀)
    have e : asPlane (Subtype.val '' ((A ⊔ B : Clopens ↥X₀) : Set ↥X₀)) = asPlane AA ∪ asPlane BB := by
      rw [show (Subtype.val '' ((A ⊔ B : Clopens ↥X₀) : Set ↥X₀)) = AA ∪ BB from image_union _ _ _]
      rfl
    have hd' : Disjoint (asPlane AA) (asPlane BB) :=
      (disjoint_image_of_injective Subtype.val_injective (by exact_mod_cast hd)).preimage planeChart.symm
    let hA := (complexChargeable_clopen hO hX A).toPlane
    let hB := (complexChargeable_clopen hO hX B).toPlane
    exact (charge_congr _ e (complexChargeable_clopen hO hX (A ⊔ B)).toPlane (hA.union hB)).trans
      (charge_union _ hA hB hd')

/-- The seam-frame cut criterion, stated directly on the support of the checked
edge charge. The frame regularity is not a hypothesis of the charge construction;
it is used only to verify the component disjointness in this implication. -/
theorem edgeChargeOnClopens_zero_of_component_cut (hO : IsOpen O) (hX : IsCompact X₀)
    {i j : Label} (hij : i ≠ j) (hPair : X₀ ⊆ P.F i ∩ P.F j) {R C : Set ℂ}
    (hR : IsCompact R) (hRO : R ⊆ O) (A : Clopens ↥X₀)
    (hC : IsCompact C) (hCR : C ⊆ interior R ∩ tripleSet P)
    (htrace : Subtype.val '' ((A : Set ↥X₀) ∩ chargeSupport (edgeChargeOnClopens hO hX hij)) = C)
    (hComp : ∀ x ∈ C, Disjoint (connectedComponentIn (R ∩ (P.F i ∩ P.F j)) x)
      (((Subtype.val '' chargeSupport (edgeChargeOnClopens hO hX hij)) \ C) ∪ (interior R)ᶜ)) :
    edgeChargeOnClopens hO hX hij A = 0 := by
  let μ := edgeChargeOnClopens hO hX hij
  let K := Subtype.val '' chargeSupport μ
  let : CompactSpace ↥X₀ := isCompact_iff_compactSpace.1 hX
  have hCK : C ⊆ K := htrace ▸ image_mono inter_subset_right
  have hK : IsCompact (K \ C) := by
    have he : K \ C = Subtype.val '' (chargeSupport μ ∩ ((A : Set ↥X₀)ᶜ)) := by
      change (Subtype.val '' chargeSupport μ) \ C = _
      rw [← htrace, ← Set.image_sdiff Subtype.val_injective]
      congr 1
      ext x
      simp only [mem_sdiff, mem_inter_iff, mem_compl_iff]
      exact ⟨fun ⟨hK,hn⟩ ↦ ⟨hK,fun h ↦ hn ⟨h,hK⟩⟩,fun ⟨hK,hn⟩ ↦ ⟨hK,fun h ↦ hn h.1⟩⟩
    rw [he]
    exact ((isClosed_chargeSupport μ).inter A.isOpen.isClosed_compl).isCompact.image continuous_subtype_val
  obtain ⟨C',hC',he,hC'X,hzero⟩ := exists_zero_edgeCharge_of_component_cut P hO hR hRO hij hPair
    hC hK hCK hCR hComp
  let B₀ : Set ↥X₀ := Subtype.val ⁻¹' C'
  have hB₀ : IsClopen B₀ := by
    refine ⟨hC'.1.isClosed.preimage continuous_subtype_val, ?_⟩
    have he' : B₀ = Subtype.val ⁻¹' ((O \ tripleSet P) ∪ C') := by
      ext x
      exact ⟨Or.inr, fun h ↦ h.resolve_left (fun h' ↦ h'.2 x.2.2)⟩
    rw [he']
    exact hC'.2.2.preimage continuous_subtype_val
  let B : Clopens ↥X₀ := ⟨B₀,hB₀⟩
  have hrepr : Subtype.val '' (B : Set ↥X₀) = C' := by
    ext x
    exact ⟨fun ⟨y,hy,e⟩ ↦ e ▸ hy, fun hx ↦ ⟨⟨x,hC'X hx⟩,hx,rfl⟩⟩
  have hb : μ B = 0 := by
    change edgeCharge P (complexChargeable_clopen hO hX B) hij 1 zero_lt_one = 0
    exact (edgeCharge_congr hrepr (complexChargeable_clopen hO hX B) hC' hij 1 zero_lt_one).trans
      (hzero 1 zero_lt_one)
  have htrace' : (A : Set ↥X₀) ∩ chargeSupport μ = (B : Set ↥X₀) ∩ chargeSupport μ := by
    apply Set.image_injective.mpr Subtype.val_injective
    rw [htrace, Set.image_inter Subtype.val_injective, hrepr]
    exact he.symm
  exact (charge_eq_of_trace_eq (edgeChargeOnClopens_isClopenCharge hO hX hij) htrace').trans hb

end EdgeCharge

end HN.Winding
