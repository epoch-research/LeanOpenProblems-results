import Submission.CoronaFrontierPacking

/-!
# Supported selected families and their actual light tests

These are definitions of selected events, not assumed geometric certificates.
All tests are actual parent or ordinary source inclusions, or ordinary P2 copies.
This module also records coordinate/fixed-fibre and physical packing adapters.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier
open SimpleGraph Finset StationaryTree RootedPacking

/-- Shrinking physical supports preserves a packing; role tags are never used. -/
theorem packing_mono_support {I V : Type*} {S T : I → Set V} {t : ℕ}
    (h : HasPacking S t) (hsub : ∀ i, T i ⊆ S i) : HasPacking T t := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun i j hij => (hc hij).mono (hsub (c i)) (hsub (c j))⟩

/-- Physically disjoint singleton middles in a fixed P2 fibre are bounded by
actual common-neighbour count. The host roots need not be artificially tagged. -/
theorem no_common_neighbor_packing {I V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z : V) (m : I → V) (hm : ∀ i, G.Adj x (m i) ∧ G.Adj z (m i))
    (p : ℕ) (hp : CommonNeighbor.codegree G x z < p) :
    ¬HasPacking (fun i => ({m i} : Set V)) p := by
  rintro ⟨c,hc⟩
  have hi : Function.Injective (m ∘ c) := by
    intro j k he
    by_contra hjk
    exact Set.disjoint_left.mp (hc hjk) rfl he
  have hs : univ.image (m ∘ c) ⊆ CommonNeighbor.commonNeighbors G x z := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact (CommonNeighbor.mem_commonNeighbors G _ _ _).mpr (hm (c j))
  have hh := card_le_card hs
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hh
  exact (Nat.not_lt_of_le hh) hp

namespace Core
variable {A B V : Type*} [Fintype A] [Fintype B] (C : Core A B)

/-- The ordinary source of any component avoiding the newly folded y embeds
literally in the full source. Old folds cannot occur inside the pendant. -/
def ordinaryInsideCopy {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∉ K) :
    Copy (C.source K Fold.ordinary) (C.source _ (C.fullFold hN f p)) :=
  C.sourceInclusion _ _ (C.sourceSet_mono (hK.trans Finset.subset_union_right) _ _ (by
    intro a ha _
    exact (C.fullFold_private hN f p (hK ha)).mpr (fun he => hyK (he ▸ ha))))

/-- Literal K core coordinates in the full source. -/
def selectedArray {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (φ : C.SourceVertex _ (C.fullFold hN f p) → V) : K → V :=
  fun u => φ (C.movingCore hN f p ⟨u.val,hK u.property⟩)

/-- A selected assignment explicitly includes homomorphism support. Input
capacity is whole-host capacity; every tested light event uses ALL its outputs. -/
structure Selected [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (q u ℓ : ℕ) (φ : C.SourceVertex _ (C.fullFold hN f p) → V) : Prop where
  hom : IsHom G (C.source _ (C.fullFold hN f p)) φ
  injective : Function.Injective φ
  input : Ample (C.pattern N) G
    ((φ ∘ C.inputCopy hN f p Finset.subset_union_left (Finset.mem_union_right _ (C.pendant_self p))) ∘ C.output N f) q
  parents : ∀ K (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∈ K), C.Admissible (N ∪ K) →
    ¬Ample (C.pattern (N ∪ K)) G (fun r => φ (C.parentFrame hN f p hK hyK (.inl r))) u
  ordinary : ∀ K (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∉ K), C.Admissible K →
    ¬Ample (C.pattern K) G ((φ ∘ C.ordinaryInsideCopy hN f p hK hyK) ∘ C.output K Fold.ordinary) u
  paths : ∀ e : Copy CommonNeighbor.P2 (C.source _ (C.fullFold hN f p)),
    ¬CommonNeighbor.Heavy G ℓ (φ (e (some false))) (φ (e (some true)))

/-- Partial fixed roles converted to their physical core positions. -/
def fixedCore {N : Finset (A ⊕ B)} (p : C.Port N) (J : Finset (C.pendant p)) : Finset (A ⊕ B) :=
  J.image Subtype.val

lemma fixedCore_subset {N : Finset (A ⊕ B)} (p : C.Port N) (J : Finset (C.pendant p)) :
    C.fixedCore p J ⊆ C.pendant p := by
  intro v hv
  obtain ⟨u,_,rfl⟩ := mem_image.mp hv
  exact u.property

lemma fixedCore_nonempty {N : Finset (A ⊕ B)} (p : C.Port N) {J : Finset (C.pendant p)}
    (hJ : J.Nonempty) : (C.fixedCore p J).Nonempty := hJ.image _

lemma fixedCore_proper {N : Finset (A ⊕ B)} (p : C.Port N) {J : Finset (C.pendant p)}
    (hJ : J ≠ univ) : C.fixedCore p J ≠ C.pendant p := by
  intro he
  apply hJ
  apply Finset.eq_univ_iff_forall.mpr
  intro u
  have hu : u.val ∈ C.fixedCore p J := he.symm ▸ u.property
  obtain ⟨v,hv,hvu⟩ := mem_image.mp hu
  exact (Subtype.ext hvu : v = u) ▸ hv

/-- In one partial fibre, every geometrically fixed source coordinate has
one common host value. No output constancy is assumed from a picture. -/
theorem fixed_agreement {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (J : Finset (C.pendant p)) (φ ψ : C.SourceVertex _ (C.fullFold hN f p) → V)
    (hext : ∀ v, ¬C.Moving hN f p v → φ v = ψ v)
    (hfix : ∀ u ∈ J, C.selectedArray hN f p (Finset.Subset.refl _) φ u =
      C.selectedArray hN f p (Finset.Subset.refl _) ψ u)
    (v : C.SourceVertex _ (C.fullFold hN f p)) (hv : ¬C.Unknown hN f p (C.fixedCore p J) v) : φ v = ψ v := by
  rcases v with ⟨a | v,hvS⟩
  · exact hext _ not_false
  · by_cases hvD : v ∈ C.pendant p
    · have hvJ : v ∈ C.fixedCore p J := by
        by_contra hh
        exact hv ⟨hvD,hh⟩
      obtain ⟨u,hu,huv⟩ := mem_image.mp hvJ
      have he : C.movingCore hN f p u = (⟨.inr v,hvS⟩ : C.SourceVertex _ (C.fullFold hN f p)) :=
        Subtype.ext (congrArg Sum.inr huv)
      rw [← he]
      exact hfix u hu
    · exact hext _ hvD

/-- A selected source coordinate is unknown exactly when it is a D core role
not in the fixed core set. -/
lemma unknown_core {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (W : Finset (A ⊕ B)) (v : C.SourceVertex _ (C.fullFold hN f p)) (hv : C.Unknown hN f p W v) :
    ∃ u : C.pendant p, C.movingCore hN f p u = v ∧ u.val ∉ W := by
  rcases v with ⟨a | v,hvS⟩
  · exact hv.elim
  · exact ⟨⟨v,hv.1⟩,rfl,hv.2⟩

/-- Embed a literal subset of D as a subset of its coordinate type. -/
def coordinateSet {N : Finset (A ⊕ B)} (p : C.Port N) (K : Finset (A ⊕ B)) : Finset (C.pendant p) :=
  univ.filter (fun u => u.val ∈ K)

@[simp] lemma mem_coordinateSet {N : Finset (A ⊕ B)} (p : C.Port N) (K : Finset (A ⊕ B)) (u : C.pendant p) :
    u ∈ C.coordinateSet p K ↔ u.val ∈ K := by simp [coordinateSet]

lemma coordinateSet_disjoint {N : Finset (A ⊕ B)} (p : C.Port N) {K : Finset (A ⊕ B)}
    {J : Finset (C.pendant p)} (hd : Disjoint K (C.fixedCore p J)) : Disjoint (C.coordinateSet p K) J := by
  apply Finset.disjoint_left.mpr
  intro u hu hj
  exact Finset.disjoint_left.mp hd ((C.mem_coordinateSet p K u).mp hu) (mem_image.mpr ⟨u,hj,rfl⟩)

/-- An array packing on the coordinate subset is a physical packing on the
literal K vertices, with no role-coloured reinterpretation. -/
lemma packing_coordinateSet {I : Type*} {N K : Finset (A ⊕ B)} (hN : C.Admissible N)
    (f : C.Fold N) (p : C.Port N) (hK : K ⊆ C.pendant p)
    (φ : I → C.SourceVertex _ (C.fullFold hN f p) → V) {t : ℕ}
    (h : HasPacking (fun i => Set.range (fun u : C.coordinateSet p K =>
      C.selectedArray hN f p (Finset.Subset.refl _) (φ i) u.val)) t) :
    HasPacking (fun i => Set.range (C.selectedArray hN f p hK (φ i))) t := by
  apply packing_mono_support h
  intro i v hv
  obtain ⟨u,rfl⟩ := hv
  exact ⟨⟨⟨u.val,hK u.property⟩,(C.mem_coordinateSet p K _).mpr u.property⟩,rfl⟩

@[simp] lemma unknown_empty {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (v : C.SourceVertex _ (C.fullFold hN f p)) : C.Unknown hN f p ∅ v ↔ C.Moving hN f p v := by
  rcases v with ⟨a | u,hv⟩ <;> simp [Unknown,Moving]

/-- The full parent output tuple is fixed already in the exterior fibre. -/
theorem full_parent_root_exterior {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (r : C.Root (N ∪ C.pendant p)) :
    ¬C.Moving hN f p (C.parentFrame hN f p (Finset.Subset.refl _) (C.pendant_self p) (.inl r)) := by
  cases r with
  | inl q =>
    exact fun h => q.property.1 (Finset.mem_union_right _ h)
  | inr a =>
    have hh := C.parent_private_fixed hN f p Finset.subset_union_left
      (Finset.mem_union_right _ (C.pendant_self p)) (Finset.Subset.refl _) ∅ a
    change ¬C.Unknown hN f p ∅ (C.parentFrame hN f p (Finset.Subset.refl _) (C.pendant_self p) (.inl (.inr a))) at hh
    exact fun hm => hh ((C.unknown_empty hN f p _).mpr hm)

end Core
end Erdos571.CoronaFrontier
