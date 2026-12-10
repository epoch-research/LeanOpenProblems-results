import Mathlib
import Submission.HNSix.BlockExcision

/-! Optional input bridge: if every strong triple center is marked, total disconnectedness
of the entire triple locus already follows from local total disconnectedness of the designated
pair contacts and finiteness of the marks. Alternatively supply the STRATA conclusion directly. -/
namespace HNSix.Blocks
open Set Metric Topology

variable {X H : Type*}

/-- The carrier of an ordered pair of hues. Pair designations can be symmetric. -/
def pairContact (F : H → Set X) (e : H × H) := F e.1 ∩ F e.2

/-- Actual points carrying three distinct hues. -/
def tripleLocus (F : H → Set X) : Set X :=
  {x | ∃ a b c, x ∈ F a ∧ x ∈ F b ∧ x ∈ F c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c}

abbrev Triple (H : Type*) := {p : H × H × H // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}

def tripleCarrier (F : H → Set X) (p : Triple H) := F p.val.1 ∩ F p.val.2.1 ∩ F p.val.2.2

theorem tripleLocus_eq (F : H → Set X) : tripleLocus F = ⋃ p, tripleCarrier F p := by
  ext x
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩
    exact mem_iUnion.mpr ⟨⟨(a,b,c),hab,hac,hbc⟩, ⟨ha,hb⟩, hc⟩
  · intro hx; obtain ⟨⟨⟨a,b,c⟩,hab,hac,hbc⟩, ⟨ha,hb⟩,hc⟩ := mem_iUnion.mp hx
    exact ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩

variable [TopologicalSpace X]

theorem isClosed_tripleCarrier {F : H → Set X} (hF : ∀ i, IsClosed (F i)) (p : Triple H) :
    IsClosed (tripleCarrier F p) := ((hF _).inter (hF _)).inter (hF _)

theorem isClosed_tripleLocus [Finite H] {F : H → Set X} (hF : ∀ i, IsClosed (F i)) :
    IsClosed (tripleLocus F) := by rw [tripleLocus_eq]; exact isClosed_iUnion_of_finite (isClosed_tripleCarrier hF)

/-- Local hypothesis only at multiple points, separately for each designated weak pair. -/
def WeakLocal (F : H → Set X) (W : X → Set (H × H)) : Prop :=
  ∀ x ∈ tripleLocus F, ∀ e ∈ W x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    IsTotallyDisconnected (pairContact F e ∩ U)

/-- Every triple which has no weak pair charges its center to the finite mark set. -/
def StrongMarked (F : H → Set X) (W : X → Set (H × H)) (M : Set X) : Prop :=
  ∀ x a b c, a ≠ b → a ≠ c → b ≠ c → x ∈ F a → x ∈ F b → x ∈ F c →
    x ∈ M ∨ (a,b) ∈ W x ∨ (a,c) ∈ W x ∨ (b,c) ∈ W x

/-- Finite exceptional points are harmless: a nontrivial preconnected subset must meet their
complement, and there a compact clopen patch cuts off any second point. -/
theorem td_of_local_off_finite [T2Space X] [RegularSpace X] {A M : Set X} (hA : IsCompact A)
    (hM : M.Finite) (hloc : ∀ x ∈ A, x ∉ M → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      IsTotallyDisconnected (A ∩ U)) : IsTotallyDisconnected A := by
  have : DiscreteTopology M := isDiscrete_iff_discreteTopology.mp hM.isDiscrete
  have tdM : IsTotallyDisconnected M := totallyDisconnectedSpace_subtype_iff.mp inferInstance
  intro S hS hconn
  by_cases hs : S ⊆ M
  · exact tdM S hs hconn
  obtain ⟨x, hx, hxM⟩ := not_subset.mp hs
  obtain ⟨U, hU, hxU, ht⟩ := hloc x (hS hx) hxM
  obtain ⟨V, ⟨hV, hxV⟩, hVU⟩ := (hasBasis_opens_closure x).mem_iff.mp (hU.mem_nhds hxU)
  suffices hh : ∀ y ∈ S, y = x from fun y hy z hz => (hh y hy).trans (hh z hz).symm
  intro y hy
  by_contra hne
  let Q := A ∩ closure V
  have hQ : IsCompact Q := hA.inter_right isClosed_closure
  have htQ : IsTotallyDisconnected Q := td_subset (inter_subset_inter_right A hVU) ht
  have hxQ : x ∈ Q := ⟨hS hx, subset_closure hV⟩
  obtain ⟨C, hC, hQC, hxC, hCV, hCQ⟩ := compact_patch hQ htQ isCompact_singleton
    (hxV.sdiff (isClosed_singleton (x := y))) (singleton_subset_iff.mpr hxQ)
    (singleton_subset_iff.mpr (show x ∈ V \ {y} from ⟨hV, Ne.symm hne⟩))
  have hx' := singleton_subset_iff.mp hxC
  let B := (Q \ C) ∪ (A \ V)
  have hB : IsClosed B := hQC.isClosed.union (hA.isClosed.sdiff hxV)
  have hsub : S ⊆ C ∪ B := by
    intro z hz
    by_cases hc : z ∈ C
    · exact Or.inl hc
    by_cases hv : z ∈ V
    · exact Or.inr (Or.inl ⟨⟨hS hz, subset_closure hv⟩, hc⟩)
    · exact Or.inr (Or.inr ⟨hS hz, hv⟩)
  have hdis : S ∩ (C ∩ B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨_, hzc, h | h⟩
    · exact h.2 hzc
    · exact h.2 (hCV hzc).1
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn _ _ hC.isClosed hB hsub hdis with hl | hr
  · exact (hCV (hl hy)).2 rfl
  · exact (hr hx).elim (fun hm => hm.2 hx') (fun hm => hm.2 hV)

/-- Derive the triple-stratum hypothesis using only weak-local pair contacts and finite
strong-center marks. At a nonmark this argument treats each *fixed* triple separately. -/
theorem triple_td_of_marks [T2Space X] [RegularSpace X] [CompactSpace X] [Finite H]
    {F : H → Set X} (hF : ∀ i, IsClosed (F i)) {M : Set X} (hM : M.Finite)
    {W : X → Set (H × H)} (hW : WeakLocal F W) (hm : StrongMarked F W M) :
    IsTotallyDisconnected (tripleLocus F) := by
  rw [tripleLocus_eq]
  apply totallyDisconnected_iUnion _ (fun p => (isClosed_tripleCarrier hF p).isCompact)
  rintro ⟨⟨a,b,c⟩, hab, hac, hbc⟩
  apply td_of_local_off_finite ((isClosed_tripleCarrier hF _).isCompact) hM
  rintro x ⟨⟨ha,hb⟩,hc⟩ hxM
  have hxT : x ∈ tripleLocus F := ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩
  have cut (e : H × H) (he : e ∈ W x) (hsub : F a ∩ F b ∩ F c ⊆ pairContact F e) :
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsTotallyDisconnected ((F a ∩ F b ∩ F c) ∩ U) := by
    obtain ⟨U, ho, hx, hu⟩ := hW x hxT e he
    exact ⟨U, ho, hx, td_subset (inter_subset_inter_left _ hsub) hu⟩
  rcases (hm x a b c hab hac hbc ha hb hc).resolve_left hxM with he | he | he
  · exact cut (a,b) he inter_subset_left
  · exact cut (a,c) he (fun z hz => ⟨hz.1.1, hz.2⟩)
  · exact cut (b,c) he (fun z hz => ⟨hz.1.2, hz.2⟩)

end HNSix.Blocks
