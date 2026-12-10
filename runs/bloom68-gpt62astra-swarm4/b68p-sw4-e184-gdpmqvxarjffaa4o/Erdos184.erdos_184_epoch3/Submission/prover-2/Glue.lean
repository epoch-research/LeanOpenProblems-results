import Submission.Parity
import Submission.Singletons

/-! # Combining edge decompositions, and reducing to even graphs -/

open SimpleGraph Filter

namespace Erdos184

variable {V : Type*} {A B G : SimpleGraph V}

/-- Regard a subgraph of a spanning subgraph as a subgraph of the ambient graph. -/
def widen (hle : A ≤ G) (H : A.Subgraph) : G.Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub h := hle (H.adj_sub h)
  edge_vert := H.edge_vert
  symm := H.symm

@[simp] theorem widen_edgeSet (hle : A ≤ G) (H : A.Subgraph) :
    (widen hle H).edgeSet = H.edgeSet := rfl

@[simp] theorem widen_coe (hle : A ≤ G) (H : A.Subgraph) :
    (widen hle H).coe = H.coe := rfl

open scoped Classical in
noncomputable def unionDec (ha : A ≤ G) (hb : B ≤ G) (s : Finset A.Subgraph) (t : Finset B.Subgraph) :
    Finset G.Subgraph := s.image (widen ha) ∪ t.image (widen hb)

private theorem union_aux {s : Finset G.Subgraph} (h : IsDecomposition G s) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : ∃ H ∈ s, e ∈ H.edgeSet := by
  rw [← h.2] at he
  simpa only [Set.mem_iUnion, exists_prop] using he

private theorem set_pw_widen (ha : A ≤ G) {s : Finset A.Subgraph} (hs : IsDecomposition A s)
    {H J : G.Subgraph} (hH : H ∈ (s : Set A.Subgraph).image (widen ha))
    (hJ : J ∈ (s : Set A.Subgraph).image (widen ha)) (hne : H ≠ J) :
    Disjoint H.edgeSet J.edgeSet := by
  obtain ⟨H, hH, rfl⟩ := hH
  obtain ⟨J, hJ, rfl⟩ := hJ
  exact hs.1 hH hJ (fun he => hne (congrArg _ he))

private theorem set_cross_widen (ha : A ≤ G) (hb : B ≤ G) (hd : Disjoint A B)
    {s : Finset A.Subgraph} {t : Finset B.Subgraph} {H J : G.Subgraph}
    (hH : H ∈ (s : Set A.Subgraph).image (widen ha))
    (hJ : J ∈ (t : Set B.Subgraph).image (widen hb)) : Disjoint H.edgeSet J.edgeSet := by
  obtain ⟨H, -, rfl⟩ := hH
  obtain ⟨J, -, rfl⟩ := hJ
  exact ((disjoint_edgeSet ..).mpr hd).mono H.edgeSet_subset J.edgeSet_subset

open scoped Classical in
theorem unionDec_ok (ha : A ≤ G) (hb : B ≤ G) (hd : Disjoint A B) (hspan : G = A ⊔ B)
    {s : Finset A.Subgraph} {t : Finset B.Subgraph} (hs : IsDecomposition A s)
    (ht : IsDecomposition B t) : IsDecomposition G (unionDec ha hb s t) := by
  classical
  constructor
  · intro H hH J hJ hne
    simp only [unionDec, Finset.coe_union, Finset.coe_image, Set.mem_union] at hH hJ
    rcases hH with hH | hH <;> rcases hJ with hJ | hJ
    · exact set_pw_widen ha hs hH hJ hne
    · exact set_cross_widen ha hb hd hH hJ
    · exact (set_cross_widen ha hb hd hJ hH).symm
    · exact set_pw_widen hb ht hH hJ hne
  · ext e
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨J, _, hJ⟩ => J.edgeSet_subset hJ, ?_⟩
    intro he
    have he' : e ∈ A.edgeSet ∪ B.edgeSet := (hspan ▸ edgeSet_sup ..) ▸ he
    rcases he' with he' | he'
    · obtain ⟨J,hJ,heJ⟩ := union_aux hs he'
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem (widen ha) hJ), heJ⟩
    · obtain ⟨J,hJ,heJ⟩ := union_aux ht he'
      exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem (widen hb) hJ), heJ⟩

open scoped Classical in
theorem unionDec_card (ha : A ≤ G) (hb : B ≤ G) (s : Finset A.Subgraph) (t : Finset B.Subgraph) :
    (unionDec ha hb s t).card ≤ s.card + t.card :=
  (Finset.card_union_le ..).trans (add_le_add Finset.card_image_le Finset.card_image_le)

def Atomic (J : G.Subgraph) : Prop :=
  (J.coe.Connected ∧ ∀ v, (J.coe.neighborSet v).ncard = 2) ∨ J.coe.edgeSet.ncard = 1

open scoped Classical in
theorem atomic_iff [Fintype V] (J : G.Subgraph) :
    Atomic J ↔ (J.coe.Connected ∧ J.coe.IsRegularOfDegree 2) ∨ J.coe.edgeFinset.card = 1 := by
  simp only [Atomic, IsRegularOfDegree, degree_eq_ncard, ecard_eq_ncard]

@[simp] theorem atomic_widen (ha : A ≤ G) (J : A.Subgraph) : Atomic (widen ha J) ↔ Atomic J :=
  Iff.rfl

open scoped Classical in
theorem unionDec_atomic (ha : A ≤ G) (hb : B ≤ G)
    {s : Finset A.Subgraph} {t : Finset B.Subgraph} (hs : ∀ H ∈ s, Atomic H)
    (ht : ∀ H ∈ t, Atomic H) : ∀ J ∈ unionDec ha hb s t, Atomic J := by
  classical
  intro J hJ
  simp only [unionDec, Finset.mem_union, Finset.mem_image] at hJ
  obtain (⟨H,hH,rfl⟩ | ⟨H,hH,rfl⟩) := hJ
  · exact (atomic_widen ..).mpr (hs _ hH)
  · exact (atomic_widen ..).mpr (ht _ hH)

open scoped Classical in
theorem lift_even_bound [Fintype V] (C : ℕ) (G : SimpleGraph V)
    (h : ∀ H ≤ G, (∀ v, Even (H.degree v)) →
      ∃ s : Finset H.Subgraph, (∀ J ∈ s, Atomic J) ∧ IsDecomposition H s ∧
        s.card ≤ C * Fintype.card V) :
    ∃ s : Finset G.Subgraph, (∀ J ∈ s, Atomic J) ∧ IsDecomposition G s ∧
       s.card ≤ (C + 1) * Fintype.card V := by
  classical
  obtain ⟨H,hle,heven,hsmall⟩ := exists_even_subgraph G
  obtain ⟨s,hsa,hsd,hsc⟩ := h H hle heven
  obtain ⟨t,hta,htd,htc⟩ := singletons (G \ H)
  simp only [ecard_eq_ncard] at htc hsmall
  refine ⟨unionDec hle sdiff_le s t, unionDec_atomic _ _ hsa (fun J hJ => (atomic_iff _).mpr (.inr (hta _ hJ))),
    unionDec_ok _ _ disjoint_sdiff_self_right (sup_sdiff_cancel_right hle).symm hsd htd, ?_⟩
  calc
    _ ≤ s.card + t.card := unionDec_card ..
    _ ≤ C * Fintype.card V + Fintype.card V := add_le_add hsc (htc.trans_le hsmall)
    _ = _ := by ring

end Erdos184
