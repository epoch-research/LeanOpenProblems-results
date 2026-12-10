import Submission.BatchRouting
import Submission.LegPlan
import Submission.PackConversion

/-! # Packing every selected-to-low edge with linearly many packets -/

open SimpleGraph Finset Erdos184.Core

namespace EG.Low

universe u v
variable {V : Type u} {κ : Type v} [Fintype V] [DecidableEq V]

private theorem exists_low_fin [Fintype κ] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S L R : Finset V) (tag : V → κ) {r : ℕ}
    (hSL : Disjoint S L) (hSR : Disjoint S R) (hLR : Disjoint L R)
    (hr : 64 ≤ r) (hmin : r^1000 ≤ Fintype.card V) (hmax : Fintype.card V ≤ r^1001)
    (hK : Fintype.card κ ≤ r^7)
    (hL : ∀ y ∈ L, (S.filter (G.Adj y)).card ≤ r^846)
    (hS : ∀ x ∈ S, (L.filter (G.Adj x)).card ≤ r^904) (hA : Available G S R tag r) :
    ∃ P : Finset (Finset (Sym2 V)), IsPacking G P ∧ P.card ≤ 15*Fintype.card V ∧
      lowEdges G S L ⊆ packed P ∧
      ∀ e ∈ packed P, e ∈ lowEdges G S L ∨ ∃ x ∈ R, ∃ y ∈ S ∪ R, e = s(x,y) := by
  obtain ⟨sing,n,bs,hv,hcap,hpair,hdis,heq,hbudget,htotal,hload⟩ :=
    exists_legPlan_of_decidable G S L tag hSL hr hmin hmax hK hL hS
  obtain ⟨p,hready,hdiff⟩ := route_batches bs hA hSR hv hcap htotal hload
  let A (i : Fin n) := (bs i).auxEdges (p i)
  let B (i : Fin n) := (bs i).edges
  let C (i : Fin n) := B i ∪ A i
  have hbase (i) : B i ⊆ lowEdges G S L := by
    rw [heq]; exact (subset_biUnion_of_mem (fun i ↦ (bs i).edges) (mem_univ i)).trans subset_union_right
  have hsingle : sing ⊆ lowEdges G S L := heq ▸ subset_union_left
  have auxFoot (i) (e) (h : e ∈ A i) : ∃ x ∈ R, ∃ y ∈ S ∪ R, e = s(x,y) :=
    (hv i).exists_ends_of_mem_aux (p i) (hready i).interiors (hready i).nodirect h
  have disAux (i) : Disjoint (lowEdges G S L) (A i) := by
    apply Finset.disjoint_left.mpr
    intro e hl ha
    obtain ⟨z,hz,w,_,eq⟩ := auxFoot _ _ ha
    obtain ⟨y,hy,x,hx,_,hxye⟩ := mem_lowEdges.mp hl
    rcases Sym2.eq_iff.mp (hxye.trans eq) with ⟨rfl,_⟩ | ⟨_,rfl⟩
    · exact Finset.disjoint_left.mp hSR hx hz
    · exact Finset.disjoint_left.mp hLR hy hz
  have hCD : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := by
    intro i j hne
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨hpair hne,(disAux j).mono_left (hbase i)⟩, Finset.disjoint_union_right.mpr
      ⟨((disAux i).mono_left (hbase j)).symm, hdiff hne⟩⟩
  have hCS (i) : Disjoint (C i) sing :=
    Finset.disjoint_union_left.mpr ⟨hdis i, ((disAux i).mono_left hsingle).symm⟩
  have hgood (i) : GoodPacket (C i) ∧ (C i : Set _) ⊆ G.edgeSet :=
    (hv i).goodPacket_routes hSR hLR (p i) (hready i).path (hready i).interiors (hready i).disjoint
  have singGood {e} (he : e ∈ sing) : e ∈ G.edgeSet := by
    obtain ⟨_,_,_,_,ha,rfl⟩ := mem_lowEdges.mp (hsingle he)
    exact ha.symm
  let P := sing.image (fun e ↦ ({e} : Finset _)) ∪ univ.image C
  have memP {t} : t ∈ P ↔ (∃ e ∈ sing, t={e}) ∨ (∃ i, t=C i) := by
    simp [P,eq_comm]
  have cardinal : P.card ≤ sing.card + n := by
    exact (card_union_le ..).trans (Nat.add_le_add card_image_le (card_image_le.trans_eq (by simp)))
  refine ⟨P,⟨?_,?_⟩,cardinal.trans hbudget,?_,?_⟩
  · intro t ht
    rcases memP.mp ht with ⟨e,he,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨Or.inl (card_singleton e), fun _ hz ↦ mem_singleton.mp hz ▸ singGood he⟩
    · exact hgood i
  · intro t ht w hw hne
    change Disjoint t w
    rcases memP.mp ht with ⟨e,he,rfl⟩ | ⟨i,rfl⟩ <;> rcases memP.mp hw with ⟨d,hd,rfl⟩ | ⟨j,rfl⟩
    · exact Finset.disjoint_singleton_left.mpr (fun h ↦ hne (congrArg Singleton.singleton (mem_singleton.mp h)))
    · exact (hCS j).symm.mono_left (singleton_subset_iff.mpr he)
    · exact (hCS i).mono_right (singleton_subset_iff.mpr hd)
    · exact hCD fun e ↦ hne (congrArg C e)
  · intro e he
    rw [heq] at he
    rcases mem_union.mp he with h | h
    · exact EG.mem_packed.mpr ⟨{e},memP.mpr (Or.inl ⟨_,h,rfl⟩),mem_singleton_self _⟩
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact EG.mem_packed.mpr ⟨C i,memP.mpr (Or.inr ⟨i,rfl⟩),mem_union_left _ hi⟩
  · intro e he
    obtain ⟨t,ht,h⟩ := EG.mem_packed.mp he
    rcases memP.mp ht with ⟨z,hz,rfl⟩ | ⟨i,rfl⟩
    · exact .inl (hsingle (mem_singleton.mp h ▸ hz))
    · exact (mem_union.mp h).imp (fun h ↦ hbase i h) (fun h ↦ auxFoot i e h)

/-- A packing of all selected--low edges, with every other packed edge running
from the star reservoir to the selected or star reservoir vertices. No ambient
bound or finiteness assumption on the *label type* is required. -/
theorem exists_packing_low [DecidableEq κ] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S L R : Finset V) (tag : V → κ) {r : ℕ}
    (hSL : Disjoint S L) (hSR : Disjoint S R) (hLR : Disjoint L R)
    (hr : 64 ≤ r) (hmin : r^1000 ≤ Fintype.card V) (hmax : Fintype.card V ≤ r^1001)
    (hK : (S.image tag).card ≤ r^7)
    (hL : ∀ y ∈ L, (S.filter (G.Adj y)).card ≤ r^846)
    (hS : ∀ x ∈ S, (L.filter (G.Adj x)).card ≤ r^904) (hA : Available G S R tag r) :
    ∃ P : Finset (Finset (Sym2 V)), IsPacking G P ∧ P.card ≤ 15*Fintype.card V ∧
      lowEdges G S L ⊆ packed P ∧
      ∀ e ∈ packed P, e ∈ lowEdges G S L ∨ ∃ x ∈ R, ∃ y ∈ S ∪ R, e = s(x,y) := by
  by_cases h : S.Nonempty
  · let T := S.image tag
    let k0 : T := ⟨tag h.choose,mem_image_of_mem _ h.choose_spec⟩
    let tag' (x : V) : T := if hx : x ∈ S then ⟨tag x,mem_image_of_mem _ hx⟩ else k0
    have hA' : Available G S R tag' r := by
      intro x hx z hz eq
      apply hA x hx z hz
      simpa [tag',hx,hz] using congrArg Subtype.val eq
    exact exists_low_fin G S L R tag' hSL hSR hLR hr hmin hmax (by simpa [T] using hK) hL hS hA'
  · have eq := Finset.not_nonempty_iff_eq_empty.mp h
    subst S
    refine ⟨∅, ⟨by simp,by simp⟩,by simp,?_,?_⟩
    · simp [lowEdges]
    · simp [packed]

end EG.Low
