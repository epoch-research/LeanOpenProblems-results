import Submission.Reroute16
import Submission.Books10

/-! Marked orientation and local return choices of a bounded-congestion book assignment. -/

namespace Erdos713.BookOrient
open Finset SimpleGraph Reroute
open scoped Classical
variable {V ι : Type*} [Fintype V] {r : ℕ}

/-- Light side of an assigned palette. -/
noncomputable def light (G : SimpleGraph V) (T : ℕ) (P : Raw V r) : Bool :=
  Classical.choose (exists_light G T P)

theorem light_spec (G : SimpleGraph V) (T : ℕ) (P : Raw V r) :
    (marked G T P (light G T P)).card ≤ r/2 :=
  Classical.choose_spec (exists_light G T P)

/-- All physical resource keys are unoriented. -/
def key (P : Raw V r) : Sym2 V := s(P.root false, P.root true)

/-- Give each assigned edge the direction *towards* its light side, and retain this
direction even after taking a bipartite subgraph. -/
noncomputable def arc (G : SimpleGraph V) (T : ℕ) (P : Raw V r) : V × V :=
  (P.root (!(light G T P)), P.root (light G T P))

noncomputable def edges (G : SimpleGraph V) (T : ℕ) (F : Finset ι) (p : ι → Raw V r) :
    Finset (V × V) := F.image (fun i => arc G T (p i))

theorem mk_arc (G : SimpleGraph V) (T : ℕ) (P : Raw V r) :
    s((arc G T P).1, (arc G T P).2) = key P := by
  dsimp [arc,key]
  cases light G T P <;> simp [Sym2.eq_swap]

theorem card_edges (G : SimpleGraph V) (T : ℕ) (F : Finset ι) (p : ι → Raw V r)
    (hk : Set.InjOn (fun i => key (p i)) ↑F) : (edges G T F p).card = F.card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  apply hk hi hj
  simpa only [mk_arc] using congrArg (fun e : V × V => s(e.1,e.2)) hij

theorem edges_adj (G : SimpleGraph V) (T : ℕ) (F : Finset ι) (p : ι → Raw V r)
    (hG : ∀ i ∈ F, (p i).Legal G) {xy : V × V} (h : xy ∈ edges G T F p) :
    G.Adj xy.1 xy.2 := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact ((hG i hi).1 (light G T (p i))).symm

/-- At a light destination, pairs have the form `(a,x)`; on the other side they are `(x,a)`. -/
def slot (dst : Bool) (x a : V) : V × V := if dst then (a,x) else (x,a)

/-- From the final oriented incoming/outgoing neighbor set of a macrovertex, pick a
raw book and a view for each anchor choice. The counts are in the actual host-label
space, without any loss from the map to ordered arcs. The load guarantee is included
both in terms of resource keys and in terms of retained diffuse labels. -/
theorem choose_options (G : SimpleGraph V) (T : ℕ) (F : Finset ι) (p : ι → Raw V r) (L : ℕ)
    (hG : ∀ i ∈ F, (p i).Legal G) (hsep : ∀ i ∈ F, (p i).Separated)
    (hcap : ∀ e, (F.filter fun i => e ∈ (p i).edges).card ≤ L)
    (dst : Bool) (x : V) (A : Finset V) (hA : ∀ a ∈ A, slot dst x a ∈ edges G T F p) :
    ∃ (P : V → Raw V r) (view : V → Bool),
      (∀ a ∈ A, (P a).Legal G ∧ (P a).Separated ∧ (P a).root (view a) = x ∧
        (P a).root (!(view a)) = a ∧ (dst = true → (marked G T (P a) (view a)).card ≤ r/2)) ∧
      (∀ e, (A.filter fun a => e ∈ (P a).edges).card ≤ L) ∧
      ∀ w, (A.filter fun a => w ∈ diffuse G T (P a) (view a)).card ≤ L+T := by
  classical
  have hchoice (a : A) : ∃ i ∈ F, arc G T (p i) = slot dst x a :=
    Finset.mem_image.mp (hA _ a.2)
  choose tag htag hxy using hchoice
  let P (a : V) : Raw V r := if ha : a ∈ A then p (tag ⟨a,ha⟩) else ⟨fun _ => x,fun _ _ => x⟩
  let view (a : V) := if dst then light G T (P a) else !(light G T (P a))
  have he a (ha : a ∈ A) : P a = p (tag ⟨a,ha⟩) := dif_pos ha
  have hview a (ha : a ∈ A) : (P a).root (view a) = x ∧ (P a).root (!(view a)) = a := by
    have h := hxy ⟨a,ha⟩
    rw [← he a ha] at h
    cases dst <;> simpa [view,arc,slot, Prod.ext_iff, and_comm] using h
  have hleg a (ha : a ∈ A) : (P a).Legal G := he a ha ▸ hG _ (htag ⟨a,ha⟩)
  have hsepa a (ha : a ∈ A) : (P a).Separated := he a ha ▸ hsep _ (htag ⟨a,ha⟩)
  have cap (e : Sym2 V) : (A.filter fun a => e ∈ (P a).edges).card ≤ L := by
    let I := A.filter fun a => e ∈ (P a).edges
    let J := F.filter fun i => e ∈ (p i).edges
    have hIJ a (ha : a ∈ I) : tag ⟨a,(Finset.mem_filter.mp ha).1⟩ ∈ J := by
      have ⟨haa,hpa⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨htag _, (he _ haa) ▸ hpa⟩
    let f (a : I) : J := ⟨tag ⟨a.1,(Finset.mem_filter.mp a.2).1⟩,hIJ _ a.2⟩
    have hf : Function.Injective f := by
      intro a b hab
      have ht := congrArg Subtype.val hab
      have ha := hxy ⟨a.1,(Finset.mem_filter.mp a.2).1⟩
      have hb := hxy ⟨b.1,(Finset.mem_filter.mp b.2).1⟩
      dsimp [f] at ht
      rw [ht] at ha
      have hh := ha.symm.trans hb
      apply Subtype.ext
      cases dst <;> simpa [slot] using hh
    exact (show I.card ≤ J.card by simpa using Fintype.card_le_of_injective f hf).trans (hcap e)
  refine ⟨P,view,?_,cap, fun w => count_diffuse G T L x A P view (fun a h => (hview a h).1)
    (fun a h => (hview a h).2) hleg (fun z => cap s(x,z)) w⟩
  intro a ha
  refine ⟨hleg _ ha,hsepa _ ha,(hview a ha).1,(hview a ha).2,?_⟩
  rintro rfl
  exact light_spec G T (P a)

open Books10

section LayoutAdapter
omit [Fintype V]

def raw (B : Layout V r) : Raw V r where
  root b := if b then B.anc else B.root
  port b := if b then B.far else B.near

@[simp] theorem key_raw (B : Layout V r) : key (raw B) = B.key := rfl

theorem raw_edges_subset (B : Layout V r) : (raw B).edges ⊆ B.uses := by
  classical
  intro e he
  simp only [Raw.edges, mem_insert, mem_union, mem_image, mem_univ, true_and] at he
  rcases he with rfl | ⟨⟨b,j⟩,rfl⟩ | ⟨j,rfl⟩
  · exact B.key_mem
  · cases b
    · exact B.first_mem j
    · change s(B.anc,B.far j) ∈ B.uses
      rw [Sym2.eq_swap]; exact B.last_mem j
  · exact B.mid_mem j

theorem raw_legal {B : Layout V r} {G : SimpleGraph V} (h : B.Realized G) :
    (raw B).Legal G := by
  refine ⟨?_,?_,?_⟩ <;> intro b <;> cases b
  · exact h.spine
  · exact h.spine.symm
  · exact h.first
  · exact fun i => (h.last i).symm
  · exact h.mid
  · exact fun i => (h.mid i).symm

theorem raw_separated {B : Layout V r} {G : SimpleGraph V} (h : B.Realized G) :
    (raw B).Separated := by
  have hroot : Function.Injective (raw B).root := by
    intro b c h1
    cases b <;> cases c <;> simp_all [raw, h.spine.ne, h.spine.ne.symm]
  have hsep (b c : Bool) (j : Fin r) : (raw B).root b ≠ (raw B).port c j := by
    cases b <;> cases c
    · exact (h.first j).ne
    · exact h.noTurnA j
    · exact h.noTurnB j
    · exact (h.last j).ne.symm
  have hip : Function.Injective (fun i : Bool × Fin r => (raw B).port i.1 i.2) := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h1
    cases b <;> cases c
    · exact congrArg (Prod.mk false) (h.nearInj h1)
    · exact ((h.apart i j) h1).elim
    · exact ((h.apart j i) h1.symm).elim
    · exact congrArg (Prod.mk true) (h.farInj h1)
  rintro (b|⟨b,i⟩) (c|⟨c,j⟩) h1
  · exact congrArg Sum.inl (hroot h1)
  · exact (hsep b c j h1).elim
  · exact (hsep c b i h1.symm).elim
  · apply congrArg Sum.inr
    exact @hip (b,i) (c,j) h1

end LayoutAdapter

/-- An anchor menu indexed by *actual vertices* adjacent to `x`. This keeps its index
cardinality equal to the corresponding pruned rich degree, without extra factors. -/
structure Menu (G : SimpleGraph V) (r T L : ℕ) (dst : Bool) (x : V) (A : Finset V) where
  P : ↥A → Raw V r
  side : ↥A → Bool
  valid (a) : (P a).Legal G
  sep (a) : (P a).Separated
  root (a) : (P a).root (side a) = x
  anc (a) : (P a).root (!(side a)) = (a : V)
  lightAt (h : dst = true) (a) : (marked G T (P a) (side a)).card ≤ r/2
  diffuseLoad (w : V) : (Finset.univ.filter fun a : A => w ∈ diffuse G T (P a) (side a)).card ≤ L+T

set_option maxHeartbeats 800000 in
/-- Low-congestion deletion dichotomy in the form used by vertical B. `E` is a set
of arcs all pointing to a light endpoint. Cutting and pruning only need to retain arcs,
because the menu guarantee applies to *any* set of retained adjacent anchors. -/
theorem delete_or_oriented (G : SimpleGraph V) (r T : ℕ) :
    ∃ (D : Finset (Sym2 V)) (E : Finset (V × V)), D ⊆ G.edgeFinset ∧
      NoBook (G.deleteEdges D) r ∧ D.card ≤ 2*E.card ∧
      (∀ e ∈ E, G.Adj e.1 e.2) ∧ ∀ (dst : Bool) (x : V) (A : Finset V),
        (∀ a ∈ A, slot dst x a ∈ E) → Nonempty (Menu G r T (3*r+1) dst x A) := by
  classical
  obtain ⟨S,D,hs,hinj,hreal,hcap,hM,hfr⟩ := delete_or_many G r
  let E := edges G T S raw
  have hcard : E.card = S.card := card_edges G T S raw hinj
  refine ⟨D,E,hs,hfr,by rw [hcard]; exact hM,fun e he =>
    edges_adj G T S raw (fun i hi => raw_legal (hreal i hi)) he,?_⟩
  intro dst x A hA
  have hload (e : Sym2 V) : (S.filter fun i => e ∈ (raw i).edges).card ≤ 3*r+1 := by
    have h := hcap e
    unfold PaletteCapacity.load at h
    apply (Finset.card_le_card ?_).trans h
    intro i hi
    obtain ⟨hiS,hpage⟩ := mem_filter.mp hi
    simp only [Finset.mem_filter]
    exact ⟨hiS, raw_edges_subset i hpage⟩
  obtain ⟨P,sides,hP,-,hsoft⟩ := choose_options G T S raw (3*r+1)
    (fun i hi => raw_legal (hreal i hi)) (fun i hi => raw_separated (hreal i hi)) hload dst x A hA
  refine ⟨{ P := fun a => P a.1, side := fun a => sides a.1,
            valid := fun a => (hP a.1 a.2).1, sep := fun a => (hP a.1 a.2).2.1,
            root := fun a => (hP a.1 a.2).2.2.1, anc := fun a => (hP a.1 a.2).2.2.2.1,
            lightAt := fun h a => (hP a.1 a.2).2.2.2.2 h, diffuseLoad := ?_ }⟩
  intro w
  refine (card_le_card_of_injOn (t := A.filter fun a => w ∈ diffuse G T (P a) (sides a))
    Subtype.val ?_ Subtype.val_injective.injOn).trans (hsoft w)
  exact fun a ha => mem_filter.mpr ⟨a.2,(mem_filter.mp ha).2⟩

end Erdos713.BookOrient
