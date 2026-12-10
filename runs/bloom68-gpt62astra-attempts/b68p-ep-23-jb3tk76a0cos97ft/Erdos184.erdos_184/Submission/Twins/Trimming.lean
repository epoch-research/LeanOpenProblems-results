import Submission.Twins.Segments
import Submission.Capped.Interval

/-! Trim each short segment to an oriented port-to-port path, keeping a
separate allowance of two singleton edges for its fringe. -/

noncomputable section
open SimpleGraph ErdosGallaiPathPartition Finset
namespace EG.Twins
variable {V : Type*} {G : SimpleGraph V}

open Classical in
def verts (p : PathPiece G) : Finset V := p.walk.support.toFinset

@[simp] lemma mem_verts {p : PathPiece G} {x : V} : x ∈ verts p ↔ x ∈ p.walk.support := by
  classical exact List.mem_toFinset

structure Body (D S : Finset V) (L : ℕ) (p : PathPiece G) : Prop where
  left : p.src ∈ D
  right : p.dst ∈ D
  ne : p.src ≠ p.dst
  short : p.walk.length ≤ L
  outside : ∀ v ∈ p.walk.support, v ∉ S

open Classical in
private lemma trim_option (D : Finset V) (p : PathPiece G) :
    ∃ R : Finset (PathPiece G), R.card ≤ 1 ∧
      (∀ q ∈ R, q.walk.IsSubwalk p.walk ∧ q.src ∈ D ∧ q.dst ∈ D ∧ q.src ≠ q.dst) ∧
      ∃ F : ES V, F.card ≤ 2 ∧ ∀ e ∈ PathE p, Hits D e → e ∈ R.biUnion PathE ∪ F := by
  obtain ⟨F, _, hF, hcov⟩ | ht := Capped.trim p D
  · exact ⟨∅, by simp, by simp, F, hF, by simpa using hcov⟩
  · obtain ⟨t⟩ := ht
    refine ⟨{t.body}, by simp, ?_, t.fringe, t.fringe_card, ?_⟩
    · intro q hq
      obtain rfl := mem_singleton.mp hq
      exact ⟨t.subwalk, t.left_mem, t.right_mem, t.distinct⟩
    · simpa [union_comm] using t.covers

open Classical in
lemma trim_family (D S : Finset V) (L : ℕ) (P : Finset (PathPiece G)) (hd : Separated P)
    (hshort : ∀ p ∈ P, p.walk.length ≤ L)
    (hh : ∀ e ∈ P.biUnion PathE, Hits D e ∧ ¬Hits S e) :
    ∃ C : Finset (PathPiece G), Separated C ∧ C.biUnion PathE ⊆ P.biUnion PathE ∧
      (∀ p ∈ C, Body D S L p) ∧ C.card ≤ P.card ∧
      (P.biUnion PathE \ C.biUnion PathE).card ≤ 2 * P.card := by
  choose R hcard hbody F hF hcov using trim_option (G := G) D
  let C := P.biUnion R
  have sub {p q : PathPiece G} (hq : q ∈ R p) : PathE q ⊆ PathE p :=
    pathE_sub (hbody p q hq).1
  have hCP : C.biUnion PathE ⊆ P.biUnion PathE := by
    intro e he
    obtain ⟨q, hq, he⟩ := mem_biUnion.mp he
    obtain ⟨p, hp, hq⟩ := mem_biUnion.mp hq
    exact mem_biUnion.mpr ⟨p, hp, sub hq he⟩
  refine ⟨C, ?_, hCP, ?_, ?_, ?_⟩
  · intro q hq q' hq' hne
    obtain ⟨p, hp, h⟩ := mem_biUnion.mp hq
    obtain ⟨p', hp', h'⟩ := mem_biUnion.mp hq'
    have hpp : p ≠ p' := by
      rintro rfl
      exact hne ((card_le_one_iff.mp (hcard p)) h h')
    exact (hd hp hp' hpp).mono (sub h) (sub h')
  · intro q hq
    obtain ⟨p, hp, h⟩ := mem_biUnion.mp hq
    obtain ⟨hw, hl, hr, hn⟩ := hbody p q h
    refine ⟨hl, hr, hn, (Walk.length_le_of_isSubwalk hw).trans (hshort p hp), ?_⟩
    intro v hv hvS
    obtain ⟨e, he, hve⟩ := incident hn hv
    exact (hh e (mem_biUnion.mpr ⟨p, hp, sub h he⟩)).2 ⟨v, hvS, hve⟩
  · simpa [C] using card_biUnion_le_card_mul P R 1 (fun p _ => hcard p)
  · have hgap : P.biUnion PathE \ C.biUnion PathE ⊆ P.biUnion F := by
      intro e he
      obtain ⟨he, hn⟩ := mem_sdiff.mp he
      obtain ⟨p, hp, hep⟩ := mem_biUnion.mp he
      obtain h | h := mem_union.mp (hcov p e hep (hh e he).1)
      · obtain ⟨q, hq, heq⟩ := mem_biUnion.mp h
        exact (hn (mem_biUnion.mpr ⟨q, mem_biUnion.mpr ⟨p, hp, hq⟩, heq⟩)).elim
      · exact mem_biUnion.mpr ⟨p, hp, h⟩
    rw [Nat.mul_comm]
    exact (card_le_card hgap).trans (card_biUnion_le_card_mul P F 2 (fun p _ => hF p))

end EG.Twins
