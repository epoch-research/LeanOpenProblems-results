import Submission.Twins.Trimming
import Submission.Twins.Incidence

/-! After maximal pairing, all paths in one color fiber meet a fixed member
of the fiber. Bound the fiber by the paths through its at most `L+1` vertices. -/

noncomputable section
open SimpleGraph ErdosGallaiPathPartition Finset
namespace EG.Twins
variable {V : Type*} {G : SimpleGraph V}

def colors (c : V → ℕ) (p : PathPiece G) := (c p.src, c p.dst)

def Mates (c : V → ℕ) (p q : PathPiece G) :=
  colors c p = colors c q ∧ Disjoint (verts p) (verts q)

open Classical in
lemma unmatched (P : Finset (PathPiece G)) (D S : Finset V) (L Δ r : ℕ) (c : V → ℕ)
    (hc : ∀ x ∈ D, c x < r) (hd : Separated P) (hb : ∀ p ∈ P, Body D S L p)
    (hdeg : ∀ x ∉ S, load (P.biUnion PathE) x ≤ Δ)
    (hstop : ¬ ∃ p ∈ P, ∃ q ∈ P, Mates c p q) :
    (P.biUnion PathE).card ≤ ((L+1)*Δ * (r*r)) * L := by
  have maps (p : PathPiece G) (hp : p ∈ P) : colors c p ∈ range r ×ˢ range r :=
    mem_product.mpr ⟨mem_range.mpr (hc _ (hb _ hp).left), mem_range.mpr (hc _ (hb _ hp).right)⟩
  have fiber (t : ℕ × ℕ) : (P.filter fun p => colors c p = t).card ≤ (L+1)*Δ := by
    let F := P.filter fun p => colors c p = t
    change F.card ≤ _
    by_cases hn : F.Nonempty
    · obtain ⟨p, hp⟩ := hn
      obtain ⟨hpP, hpt⟩ := mem_filter.mp hp
      let through (x : V) := P.filter fun q => x ∈ q.walk.support
      have hcov : F ⊆ (verts p).biUnion through := by
        intro q hq
        obtain ⟨hqP, hqt⟩ := mem_filter.mp hq
        have hmeet : ¬Disjoint (verts p) (verts q) := fun h =>
          hstop ⟨p, hpP, q, hqP, hpt.trans hqt.symm, h⟩
        obtain ⟨x, hxp, hxq⟩ := not_disjoint_iff.mp hmeet
        exact mem_biUnion.mpr ⟨x, hxp, mem_filter.mpr ⟨hqP, mem_verts.mp hxq⟩⟩
      have hth (x) (hx : x ∈ verts p) : (through x).card ≤ Δ :=
        (paths_through_le P hd (fun q hq => (hb q hq).ne) x).trans
          (hdeg x ((hb p hpP).outside x (mem_verts.mp hx)))
      have hsize : (verts p).card ≤ L+1 := by
        rw [verts, List.toFinset_card_of_nodup p.isPath.support_nodup, Walk.length_support]
        exact Nat.succ_le_succ (hb p hpP).short
      exact (card_le_card hcov).trans ((card_biUnion_le_card_mul _ through Δ hth).trans
        (Nat.mul_le_mul_right Δ hsize))
    · simp [not_nonempty_iff_eq_empty.mp hn]
  have hnum : P.card ≤ (L+1)*Δ * (r*r) := by
    simpa only [card_product, card_range] using
      card_le_mul_card_image_of_maps_to maps ((L+1)*Δ) (fun t _ => fiber t)
  exact (card_biUnion_le_card_mul P PathE L (fun p hp => (card_pathE p).le.trans (hb p hp).short)).trans
    (Nat.mul_le_mul_right L hnum)

end EG.Twins
