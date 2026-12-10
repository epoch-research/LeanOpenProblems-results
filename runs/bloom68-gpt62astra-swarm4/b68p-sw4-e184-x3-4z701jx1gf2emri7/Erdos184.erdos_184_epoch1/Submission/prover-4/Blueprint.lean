import Submission.Frames

/-! A prescribed family of partially open cycles, with aggregated routing budgets. -/
namespace E184

structure Blueprint (E : Edges) (ok : Hole → Prop) (p m L b g : ℕ) where
  fs : List Frame
  valid : ∀ f ∈ fs, f.Valid
  tiles : Tiles (fs.map Frame.fixed) E
  good : ∀ f ∈ fs, ∀ j ∈ f.holes, ok j
  price : fs.length ≤ p
  mass : (fs.flatMap Frame.holes).length ≤ m
  load : ∀ z, FramesLoad fs z ≤ L
  anchors : ∀ f ∈ fs, ∀ j ∈ f.holes, (j.allow ∩ f.body.toFinset).card ≤ b
  block : ∀ f ∈ fs, f.holes.length ≤ g

def PlainHoles (cs : List Nodes) (j : Hole) : Prop := j.dom ∈ cs ∧ j.allow = j.dom

def ColorHoles (cs : List Nodes) (col : ℕ → Fin 3) (j : Hole) : Prop :=
  j.dom ∈ cs ∧ ∃ i : Fin 3, j.allow = j.dom.filter (fun z => col z = i)

/-- Sparse external-edge compression, with the graph inside the surviving outside set
 kept intact. Only internal edges of the old cores may be spent in lifting. -/
def PorterSolver : Prop := ∃ K : ℕ, ∀ (v : Nodes) (bank active rest : Edges) (cs : List Nodes) (q : ℕ),
  let N := v.card
  let S := carriers cs
  let h := N / q
  IsGraph v bank → IsGraph v active → IsGraph (v \ S) rest →
  CoreFamily v bank h cs → bank = inner bank cs →
  Disjoint active bank → cut active (v \ S) (v \ S) = ∅ → inner active cs = ∅ →
  q ≥ 1000 → q^100 ≤ N → active.card * q^20 ≤ N^2 →
  ∃ w f, IsGraph w f ∧ 4*w.card + S.card ≤ 4*N ∧
    w.card ≤ (v \ S).card + N/q^3 ∧
    (w.card - (v \ S).card - cs.length) * (N/q^8) ≤ 2*active.card ∧ f.card ≤ rest.card + active.card ∧
    ∀ p, HasParts f p → ∃ used ⊆ bank,
      (∀ z ∈ v, (nbrs v used z).card ≤ h/2) ∧ HasParts (rest ∪ active ∪ used) (p + K*S.card)

end E184
