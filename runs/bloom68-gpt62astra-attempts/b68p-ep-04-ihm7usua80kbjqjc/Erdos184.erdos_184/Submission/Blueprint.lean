import Submission.Itinerary
import Submission.BlueprintPaths
import Submission.BlueprintAllocation

/-! Choose simple label paths for all requests and supply their crossings with
pairwise distinct, oriented bridges. -/

namespace EG
open SimpleGraph BlueprintConstruction

private theorem orient {V C : Type*} {L : V → C} {e : Sym2 V} {a b : C}
    (he : Sym2.map L e = s(a, b)) : ∃ x y, L x = a ∧ L y = b ∧ s(x, y) = e := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨u, v, hx, hy, rfl⟩
    · exact ⟨v, u, hy, hx, Sym2.eq_swap⟩

/-- Construct the intercluster blueprint for a family of internal requests. -/
theorem blueprint {V I : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V}
    {W S : Finset V} {k : ℕ} {R : Routers G W S k} {B : Bridges R}
    (P : Requests B I) : Nonempty (Blueprint B P.a P.b) := by
  classical
  let path (i : I) := labelPath R.label (P.walk i) R.clusters
    (fun v hv => R.label_mem v (B.subT (P.stays i v hv)))
  let q (i : I) := (path i).val
  let n (i : I) := (q i).length
  let lab (i : I) (j : Fin (n i + 1)) := (q i).getVert j
  let D := Σ i, Fin (n i)
  let row (p : D) := s(lab p.1 p.2.castSucc, lab p.1 p.2.succ)
  have crossing (p : D) :
      (labelGraph R.label (P.walk p.1).edges).Adj (lab p.1 p.2.castSucc) (lab p.1 p.2.succ) :=
    (q p.1).adj_getVert_succ p.2.isLt
  have once (p p' : D) (hi : p.1 = p'.1) (hr : row p = row p') : p = p' := by
    obtain ⟨i, j⟩ := p
    obtain ⟨i', j'⟩ := p'
    change i = i' at hi
    subst i'
    exact congrArg (Sigma.mk i) (transition_injective (path i).property.1 hr)
  obtain ⟨f, hf⟩ := assign P (fun p : D => p.1) row
    (fun p h => (crossing p).1 (Sym2.mk_isDiag_iff.mp h)) once (fun p => (crossing p).2)
  have oriented (p : D) : ∃ x y, R.label x = lab p.1 p.2.castSucc ∧
      R.label y = lab p.1 p.2.succ ∧ s(x, y) = f p := orient (Finset.mem_filter.mp (hf p)).2
  choose x y hx hy hxy using oriented
  exact ⟨{
    steps := n, size := fun i => (path i).property.2, lab := lab
    start := fun i => (q i).getVert_zero, stop := fun i => (q i).getVert_length
    x := fun i j => x ⟨i, j⟩, y := fun i j => y ⟨i, j⟩
    source := fun i j => hx ⟨i, j⟩, target := fun i j => hy ⟨i, j⟩
    bridge := fun i j => by rw [hxy]; exact (Finset.mem_filter.mp (hf ⟨i, j⟩)).1
    unique := fun {p p'} he => f.injective ((hxy p).symm.trans (he.trans (hxy p'))) }⟩

end EG
