import Submission.Regime
import Submission.Abundance
import Submission.PathCap
import Submission.TwoPathChain

namespace E571
open Filter Finset SimpleGraph Chain

/-- An abundant family of paths with fresh alternatives at their ends. -/
def PathSignal {n : ℕ} (H : Host n) (d j M L : ℕ) : Prop :=
  ∃ O : Finset (PathCap.Path H j), n*d^j ≤ L*O.card ∧
    ∀ p ∈ O, PathCap.Ample H j M (p.pt 0) (p.pt j)

open scoped Classical in
/-- Many oriented copies of one saturated test whose labelled root tuple
admits disjoint alternatives. Includes the whole interval. -/
def TileSignal (W : Word) (b : Bool) (l h : ℕ) {n : ℕ} (H : Host n) (d M L : ℕ) : Prop :=
  n * d^(W.testGraph l h).edgeFinset.card ≤
    L * (Abundance.ampleCopies (W.testGraph l h) H (fun v => side W.k b v.val) (W.testRoots l h) M).card

lemma PathSignal.weaken {n d j M m L : ℕ} {H : Host n} (s : PathSignal H d j M L) (h : m ≤ M) : PathSignal H d j m L := by
  obtain ⟨O,ho,hr⟩ := s; exact ⟨O,ho,fun p hp X hX => hr p hp X (hX.trans h)⟩
lemma TileSignal.weaken {n d l h M m L : ℕ} {H : Host n} {W : Word} {b : Bool}
    (s : TileSignal W b l h H d M L) (hh : m ≤ M) : TileSignal W b l h H d m L := by
  classical
  apply s.trans
  apply Nat.mul_le_mul_left
  apply card_le_card; intro f hf
  obtain ⟨hc,P,hP,hsize,ha,hb⟩ := Abundance.mem_ampleCopies.mp hf
  exact Abundance.mem_ampleCopies.mpr ⟨hc,P,hP,hh.trans hsize,ha,hb⟩

end E571
