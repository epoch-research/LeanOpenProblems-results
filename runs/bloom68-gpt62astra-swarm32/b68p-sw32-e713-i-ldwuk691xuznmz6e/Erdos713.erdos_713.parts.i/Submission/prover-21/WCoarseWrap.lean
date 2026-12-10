import Submission.WCoarse
import Submission.PortGraph29
import Submission.WQuotTail

/-! The coarse cap, in the actual PortGraph and QuotTail interfaces. -/

namespace Erdos713.Coarse

open Function Finset SimpleGraph Fintype
open scoped Classical

variable {V P L : Type*} {m : ℕ}

/-- The permutation of labels between the compiler definition and the coarse lemma. -/
def decode : PortGraph.Vert P L m ≃ Label P L (Fin m) (Fin 5) where
  toFun
    | .inl (p,true,i) => .inl (.inr (.inl (p,i)))
    | .inl (p,false,i) => .inl (.inr (.inr (p,i)))
    | .inr (.inr (.inl p)) => .inl (.inl (.inl p))
    | .inr (.inl l) => .inl (.inl (.inr l))
    | .inr (.inr (.inr z)) => .inr z
  invFun
    | .inl (.inr (.inl (p,i))) => .inl (p,true,i)
    | .inl (.inr (.inr (p,i))) => .inl (p,false,i)
    | .inl (.inl (.inl p)) => .inr (.inr (.inl p))
    | .inl (.inl (.inr l)) => .inr (.inl l)
    | .inr z => .inr (.inr (.inr z))
  left_inv := by rintro (⟨p,_|_,i⟩|l|p|z) <;> rfl
  right_inv := by rintro (((p|l)|(⟨p,i⟩|⟨p,j⟩))|z) <;> rfl

theorem Model.contained {inc : P → L → Prop} {slot : P → L → Fin m} {G : SimpleGraph V}
    (X : Model (Fin 5) inc slot G) : (PortGraph.graph inc slot).IsContained G := by
  apply PortGraph.contained inc slot G (decode.toEmbedding.trans X.f)
  · intro p b i; cases b
    · exact X.anchorDum p i
    · exact X.anchorAct p i
  · exact X.incidence
  · intro p i j k; exact (X.markAct p i j k).symm
  · intro p i j k; exact (X.markDum p i j k).symm

theorem tail_eq_tailMass [Fintype V] (G : SimpleGraph V) (h : ℕ) :
    tail G h = QuotTail.tailMass G.Adj h := by
  have hh (x y : V) : codeg G x y = QuotTail.coIn G.Adj univ x y := by
    unfold codeg QuotTail.coIn; congr 1; ext z; simp [N]
  simp only [tail, QuotTail.tailMass, QuotTail.wt, hh]

open Filter in
/-- At bounded degree and any fixed scale, the weighted tail above the order of
the port graph is negligible uniformly over all free hosts. -/
theorem compiler_coarse [Fintype P] [Fintype L] [Nonempty P] [NeZero m]
    (seed : DenseSeed P (L ⊕ Fin m)) (inc : P → L → Prop) (slot : P → L → Fin m)
    (hslot : ∀ p l l', inc p l → inc p l' → slot p l = slot p l' → l = l')
    {ε C : ℝ} (he : 0 < ε) (hc : 0 < C) : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (PortGraph.graph inc slot).Free G → (∀ a, (G.degree a : ℝ) ≤ C * Real.sqrt n) →
      (QuotTail.tailMass G.Adj (Fintype.card (PortGraph.Vert P L m)) : ℝ) < ε*n^2 := by
  have heq := (Fintype.card_congr (decode (P := P) (L := L) (m := m))).symm.le
  filter_upwards [eventually_tail seed inc slot hslot heq he hc] with n hn G hf hd
  rw [← tail_eq_tailMass]
  exact hn G hd (fun ⟨X⟩ => hf X.contained)

end Erdos713.Coarse
