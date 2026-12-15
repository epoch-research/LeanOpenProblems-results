import Submission.Cu.Shapes

namespace Erdos104.Cu

abbrev Point := ℝ × ℝ

def eqOne (a p : Point) : Prop := (p.1 - a.1)^2 + (p.2 - a.2)^2 = 1

def tr (p a b : Point) : Prop :=
  (p.1-a.1)*(p.2-b.2)-(p.2-a.2)*(p.1-b.1) ≠ 0

structure Regular (p a b c : Point) : Prop where
  ia : eqOne a p
  ib : eqOne b p
  ic : eqOne c p
  ab : tr p a b
  bc : tr p b c
  ca : tr p c a

def Grid (n : ℕ) : Prop := ∃ A B C : Finset (Fin n) → Point,
    ∃ P : Finset (Fin n) → Finset (Fin n) → Point,
      Function.Injective A ∧ Function.Injective B ∧ Function.Injective C ∧
      (∀ i j m r, Disjoint i j → Disjoint m r → P i j = P m r → i = m ∧ j = r) ∧
      ∀ i j, Disjoint i j → Regular (P i j) (A i) (B j) (C (i ∪ j))

end Erdos104.Cu
