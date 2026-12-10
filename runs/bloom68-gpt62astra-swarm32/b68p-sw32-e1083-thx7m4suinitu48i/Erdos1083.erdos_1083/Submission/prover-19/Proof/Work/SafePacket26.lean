import Submission.Proof.PolarSchedule
import Submission.Proof.Work.PolarFamily32

/-! # Endpoint packet contract on selected parent pairs

One envelope simultaneously bounds the required ambient radius, wall degrees,
strict fanout and radius comparison.  It is chosen before the parent index.
-/
namespace Erdos1083.Safe26

open MvPolynomial PolarForest32 PolarClaims5 Finset
noncomputable section

abbrev Pt (n : ℕ) := Fin n → ℝ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

def Relations {n : ℕ} (P : Finset (Pt n)) (t D : ℕ) : Prop :=
  ∀ f : Fin (t+1) ↪ Fin n, ∃ q : Poly (t+1), q ≠ 0 ∧ q.totalDegree ≤ D ∧
    ∀ u ∈ P, eval (u ∘ f) q = 0

open Classical in
def probe {I X Y : Type*} {n : ℕ} (E : Finset I) (src : I → X) (dst : I → Y)
    (p : X → Pt n) (y : Y) : Finset (Pt n) :=
  (E.filter fun z => dst z = y).image (p ∘ src)

open Classical in
def wallMask {I X : Type*} {n : ℕ} (E : Finset I) (src : I → X)
    (p : X → Pt n) (g : Poly n) : Finset I := E.filter fun z => eval (p (src z)) g = 0

variable {a b : ℕ} (F : Family a b)

structure Packet {i : F.ι} (E : Finset (F.Pair i)) {h j : ℕ}
    (p : F.Left i → Pt h) (q : F.Right i → Pt j) (ε η : ℝ) (N : ℕ) where
  rx : Poly h
  ry : Poly j
  rx_ne : rx ≠ 0
  ry_ne : ry ≠ 0
  rx_deg : rx.totalDegree ≤ N
  ry_deg : ry.totalDegree ≤ N
  ns : ℕ
  fan : ns ≤ N
  strict : Fin ns → StrictLeaf F N i
  cover : (3/4:ℝ)*E.card ≤ (wallMask E Prod.fst p rx).card + (wallMask E Prod.snd q ry).card +
    ∑ k, ((strict k).E.card : ℝ)
  pack : ∑ k, price a b (strict k).r ε ≤ (3/4:ℝ)*η*price a b (F.R i) ε

/-- The geometric two-pass cutter boundary. No support, wall return, or scale IH. -/
def Provider (ε : ℝ) : Prop := ∀ h j cx cy DX DY : ℕ, cx ≤ h → cy ≤ j →
  Polar24.Schedule a b h j cx cy → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
  ∀ i : F.ι, N ≤ F.R i → ∀ E : Finset (F.Pair i), E ⊆ F.flags i →
  ∀ (p : F.Left i → Pt h) (q : F.Right i → Pt j),
  (∀ y ∈ F.Y i, Relations (probe E Prod.fst Prod.snd p y) (h-cx) DX) →
  (∀ x ∈ F.X i, Relations (probe E Prod.snd Prod.fst q x) (j-cy) DY) →
  Nonempty (Packet F E p q ε η N)

end
end Erdos1083.Safe26
