import Submission.Proof.Work.SafePacket26
import Submission.Proof.Work.GermPartition6
import Submission.Proof.Work.PolarForest32

/-! # Original-pair tests and bounded-format support nodes

The tests are required to hold on the selected original edges only. A rectangle
bill is paid only for counted parent edges. Thus the scene applies equally to
split parents with exclusions, and to compressed parents without exclusions.
-/
namespace Erdos1083.Safe26

open MvPolynomial PolarForest32 PolarClaims5 RealRank Finset
noncomputable section

abbrev Format {n : ℕ} (S : Set (Pt n)) (B : ℕ) := RQE.HasFormat (RingHom.id ℝ) S B

def ZeroOn {n : ℕ} (S : Set (Pt n)) (p : Poly n) := ∀ u ∈ S, eval u p = 0

variable {a b : ℕ} (F : Family a b)

/-- Names, polynomial probes and payment for complete on-support rectangles. -/
structure Scene (i : F.ι) (nx ny D : ℕ) (A ε : ℝ) where
  E : Finset (F.Pair i)
  sub : E ⊆ F.flags i
  x : F.Left i → Pt nx
  y : F.Right i → Pt ny
  px : F.Right i → Poly nx
  py : F.Left i → Poly ny
  degX : ∀ z ∈ E, (px z.2).totalDegree ≤ D
  degY : ∀ z ∈ E, (py z.1).totalDegree ≤ D
  hitX : ∀ z ∈ E, eval (x z.1) (px z.2) = 0
  hitY : ∀ z ∈ E, eval (y z.2) (py z.1) = 0
  rectX : ∀ K ⊆ E, (∀ p ∈ K, ∀ q ∈ K, eval (x p.1) (px q.2) = 0) →
    (K.card : ℝ) ≤ A * price a b (F.R i) ε
  rectY : ∀ K ⊆ E, (∀ p ∈ K, ∀ q ∈ K, eval (y q.2) (py p.1) = 0) →
    (K.card : ℝ) ≤ A * price a b (F.R i) ε

/-- Bounded supports on the two actual endpoint types; `hmax`, `jmax` are
external numerical upper bounds. No projection/regularity certificate. -/
structure Node (i : F.ι) (nx ny D : ℕ) (A ε : ℝ) (hmax jmax : ℕ) where
  scene : Scene F i nx ny D A ε
  Sx : Set (Pt nx)
  Sy : Set (Pt ny)
  hx : dim Sx ≤ hmax
  hy : dim Sy ≤ jmax
  fmt : ℕ
  fx : Format Sx fmt
  fy : Format Sy fmt
  E : Finset (F.Pair i)
  sub : E ⊆ scene.E
  ends : ∀ z ∈ E, scene.x z.1 ∈ Sx ∧ scene.y z.2 ∈ Sy

variable {F} {nx ny D hmax jmax : ℕ} {A ε : ℝ}

/-- Dimension followed by the number of active projections. The latter also
decreases on nonirreducible ties of the maximal projected dimension. -/
def Node.score {i : F.ι} (N : Node F i nx ny D A ε hmax jmax) :=
  (dim N.Sx + dim N.Sy) * (2^nx + 2^ny + 1) + (active N.Sx).card + (active N.Sy).card

variable (F nx ny D A ε hmax jmax) in
/-- A support scene leaves the full underlying family of good parents unchanged. -/
abbrev strata : Strata F where
  Node i := Node F i nx ny D A ε hmax jmax
  edges N := N.E
  eligible N := N.sub.trans N.scene.sub
  rank N := N.score
  fmt N := N.fmt

/-- All ordinary bare fallback regimes use this hereditary, finite schedule premise. -/
def Schedulable (a b hx hy : ℕ) : Prop :=
  ∀ h ≤ hx, ∀ j ≤ hy, 0 < h → 0 < j → Nonempty (Polar24.Schedule a b h j 1 1)

theorem schedulable_of_regime {a b hx hy : ℕ} (ha : 0 < a) (hb : 0 < b)
    (r : Polar24.Regime a b hx hy 1 1) : Schedulable a b hx hy := by
  intro h hh j hj hpos jpos
  apply Polar24.schedule_of_regime ha hb (by decide) (by decide) hpos jpos
  cases r with
  | balanced H J => exact .balanced (hh.trans H) (hj.trans J)
  | criticalLeft H J ab => exact .criticalLeft (hh.trans H) (hj.trans J) ab
  | criticalRight H J ba => exact .criticalRight (hh.trans H) (hj.trans J) ba
  | oneRed one J => exact .oneRed one (hj.trans J)
  | oneBlue one H => exact .oneBlue one (hh.trans H)

end
end Erdos1083.Safe26
