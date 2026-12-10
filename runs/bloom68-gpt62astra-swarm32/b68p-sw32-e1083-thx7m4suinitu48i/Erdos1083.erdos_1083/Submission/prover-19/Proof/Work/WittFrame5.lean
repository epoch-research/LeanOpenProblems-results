import Submission.Proof.Work.PolarFamily32
import Submission.Proof.Work.RQEUniversal
import Submission.Proof.Work.RealCoordRank

/-! # Shared ordinary-coordinate ABI for one bare compressed witness chart

The ambient widths and coefficient-degree budget are fixed before the parent realization.
Both scalar label names live on the original populations, not on edges. The frame itself
is independent of the selected mask. Only the chosen witness position depends on an edge.
This interface does not refer to a particular quadratic-space decomposition, real-QE cutter
or proof of the recursion. -/
noncomputable section
namespace Erdos1083.WittFrame5
open PolarForest32
open scoped BigOperators

abbrev Label (a b : ℕ) := Fin (a+b+1) → ℝ
abbrev Site (a b : ℕ) := Fin ((a+b+1)-2) → ℝ
abbrev PMat (a b : ℕ) := Matrix (Fin (a+b+1)) (Fin a) (MvPolynomial (Fin ((a+b+1)-2)) ℝ)

variable {a b : ℕ} (F : Family a b) (i : F.ι)

/-- Native endpoint readout; evaluates the true original relation on both finite shores.
The stated equivalence is appropriate when full original flags have no deletion, e.g.
`termFamily RealCanon m a b 0 0` in either mode, not in general the split ordinary mask. -/
structure Names where
  x : F.Left i → Label a b
  y : F.Right i → Label a b
  x_inj : Set.InjOn x (F.X i : Set (F.Left i))
  y_inj : Set.InjOn y (F.Y i : Set (F.Right i))
  x_norm : ∀ u ∈ F.X i, (1 : ℝ) ∈ Set.range (x u)
  y_norm : ∀ v ∈ F.Y i, (1 : ℝ) ∈ Set.range (y v)
  Q : QuadraticForm ℝ (Label a b)
  Q_ne : Q ≠ 0
  y_null : ∀ v ∈ F.Y i, Q (y v) = 0
  exact_iff : ∀ u ∈ F.X i, ∀ v ∈ F.Y i, dotProduct (x u) (y v) = 0 ↔ (u,v) ∈ F.flags i

/-- One polynomial-matrix branch on one parent, with the native names shared across
all submasks/walls. No fiber degree, rank-locus, or recursion price is an input. -/
structure Frame (D : ℕ) extends Names F i where
  M : PMat a b
  degree : ∀ t j, (M t j).totalDegree ≤ D
  independent : ∀ w : Site a b, LinearIndependent ℝ (fun j t ↦ MvPolynomial.eval w (M t j))

variable {F i} {D : ℕ}

/-- Selects an ordinary annihilating row and a column-space point at the SAME matrix
parameter; the data show these are actual native labels at the chosen edge. -/
def RedAt (d : Frame F i D) (u : F.Left i) (w : Site a b) : Prop :=
  ∀ j, ∑ t, d.x u t * MvPolynomial.eval w (d.M t j) = 0

def BlueAt (d : Frame F i D) (v : F.Right i) (w : Site a b) : Prop :=
  ∃ c : Fin a → ℝ, ∀ t, d.y v t = ∑ j, MvPolynomial.eval w (d.M t j) * c j

theorem Frame.sound (d : Frame F i D) {u v} (hu : u ∈ F.X i) (hv : v ∈ F.Y i) {w : Site a b}
    (hx : RedAt d u w) (hy : BlueAt d v w) : (u,v) ∈ F.flags i := by
  obtain ⟨c,hc⟩ := hy
  apply (d.exact_iff u hu v hv).mp
  calc
    dotProduct (d.x u) (d.y v) = ∑ t, ∑ j, (d.x u t * MvPolynomial.eval w (d.M t j))*c j := by
      simp only [dotProduct, hc, Finset.mul_sum, mul_assoc]
    _ = ∑ j, (∑ t, d.x u t * MvPolynomial.eval w (d.M t j))*c j := by
      rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hx j,zero_mul]

/-- Entry mask of the matrix affordability engine. Its initial witness wall is all of
`Site a b`; refinements must price or cut these same Y,X edge IDs. The map `w` is total
merely to avoid subtype casts: its values off `E` are unrestricted. -/
def MatrixMask (F : Family a b) (d : ℕ) (i : F.ι) (E : Finset (F.Pair i)) : Prop :=
  ∃ (C : Frame F i d) (w : F.Pair i → Site a b),
    ∀ z ∈ E, RedAt C z.1 (w z) ∧ BlueAt C z.2 (w z)

/-- Safe fallback at exactly the original `Names`. A new upper support on one shore
suffices. Rescreening of the opposite whole support is handled by the safe endpoint cuts. -/
def NativeHigh (F : Family a b) (d : ℕ) (i : F.ι) (E : Finset (F.Pair i)) : Prop :=
  ∃ (C : Names F i) (S : Set (Label a b)), RQE.HasFormat (RingHom.id ℝ) S d ∧
    ((Erdos1083.RealRank.dim S ≤ a+b-1 ∧ ∀ z ∈ E, C.x z.1 ∈ S) ∨
      (Erdos1083.RealRank.dim S ≤ a+b-2 ∧ ∀ z ∈ E, C.y z.2 ∈ S))

end Erdos1083.WittFrame5
