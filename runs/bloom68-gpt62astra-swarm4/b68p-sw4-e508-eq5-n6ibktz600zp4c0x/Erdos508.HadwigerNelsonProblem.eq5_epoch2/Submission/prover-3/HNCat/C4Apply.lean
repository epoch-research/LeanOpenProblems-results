import Submission.HNCat.C4ApplyList
import Submission.HNCat.C4ApplyRules

/-! # An actual four-cycle of links violates the tangent-axis rule

The only unproved input to `noC4Link` is `C4NoThreeAt`, a statement about
common closure points of the two projective sets for an actual rim. The
proof does not assume either diagonal occurs, nor is a limiting angle read
as a regular list. A copy need not be induced: chords of the cycle are harmless.
-/

set_option autoImplicit false

namespace HNCat
open Set Wheel Wheel.Letter Wheel.C4

/-- The tangent rule is required only for a rim representing the actual
lists in this labeling, and only when both diagonal regions are nonempty. -/
abbrev C4NoThreeAt (M : OpenModel) (o : ℂ) (e : Fin 5 ≃ Digit) : Prop :=
  ∀ {R : Rim Letter}, C4Trace M o e R → (R.region A).Nonempty → (R.region B).Nonempty →
    NoThree (axes R A) (axes R B)

/-- The `NoThree` variant of `Wheel.C4.impossible`. Use its binary
reduction and antipodal reduction before passing the resulting rules to
`impossible_of_noThree`. No implication from `NoThree` to unrestricted
noninterlacing is assumed. -/
theorem C4Trace.false_of_noThree {M : OpenModel} {o : ℂ} {e : Fin 5 ≃ Digit} {R : Rim Letter}
    (T : C4Trace M o e R) (cones : (R.region A).Nonempty → (R.region B).Nonempty →
      NoThree (axes R A) (axes R B)) : False := by
  have both := both_diagonals R T.adjacent T.two
  have gap := T.rectangle both.1 both.2
  exact impossible_of_noThree (R := R)
    ⟨T.adjacent, antipodal_of_elimination R T.adjacent gap.1 T.elimX, gap.1, gap.2⟩
    (cones both.1 both.2)

/-- Alternatively the original (ordered, rather than closure-based) tangent
interface can be plugged directly into the full Wheel theorem. -/
theorem C4Trace.false_of_noInterlacing {M : OpenModel} {o : ℂ} {e : Fin 5 ≃ Digit} {R : Rim Letter}
    (T : C4Trace M o e R) (cones : (R.region A).Nonempty → (R.region B).Nonempty →
      ¬ Interlaces (axes R A) (axes R B)) : False := by
  have both := both_diagonals R T.adjacent T.two
  exact Wheel.C4.impossible R T.adjacent T.two T.rectangle T.elimX (cones both.1 both.2)

/-- C4 obstruction for an already-chosen permutation of the digit set. -/
theorem noC4LinkEquiv (M : OpenModel) (o : ℂ) (e : Fin 5 ≃ Digit)
    (h01 : Link M o (e 0) (e 1)) (h12 : Link M o (e 1) (e 2))
    (h23 : Link M o (e 2) (e 3)) (h30 : Link M o (e 3) (e 0))
    (cones : C4NoThreeAt M o e) : False := by
  obtain ⟨R,T⟩ := exists_c4Trace e h01 h12 h23 h30
  exact T.false_of_noThree (cones T)

/-- Extend the bijection on the four cycle labels, sending `4` to the unique spare. -/
theorem exists_c4Labeling {i0 i1 i2 i3 : Digit}
    (h01 : i0 ≠ i1) (h12 : i1 ≠ i2) (h23 : i2 ≠ i3) (h30 : i3 ≠ i0)
    (h02 : i0 ≠ i2) (h13 : i1 ≠ i3) :
    ∃ e : Fin 5 ≃ Digit, e 0 = i0 ∧ e 1 = i1 ∧ e 2 = i2 ∧ e 3 = i3 := by
  let v : Fin 4 → Digit := ![i0,i1,i2,i3]
  have hv : Function.Injective v := by
    intro i j; fin_cases i <;> fin_cases j <;> simp_all [v] <;> grind
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair Fin.castSucc v (Fin.castSucc_injective 4) hv
  exact ⟨e, he 0, he 1, he 2, he 3⟩

/-- No four distinct cycle labels can be linked at `o`, under the sole
`NoThree` tangent input. Neighboring labels are already distinct by `Link`;
only the two other inequalities need to be supplied. -/
theorem noC4Link (M : OpenModel) (o : ℂ) {i0 i1 i2 i3 : Digit}
    (h01 : Link M o i0 i1) (h12 : Link M o i1 i2)
    (h23 : Link M o i2 i3) (h30 : Link M o i3 i0) (h02 : i0 ≠ i2) (h13 : i1 ≠ i3)
    (cones : ∀ e : Fin 5 ≃ Digit, e 0 = i0 → e 1 = i1 → e 2 = i2 → e 3 = i3 →
      C4NoThreeAt M o e) : False := by
  obtain ⟨e,rfl,rfl,rfl,rfl⟩ := exists_c4Labeling h01.1 h12.1 h23.1 h30.1 h02 h13
  exact noC4LinkEquiv M o e h01 h12 h23 h30 (cones e rfl rfl rfl rfl)

/-- Graph-copy formulation for any graph of actual links. In particular the
`edge` argument for `Seams.linkGraph M o` is just the identity. -/
theorem c4Free_of_noThree (M : OpenModel) (o : ℂ) (G : SimpleGraph Digit)
    (edge : ∀ {i j}, G.Adj i j → Link M o i j)
    (cones : ∀ e : Fin 5 ≃ Digit, Link M o (e 0) (e 1) → Link M o (e 1) (e 2) →
      Link M o (e 2) (e 3) → Link M o (e 3) (e 0) → C4NoThreeAt M o e) :
    (SimpleGraph.cycleGraph 4).Free G := by
  rintro ⟨f⟩
  have h {i j : Fin 4} (a : (SimpleGraph.cycleGraph 4).Adj i j) : Link M o (f i) (f j) :=
    edge (f.toHom.map_rel a)
  have h01 := h (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1)
  have h12 := h (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2)
  have h23 := h (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3)
  have h30 := h (by decide : (SimpleGraph.cycleGraph 4).Adj 3 0)
  apply noC4Link M o h01 h12 h23 h30 (f.injective.ne (by decide)) (f.injective.ne (by decide))
  intro e he0 he1 he2 he3
  apply cones <;> simp only [he0,he1,he2,he3] <;> assumption

end HNCat
