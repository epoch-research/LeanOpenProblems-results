import Submission.StaticMarks
import Submission.MarkGeneric
import Submission.GermSeeds
import Submission.SplitCircleFields

/-! # A different unary first coordinate misses the center on the same mark

Only the mark rows must be finite. The alternatives range over the whole unary
field of germs, not just germs with representatives of bounded complexity.
-/

namespace Erdos104.AlternateNull
open Filter GermSeeds SevenDegree

variable {L0 : Type*} [Field L0] {E U : ℕ → Type*} [∀ n, Fintype (E n)]
variable (V : Ultrafilter (Sigma E)) (hV : (V : Filter _) ≤ MarkGeneric.densityFilter E)
variable (b : ∀ n, E n → U n) (π : Sigma E → Sigma U)
variable (hπ : ∀ n (e : E n), π ⟨n, e⟩ = ⟨n, b n e⟩)
variable {width : ℕ → ℕ} {D : ℕ} (hw : Tendsto width atTop atTop)
variable (hd : ∀ᶠ n in atTop, width n ^ 2 ≤ D * Fintype.card (E n))
variable (hb : open scoped Classical in ∀ᶠ n in atTop, (Finset.univ.image (b n)).card ≤ width n)
variable (z w : Sigma U → L0) (Z W : Sigma E → L0)
variable (hZ : ∀ n, Function.Injective (fun e : E n ↦ Z ⟨n, e⟩))
variable (hhit : ∀ e, (z (π e) - Z e) * (w (π e) - W e) = 1)
include hπ hw hd hb hZ hhit

/-- For any unary representatives, a changed first coordinate and a second hit
on the same marked center occur together only on a density-zero set. -/
theorem eventually_not_alternate (z' w' : Sigma U → L0) :
    ∀ᶠ e in MarkGeneric.densityFilter E, ¬(z (π e) ≠ z' (π e) ∧
      (z' (π e) - Z e) * (w' (π e) - W e) = 1) := by
  classical
  let bad : Set (Sigma E) := {e | z (π e) ≠ z' (π e) ∧
    (z' (π e) - Z e) * (w' (π e) - W e) = 1}
  change badᶜ ∈ MarkGeneric.densityFilter E
  apply MarkGeneric.notin_linear_scale E hw (C := 2) (by simpa only [pow_two] using hd)
  filter_upwards [hb] with n hn
  have hc := StaticMarks.alternate Finset.univ (b n)
    (fun u ↦ z ⟨n, u⟩) (fun u ↦ w ⟨n, u⟩) (fun u ↦ z' ⟨n, u⟩) (fun u ↦ w' ⟨n, u⟩)
    (fun e ↦ Z ⟨n, e⟩) (fun e ↦ W ⟨n, e⟩) (hZ n).injOn
    (fun e _ ↦ by simpa only [hπ] using hhit ⟨n, e⟩)
  simpa only [MarkGeneric.sectionCount, bad, Set.mem_ofPred_eq, hπ] using
    hc.trans (Nat.mul_le_mul_left 2 hn)

include hV in
/-- The field embedding `GermSeeds.pull V π` is the one used by the unary flip.
Only the first scalar must differ in the unary germ; `w'` is arbitrary. -/
theorem not_hit (z' w' : G (V.map π) L0) (hz : z' ≠ Germ.ofFun z) :
    ¬ SplitCircleFields.hit (onPt (pull V π) (z', w')) (Germ.ofFun Z, Germ.ofFun W) := by
  revert hz
  refine Germ.inductionOn₂ z' w' ?_
  intro zr wr hne h
  have hbad := hV (eventually_not_alternate b π hπ hw hd hb z w Z W hZ hhit zr wr)
  have hrow : ∀ᶠ e in V, (zr (π e) - Z e) * (wr (π e) - W e) = 1 := by
    apply Germ.coe_eq.mp
    exact h
  apply hne
  apply Germ.coe_eq.mpr
  change ∀ᶠ e in V, zr (π e) = z (π e)
  filter_upwards [hbad, hrow] with e he hh
  by_contra hn
  exact he ⟨Ne.symm hn, hh⟩

end Erdos104.AlternateNull
