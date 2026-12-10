import Submission.Physical8
import Submission.DrawnSeed8

/-! # An intrinsic switched seed on the selected physical region

The telescope is that of the *full* retained plot. A label is selected when it
occurs on a selected rank. Saturation in the old physical coordinates makes
this a well-defined row property even before coordinate comparison on the
selected component. No choices of chart, finite basis, or event representatives
vary measurably, nor is a post-restriction telescope needed. -/
namespace Erdos101.Physical8.Region
open Stencil8 PrimaryType8 Retained14 Function
noncomputable section
universe l e p w k
variable {Ω : Type w} {ι : Type k} [MeasurableSpace Ω] [Countable ι]
  {A : FieldFamily Ω ι} {C : Coordinates A Grid} {x : Ω}

/-- A named finite seed for the *original chosen gauge*, already on every
physical region. Its hypotheses do not mention a number field or algebraic
holonomies, and include the empty component as well. -/
theorem hasSeed (R : Region.{l,e,p} C x) : ActiveChart8.HasSeed C x := by
  classical
  have inj : Injective R.Y.ev := by
    intro z t h
    have eq := (R.Y.loc z).symm.trans ((congrArg R.Y.W.pos h).trans (R.Y.loc t))
    apply Subtype.ext; apply Prod.ext
    · exact Int.cast_injective (α := ℝ) (show (z.val.1:ℝ)=(t.val.1:ℝ) from congrArg Complex.re eq)
    · exact Int.cast_injective (α := ℝ) (show (z.val.2:ℝ)=(t.val.2:ℝ) from congrArg Complex.im eq)
  let q : Subtype R.old ≃ R.E := Equiv.ofBijective R.Y.ev ⟨inj,R.onto⟩
  let loc (f : R.E) := (q.symm f).val
  let id (f : R.E) (i : Fin 4) := R.Y.name (q.symm f,i)
  let keep (b : R.L) := ∃ (f : R.E) (i : Fin 4), x ∈ C.marked (loc f) ∧ id f i = b
  have listed (b : R.L) (f : R.E) : b ∈ R.Y.W.rows f ↔ ∃ i, id f i = b := by
    have h := R.listed b (q.symm f)
    change b ∈ R.Y.W.rows (q (q.symm f)) ↔ ∃ i, id f i = b at h
    rwa [q.apply_symm_apply] at h
  obtain ⟨T⟩ := R.Y.W.has_telescope R.Y.param R.Y.tails
  apply ActiveChart8.seed_of_drawn C T R.pair x R.drawn loc id listed keep
  · intro b f h
    obtain ⟨j,hj⟩ := (listed b f).mp h
    constructor
    · rintro ⟨g,i,hg,hi⟩
      exact R.sat (q.symm g,i) (q.symm f,j) hg ((R.Y.same _ _).mp (hi.trans hj.symm))
    · exact fun hf => ⟨f,j,hf,hj⟩
  · intro z hz
    let g : Subtype R.old := ⟨z,R.inc z hz⟩
    exact ⟨q g,congrArg Subtype.val (q.symm_apply_apply g)⟩
  · intro a i b j ha hb h
    exact (R.cmp (⟨loc a,ha⟩,i) (⟨loc b,hb⟩,j)).mp ((R.Y.same (q.symm a,i) (q.symm b,j)).mp h)

end
end Erdos101.Physical8.Region
#print axioms Erdos101.Physical8.Region.hasSeed
