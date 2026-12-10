import Submission.GroundPlanes
import Submission.PlaneSparse

/-! No recurrent ground-midpoint examples can remain once the two-frame plane row quota
is imposed. Selection operates on true marked subsets of the original split rows. -/
namespace Erdos104.StaticFront
open Filter

/-- Arithmetic contradiction in the supplied original recurrent rows. The row scale,
translation, coefficient table, and posterior plane can all vary. -/
theorem noGround_of_planes
    (ps : ∀ d : ℕ, ∃ N, ∀ n≥N, ∀ (I : Type) [Fintype I],
      PlaneRows.Row I n → d*Fintype.card I<n^2) (R : ℕ → Row)
    (hR : Tendsto (fun n ↦ (R n).width) atTop atTop) :
    ¬∃ m D : ℕ, ∃ᶠ n in atTop, ∃ W : Finset (R n).E,
        (R n).width^2 ≤ D*W.card ∧ Nonempty (GroundModel (R n) W m) := by
  rintro ⟨m,D,hr⟩
  choose v hv W hW g using frequently_atTop.mp hr
  let R' (j : ℕ) := R (v j)
  have hw' : Tendsto (fun j ↦ (R' j).width) atTop atTop :=
    hR.comp (tendsto_atTop_atTop.mpr (fun a ↦ ⟨a,fun j hj ↦ hj.trans (hv j)⟩))
  obtain ⟨C,large⟩ := frequent_planes (R:=R') (W:=W) (fun i ↦ (g i).some) hw' hW
  obtain ⟨N,hN⟩ := ps C
  obtain ⟨n,⟨S,hs,hp⟩,hn⟩ := (large.and_eventually (hw'.eventually_ge_atTop N)).exists
  have hh := hN _ hn S hp.some
  exact Nat.not_lt_of_ge hs (by simpa only [Fintype.card_coe] using hh)

/-- Full recurrent-row contradiction using exactly the ordinary pair-frame and quartic
bounds. For the canonical endpoints use `PairFrame.law` and `QuarticRows.sparse 8`. -/
theorem noGround (cap : ∀ d, ∃ N, PairFrame.Law.{0,0} d N)
    (qc : ∀ d, ∃ N, ∀ n≥N, ∀ (I : Type) [Fintype I],
      QuarticRows.Row I n 8 → d*Fintype.card I<n^2) (P : Sequence) :
    ¬∃ m D : ℕ, ∃ᶠ n in atTop, ∃ W : Finset (P.row n).E,
        (P.row n).width^2 ≤ D*W.card ∧ Nonempty (GroundModel (P.row n) W m) :=
  noGround_of_planes (PlaneRows.classified_sparse cap qc) P.row P.atTop_width

end Erdos104.StaticFront
