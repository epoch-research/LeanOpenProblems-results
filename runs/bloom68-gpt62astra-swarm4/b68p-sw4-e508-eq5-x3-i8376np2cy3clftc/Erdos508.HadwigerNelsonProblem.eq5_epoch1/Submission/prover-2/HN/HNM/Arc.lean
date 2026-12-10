import Submission.HN.HNM.ArcCenters
import Submission.HN.HNM.ArcTranslate

/-! # Singleton blockers are null on every needle circle centered in their support -/

open MeasureTheory Set Filter Topology

namespace HNM

/-- For each `p ∈ F i`, almost every direction has an available label different
from `i` at `p+u`. The first-step law need not be absolutely continuous. -/
theorem single_arc_null {S : CircleLaw} {k} (P : Pack S k) (F : Fin k → Set ℂ)
    (hc : ∀ i, IsClosed (F i)) (hs : Supported P F) (hm : Minimal (S := S) F)
    (i) (p) (hp : p ∈ F i) : ∀ᵐ u ∂S.σ, p + u ∉ single P F i := by
  obtain ⟨x, hx, hxlim⟩ := Arc.centers P F hs hm hp
  obtain ⟨g, hg, hdouble⟩ := Arc.double_stable P hxlim
  let y := x ∘ g
  have hylim : Tendsto y atTop (𝓝 p) := hxlim.comp hg
  have hnot (n : ℕ) : ∀ᵐ u ∂S.σ, y n + u ∉ P.A i :=
    ((hx (g n)).2.1.edge i).mono fun _ he ha => he ⟨(hx (g n)).1, ha⟩
  have hsite (n : ℕ) : ∀ᵐ u ∂S.σ, Arc.Site P F (y n + u) := (hx (g n)).2.2
  filter_upwards [hdouble, ae_all_iff.2 hnot, ae_all_iff.2 hsite] with u hu hu_not hu_site
  -- At this direction one label recurs along arbitrarily late first-step sites.
  have hcover : ∃ᶠ n : ℕ in atTop, ∃ j, y n + u ∈ P.A j :=
    (Eventually.of_forall (fun n => (hu_site n).cover)).frequently
  obtain ⟨j, hj⟩ := frequently_exists.1 hcover
  have hji : j ≠ i := by
    rintro rfl
    obtain ⟨n, hn⟩ := hj.exists
    exact hu_not n hn
  have hF : p + u ∈ F j := (hc j).mem_of_frequently_of_tendsto
    (hj.mono fun n hn => (hu_site n).support j hn) (hylim.add tendsto_const_nhds)
  have hclear : ∀ᵐ v ∂S.σ, ∀ n, ¬(y n + u ∈ P.A j ∧ y n + u + v ∈ P.A j) :=
    ae_all_iff.2 fun n => (hu_site n).edge j
  refine fun hsingle => hsingle j hji ⟨hF, ?_⟩
  -- A second-step `j` would persist eventually, conflicting with recurring `j`.
  filter_upwards [hu, hclear] with v hv he hvA
  obtain ⟨n, hn, hn'⟩ := (hj.and_eventually (hv j hvA)).exists
  exact he n ⟨hn, hn'⟩

end HNM
