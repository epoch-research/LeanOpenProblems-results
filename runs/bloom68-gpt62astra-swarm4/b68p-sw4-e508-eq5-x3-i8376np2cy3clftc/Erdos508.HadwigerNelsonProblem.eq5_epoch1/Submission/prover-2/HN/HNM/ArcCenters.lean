import Submission.HN.HNM.Basic

/-! # Typical centers approximating a point of a minimal support -/

open MeasureTheory MeasureTheory.Measure Set Filter Topology

namespace HNM
namespace Arc

variable {S : CircleLaw} {k : ℕ}

/-- All the packing assertions that hold at a typical site, with the outgoing
needle condition rooted at that site (rather than at a typical direction). -/
structure Site (P : Pack S k) (F : Fin k → Set ℂ) (x : ℂ) : Prop where
  cover : ∃ j, x ∈ P.A j
  support : ∀ j, x ∈ P.A j → x ∈ F j
  edge : ∀ j, ∀ᵐ u ∂S.σ, ¬(x ∈ P.A j ∧ x + u ∈ P.A j)

theorem site_ae (P : Pack S k) (F : Fin k → Set ℂ) (hs : Supported P F) :
    ∀ᵐ x ∂(volume : Measure ℂ), Site P F x := by
  have he (j : Fin k) : ∀ᵐ x ∂(volume : Measure ℂ),
      ∀ᵐ u ∂S.σ, ¬(x ∈ P.A j ∧ x + u ∈ P.A j) := by
    apply (ae_ae_comm (p := fun u x : ℂ => ¬(x ∈ P.A j ∧ x + u ∈ P.A j)) ?_).1 (P.clear j)
    exact ((measurable_snd (P.meas j)).inter
      ((measurable_snd.add measurable_fst) (P.meas j))).compl
  filter_upwards [P.cover, ae_all_iff.2 hs, ae_all_iff.2 he] with x hx hxF hxE
  exact ⟨hx, hxF, hxE⟩

/-- Starting at an area-typical center, a single step is still area-typical.
This says nothing about starting at an individual prescribed center. -/
theorem one_step (R : ℂ → Prop) (hR : ∀ᵐ x ∂(volume : Measure ℂ), R x) :
    ∀ᵐ x ∂(volume : Measure ℂ), ∀ᵐ u ∂S.σ, R (x + u) := by
  have h : Measure.QuasiMeasurePreserving (fun z : ℂ × ℂ => z.1 + z.2)
      ((volume : Measure ℂ).prod S.σ) volume :=
    quasiMeasurePreserving_fst.comp (measurePreserving_add_prod volume S.σ).quasiMeasurePreserving
  exact ae_ae_of_ae_prod (h.ae hR)

/-- Any conull condition can be imposed on the centers in the approximation to `p`. -/
theorem seq_of_minimal (P : Pack S k) (F : Fin k → Set ℂ) (hs : Supported P F)
    (hm : Minimal (S := S) F) {i : Fin k} {p : ℂ} (hp : p ∈ F i)
    {R : ℂ → Prop} (hR : ∀ᵐ x ∂(volume : Measure ℂ), R x) :
    ∃ x : ℕ → ℂ, (∀ n, x n ∈ P.A i ∧ R (x n)) ∧ Tendsto x atTop (𝓝 p) := by
  apply (mem_closure_iff_seq_limit (s := {x | x ∈ P.A i ∧ R x})).1
  by_contra hn
  apply Set.disjoint_left.1 (hm P hs i _ isClosed_closure.isOpen_compl ?_) hn hp
  filter_upwards [hR] with x hx hxA
  exact fun hxU => hxU (subset_closure (show x ∈ {x | x ∈ P.A i ∧ R x} from ⟨hxA, hx⟩))

/-- Both generations of rooted packing assertions can be imposed simultaneously. -/
theorem centers (P : Pack S k) (F : Fin k → Set ℂ) (hs : Supported P F)
    (hm : Minimal (S := S) F) {i : Fin k} {p : ℂ} (hp : p ∈ F i) :
    ∃ x : ℕ → ℂ, (∀ n, x n ∈ P.A i ∧ Site P F (x n) ∧
      ∀ᵐ u ∂S.σ, Site P F (x n + u)) ∧ Tendsto x atTop (𝓝 p) :=
  seq_of_minimal P F hs hm hp ((site_ae P F hs).and (one_step _ (site_ae P F hs)))

end Arc
end HNM
