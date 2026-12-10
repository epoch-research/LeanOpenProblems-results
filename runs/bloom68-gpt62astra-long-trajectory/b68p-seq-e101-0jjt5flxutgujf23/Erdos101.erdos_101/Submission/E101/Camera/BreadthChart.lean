import Submission.E101.Camera.BreadthBase
import Submission.E101.Camera.ChartIncidence

/-! # Adapter for the stationary arithmetic chart

Injectivity of the named support pencils follows from the true record, not
from assuming the real camera injective after scalar extension. -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Submodule Module Function
noncomputable section
variable {k : Subfield ℝ} [Countable k] {m : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}

def ofChart (L : Law k μ gap X m) : Model k m μ gap X where
  drawing := L.drawing
  q z := (L.view z).q
  read := L.measurable_q
  move g z := glEquiv (L.lift g z)
  measurable_move g := by
    let : MeasurableSpace (V k m ≃ₗ[k] V k m) := ⊤
    exact (measurable_from_top (f := fun A : GLab k m => glEquiv A)).comp (L.measurable_lift g)
  transport g := L.motion.mono fun _ h => (h g).choose_spec.2.rays
  names := L.geometry.mono fun z H i j hi hj => ⟨fun ⟨u,e⟩ => H.distinct hi hj u e,fun e => ⟨1,by simp [H.named e]⟩⟩
  pairs := (L.geometry.and L.drawing.valid).mono fun _ ⟨H,hv⟩ p hp a b h => ⟨H.pair_independent hv hp h,H.span_pair hp a b h⟩
  centers := by
    filter_upwards [L.geometry,L.drawing.valid,L.drawing.liftable] with z H v lift p t hp ht eqn
    have ex (a : Role) := (H.mem_pencil_iff v ht (i := (p,a)) hp).mp (by change _ ∈ pencil (L.view z).q t; rw [← eqn]; exact subset_span ⟨a,rfl⟩)
    obtain ⟨b,hb⟩ := ex 0; obtain ⟨c,hc⟩ := ex 1
    exact eq_of_two lift hp ht (by decide : (0 : Role) ≠ 1) (v.nameLaw.same_rev hb) (v.nameLaw.same_rev hc)

theorem ofChart_rank (L : Law k μ gap X m) : ∀ᵐ z ∂μ, finrank k ((ofChart L).carrier z) = m := by
  filter_upwards [L.geometry] with z H
  have e : (ofChart L).carrier z = ⊤ := by
    apply top_unique; rw [← H.spans]; apply span_le.mpr; rintro _ ⟨i,hi,rfl⟩
    exact mem_rowSpan (q := (L.view z).q) (b := (X z).live) (p := i.1) hi (Finset.mem_univ i.2)
  rw [e,finrank_top,finrank_fin_fun]

end
end E101.Camera.Breadth
