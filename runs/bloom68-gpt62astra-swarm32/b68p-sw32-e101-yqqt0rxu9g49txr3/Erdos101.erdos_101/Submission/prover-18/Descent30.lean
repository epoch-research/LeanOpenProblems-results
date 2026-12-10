import Submission.DescentCore30
import Submission.RulerIncidence17

/-! # Faithfulness of the full scalar basis on an ordinary sample
-/

namespace Erdos101.Descent30
open Ordinary29 ChartClosure29 UniversalPivots MeasureTheory

variable {I J : Type*} {D : Sample I J} {r : ℕ}

private theorem velocity_iff (meet : ∀ e k, OnLine (D.coeff (D.edge e k)) (D.pos e))
    (sep : RulerIncidence.Sep D.edge D.coeff) (V : I → Plane) :
    RulerIncidence.IsVelocity D.edge D.coeff V ↔ FlexLift.IsVelocity (support D) (slope D)
      (time D) (fun i => (V i).1) (fun i => (V i).2) := by
  have cross (e : J) : Ruler.crossPoint (D.coeff (D.edge e 0)) (D.coeff (D.edge e 1)) = D.pos e :=
    Ruler.crossPoint_eq (sep e) (meet e 0) (meet e 1)
  constructor
  · intro hv e
    obtain ⟨dx, dy, h⟩ := hv e
    refine ⟨dy, -dx, ?_⟩
    rintro _ ⟨k, rfl⟩
    simpa [cross e, ChartClosure29.time, ChartClosure29.slope, sub_eq_add_neg, mul_comm] using h k
  · intro hv e
    obtain ⟨a, b, h⟩ := hv e
    refine ⟨-b, a, fun k => ?_⟩
    simpa [cross e, ChartClosure29.time, ChartClosure29.slope, mul_comm] using h _ ⟨k, rfl⟩

private theorem exists_row (B : Module.Basis (Fin r) ℝ (Y D)) {w : I → ℝ} (hw : w ∈ Y D) :
    ∃ l : ProjectJet.Vec (Fin r), ∀ i, ProjectJet.dot l ((basisRows B).col i) = w i := by
  obtain ⟨l, hl⟩ := basisRows_exists_coeffs B hw
  exact ⟨l, fun i => (hl i).symm⟩

private theorem camera (B : Module.Basis (Fin r) ℝ (Y D))
    (meet : ∀ e k, OnLine (D.coeff (D.edge e k)) (D.pos e)) (sep : RulerIncidence.Sep D.edge D.coeff)
    (tangent : FlexLift.SlopeModel (support D) (slope D) (time D)) :
    ∃ a : ProjectJet.P (Fin r), RulerIncidence.Model D.edge D.coeff (basisRows B).col a ∧
      RulerIncidence.AllProjective D.edge D.coeff (basisRows B).col := by
  have concur : ∀ e i, i ∈ support D e → (D.coeff i).2 + time D e * slope D i = (D.pos e).2 := by
    rintro e _ ⟨k, rfl⟩
    simpa only [OnLine, ChartClosure29.time, ChartClosure29.slope, mul_comm, add_comm] using meet e k
  obtain ⟨l₀, h₀⟩ := exists_row B (w := fun _ => 1) (fun _ => ⟨1, 0, by simp⟩)
  obtain ⟨l₁, h₁⟩ := exists_row B (w := slope D) (fun _ => ⟨0, 1, by simp⟩)
  have hb : (fun i => (D.coeff i).2) ∈ Y D := fun e =>
    ⟨(D.pos e).2, -time D e, fun i hi => by linarith only [concur e i hi]⟩
  obtain ⟨l₂, h₂⟩ := exists_row B hb
  refine ⟨![l₀, l₁, l₂], ⟨h₀, h₁, h₂, sep, ?_⟩, ?_⟩
  · intro e
    choose U V h using fun j => basisRows_mem B j e
    refine ⟨U, V, fun k => ⟨1, slope D (D.edge e k), ?_⟩⟩
    funext j
    change basisRows B j (D.edge e k) = 1 * U j + slope D (D.edge e k) * V j
    simpa only [one_mul, mul_one, mul_comm] using h j _ ⟨k, rfl⟩
  · intro V hV
    obtain ⟨h, hh, z, hz, k, hk, hv⟩ := common_mode concur tangent ((velocity_iff meet sep V).mp hV)
    obtain ⟨v₀, hden⟩ := exists_row B ((Y D).neg_mem hk)
    obtain ⟨v₁, hnum⟩ := exists_row B hh
    obtain ⟨v₂, znum⟩ := exists_row B hz
    refine ⟨![v₀, v₁, v₂], fun i => ?_⟩
    change V i = (ProjectJet.dot v₁ ((basisRows B).col i) - (D.coeff i).1 * ProjectJet.dot v₀ ((basisRows B).col i),
      ProjectJet.dot v₂ ((basisRows B).col i) - (D.coeff i).2 * ProjectJet.dot v₀ ((basisRows B).col i))
    rw [hden, hnum, znum]
    apply Prod.ext
    · simpa [ChartClosure29.slope, mul_comm] using (hv i).1
    · simpa [mul_comm] using (hv i).2

theorem faithful_of_capLift (B : Module.Basis (Fin r) ℝ (Y D)) (cap : D.CapLift) (hc : Closed D)
    (meet : ∀ e k, OnLine (D.coeff (D.edge e k)) (D.pos e)) (sep : RulerIncidence.Sep D.edge D.coeff) :
    Faithful D r B := by
  classical
  obtain ⟨S, cover⟩ := hc.ruler
  have marked : RulerBridge.Marked D.edge (slope D) (fun i => (D.coeff i).2) (time D)
      (fun e => (D.pos e).2) := meet
  let tree : (i : I) → Ruler.Built D.edge (Subtype.val : S → I) D.coeff i := RulerBridge.tree marked cover
  obtain ⟨a, model, proj⟩ := camera B meet sep hc.tangent
  constructor
  · apply RulerIncidence.universal_injective tree model proj
    intro i j hij E δ hδ
    obtain ⟨z, hz, he, hin, _⟩ := cap.replay_inputs (Subtype.val : S → I) {i, j} E δ hδ
    exact ⟨z, hz, he, fun h => hij (hin (by simp) (by simp) h)⟩
  · refine RulerIncidence.universal_no_five tree model proj ?_
    intro f E δ hδ
    obtain ⟨z, hz, he, _, hf⟩ := cap.replay_inputs (Subtype.val : S → I) (Finset.univ.map f) E δ hδ
    exact ⟨z, hz, he, hf f (fun i => Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]

theorem descend (O : OrdinaryModel (Ω := Ω) lattice P) : ChartClosure29.DescentStatement O := by
  apply descent_of_faithfulness
  filter_upwards [O.cap_liftable] with x cap hc r B
  apply faithful_of_capLift B cap hc (fun e k => O.meet x e e.property k)
  intro e
  have hgap := O.gap x _ (O.layout.live x e e.property 0) _ (O.layout.live x e e.property 1)
    (by rw [O.types x e e.property 0, O.types x e e.property 1]; decide)
  exact (sub_pos.mp (O.gap_pos.trans_le hgap)).ne

end Erdos101.Descent30
