import Submission.BoundedFrame3

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace E101RigidityTarget1
open Erdos101.Ordinary29

variable {I E Ω : Type*} [MeasurableSpace Ω]

/-- The same half-open named hits used in the Palm and moving-window producers. -/
abbrev hits (L : Layout Ω) (x : Ω) (i : ℕ) (a b : ℝ) : Set ℕ :=
  {e | e ∈ L.event x ∧ (L.pos x e).1 ∈ Ico a b ∧ ∃ s, i=L.edge x e s}

def rateAt (L : Layout Ω) (x : Ω) (c : ℝ) (i : ℕ) : Prop :=
  (∀ d : ℤ, (hits L x i d (d+1)).Finite) ∧ ∃ r : ℝ, c ≤ r ∧
    Tendsto (fun n : ℕ => ((hits L x i 0 n).ncard : ℝ)/n) atTop (𝓝 r) ∧
    Tendsto (fun n : ℕ => ((hits L x i (1-n) 1).ncard : ℝ)/n) atTop (𝓝 r)

abbrev healthy (L : Layout Ω) (x : Ω) (c : ℝ) : Prop := ∀ i ∈ L.line x, rateAt L x c i

abbrev connected (S : Sample I E) : Prop := ∃ e₀ : E, ∀ i,
  Relation.ReflTransGen (fun a b => ∃e, a ∈ range (S.edge e) ∧ b ∈ range (S.edge e)) (S.edge e₀ 0) i

abbrev scalar (S : Sample I E) (w : I → ℝ) : Prop :=
  ∀ e, ∃ a b : ℝ, ∀ i ∈ range (S.edge e), w i = a + b*(S.coeff i).1

abbrev velocity (S : Sample I E) (u d : I → ℝ) : Prop :=
  ∀ e, ∃ a b : ℝ, ∀ i ∈ range (S.edge e), d i+(S.pos e).1*u i = a + b*(S.coeff i).1

abbrev numerical (S : Sample I E) : Prop := ∀ u d, velocity S u d →
  ∃ h, scalar S h ∧ ∃ k, scalar S k ∧ ∀ i, u i = h i + k i*(S.coeff i).1

variable [StandardBorelSpace Ω] [AddAction Plane Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The single target to be proved on a `Ready` input, rather than four independent
per-test a.e. statements. -/
abbrev AENumerical (O : OrdinaryModel (AddMonoidHom.id Plane) P) := ∀ᵐ x ∂P, numerical (O.layout.sample x)

universe w

/-- Interface below calibration. The `net` needs not choose any measurable obstructor.
Only solve bounded fields on this extension; every inferred slope velocity is unrestricted. -/
def FramedClaim : Prop :=
  ∀ {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] [AddAction Plane X]
    {Q : Measure X} [IsProbabilityMeasure Q] [ErgodicVAdd Plane X Q]
    (O : OrdinaryModel (AddMonoidHom.id Plane) Q) {k : ℕ} (F : BoundedFrame3.Frame O.layout Q k),
    (∀ t x i, i ∈ O.layout.line x → F.rows (t +ᵥ x) (O.lineMove.perm t x i) = F.rows x i) → ∀ {c : ℝ}, 0 < c →
    (∀ᵐ x ∂Q, healthy O.layout x c) →
    (∀ᵐ x ∂Q, connected (O.layout.sample x)) → AENumerical O

end E101RigidityTarget1
