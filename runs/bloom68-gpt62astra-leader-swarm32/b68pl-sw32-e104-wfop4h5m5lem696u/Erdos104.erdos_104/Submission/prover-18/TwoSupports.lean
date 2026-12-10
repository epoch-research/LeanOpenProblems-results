import Submission.RadiusFinal
import Submission.LineRich

/-! # Erdős 104 for configurations on any two generalized circles -/
noncomputable section
open Finset Filter Asymptotics EuclideanGeometry
open scoped EuclideanGeometry
namespace Erdos104

/-- A generalized circle, with a line allowed in arbitrary isometric coordinates. -/
inductive Support
  | circle (u : Sphere ℝ²)
  | line (g : LineQuartic.Pose)

namespace Support

def holds : Support → ℝ² → Prop
  | .circle u,x => x∈u
  | .line g,x => (LineQuartic.coords g x).2=0

def doubleHits (P : Finset ℝ²) (u : Support) : Set (Sphere ℝ²) :=
  {s | s.radius=1 ∧ 3≤{p∈(P:Set ℝ²) | p∈s}.ncard ∧ 2≤{p∈(P:Set ℝ²) | p∈s ∧ u.holds p}.ncard}

@[simp] theorem doubleHits_circle (P : Finset ℝ²) (u:Sphere ℝ²) : doubleHits P (.circle u)=DoubleHit.doubleHitCircles P u := rfl

@[simp] theorem doubleHits_line (P : Finset ℝ²) (g:LineQuartic.Pose) : doubleHits P (.line g)=LineQuartic.doubleLineCircles g P := by
  classical
  ext s
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  let S := P.filter (·∈s); let T := S.filter (fun p => (LineQuartic.coords g p).2=0)
  have hs : {p∈(P:Set ℝ²) | p∈s}=(S:Set ℝ²) := by ext; simp [S]
  have ht : {p∈(P:Set ℝ²) | p∈s ∧ (line g).holds p}=(T:Set ℝ²) := by ext; simp [T,S,holds,and_assoc]
  simp only [hs,ht,Set.ncard_coe_finset]; rfl

lemma finite (P : Finset ℝ²) (u : Support) : (doubleHits P u).Finite := by
  cases u with
  | circle u => exact RadiusGeometry.doubleHit_finite P u
  | line g => rw [doubleHits_line]; exact (LineQuartic.line_bound_finite g P).1

theorem uniform_doubleHits {ε : ℝ} (hε:0<ε) : ∀ᶠ n : ℕ in atTop, ∀ (P:Finset ℝ²), P.card≤n → ∀u:Support,
    ((doubleHits P u).ncard:ℝ) ≤ ε*(n:ℝ)^2 := by
  filter_upwards [RadiusGeometry.uniform_doubleHit hε,LineQuartic.uniform_doubleLineCircles hε] with n hc hl
  intro P hp u; cases u with
  | circle u => exact hc P hp u
  | line g => rw [doubleHits_line]; exact hl P hp g

end Support
end Erdos104
