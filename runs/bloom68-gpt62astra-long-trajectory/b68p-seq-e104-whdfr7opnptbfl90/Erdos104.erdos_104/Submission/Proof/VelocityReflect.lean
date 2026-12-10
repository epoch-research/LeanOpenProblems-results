import Submission.Proof.VelocityReflectMarks
import Submission.Proof.VelocityReflectFormat
import Submission.Proof.VelocityReflectInput
import Submission.Proof.VelocityReflectTime

/-! # Physical first-jet reduction for two plane velocity walls

This is the finite-correspondence input of FirstJetProof §§2–3. The walls are
arbitrary nonzero polynomials of the indicated total degree, in the order
`![position, velocity]`. The relation is chosen **before** the table. Each pivot
only uses its position and velocity at the given real time. No claim about
polynomial partitioning, packet matching, or a power saving is made here.
-/
namespace Audit104.VelocityReflect
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate

/-- The Vieta identity written with ordinary coefficient conjugation and
explicit substitution on the reduced rational fraction. -/
theorem Full.vieta {G : Plane} {s a : ℂ} (hf : Full G s a) (hp : 0 < G.natDegree) :
    aeval (mob s) ((mean G).num.map cj) / aeval (mob s) ((mean G).denom.map cj) =
      c (conj a) - (mean G - c a) / gap s ^ 2 := by
  have h := hf.meanLaw hp
  unfold MeanLaw at h
  conv at h => lhs; rw [← (mean G).num_div_denom]
  rw [map_div₀,reflectRat_inc,reflectRat_inc] at h; exact h

/-- Finite-to-finite on the *entire two planes*. The `Finite` conjuncts are
important since Lean's `ncard` alone does not assert finiteness. -/
def Both (N : ℕ) (R : ℂ → ℂ → Prop) : Prop :=
  (∀ x, {y | R x y}.Finite ∧ {y | R x y}.ncard ≤ N) ∧ (∀ y, {x | R x y}.Finite ∧ {x | R x y}.ncard ≤ N)

/-- End-to-end physical reduction. There are at most `2D²+12D+10` polynomial
zero-test occurrences before projecting out four complex witnesses. Losing
vertical and full components is linear in the pin count for fixed `D`; the
separate diameter term is bounded in square by `3n³`. -/
theorem first_jet_reduction {D : ℕ} (L R : Input) (hL : L ≠ 0) (hR : R ≠ 0)
    (dL : L.totalDegree ≤ D) (dR : R.totalDegree ≤ D) :
    ∃ r : ℂ → ℂ → ℂ → ℂ → Prop,
      (∀ p w, Both (36*D^5) (r p w)) ∧
      (∀ p w, ∃ f : Format.Formula, f.atoms ≤ 2*D^2+12*D+10 ∧ f.deg ≤ max 2 (2*D) ∧ ∀ x y,
        r p w x y ↔ ∃ s a v u : ℂ, f.Holds ![x,y,s,a,v,u]) ∧
      ∀ M : Table, ∃ E ⊆ M.sites, ∃ d : ℕ, d^2 ≤ 3*M.pins.card^3 ∧
        E.card ≤ d+2*D*(1+(D+1)*(M.pins.card*2)) ∧ ∀ s ∈ M.sites, s ∉ E →
        MvPolynomial.eval ![M.left s,M.pinVel (M.left s)] L = 0 →
        MvPolynomial.eval ![M.right s,M.pinVel (M.right s)] R = 0 →
        r (M.pivot s) (M.pinVel (M.pivot s)) (M.left s) (M.right s) := by
  let U := Wall.ofMv L hL dL
  let W := Wall.ofMv R hR dR
  refine ⟨Rel U W,finite_fibers U W,Format.projected_format U W,fun M ↦ ?_⟩
  obtain ⟨E,hE,d,hd,hc,he⟩ := physical_marks U W M
  refine ⟨E,hE,d,hd,hc,fun s hs hn hl hr ↦ he s hs hn ?_ ?_⟩
  · exact (value_fromMv L ..).trans hl
  · exact (value_fromMv R ..).trans hr

end
end Audit104.VelocityReflect
