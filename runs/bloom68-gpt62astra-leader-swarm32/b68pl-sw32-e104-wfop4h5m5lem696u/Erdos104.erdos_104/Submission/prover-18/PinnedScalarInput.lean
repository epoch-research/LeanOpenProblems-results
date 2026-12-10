import Submission.ScalarTemplateGate
import Submission.SnapshotRing

/-! # A frozen scalar template as input to the pinned snapshot model

Use the literal seed coordinates of the pinned sites for ordinary evaluations. At a
prime the same seed polynomials `X j / 1` still occur at their original site owners.
-/

namespace Erdos104.PinnedScalarInput
open CoalescentFrame SeedSnapModel ScalarTemplate MvPolynomial
noncomputable section

variable {I J : Type*} {s : Finset I} {M : ℕ} {inc : I → J → Prop}

/-- Scalar layout of a split site snapshot: `false` is `z`, `true` is `w`. -/
abbrev coords (p : I → Split ℂ) : I × Bool → ℂ := PinnedShot.splits p

/-- Use the chart's two literal numerator/denominator pairs, without cancellation. -/
def site (A : ScalarTemplate.Chart s ℂ M) (i : I) : Split (Expr (SeedSnapModel.Poly (Seeds s))) :=
  ⟨⟨A.N (i, false), A.D (i, false)⟩, ⟨A.N (i, true), A.D (i, true)⟩⟩

/-- Extend only at centers; the site half remains definitionally `site A`. -/
def full (A : ScalarTemplate.Chart s ℂ M) (tri : J → Fin 3 → I) : SeedSnapModel.Chart (Seeds s) I J :=
  PinnedShot.extend (site A) tri

variable (A : ScalarTemplate.Chart s ℂ M)

/-- Both denominator guards and the joint split value at the same seed evaluation. -/
theorem hsite (p : I → Split ℂ) (hm : A.Matches (coords p)) (i : I) :
    (site A i).z.valid (eval (values s (coords p))) ∧
    (site A i).w.valid (eval (values s (coords p))) ∧
    CenterDecoder.splitVal (eval (values s (coords p))) (site A i) = p i := by
  have hz := hm (i, false)
  have hw := hm (i, true)
  exact ⟨hz.1, hw.1, congrArg₂ Split.mk hz.2 hw.2⟩

/-- A match at the pinned sites suffices for a match on the entire pinned snapshot. -/
theorem «matches» (F : RealFamily inc) (i₀ i₁ : I) (j₁ : J) (hsp : inc i₁ j₁)
    (tri : J → Fin 3 → I) (htri : ∀ j, Function.Injective (tri j))
    (hinc : ∀ j b, inc (tri j b) j) (t : ℕ)
    (hm : A.Matches (coords (fun i => F.snap i₀ i₁ j₁ t (.inl i)))) :
    matchesAt i₀ i₁ j₁ F (full A tri)
      (fun u => values s (coords (fun i => F.snap i₀ i₁ j₁ u (.inl i)))) t :=
  PinnedShot.extend_matches F i₀ i₁ j₁ hsp (site A) tri htri hinc _ t (hsite A _ hm)

/-- Both site expressions meet the chart's original scalar box budget. -/
theorem cost (i : I) : SeedWidths.cost (site A i).z ≤ M ∧ SeedWidths.cost (site A i).w ≤ M := by
  have h (a : I × Bool) : (∑ j, (A.N a).degreeOf j) + (∑ j, (A.D a).degreeOf j) ≤ M := by
    simpa only [Finset.sum_add_distrib] using A.box_sum a
  exact ⟨h (i, false), h (i, true)⟩

/-- Every field seed at any prime is a coordinate of a true site (its original owner). -/
theorem owns (tri : J → Fin 3 → I) (q : Ideal (SeedSnapModel.Poly (Seeds s))) [q.IsPrime] (j : Seeds s) :
    ∃ i : I, GenericSnap.point q j = (value (full A tri) (GenericSnap.image q) (.inl i)).z ∨
      GenericSnap.point q j = (value (full A tri) (GenericSnap.image q) (.inl i)).w := by
  have h : GenericSnap.point q j =
      GenericSnap.image q (A.N (owner s j)) / GenericSnap.image q (A.D (owner s j)) := by
    simp only [GenericSnap.point, A.seed_N, A.seed_D, map_one, div_one]
  obtain ⟨i, b⟩ := j
  refine ⟨i.1, ?_⟩
  cases b
  · exact Or.inl h
  · exact Or.inr h

/-- A vanishing score clears at the same snapshot, over the very same seed values as `matches`. -/
theorem clear_zero [Fintype I] (p : I → Split ℂ) (hm : A.Matches (coords p))
    (P : SeedSnapModel.Poly (I × Bool)) (hP : eval (coords p) P = 0) :
    eval (values s (coords p)) (GateJacobian.clearNum A.N A.D P) = 0 := by
  have h := GateJacobian.clear_spec (RingHom.id ℂ) (values s (coords p)) (coords p)
    A.N A.D P (A.mul_eq hm)
  simpa only [eval₂_id, hP, mul_zero] using h

end
end Erdos104.PinnedScalarInput
