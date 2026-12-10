import Submission.IntegralWeb26

/-! Present a source for the finite residual-tag geometry by a flattened integral array. -/
namespace Erdos101.IntegralWeb26
open Matrix Function Finset Module Erdos101.LocalGauge26
variable {K Γ I V : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ) [Fintype I] [Nonempty I] [DecidableEq I]

/-- Adapts the two-slot projective coincidence and all-minors three-slot tests of the
finite degeneration interface. Does not assume the residue field embeds in ℂ. -/
theorem tag_data (p : V → I → K) (hn : ∀ i, p i ≠ 0) (T : Matrix I I K) (hT : IsUnit T)
    (u : I → IsLocalRing.ResidueField v.integer) (hu : u ≠ 0) :
    ∃ (M : V × I → v.integer) (h : I), let π := IsLocalRing.residue v.integer
      (∀ i : V, ∃ c, π (M (i,c)) ≠ 0) ∧
      (∀ i : V, π (M (i,h)) = 0 ↔ u ⬝ᵥ reduced v (T *ᵥ p i) = 0) ∧
      (∀ i j : V, (∀ a b : I, M (i,a) * M (j,b) = M (i,b) * M (j,a)) ↔
        ¬LinearIndependent K ![p i,p j]) ∧
      (∀ a : Fin 3 → V, (∀ c : Fin 3 → I, (Matrix.of fun i j => M (a i, c j)).det = 0) ↔
        ¬LinearIndependent K (p ∘ a)) := by
  classical
  obtain ⟨q,h,hq,hh,hdep⟩ := prepare_minors v p hn T hT u hu
  refine ⟨Function.uncurry q,h,fun i => Function.ne_iff.mp (hq i),hh,?_,?_⟩
  · intro i j
    have hd := (hdep 2 ![i,j]).not
    rw [not_exists] at hd
    simp only [not_not] at hd
    have hcomp : p ∘ ![i,j] = ![p i,p j] := funext (fun z => by fin_cases z <;> rfl)
    rw [←hcomp, ←hd]
    simp_rw [Matrix.det_fin_two]
    constructor
    · intro h c; exact sub_eq_zero.mpr (h (c 0) (c 1))
    · intro h a b; exact sub_eq_zero.mp (h ![a,b])
  · intro a; change (∀ c : Fin 3 → I, (Matrix.of fun i j => q (a i) (c j)).det = 0) ↔ _
    exact (by simpa only [not_exists,not_not] using (hdep 3 a).not)

end Erdos101.IntegralWeb26
#print axioms Erdos101.IntegralWeb26.tag_data
