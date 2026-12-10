import Submission.FullER

/-! # Three-point and four-point ordered Erdős–Rado specializations -/
namespace Erdos595Aux.FiniteER

universe u

/-- An index well-order for the three-point pair homogenization. -/
theorem exists_pair3 (D : Type u) :
    ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I),
      ∀ f : I → I → D, ∃ a b c, a < b ∧ b < c ∧ f a b = f a c ∧ f a c = f b c := by
  classical
  let W := ULift.{u, 0} ℕ
  obtain ⟨I,o,wo,hI⟩ := exists_fin_ramsey_ordered 2 W D
  let _ : LinearOrder I := o
  let _ : WellFoundedLT I := wo
  refine ⟨I,o,wo,fun f ↦ ?_⟩
  obtain ⟨p,n,hp⟩ := hI (fun z ↦ f (z 0) (z 1))
  let a (i : ℕ) := p (ULift.up i : W)
  have hcol (i j : ℕ) (h : i < j) : f (a i) (a j) = n := by
    let s : Fin 2 → W := ![ULift.up i, ULift.up j]
    have hs : StrictMono s := by
      refine Fin.strictMono_iff_lt_succ.mpr ?_
      intro t
      fin_cases t
      exact h
    exact hp s hs
  refine ⟨a 0, a 1, a 2, p.strictMono (by decide), p.strictMono (by decide), ?_, ?_⟩
  · exact (hcol 0 1 (by decide)).trans (hcol 0 2 (by decide)).symm
  · exact (hcol 0 2 (by decide)).trans (hcol 1 2 (by decide)).symm

/-- An index well-order for the four-point triple homogenization. -/
theorem exists_triple4 (D : Type u) :
    ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I),
      ∀ f : I → I → I → D, ∃ a b c d, a < b ∧ b < c ∧ c < d ∧
        f a b c = f a b d ∧ f a b d = f a c d ∧ f a c d = f b c d := by
  classical
  let W := ULift.{u, 0} ℕ
  obtain ⟨I,o,wo,hI⟩ := exists_fin_ramsey_ordered 3 W D
  let _ : LinearOrder I := o
  let _ : WellFoundedLT I := wo
  refine ⟨I,o,wo,fun f ↦ ?_⟩
  obtain ⟨p,n,hp⟩ := hI (fun z ↦ f (z 0) (z 1) (z 2))
  let a (i : ℕ) := p (ULift.up i : W)
  have hcol (i j k : ℕ) (h : i < j) (h' : j < k) : f (a i) (a j) (a k) = n := by
    let s : Fin 3 → W := ![ULift.up i, ULift.up j, ULift.up k]
    have hs : StrictMono s := by
      refine Fin.strictMono_iff_lt_succ.mpr ?_
      intro t
      fin_cases t
      · exact h
      · exact h'
    exact hp s hs
  refine ⟨a 0, a 1, a 2, a 3, p.strictMono (by decide), p.strictMono (by decide),
    p.strictMono (by decide), ?_, ?_, ?_⟩
  · exact (hcol 0 1 2 (by decide) (by decide)).trans (hcol 0 1 3 (by decide) (by decide)).symm
  · exact (hcol 0 1 3 (by decide) (by decide)).trans (hcol 0 2 3 (by decide) (by decide)).symm
  · exact (hcol 0 2 3 (by decide) (by decide)).trans (hcol 1 2 3 (by decide) (by decide)).symm

end Erdos595Aux.FiniteER
