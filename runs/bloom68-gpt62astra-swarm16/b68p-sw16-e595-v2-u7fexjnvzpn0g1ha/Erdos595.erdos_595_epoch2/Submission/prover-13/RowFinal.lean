import Submission.OrdinalRamsey

/-! # A skew monochromatic triangle in an array of rows

The first pair of indices is called an arc. There are two consecutive arcs
with the same full matrix of colors; inside that matrix there is a monochromatic
triangle. In particular, the colors on the two earlier sides of the triangle can
be read on the first arc, and the remaining one on its successor arc.
-/
namespace Erdos595.RowFinal
universe u

/-- For any palette, a large enough ordinal has a monochromatic ordered triangle. -/
theorem exists_triangle (C : Type u) : ∃ o : Ordinal.{u},
    ∀ b : o.ToType → o.ToType → C,
    ∃ i j k, i < j ∧ j < k ∧ b i j = b i k ∧ b i k = b j k := by
  obtain ⟨o, ho⟩ := ER.homogeneous.{u} Ordinal.omega0 C 2
  refine ⟨o, fun b => ?_⟩
  obtain ⟨g, c, hc⟩ := ho fun p => b (p 0) (p 1)
  let q (n : ℕ) : Ordinal.omega0.{u}.ToType :=
    Ordinal.ToType.mk ⟨n, Ordinal.natCast_lt_omega0 n⟩
  have hq : StrictMono q := by
    intro n m h
    apply Ordinal.ToType.mk.strictMono
    change (n : Ordinal) < m
    exact_mod_cast h
  have h (n m : ℕ) (hnm : n < m) : b (g (q n)) (g (q m)) = c := by
    apply hc ![q n, q m]
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact hq hnm
  exact ⟨g (q 0), g (q 1), g (q 2), g.strictMono (hq (by decide)),
    g.strictMono (hq (by decide)), (h 0 1 (by decide)).trans (h 0 2 (by decide)).symm,
    (h 0 2 (by decide)).trans (h 1 2 (by decide)).symm⟩

/-- Some ordinal pair forces the triangular test that is ruled out by the masked construction. -/
theorem exists_rowFork : ∃ (θ ι : Ordinal.{u}),
    ∀ d : ι.ToType → ι.ToType → θ.ToType → θ.ToType → ℕ,
    ∃ i j k x y z, i < j ∧ j < k ∧ x < y ∧ y < z ∧
      d i j x y = d i j x z ∧ d i j x z = d j k y z := by
  obtain ⟨θ, hθ⟩ := exists_triangle (ULift.{u} ℕ)
  obtain ⟨ι, hι⟩ := exists_triangle (θ.ToType → θ.ToType → ℕ)
  refine ⟨θ, ι, fun d => ?_⟩
  obtain ⟨i,j,k,hij,hjk,h₁,h₂⟩ := hι d
  obtain ⟨x,y,z,hxy,hyz,h₃,h₄⟩ := hθ fun x y => ULift.up (d i j x y)
  refine ⟨i,j,k,x,y,z,hij,hjk,hxy,hyz,congrArg ULift.down h₃,?_⟩
  exact (congrArg ULift.down h₄).trans (congrFun (congrFun (h₁.trans h₂) y) z)

end Erdos595.RowFinal
