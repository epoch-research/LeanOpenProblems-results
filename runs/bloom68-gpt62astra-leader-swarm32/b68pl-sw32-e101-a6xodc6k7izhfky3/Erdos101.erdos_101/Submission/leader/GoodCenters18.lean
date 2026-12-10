import FormalConjecturesUtil
import Submission.TangentCert18
import Submission.TangentField28

/-! Uniform ordinary tangents through all but boundedly many centers on a nonlinear plane curve. -/

noncomputable section

namespace Erdos101.GoodCenters18

open Polynomial Erdos101.Tangent18 Erdos101.Specialize18 Erdos101.TangentCert18

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- For an arbitrary fixed chart size and finite forbidden lists, a polynomial cut of
uniformly bounded bidegree excludes all failures of ordinary tangency at a *distinct*
point. The excluded polynomial is not divisible by the primary irreducible `f`,
so the planar intersection bound applies directly. One can take `g=1` to omit the
opposing-curve requirement. -/
theorem good_centers (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (D n s : ℕ) :
    ∃ B : ℕ, ∀ (f g : Bi k), f.Monic → Irreducible f → 3 ≤ f.natDegree →
      f.natDegree ≤ D → (∀ i ≤ f.natDegree, (f.coeff i).natDegree ≤ f.natDegree - i) →
      Format D g → (g = 1 ∨ g.Monic ∧ Irreducible g ∧ f≠g) → (∀ (p : Fin n → k × k) (t : Fin s → k),
      ∃ h : Bi k, Format B h ∧ ¬f ∣ h ∧ ∀ x y : k, point f x y=0 → point h x y≠0 →
        ∃ m b q : k, FiberGood f g p t x y m b q) := by
  let L := AlgebraicClosure (RatFunc k)
  obtain ⟨B,hB⟩ := spread (k := k) (L := L) D n s
  refine ⟨B,fun f g hm hi h3 hd hxy hg ho p t ↦ ?_⟩
  obtain ⟨q,m,b,r,hq,hr,htrans,hne,_,hR,hQ,hQ',hQ'',huniq,hnocon,hother⟩ :=
    Erdos101.TangentField28.generic_tangent f hm hi f.natDegree rfl h3 hxy
  have hf : Format D f := ⟨hd,fun i ↦ by
    by_cases h : i ≤ f.natDegree
    · exact (hxy i h).trans ((Nat.sub_le _ _).trans hd)
    · simp [coeff_eq_zero_of_natDegree_lt (not_le.mp h)]⟩
  have hir : Irreducible (genericFiber f) := hm.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hy : (slice f.derivative m b).eval q ≠ 0 := by
    rw [eval_slice,point,fiber,← derivative_map]
    exact (fiber_separable hir.separable hq).eval₂_derivative_ne_zero (RingHom.id _) ((eval_slice _ _ _ _).symm.trans hQ)
  have hh : FiberGood f g p t r (m*r+b) m b q := by
    refine ⟨rfl,hne.symm,⟨hQ,hQ',hQ'',huniq⟩,hy,?_,fun j ↦ hnocon _ _,fun i hv ↦ ?_⟩
    · rcases ho with rfl | ⟨h1,h2,h3⟩
      · simp [slice]
      · exact hother g h1 h2 h3
    · exact htrans (hv ▸ isAlgebraic_algebraMap (x := t i))
  have zf := (eval_slice f m b r).symm.trans hR
  obtain ⟨h,hfmt,hn,hgds⟩ := hB f g hf hg hm hir p t r _ m b q hr zf hh
  refine ⟨h,hfmt,?_,hgds⟩
  rintro ⟨j,rfl⟩
  apply hn
  rw [← atXY_apply, map_mul, atXY_apply (g := f),zf,zero_mul]

end Erdos101.GoodCenters18
