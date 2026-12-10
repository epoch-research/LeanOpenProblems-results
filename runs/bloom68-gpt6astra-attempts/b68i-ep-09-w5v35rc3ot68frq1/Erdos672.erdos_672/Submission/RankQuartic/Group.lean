import Mathlib

/-!
# A rank-zero consequence of descent

For a finitely generated abelian group, if every element is a double plus
an element killed by two, the group is finite. The final lemma supplies
finite generation directly from a Northcott height and its approximate
parallelogram law. Thus no unproved rank or Selmer computation is used.
-/

namespace RankQuartic

/-- The conclusion of the explicit descent, stated without a choice of
representatives for the four 2-torsion classes. -/
def TwoDescent (G : Type*) [AddCommGroup G] : Prop :=
  ∀ P : G, ∃ T Q : G, (2 : ℕ) • T = 0 ∧ P = T + 2 • Q

lemma finite_of_fg_twoDescent {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (hd : TwoDescent G) : Finite G := by
  classical
  obtain ⟨r, ι, fι, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have hr : r = 0 := by
    by_contra hr
    let i : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    let P := eqv.symm (Finsupp.single i 1, 0)
    obtain ⟨T, Q, hT, hP⟩ := hd P
    have ht : (eqv T).1 i + (eqv T).1 i = 0 := by
      have h := congrArg (fun g : G => (eqv g).1 i) hT
      simpa [two_nsmul, map_add] using h
    have hq : (1 : ℤ) = (eqv T).1 i + ((eqv Q).1 i + (eqv Q).1 i) := by
      have h := congrArg (fun g : G => (eqv g).1 i) hP
      simpa [P, two_nsmul, map_add] using h
    omega
  subst r
  have hne (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).pos.ne'⟩
  let : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
    Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  exact Finite.of_equiv _ eqv.symm.toEquiv

lemma finite_quotient_two_of_twoDescent {G : Type*} [AddCommGroup G]
    [Finite (AddCommGroup.torsion G)] (hd : TwoDescent G) :
    Finite (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) := by
  let f : AddCommGroup.torsion G → G ⧸ (nsmulAddMonoidHom (α := G) 2).range :=
    fun T => QuotientAddGroup.mk (T : G)
  apply Finite.of_surjective f
  intro p
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective p
  obtain ⟨T, Q, hT, hP⟩ := hd P
  have ht : T ∈ AddCommGroup.torsion G :=
    (AddCommGroup.mem_torsion T).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, hT⟩)
  refine ⟨⟨T, ht⟩, ?_⟩
  apply QuotientAddGroup.eq.mpr
  refine ⟨Q, ?_⟩
  change 2 • Q = -T + P
  rw [hP]
  abel

/-- Height descent plus the explicit four-class descent forces finiteness. -/
lemma finite_of_height_twoDescent {G : Type*} [AddCommGroup G]
    {h : G → ℝ} [Northcott h] {C : ℝ}
    (hnonneg : ∀ P, 0 ≤ h P)
    (hpar : ∀ P Q, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C)
    (hd : TwoDescent G) : Finite G := by
  let := AddCommGroup.finite_torsion_of_descent' hpar
  let := finite_quotient_two_of_twoDescent hd
  let : AddGroup.FG G := AddCommGroup.fg_of_descent'
    AddSubgroup.finiteIndex_of_finite_quotient hnonneg hpar
  exact finite_of_fg_twoDescent hd

end RankQuartic
