import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The affine binary polarity graph

Both points and line labels are pairs of field elements. Incidence is symmetric,
but, unlike adjacency in the graph, allows a point to be incident with its own
label. The counting and uniqueness lemmas do not need the characteristic assumption.
-/

namespace E713

variable {F : Type*} [Field F]

/-- `BinaryInc X L` says that `X` is on the polar line of the label `L`. -/
def BinaryInc (X L : F × F) : Prop := X.2 + L.2 = X.1 * L.1

instance [DecidableEq F] (X L : F × F) : Decidable (BinaryInc X L) :=
  inferInstanceAs <| Decidable (X.2 + L.2 = X.1 * L.1)

theorem BinaryInc.symm {X L : F × F} (h : BinaryInc X L) : BinaryInc L X := by
  simpa only [BinaryInc, add_comm L.2, mul_comm L.1] using h

private theorem ordinate {X L : F × F} (h : BinaryInc X L) : X.2 = X.1 * L.1 - L.2 :=
  eq_sub_of_add_eq h

/-- Distinct points of an affine polar line have different abscissas. -/
theorem binary_fst_ne {X Y L : F × F} (h : X ≠ Y) (hX : BinaryInc X L)
    (hY : BinaryInc Y L) : X.1 ≠ Y.1 := by
  intro h₁
  exact h (Prod.ext h₁ (by rw [ordinate hX, ordinate hY, h₁]))

/-- Two different points have at most one common incident line label.
By symmetry this also gives uniqueness of the intersection of two different lines. -/
theorem binary_join_unique {X Y L M : F × F} (h : X ≠ Y)
    (hXL : BinaryInc X L) (hYL : BinaryInc Y L)
    (hXM : BinaryInc X M) (hYM : BinaryInc Y M) : L = M := by
  have hz : (X.1 - Y.1) * (L.1 - M.1) = 0 := by
    unfold BinaryInc at *
    linear_combination -hXL + hYL + hXM - hYM
  have h₁ : L.1 = M.1 := sub_eq_zero.mp <|
    (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (binary_fst_ne h hXL hYL))
  exact Prod.ext h₁ (by rw [ordinate hXL.symm, ordinate hXM.symm, h₁])

/-- The simple, loop-deleted affine polarity graph. -/
def binaryPolarity (F : Type*) [Field F] : SimpleGraph (F × F) where
  Adj X Y := X ≠ Y ∧ BinaryInc X Y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem binaryPolarity_adj {X Y : F × F} :
    (binaryPolarity F).Adj X Y ↔ X ≠ Y ∧ BinaryInc X Y := Iff.rfl

instance [DecidableEq F] : DecidableRel (binaryPolarity F).Adj := fun X Y ↦
  inferInstanceAs <| Decidable (X ≠ Y ∧ X.2 + Y.2 = X.1 * Y.1)

/-- In the graph, distinct vertices have at most one common neighbour. -/
theorem binary_commonNeighbors_subsingleton {X Y : F × F} (h : X ≠ Y) :
    ((binaryPolarity F).commonNeighbors X Y).Subsingleton := by
  intro L hL M hM
  exact binary_join_unique h hL.1.2 hL.2.2 hM.1.2 hM.2.2

/-- Parametrize an entire polar line (before loop deletion) by the first coordinate. -/
def binaryPolarEquiv (L : F × F) : F ≃ {X : F × F // BinaryInc X L} where
  toFun t := ⟨(t, t * L.1 - L.2), sub_add_cancel _ _⟩
  invFun X := X.val.1
  left_inv _ := rfl
  right_inv X := Subtype.ext (Prod.ext rfl (ordinate X.property).symm)

theorem binary_card_commonNeighbors_le_one {X Y : F × F}
    [Fintype ((binaryPolarity F).commonNeighbors X Y)] (h : X ≠ Y) :
    Fintype.card ((binaryPolarity F).commonNeighbors X Y) ≤ 1 :=
  Fintype.card_le_one_iff_subsingleton.mpr <|
    (Set.subsingleton_coe _).mpr (binary_commonNeighbors_subsingleton h)

section Finite

variable [Fintype F]

theorem binary_polar_card (L : F × F) [Fintype {X : F × F // BinaryInc X L}] :
    Fintype.card {X : F × F // BinaryInc X L} = Fintype.card F :=
  Fintype.card_congr (binaryPolarEquiv L).symm

/-- Removing a loop loses at most one of the points of a polar. -/
theorem binary_degree_ge (L : F × F) [Fintype ((binaryPolarity F).neighborSet L)] :
    Fintype.card F - 1 ≤ (binaryPolarity F).degree L := by
  classical
  let s : Finset (F × F) := Finset.univ.filter (fun X ↦ BinaryInc X L)
  have hs : s.card = Fintype.card F :=
    (Fintype.card_subtype (fun X : F × F ↦ BinaryInc X L)).symm.trans (binary_polar_card L)
  have he : (binaryPolarity F).neighborFinset L = s.erase L := by
    ext X
    simp only [SimpleGraph.mem_neighborFinset, binaryPolarity_adj, s, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr ne_comm ⟨BinaryInc.symm, BinaryInc.symm⟩
  rw [← hs, SimpleGraph.degree, he]
  exact Finset.pred_card_le_card_erase

/-- A size bound with no asymptotic notation: there are `q^2` vertices,
and at least `q^2 * (q-1)` oriented edges. -/
theorem binary_edge_bound [DecidableRel (binaryPolarity F).Adj] :
    Fintype.card F ^ 2 * (Fintype.card F - 1) ≤ 2 * (binaryPolarity F).edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  calc
    _ = ∑ _ : F × F, (Fintype.card F - 1) := by simp [pow_two]
    _ ≤ _ := Finset.sum_le_sum fun L _ ↦ binary_degree_ge L

end Finite

/-! ## The split-diagonal obstruction

This is the affine version of the obstruction in §2 of `erdos713-flag-capacity.md`.
Use signed triangle areas, without dividing by any area or assuming a projective
frame. The only possible zero factor we have to handle separately is `AD = BC`.
-/

private def area (A B C : F × F) : F :=
  (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

private def residual (X L : F × F) : F := X.2 + L.2 - X.1 * L.1

private theorem area_swap [CharP F 2] (A B C : F × F) : area A B C = area A C B := calc
  area A B C = -area A C B := by unfold area; ring
  _ = _ := CharTwo.neg_eq _

/-- If `T` lies on the opposite sides `L = AB` and `M = CD`, evaluation of any
line equation `U` at `T`, times a scale factor, is the indicated difference of
weighted evaluations at `C,D`. The formula works even when the sides coincide. -/
private theorem diagonal_identity {A B C D T L M : F × F} (U : F × F)
    (hL : BinaryInc A L ∧ BinaryInc B L ∧ BinaryInc T L)
    (hM : BinaryInc C M ∧ BinaryInc D M ∧ BinaryInc T M) :
    area A B D * residual C U - area A B C * residual D U =
      (B.1 - A.1) * (D.1 - C.1) * (M.1 - L.1) * residual T U := by
  simp only [area, residual, ordinate hL.1, ordinate hL.2.1, ordinate hM.1,
    ordinate hM.2.1, ordinate hL.2.2.symm, ordinate hM.2.2.symm]
  ring

/-- Seven distinct point labels cannot realize the split-diagonal configuration
with *distinct diagonal joins* `U,V`. No inequalities between the six side labels,
or between any point label and any line label, are assumed. -/
theorem binary_nonFano [CharP F 2] {A B C D P Q R AB CD AC BD AD BC U V : F × F}
    (hpts : [A, B, C, D, P, Q, R].Nodup) (hUV : U ≠ V)
    (hAB : BinaryInc A AB ∧ BinaryInc B AB ∧ BinaryInc P AB)
    (hCD : BinaryInc C CD ∧ BinaryInc D CD ∧ BinaryInc P CD)
    (hAC : BinaryInc A AC ∧ BinaryInc C AC ∧ BinaryInc Q AC)
    (hBD : BinaryInc B BD ∧ BinaryInc D BD ∧ BinaryInc Q BD)
    (hAD : BinaryInc A AD ∧ BinaryInc D AD ∧ BinaryInc R AD)
    (hBC : BinaryInc B BC ∧ BinaryInc C BC ∧ BinaryInc R BC)
    (hU : BinaryInc P U ∧ BinaryInc Q U) (hV : BinaryInc Q V ∧ BinaryInc R V) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hpts
  obtain ⟨⟨hab, hac, had, -⟩, ⟨hbc, -⟩, -, -, ⟨hpq, -⟩, hqr⟩ := hpts
  suffices hRU : BinaryInc R U from hUV (binary_join_unique hqr hU.2 hRU hV.1 hV.2)
  by_cases he : AD = BC
  · -- All four corners lie on this one line; so do P and Q, which determine U.
    subst BC
    have eAB : AB = AD := binary_join_unique hab hAB.1 hAB.2.1 hAD.1 hBC.1
    have eAC : AC = AD := binary_join_unique hac hAC.1 hAC.2.1 hAD.1 hBC.2.1
    have eU : U = AD := binary_join_unique hpq hU.1 hU.2 (eAB ▸ hAB.2.2) (eAC ▸ hAC.2.2)
    exact eU ▸ hAD.2.2
  · -- The evaluations at P,Q vanish. In characteristic two, swapping the last
    -- two corners of an area does not change its sign, so the third difference
    -- of weighted evaluations vanishes too.
    have hp := diagonal_identity U hAB hCD
    have hq := diagonal_identity U hAC hBD
    have hr := diagonal_identity U hAD hBC
    have hp0 : residual P U = 0 := sub_eq_zero.mpr hU.1
    have hq0 : residual Q U = 0 := sub_eq_zero.mpr hU.2
    rw [hp0, mul_zero, sub_eq_zero] at hp
    rw [hq0, mul_zero, sub_eq_zero] at hq
    have hc : area A D C * residual B U = area A D B * residual C U := calc
      _ = area A C D * residual B U := by rw [area_swap A D C]
      _ = area A C B * residual D U := hq
      _ = area A B C * residual D U := by rw [area_swap A C B]
      _ = area A B D * residual C U := hp.symm
      _ = _ := by rw [area_swap A B D]
    rw [hc, sub_self] at hr
    have hk : (D.1 - A.1) * (C.1 - B.1) * (BC.1 - AD.1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (binary_fst_ne (Ne.symm had) hAD.2.1 hAD.1))
        (sub_ne_zero.mpr (binary_fst_ne (Ne.symm hbc) hBC.2.1 hBC.1)))
        (sub_ne_zero.mpr (binary_fst_ne (Ne.symm he) hBC.2.2.symm hAD.2.2.symm))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hr.symm).resolve_left hk)

/-! ## The power-of-two family -/

/-- The affine graph with coordinate field `GaloisField 2 j` (use `j ≠ 0` for the counts). -/
noncomputable abbrev binaryGaloisGraph (j : ℕ) := binaryPolarity (GaloisField 2 j)

theorem binary_galois_order {j : ℕ} (hj : j ≠ 0) :
    Nat.card (GaloisField 2 j × GaloisField 2 j) = 4 ^ j := by
  rw [Nat.card_prod, GaloisField.card 2 j hj, ← mul_pow, show 2 * 2 = (4 : ℕ) from rfl]

theorem binary_galois_degree_ge {j : ℕ} (hj : j ≠ 0) (L : GaloisField 2 j × GaloisField 2 j) :
    2 ^ j - 1 ≤ Nat.card ((binaryGaloisGraph j).neighborSet L) := by
  classical
  let := Fintype.ofFinite (GaloisField 2 j)
  have hq := GaloisField.card 2 j hj
  rw [Nat.card_eq_fintype_card] at hq
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree, ← hq]
  exact binary_degree_ge L

theorem binary_galois_edge_bound {j : ℕ} (hj : j ≠ 0) :
    4 ^ j * (2 ^ j - 1) ≤ 2 * Nat.card (binaryGaloisGraph j).edgeSet := by
  classical
  let := Fintype.ofFinite (GaloisField 2 j)
  have hq := GaloisField.card 2 j hj
  rw [Nat.card_eq_fintype_card] at hq
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have h := binary_edge_bound (F := GaloisField 2 j)
  rw [hq, pow_two, ← mul_pow] at h
  exact h

end E713
