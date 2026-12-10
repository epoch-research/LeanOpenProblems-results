import Submission.WireMacro.GeoCaps
import Submission.WireMacro.Scale
import Submission.WireMacro.Transfer
import Submission.WireTransfer.Cover
import Submission.StarWire.BadRoute

/-! # Almost all projected star inputs have actual, robust double and long returns

The second density estimate is taken **on macros above good doubles only**. In
particular every intermediate edge in a supplied long return has a privately reroutable
first two legs. The two fixed (but arbitrary) blocker budgets are independent.
-/
namespace Erdos713.WireMacro
open WGeo WireConflict
open scoped Classical

/-- Geometry caps plus the finite, fully uniform blocking theorem, expressed as a
fourth-moment saving. Finiteness/positivity of either *support* is not assumed. -/
theorem GeometryCaps.bad_fourth {X Y F P : Type*} [Finite X] [Finite Y] [Finite F]
    {B : Bip X Y F} {vx : X → Finset P} {vy : Y → Finset P} {foot : F → Finset P}
    {q s cD cE : ℕ} (H : GeometryCaps X Y F P B.left B.right vx vy foot q s cD cE)
    (hq : 0 < q) (k K : ℕ) (hk : 12 ≤ k+1) :
    (Nat.card {m // ¬ B.Robust vx vy foot (Net.period k - 1) K m})^4 * q ≤
      rarityFactor k (15+K) cD cE * (q^(s+7))^4 := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite F
  apply bad_fourth_of_density_fail (nx := Fintype.card X) (ny := Fintype.card Y)
    hq hk (by simpa only [Nat.card_eq_fintype_card] using H.cardX) (by simpa only [Nat.card_eq_fintype_card] using H.cardY)
  apply B.bad_card_pow_le k K (by omega) vx vy foot _ _ _ _ H.own H.footL H.footR
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using H.degX
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using H.degY
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using H.hitY
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using H.hitX

variable {P : Type*} {R : P → P → Prop}

/-- Photographic doubles as bipartite atoms: both shores are copies of the *same*
star space. Original labels remain in `P` without shore tags. -/
def dNet (R : P → P → Prop) : Bip (Star R) (Star R) (Double R) := ⟨Double.A, Double.C⟩

/-- A uniformly robust length-1999 return in atoms; expanding each double doubles
the length. Tested against every outside finite list of size at most `K`. -/
def DGood (K : ℕ) (d : Double R) : Prop :=
  (dNet R).Robust Star.labels Star.labels (fun x => x.M.labels) 1999 K d

/-- Only macros whose double is robust are candidates at the second stage. -/
abbrev Active (K : ℕ) (R : P → P → Prop) := {m : Macro R // DGood K m.d}

def lNet (K : ℕ) (R : P → P → Prop) : Bip (Star R) (Star (dual R)) (Active K R) :=
  ⟨fun m => m.val.d.A, fun m => m.val.B⟩

/-- Robust outer length-1999 route through the restricted atom network. -/
def LGood (K0 K1 : ℕ) (m : Active K0 R) : Prop :=
  (lNet K0 R).Robust Star.labels Star.labels (fun x => x.val.d.C.labels) 1999 K1 m

/-- Joint coverage of the *one* input by both returns on the *same* macro. -/
def InputOK (K0 K1 : ℕ) (i : Input R) : Prop :=
  ∃ m : Active K0 R, m.val.input = i ∧ LGood K0 K1 m

private def rawGood (K0 K1 : ℕ) (m : Macro R) : Prop :=
  ∃ h : DGood K0 m.d, LGood K0 K1 ⟨m,h⟩

private theorem notOK_iff (K0 K1 : ℕ) (i : Input R) : ¬ InputOK K0 K1 i ↔
    NoGoodLift Macro.d Macro.input (DGood K0) (rawGood K0 K1) i := by
  apply not_congr
  constructor
  · rintro ⟨⟨m,h⟩,hi,hr⟩
    exact ⟨m,hi,h,h,hr⟩
  · rintro ⟨m,hi,_,h,hr⟩
    exact ⟨⟨m,h⟩,hi,hr⟩

private def badActiveEquiv (K0 K1 : ℕ) :
    BadLiftedMacro (Macro.d (R := R)) (DGood K0) (rawGood K0 K1) ≃
      {m : Active K0 R // ¬ LGood K0 K1 m} where
  toFun m := ⟨⟨m.val,m.property.1⟩,fun h => m.property.2 ⟨_,h⟩⟩
  invFun m := ⟨m.val.val,m.val.property,fun ⟨_,h⟩ => m.property h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A single positive error constant serves both stages and the input coverage.
It depends only on the requested capacities. -/
def inputConstant (K0 K1 : ℕ) : ℕ :=
  68 + rarityFactor 999 (15+K0) 1 2 + rarityFactor 999 (15+K1) 1 4

theorem inputConstant_pos (K0 K1 : ℕ) : 0 < inputConstant K0 K1 := by unfold inputConstant; omega

variable [Finite P] {q : ℕ}

/-- Only a true square-free relation, an ordinary loopless label convention, degree
caps and an order upper bound are needed. Missing incidences do not affect this estimate. -/
theorem dgood_exceptions (K : ℕ) (hq : 0 < q) (hN : Nat.card P ≤ q^2)
    (hp : DegreeBound R q) (hl : DegreeBound (dual R) q) (sf : SquareFree R) :
    (Nat.card {d : Double R // ¬ DGood K d})^4 * q ≤ rarityFactor 999 (15+K) 1 2 * (q^10)^4 := by
  have h := GeometryCaps.bad_fourth (B := dNet R) (double_caps hN hp hl sf)
    hq 999 K (by decide)
  exact h

/-- Rare bad active macros. C is the middle footprint; the other middle star M
can touch the final axis and must NOT be included in the macro footprint. -/
theorem lgood_exceptions (K0 K1 : ℕ) (hq : 0 < q) (hN : Nat.card P ≤ q^2)
    (hp : DegreeBound R q) (hl : DegreeBound (dual R) q) (sf : SquareFree R) :
    (Nat.card {m : Active K0 R // ¬ LGood K0 K1 m})^4 * q ≤
      rarityFactor 999 (15+K1) 1 4 * (q^11)^4 := by
  have h := GeometryCaps.bad_fourth (B := lNet K0 R) (macro_caps (DGood K0) hN hp hl sf)
    hq 999 K1 (by decide)
  exact h

private theorem jointBounds (K0 K1 : ℕ) (hq : 0 < q) (hN : Nat.card P ≤ q^2)
    (hp : DegreeBound R q) (hl : DegreeBound (dual R) q) (sf : SquareFree R)
    (irr : ∀ a, ¬ R a a) :
    DoubleLongBounds Macro.d Macro.input (DGood K0) (rawGood K0 K1 : Macro R → Prop)
      q (missingCount R + missingCount (dual R) : ℕ) 1 (inputConstant K0 K1) := by
  let C := inputConstant K0 K1
  have h68 : 68 ≤ C := by dsimp [C, inputConstant]; omega
  have h0 : rarityFactor 999 (15+K0) 1 2 ≤ C := by dsimp [C, inputConstant]; omega
  have h1 : rarityFactor 999 (15+K1) 1 4 ≤ C := by dsimp [C, inputConstant]; omega
  refine ⟨?_,?_,?_,?_⟩
  · intro d
    simpa only [one_mul] using (Nat.cast_le.mpr (Macro.card_promotions_le sf hp d) :
      (Nat.card {m : Macro R // m.d = d} : ℝ) ≤ q)
  · exact_mod_cast (dgood_exceptions K0 hq hN hp hl sf).trans (Nat.mul_le_mul_right _ h0)
  · have h := (lgood_exceptions K0 K1 hq hN hp hl sf).trans (Nat.mul_le_mul_right _ h1)
    rw [← Nat.card_congr (badActiveEquiv (R := R) K0 K1)] at h
    exact_mod_cast h
  · have h := card_not_range_macro_input_le sf irr hN hp hl
    let A := missingCount R
    let B := missingCount (dual R)
    change Nat.card (MissingInput (Macro.input (R := R))) ≤ (7*A + 5*B)*q^7 + 68*q^10 at h
    have h' : Nat.card (MissingInput (Macro.input (R := R))) ≤ C * ((A+B)*q^7 + q^10) := by
      refine h.trans (le_trans ?_ (Nat.mul_le_mul_right _ h68))
      rw [Nat.mul_add, ← Nat.mul_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    exact_mod_cast h'

/-- Direct interface to the near-full selection estimate (`WireTrialBudget.prior_choice`).
`K0,K1` are arbitrary fixed capacities on the two safe returns; `K=1` in the
fiber bound is literal, and `C=inputConstant K0 K1` is uniform in the entire geometry. -/
theorem input_rare (K0 K1 : ℕ) (hq : 0 < q) (hN : Nat.card P ≤ q^2)
    (hp : DegreeBound R q) (hl : DegreeBound (dual R) q) (sf : SquareFree R)
    (irr : ∀ a, ¬ R a a) : let C : ℝ := inputConstant K0 K1
    let h : ℕ := missingCount R + missingCount (dual R)
    (Nat.card {i : Input R // ¬ InputOK K0 K1 i} : ℝ) / (q:ℝ)^11 ≤
      C * ((h:ℝ) / (q:ℝ)^4 + 1 / q) + (1+1 : ℝ) * (C / q)^((4:ℝ)⁻¹) := by
  have h := (jointBounds K0 K1 hq hN hp hl sf irr).badInput_div_le
    (show 1 ≤ (q:ℝ) by exact_mod_cast hq) (by norm_num) (by positivity)
  rw [Nat.card_congr (Equiv.subtypeEquivRight (notOK_iff K0 K1))]
  exact h

end Erdos713.WireMacro
