import Submission.RadialLine
import Submission.RadialCuts
import Submission.RadialDegreeOne

/-! # Plane chart occupancies from prime curves and stationary cone hosts

This file connects the prime-ideal curve convention to the finite radial incidence estimate.
It uses actual Bezout cuts and point counts and disposes of the linear carriers with the
same point-population hypothesis used for the other carriers. -/

namespace Erdos1083.RadialIdeals

open MvPolynomial Finset Module RadialLine

variable {K : Type*} [Field K]

/-- The polynomial of the cone translated to the given vertex. -/
noncomputable def atPin (a : Vec K) (f : Form K) : Form K :=
  aeval (fun j => X j - C (a j)) f

/-- The ideal of a host curve contains the translated cone equation. -/
def onCone (a : Vec K) (f : Form K) (i : Curve K) : Prop := atPin a f ∈ i.val

/-- Translation does not increase the total degree. -/
theorem atPin_degree (a : Vec K) (f : Form K) : (atPin a f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [atPin,f.as_sum, map_sum]
  apply totalDegree_finsetSum_le; intro v hv
  rw [aeval_monomial]
  have hj (j) : (X j - C (a j)).totalDegree ≤ 1 := by
    simpa using (totalDegree_sub (X j) (C (a j)))
  let L := fun j => (X j - C (a j) : Form K) ^ (v j)
  change (C (f.coeff v) * ∏ j ∈ v.support, L j).totalDegree ≤ f.totalDegree
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd v.support L).trans ?_
  apply le_trans (b := ∑ j ∈ v.support, v j) _ (le_totalDegree hv)
  exact sum_le_sum fun j _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (hj j)).trans_eq (Nat.mul_one _))

open Classical in
/-- The finite proper-section estimate on the particular curve and translated equation. -/
theorem proper_section [DecidableEq K] (P : Finset (Vec K)) (a : Vec K) (f : Form K) (i : Curve K)
    (hd : Affine.HasDegree i.val (curveDegree i)) (hp : ¬onCone a f i) :
    (P.filter fun x => onCurve i x ∧ eval (x-a) f=0).card ≤ f.totalDegree*curveDegree i := by
  classical
  have hi := i.property.1
  let φ := Ideal.Quotient.mkₐ K i.val
  have hker : RingHom.ker φ = i.val := Ideal.mk_ker
  have hdeg (n) : finrank K ((restrictTotalDegree _ K n).map φ.toLinearMap) ≤ curveDegree i*(n+1) := by
    change BezoutCut.hilb i.val n ≤ _
    simpa only [i.property.2,Nat.choose_one_right] using hd.upper n
  refine (BezoutCut.card_curve_zeros φ _ (fun w hw => ?_) hdeg (atPin a f)
    (fun h => hp (Ideal.Quotient.eq_zero_iff_mem.mp h)) (fun w hw => ?_)).trans
      (Nat.mul_le_mul_right (curveDegree i) (atPin_degree a f))
  · rw [hker]; exact (mem_filter.mp hw).2.1
  · change eval w (aeval (fun i => X i - C (a i)) f) = 0
    rw [RadialForms.eval_shift]; exact (mem_filter.mp hw).2.2

/-- For a line curve, every irreducible nonlinear cone hosting the curve has vertex on it. -/
theorem pins_lie_on_line [IsAlgClosed K] (B : Finset (Vec K)) (q : Vec K → Form K) (h : ℕ)
    (hq : Queries B q h) (i : Curve K) (hd : Affine.HasDegree i.val (curveDegree i))
    (h1 : curveDegree i ≤ 1) : ∀ a ∈ pins onCone B q i, onCurve i a := by
  classical
  have := i.property.1
  have hu := hd.upper 1
  simp [i.property.2] at hu
  obtain ⟨u,v,hv,hl⟩ := line_of_hilb_one_le_two i.val i.property.2 (by omega)
  let H := pins onCone B q i
  have h₁ (a) (ha : a∈H) := (hq a (mem_filter.mp ha).1).1
  have hz (a) (ha : a∈H) (t : K) : eval ((u+t • v)-a) (q a) = 0 := by
    have hx := (hl (u+t • v)).2 ⟨t,rfl⟩
    have hmem := hx ((mem_filter.mp ha).2 : onCone a (q a) i)
    exact (RadialForms.eval_shift a (u+t • v) (q a)).symm.trans hmem
  have hs := host_on_linear_carrier H id q u v hv (fun a ha =>
    ⟨(h₁ a ha).1, (h₁ a ha).2.2, (h₁ a ha).2.1⟩) hz
  exact fun a ha => (hl a).2 (hs a ha)

/-- The two bounds needed from nonlinear cone geometry. These are uniform in the finite
pin family, and do not assume it is the ambient physical cloud. `pair` also applies
when one equation at each vertex contains the two curves with different multiplicities. -/
structure StationaryBound (K : Type*) [Field K] (C : ℕ) : Prop where
  high : ∀ (B : Finset (Vec K)) (q : Vec K → Form K) (h : ℕ), Queries B q h →
    ∀ i : Curve K, 1 < curveDegree i → 4*h < curveDegree i →
      (∀ a ∈ B, onCone a (q a) i) → B.card ≤ C*h^2
  pair : ∀ (B : Finset (Vec K)) (q : Vec K → Form K) (h : ℕ), Queries B q h →
    ∀ i j : Curve K, 1 < curveDegree i → 1 < curveDegree j → i ≠ j →
      (∀ a ∈ B, onCone a (q a) i ∧ onCone a (q a) j) → B.card ≤ C*h^2

open Classical in
/-- Construct all six finite incidence hypotheses from a physical curve mass bound
and the stationary estimate for nonlinear carriers. No independent line cap is required. -/
theorem curveData [IsAlgClosed K] [DecidableEq K] (P : Finset (Vec K)) (r C : ℕ)
    (hw : ∀ I : Ideal (Form K), I.IsPrime → ∃ b, Affine.HasDegree I b)
    (hmass : ∀ i : Curve K, (P.filter (onCurve i)).card ≤ C*r^2 * curveDegree i)
    (hs : StationaryBound K C) :
    CurveData P r C curveDegree onCurve onCone (fun i => curveDegree i ≤ 1) := by
  classical
  have hd (i : Curve K) : Affine.HasDegree i.val (curveDegree i) :=
    Affine.hasDegree_degree (hw i.val i.property.1)
  refine ⟨proper_cuts hw P, hmass, fun a _ f _ _ _ i => proper_section P a f i (hd i), ?_, ?_, ?_⟩
  · intro B hB h q hq i hline
    have hp := pins_lie_on_line B q h hq i (hd i) hline
    calc
      _ ≤ (P.filter (onCurve i)).card := card_le_card fun a ha =>
        mem_filter.mpr ⟨hB (mem_filter.mp ha).1, hp a ha⟩
      _ ≤ _ := (hmass i).trans ((Nat.mul_le_mul_left _ hline).trans_eq (Nat.mul_one _))
  · intro B _ h q hq i hi hi'
    exact hs.high _ q h (fun a ha => hq a (mem_filter.mp ha).1) i (lt_of_not_ge hi) hi'
      (fun a ha => (mem_filter.mp ha).2)
  · intro B _ h q hq i j hi hj hij
    exact hs.pair _ q h (fun a ha => hq a (mem_filter.mp (mem_inter.mp ha).1).1) i j
      (lt_of_not_ge hi) (lt_of_not_ge hj) hij (fun a ha =>
        ⟨(mem_filter.mp (mem_inter.mp ha).1).2, (mem_filter.mp (mem_inter.mp ha).2).2⟩)

end Erdos1083.RadialIdeals
