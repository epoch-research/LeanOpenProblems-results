import Submission.Proof.FollowForceFrame

/-! # Comparing one incidence with its pin's all-stay history

A discrepancy at an active native follow is twice the private mass, even
when a different partner is dirty. Split it into the charge for *either*
dirty partner and the two possible globally oriented model payments.
-/
namespace Audit104.FollowForce
open Audit104.Height Audit104.PoleLayer Audit104.FollowLocal Finset
open scoped Classical
noncomputable section
variable {k F I E : Type*} [Field k] [Field F] [Algebra k F]

def stayPrice (v : Place k F) (U : Prop) (p : Point F) : ℤ :=
  if U then (match native v p with
    | .direct => -(mass v p : ℤ)
    | .other => (mass v p : ℤ)) else 0

theorem stay_discrepancy (v : Place k F) (U : Prop) (p h : Point F) :
    |posted v U p h - stayPrice v U p| =
      if U ∧ Follows v ((native v p).chart p) ((native v p).chart h) then 2*(mass v p : ℤ) else 0 := by
  by_cases hu : U
  · cases ha : native v p with
    | direct => by_cases hf : Follows v p h <;> simp [posted, stayPrice, hu, signPH, ha, Axis.sign,
        Axis.chart, bitSign, hf, two_mul, sub_neg_eq_add]
    | other =>
      by_cases hf : Follows v p.swap h.swap
      · simp [posted, stayPrice, hu, signPH, ha, Axis.sign, Axis.chart, bitSign, hf,
          abs_of_nonpos (show -(mass v p : ℤ) - mass v p ≤ 0 by omega)]; ring
      · simp [posted, stayPrice, hu, signPH, ha, Axis.sign, Axis.chart, bitSign, hf]
  · simp [posted, stayPrice, hu]

namespace Frame
variable (D : Frame I E F) (V : Finset (Place k F)) (A : ℕ) (β : ℝ)

/-- A summand of the actual follow model bill. In particular a native bit
with *one* unclean partner does not automatically pay. -/
def payment (a : Axis) (v : V) (e : E) : ℕ :=
  let m := D.model V β a
  if v ∈ m.follow e then m.pole v (D.T.p e) else 0

theorem sum_payment [Fintype E] (a : Axis) : ∑ e, ∑ v : V, D.payment V β a v e = (D.model V β a).bill := by
  unfold Model.bill Model.totalLength payment
  apply sum_congr rfl; intro e _
  exact Fintype.sum_ite_mem _ _

/-- All-stay in *branch* convention (hence a pin- and place-specific signed
price in the original axis). There is no `site` or partner argument. -/
def history (v : V) (i : I) : ℝ := stayPrice v.1 (Active v.1 D.pool D.pin A β i) (D.pin i)

def deviation (v : V) (e : E) : ℝ :=
  let i := D.T.p e
  |(posted v.1 (Active v.1 D.pool D.pin A β i) (D.pin i) (D.site e) : ℝ) - D.history V A β v i|

/-- The comparison is pointwise. Usable dirty events cost the hub's full
mass even if it was the *other*, unmeasured side that got dirty. -/
theorem deviation_le (hβ : 0 ≤ β) (hhalf : β < 1/2) (v : V) (e : E) :
    D.deviation V A β v e ≤ 2*(spoiledMass D.T D.pool D.pin v.1 A β e : ℝ) +
      4*((D.payment V β .direct v e : ℝ) + D.payment V β .other v e) := by
  let i := D.T.p e
  let p := D.pin i
  let h := D.site e
  let a := native v.1 p
  let U := Active v.1 D.pool D.pin A β i
  let clean := NativeClean v.1 (tolerance v.1 β p) p
  change |(posted v.1 U p h : ℝ) - (stayPrice v.1 U p : ℝ)| ≤ _
  rw [← Int.cast_sub, ← Int.cast_abs, stay_discrepancy]
  by_cases he : U ∧ Follows v.1 (a.chart p) (a.chart h)
  · rw [if_pos he]; push_cast
    by_cases hc : clean (D.pin (D.T.q e)) ∧ clean (D.pin (D.T.r e))
    · have hnative : v.1.pole (a.chart p).x = depth v.1 p := native_pole v.1 p
      have hle : v.1.pole (a.chart p).y ≤ v.1.pole (a.chart p).x := by
        have hh := le_max_right (v.1.pole (a.chart p).x) (v.1.pole (a.chart p).y)
        change _ ≤ depth v.1 (a.chart p) at hh
        exact hh.trans_eq ((depth_chart v.1 a p).trans hnative.symm)
      have ht := small_floor he.1.positive hβ hhalf
      have hv : v ∈ (D.model V β a).follow e := mem_filter.mpr ⟨mem_univ _,hle,
        by change 2*tolerance v.1 β p < v.1.pole (a.chart p).x; rwa [hnative],hc.1,hc.2,he.2⟩
      have hd : D.payment V β a v e = depth v.1 p := by rw [payment,if_pos hv]; exact hnative
      have hcost : (mass v.1 p : ℝ) ≤ 2*(depth v.1 p : ℝ) := by exact_mod_cast mass_le v.1 p
      have hsum : (depth v.1 p : ℝ) ≤ (D.payment V β .direct v e : ℝ) + D.payment V β .other v e := by
        rw [← hd]; cases a <;> simp
      linarith only [hcost,hsum,Nat.cast_nonneg (α := ℝ) (spoiledMass D.T D.pool D.pin v.1 A β e)]
    · have hs : spoiledMass D.T D.pool D.pin v.1 A β e = mass v.1 p := by
        unfold spoiledMass; apply if_pos; exact ⟨he.1,not_and_or.mp hc⟩
      rw [hs]; exact le_add_of_nonneg_right (by positivity)
  · rw [if_neg he,Int.cast_zero]; positivity

section Sum
variable [Fintype E] [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

def twoBills : ℝ := ((D.model V β .direct).bill : ℝ) + (D.model V β .other).bill

theorem deviation_sum (hβ : 0 ≤ β) (hhalf : β < 1/2) :
    ∑ e, ∑ v : V, D.deviation V A β v e ≤ 8*(A:ℝ)*weight k D.pool D.pin + 4*D.twoBills V β := by
  have hs := sum_spoiledMass_le D.T D.pool D.pin D.within A β V
  rw [← sum_coe_sort, sum_comm] at hs
  have hsr : ∑ e, ∑ v : V, (spoiledMass D.T D.pool D.pin v.1 A β e : ℝ) ≤ 4*(A:ℝ)*weight k D.pool D.pin := by
    exact_mod_cast hs
  have hb (a : Axis) : ∑ e, ∑ v : V, (D.payment V β a v e : ℝ) = (D.model V β a).bill := by
    exact_mod_cast D.sum_payment V β a
  have hh := sum_le_sum (s := univ) fun e _ ↦ sum_le_sum (s := univ) fun v _ ↦ D.deviation_le V A β hβ hhalf v e
  simp only [sum_add_distrib, ← mul_sum, hb] at hh
  unfold twoBills; linarith only [hsr,hh]

end Sum
end Frame
end
end Audit104.FollowForce
