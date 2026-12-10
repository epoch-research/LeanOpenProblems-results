import Submission.Erdos713.ChooseOrders
import Submission.Erdos713.NearBlowLift

/-! # Transferring the obstruction from the graph to its approximate incidence quotient -/
namespace Erdos713.BoolNet
open SimpleGraph Finset Filter
open scoped Classical

/-- Fixed constant for the finite bag lifting construction. -/
noncomputable def liftMin (k : ℕ) : ℕ := Classical.choose (E713.Pattern.nearBlowLift.{0,0} test k)

lemma liftMin_pos (k : ℕ) : 0 < liftMin k := (Classical.choose_spec (E713.Pattern.nearBlowLift.{0,0} test k)).1

/-- An induced positive-min-degree base of an approximate blow-up obeys the projective identity.
There is no claim of literal planarity here: the identity just excludes one specified configuration.
-/
lemma no_failure_core {I U : Type} [Fintype I] [Nonempty U] {Q : SimpleGraph I} {G : SimpleGraph U}
    {k t : ℕ} (ht : liftMin k ≤ t) (hfr : (test.graph k t).Free G) (C : I → Finset U)
    (sep : ∀ ⦃i j x⦄, x∈C i → x∈C j → i=j)
    (size : ∀ i, t ≤ (C i).card + t/liftMin k)
    (miss : ∀ i j, Q.Adj i j → (((C i) ×ˢ (C j)).filter (fun z ↦ ¬ G.Adj z.1 z.2)).card ≤ (t/liftMin k)^2)
    (W : Finset I) (hd : ∀ i : W, liftMin k ≤ Dg (Q.induce (W:Set I)) i) :
    ¬HasStrongFailure (Q.induce (W:Set I)) := by
  intro hf
  let Q' := Q.induce (W:Set I)
  apply hfr
  apply (Classical.choose_spec (E713.Pattern.nearBlowLift.{0,0} test k)).2 t ht Q' G (C ∘ Subtype.val)
  · intro i j x hi hj
    exact Subtype.ext (sep hi hj)
  · intro i; exact size i
  · intro i j hij; exact miss i j hij
  · intro i
    apply (hd i).trans_eq
    apply congrArg Finset.card
    ext x; simp only [N,mem_neighborFinset,mem_filter,mem_univ,true_and]; rfl
  · exact (occurs_iff_strong Q').mpr hf

/-- Convenient integer-room inequalities for the lift: every error here is relative to the
fixed constant `K`, while `t` is chosen later to be a multiple of `K`. -/
lemma room_of_real {s t k : ℕ} (hk : 0<k) (hkt : k ∣ t) (h : (1-1/(k:ℝ)) * t ≤ (s:ℝ)) :
    t ≤ s+t/k := by
  have hke : (t / k : ℕ) * k = t := Nat.div_mul_cancel hkt
  have hr : ((t/k:ℕ):ℝ)*(k:ℝ)=t := by exact_mod_cast hke
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  apply le_of_mul_le_mul_right (a:=(k:ℝ)) _ hk'
  field_simp at h
  nlinarith

lemma missing_of_real {s t k : ℕ} (hk : 0<k) (hkt : k ∣ t) (h : (s:ℝ) ≤ (1/(k:ℝ)^2) * (t:ℝ)^2) :
    s ≤ (t/k)^2 := by
  have hr : ((t/k:ℕ):ℝ)*(k:ℝ)=t := by exact_mod_cast Nat.div_mul_cancel hkt
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  rw [← hr] at h
  field_simp at h
  nlinarith [sq_nonneg ((t/k:ℕ):ℝ)]
end Erdos713.BoolNet
