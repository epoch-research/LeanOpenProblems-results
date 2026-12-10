import Submission.Proof.FollowLocal
import Submission.Proof.HeightClient

/-!
# Discharging the two local geometric fields of `HeightClient.scalarModel`

Use one fixed choice of axes throughout this model. The eligible set may be
restricted further; here we take *all* clean direct-native follows on the given
finite list. We do not infer a lower bound on their total weight.
-/

namespace Audit104.FollowLocal
open Audit104.Height Audit104.PoleLayer Finset
open scoped Classical
noncomputable section
variable {k F I E : Type*} [Field k] [Field F] [Algebra k F]
variable (T : Table I E) (V : Finset (Place k F)) (pin : I → Point F) (site : E → Point F)

structure Bars : Prop where
  hub : ∀ e, Bar (pin (T.p e)) (site e)
  left : ∀ e, Bar (pin (T.q e)) (site e)
  right : ∀ e, Bar (pin (T.r e)) (site e)

def spokeOrder (v : V) (e : E) (i : I) : ℤ := v.1.ord (spoke (pin i) (site e))

variable (tol : V → E → ℕ)

def eligible (v : V) (e : E) : Prop :=
  v.1.pole (pin (T.p e)).y ≤ v.1.pole (pin (T.p e)).x ∧ 2*tol v e < v.1.pole (pin (T.p e)).x ∧
  Clean v.1 (tol v e) (pin (T.p e)) (pin (T.q e)) ∧ Clean v.1 (tol v e) (pin (T.p e)) (pin (T.r e)) ∧
  Follows v.1 (pin (T.p e)) (site e)

def followPlaces (e : E) : Finset V := univ.filter fun v ↦ eligible T V pin site tol v e

variable (bars : Bars T pin site) (sep : Set.InjOn (fun i ↦ (pin i).y) ↑T.ends)

include bars in
theorem followPlaces_mixed (e : E) (v : V) (hv : v ∈ followPlaces T V pin site tol e) :
    T.Mixed (spokeOrder V pin site) v e := by
  obtain ⟨_, ht, cq, _, hf⟩ := (mem_filter.mp hv).2
  obtain ⟨hp,hq,_⟩ := follow_orders v.1 (bars.hub e) (bars.left e) cq (by omega) hf
  rintro ⟨he, _⟩; unfold spokeOrder at he
  have := cq.opposite; omega

include bars sep in
theorem followPlaces_bill (e : E) (v : V) (hv : v ∈ followPlaces T V pin site tol e) :
    FollowBill v.1 (tol v e) (pin (T.p e)) (pin (T.q e)) (pin (T.r e)) (site e) := by
  obtain ⟨_, ht, cq, cr, hf⟩ := (mem_filter.mp hv).2
  exact follow_bill v.1 (bars.hub e) (bars.left e) (bars.right e) cq cr (by omega) hf
    fun he ↦ T.qr_ne e (sep (T.q_end e) (T.r_end e) he)

/-- This is the existing scalar model, not a valuation-free model populated with
hypothetical orders or a posited contact inequality. -/
def followModel : Model T V (Set F) :=
  HeightClient.scalarModel T V (fun i ↦ (pin i).x) (fun i ↦ (pin i).y) sep
    (spokeOrder V pin site) (followPlaces T V pin site tol) (followPlaces_mixed T V pin site tol bars)
    fun e v hv ↦ (followPlaces_bill T V pin site tol bars sep e v hv).multiple.trans (Nat.sub_le ..)

theorem followModel_caps [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] [FunctionField k F] {H : ℝ}
    (hx : ∀ i ∈ T.hubs, (height k (pin i).x : ℝ) ≤ H) (hy : ∀ i ∈ T.ends, (height k (pin i).y : ℝ) ≤ H) :
    (followModel T V pin site tol bars sep).HeightCaps H :=
  HeightClient.layerCaps _ _ _ _ _ _ _ _ _ hx hy

end
end Audit104.FollowLocal
