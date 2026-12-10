import Submission.Proof.FollowForceFrame

/-! # Restricting the checked whole-curve `table_binary_estimate_all` to one side -/
namespace Audit104.FollowForce.Frame
open Audit104.Height Audit104.PoleLayer Audit104.FollowLocal Finset
open scoped Classical
noncomputable section
variable {k F I E : Type*} [Field k] [Field F] [Algebra k F] (D : Frame I E F)

private theorem side_data (e : E) (a : Side) :
    let ij := sideKey D.T (e,a)
    ij.1 ∈ D.pool ∧ ij.2 ∈ D.pool ∧ Bar (D.pin ij.1) (D.site e) ∧ Bar (D.pin ij.2) (D.site e) := by
  cases a
  · exact ⟨D.p_in e,D.q_in e,D.bars.hub e,D.bars.left e⟩
  · exact ⟨D.p_in e,D.r_in e,D.bars.hub e,D.bars.right e⟩
  · exact ⟨D.q_in e,D.r_in e,D.bars.left e,D.bars.right e⟩

theorem turn_off {V : Finset (Place k F)} (hV : D.Supports V) {v : Place k F} (hv : v ∉ V) (e : E) :
    turn v (D.pin (D.T.p e)) (D.pin (D.T.q e)) (D.site e) = 0 := by
  have h := turn_bound v (D.bars.hub e) (D.bars.left e)
  simpa [hV v hv _ (D.p_in e), hV v hv _ (D.q_in e)] using h

variable [Fintype E] [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- A parent-table mixed count suffices here. The hereditary version is only
needed in the final layer client. No finite list of exceptional places is an input. -/
theorem binary_pq {V : Finset (Place k F)} (hV : D.Supports V) {A M : ℕ} {β : ℝ}
    (hA : 0 < A) (hAn : A ≤ D.n) (hβ : 0 < β) (hhalf : β < 1/2)
    (mix : ∀ v : Place k F, (mixedSites D.T D.pin D.site v).card ≤ M) :
    ∑ e, ∑ v : V, edgeError v.1 D.pool D.pin A β (D.T.p e) (D.T.q e) (D.site e) ≤
      (8*β*D.n + 24*(A:ℝ) + 18*M*D.n/(β*(A:ℝ)^2))*weight k D.pool D.pin := by
  let err (v : Place k F) (e : E) (a : Side) := edgeError v D.pool D.pin A β
    (sideKey D.T (e,a)).1 (sideKey D.T (e,a)).2 (D.site e)
  have h := table_binary_estimate_all D.T D.pool D.pin D.site D.within D.sep D.bars A β hA hAn hβ hhalf M mix
  change ∑ᶠ v : Place k F, ∑ e, ∑ a, err v e a ≤ _ at h
  have hn (v e a) : 0 ≤ err v e a := by
    unfold err edgeError FollowLocal.residual; positivity
  have hs : Function.support (fun v : Place k F ↦ ∑ e, ∑ a, err v e a) ⊆ ↑V := by
    intro v hv; by_contra hout
    apply hv; apply sum_eq_zero; intro e _; apply sum_eq_zero; intro a _
    let ij := sideKey D.T (e,a)
    obtain ⟨hl,hr,bl,br⟩ := D.side_data e a
    have hl' : depth v (D.pin ij.1) = 0 := hV v hout _ hl
    have hr' : depth v (D.pin ij.2) = 0 := hV v hout _ hr
    have hh := residual_dirty v (Active v D.pool D.pin A β ij.1) (Active v D.pool D.pin A β ij.2)
      bl br (show depth v (D.pin ij.2) ≤ depth v (D.pin ij.1) by rw [hl',hr'])
    change FollowLocal.residual v _ _ (D.pin ij.1) (D.pin ij.2) _ ≤ 6*(depth v (D.pin ij.1) : ℤ) at hh
    rw [hl',Nat.cast_zero,mul_zero] at hh
    exact le_antisymm (Int.cast_nonpos.mpr hh) (hn v e a)
  rw [finsum_eq_sum_of_support_subset _ hs, ← sum_coe_sort V (fun v ↦ ∑ e, ∑ a, err v e a)] at h
  change ∑ e, ∑ v : V, err v.1 e .pq ≤ _
  rw [sum_comm]; apply le_trans _ h
  apply sum_le_sum; intro v _; apply sum_le_sum; intro e _
  exact single_le_sum (f := err v.1 e) (fun a _ ↦ hn v.1 e a) (mem_univ Side.pq)

end
end Audit104.FollowForce.Frame
