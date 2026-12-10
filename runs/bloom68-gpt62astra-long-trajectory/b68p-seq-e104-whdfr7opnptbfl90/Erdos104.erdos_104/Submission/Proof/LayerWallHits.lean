import Submission.Proof.LayerWallScaled
import Submission.Proof.LayerBatch
import Submission.Proof.FollowLocalClient

/-! # The spare digit on the actual neighbors of a half-tick -/

namespace Audit104.LayerWall
noncomputable section
open Audit104.Height Audit104.LocalDeriv Audit104.SpanWall Audit104.PoleLayer Finset
open scoped Classical
variable {k F I E K : Type*} [Field k] [Field F] [Algebra k F]
  {T : Table I E} {V : Finset (Place k F)} (D : Model T V K)

/-- Only the actual paid incidences of `G` need the extra order. -/
def SpareOn (G : Finset E) (y : I → F) : Prop := ∀ e ∈ G, ∀ l : V × ℕ, D.Pays l e →
  D.pole l.1 (T.p e) + 1 ≤ l.1.1.contact (y (T.q e)) (y (T.r e))

/-- Reading the stronger inequality from the edge that produced this neighbor,
rather than asking `label_spec` (which only certifies the unshifted tick). -/
theorem neighbor_spare {G : Finset E} {L : ℕ} {y : I → F} (sp : SpareOn D G y)
    {l : V × ℕ} {i j : I} (hj : j ∈ D.neighbors G L l i) :
    l.2/2+1+1 ≤ l.1.1.contact (y i) (y j) := by
  simp only [Model.neighbors, mem_image, mem_filter, Table.incident, Model.smallLayers] at hj
  obtain ⟨e,⟨⟨he,hi⟩,_,hp,_⟩,rfl⟩ := hj
  have hc := sp e he l hp
  have ht := hp.2.2
  rcases hi with hi | hi
  · subst i
    simp [Table.partner]; omega
  · subst i
    simp only [Table.partner, if_neg (T.qr_ne e)]
    rw [Place.contact_comm]; omega

/-- The FollowLocal nominations do have a spare order on every paid incidence,
even at the smallest positive pole. `multiple` has a truncated subtraction, so
one must use positivity of the pole (from `Pays`). -/
theorem followModel_spare (T : Table I E) (V : Finset (Place k F)) (pin : I → FollowLocal.Point F)
    (site : E → FollowLocal.Point F) (tol : V → E → ℕ) (bars : FollowLocal.Bars T pin site)
    (sep : Set.InjOn (fun i ↦ (pin i).y) ↑T.ends) (G : Finset E) :
    SpareOn (FollowLocal.followModel T V pin site tol bars sep) G (fun i ↦ (pin i).y) := by
  intro e _ l hp
  have h := (FollowLocal.followPlaces_bill T V pin site tol bars sep e l.1 hp.1).multiple
  have ht := hp.2.2
  change l.2 < 2*l.1.1.pole (pin (T.p e)).x at ht
  change l.1.1.pole (pin (T.p e)).x + 1 ≤ l.1.1.contact (pin (T.q e)).y (pin (T.r e)).y
  omega

variable [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] {t : F}

/-- Apply the union test directly to the `LayerBatch` hit count (no conversion
to jetHitTicks, no additional choice shared between different places). -/
theorem force_batch {G : Finset E} {L : ℕ} {f : I → F} (sp : SpareOn D G f)
    (hf : ∀ i ∈ T.ends, ∀ v : V, f i ∈ v.1.integers) (ht : Transcendental k t)
    {C : Div k F} {d : ℕ} {p : PlanePoly F} (hp : IsWall C d p) {S : Finset I} (hS : S ⊆ T.ends)
    (hz : ∀ i ∈ S, atPoint p (f i) (paramDeriv k ht (f i)) = 0) (i : I) (hi : i ∈ T.ends)
    (bill : 2*(C.degree + d*(pointDiv k (f i) (paramDeriv k ht (f i))).degree + d*(jetLossDiv ht 1).degree) <
      (D.hitTicks G L i S).card) : atPoint p (f i) (paramDeriv k ht (f i)) = 0 := by
  unfold Model.hitTicks at bill
  rw [D.count_ticks] at bill
  apply force_scaled_ticks hp ht (X := fun j : S ↦ f j) (fun j ↦ hz j j.2) (f i) V _ _ bill
  intro v u hu
  obtain ⟨j,hj⟩ := (mem_filter.mp hu).2
  obtain ⟨hne,hj⟩ := mem_inter.mp hj
  have hd := neighbor_spare D sp hne
  have h₁ := hf i hi v
  have h₂ := hf j (hS hj) v
  refine ⟨⟨j,hj⟩,h₁,h₂,?_⟩
  rcases eq_or_ne (f i) (f j) with he | he
  · exact Or.inl (sub_eq_zero.mpr he)
  · have hc := v.1.cast_contact_of_integral he (v.1.mem_integers_iff_ord_nonneg.mp h₁)
      (v.1.mem_integers_iff_ord_nonneg.mp h₂)
    change u/2+1+1 ≤ v.1.contact (f i) (f j) at hd
    apply Or.inr; dsimp only; omega

end
end Audit104.LayerWall
