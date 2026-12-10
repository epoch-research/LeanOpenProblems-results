import Submission.Proof.LayerWallBatch

/-! # Clients of the actual scalar and clean-follow models -/

namespace Audit104.LayerWall
noncomputable section
open Audit104.Height Audit104.LocalDeriv Audit104.SpanWall Audit104.PoleLayer Module Finset
open scoped Classical
variable {k F I E ι : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F] [Fintype ι] [Fintype E]
  {t : F} (T : Table I E) (V : Finset (Place k F))

section Scalar
variable (x y : I → F) (sep : Set.InjOn y ↑T.ends) (order : V → E → I → ℤ) (follow : E → Finset V)
  (hmix : ∀ e v, v ∈ follow e → T.Mixed order v e)
  (hfollow : ∀ e v, v ∈ follow e → v.1.pole (x (T.p e)) ≤ v.1.contact (y (T.q e)) (y (T.r e)))
local notation "M" => HeightClient.scalarModel T V x y sep order follow hmix hfollow

/-- The model may have weak follows elsewhere. It is only on *paid* incidences
in this graph that contact must cover `pole + 1`. Capacities are obtained from
the individual scalar heights. -/
theorem scalar_two_walls (b : Basis ι (RatFunc k) F) {A : Div k F} (hb : ∀ j, b j ∈ SpanWall.L A)
    (ht : Transcendental k t) (G : Finset E)
    (extra : ∀ e ∈ G, ∀ l : V × ℕ, (M).Pays l e → l.1.1.pole (x (T.p e)) + 1 ≤ l.1.1.contact (y (T.q e)) (y (T.r e)))
    {L N n H : ℕ} (hL : 0 < L) (hN : 0 < N) (hNn : N ≤ n) (hn : T.ends.card ≤ n)
    {a C J : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (hJ : 0 < J)
    (hx : ∀ i ∈ T.hubs, (height k (x i) : ℝ) ≤ C*J) (hy : ∀ i ∈ T.ends, height k (y i) ≤ H) (hHJ : (H : ℝ) ≤ C*J)
    (hm : ∀ i, (T.incident G i).Nonempty → a*n*J ≤ (∑ l ∈ (M).layers, ((M).neighbors G L l i).card : ℕ))
    (high : (tickCost N H (jetLossDiv ht 1).degree A.degree : ℝ) < a*N*J/(4*L)) :
    TwoWalls M G L N (a*N*J/(4*L)) ((a/(16*L*C))^2) y (fun i ↦ paramDeriv k ht (y i)) :=
  two_batch_walls M b hb ht G y extra hL hN hNn hn ha hC hJ
    (HeightClient.layerCaps _ _ _ _ _ _ _ _ _ hx (fun i hi ↦ (Nat.cast_le.mpr (hy i hi)).trans hHJ)) hm hy high
end Scalar

section Follow
variable (pin : I → FollowLocal.Point F) (site : E → FollowLocal.Point F) (tol : V → E → ℕ)
  (bars : FollowLocal.Bars T pin site) (sep : Set.InjOn (fun i ↦ (pin i).y) ↑T.ends)
local notation "M" => FollowLocal.followModel T V pin site tol bars sep

/-- Entry on a clean direct-axis follow table. In particular neither a bound
on the degree of the derivative denominator nor a separate jet incidence,
strong-contact, or jet-height hypothesis is required. -/
theorem follow_two_walls (b : Basis ι (RatFunc k) F) {A : Div k F} (hb : ∀ j, b j ∈ SpanWall.L A)
    (ht : Transcendental k t) (G : Finset E) {L N n H : ℕ}
    (hL : 0 < L) (hN : 0 < N) (hNn : N ≤ n) (hn : T.ends.card ≤ n) {a C J : ℝ}
    (ha : 0 ≤ a) (hC : 0 < C) (hJ : 0 < J)
    (hx : ∀ i ∈ T.hubs, (height k (pin i).x : ℝ) ≤ C*J)
    (hy : ∀ i ∈ T.ends, height k (pin i).y ≤ H) (hHJ : (H : ℝ) ≤ C*J)
    (hm : ∀ i, (T.incident G i).Nonempty → a*n*J ≤ (∑ l ∈ (M).layers, ((M).neighbors G L l i).card : ℕ))
    (high : (tickCost N H (jetLossDiv ht 1).degree A.degree : ℝ) < a*N*J/(4*L)) :
    TwoWalls M G L N (a*N*J/(4*L)) ((a/(16*L*C))^2) (fun i ↦ (pin i).y) (fun i ↦ paramDeriv k ht (pin i).y) :=
  two_batch_walls M b hb ht G _ (followModel_spare T V pin site tol bars sep G) hL hN hNn hn ha hC hJ
    (FollowLocal.followModel_caps T V pin site tol bars sep hx (fun i hi ↦ (Nat.cast_le.mpr (hy i hi)).trans hHJ)) hm hy high
end Follow

/-- Explicit square-root-sized tick price, without asymptotic notation. -/
theorem tickCost_eq (N H R M : ℕ) : tickCost N H R M = 4*M + 32*N.sqrt*H + 24*N.sqrt*R := by
  unfold tickCost wallDegree; ring

/-- In particular `32√N (H+R+deg A)` suffices for positive sample budgets. -/
theorem tickCost_le {N : ℕ} (hN : 0 < N) (H R M : ℕ) : tickCost N H R M ≤ 32*N.sqrt*(H+R+M) := by
  have h : 1 ≤ N.sqrt := Nat.sqrt_pos.mpr hN
  have hm := Nat.mul_le_mul_right M h
  rw [one_mul] at hm
  rw [tickCost_eq]; nlinarith only [hm, Nat.zero_le (N.sqrt*M), Nat.zero_le (N.sqrt*R)]

end
end Audit104.LayerWall
