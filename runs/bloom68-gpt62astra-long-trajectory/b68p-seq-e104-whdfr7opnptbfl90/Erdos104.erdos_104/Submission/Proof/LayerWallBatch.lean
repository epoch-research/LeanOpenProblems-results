import Submission.Proof.LayerWallHits
import Submission.Proof.LayerWallRaw

/-!
# Common raw-coordinate walls for the two deterministic batches

`tickCost` is in half-ticks. With `d = 4 ⌊√N⌋`, the sample bill is
`2 deg A + d(2H+R)`, the target bill is `d(2H+R)`, and the local change
of velocity costs at most another `dR` on the *entire* union. There is no
claim here that `R = 0`, even for `F = k(X)` with a nonstandard clock.
-/

namespace Audit104.LayerWall
noncomputable section
open Audit104.Height Audit104.LocalDeriv Audit104.SpanWall Audit104.PoleLayer Module Finset
open scoped Classical
variable {I E V K W : Type*} {T : Table I E} (D : Model T V K) [Fintype V] [Field W]

/-- A wall in the requested position and velocity coordinates, containing all
sample rows AND all endpoints passing the LayerBatch threshold for this sample. -/
structure SampleWall (G : Finset E) (L N : ℕ) (τ : ℝ) (S : Finset I) (z w : I → W) (p : PlanePoly W) : Prop where
  ne_zero : p ≠ 0
  degree_le : p.totalDegree ≤ 2*wallDegree N
  sample : ∀ i ∈ S, atPoint p (z i) (w i) = 0
  capture : ∀ i ∈ T.ends, τ ≤ ((D.hitTicks G L i S).card : ℝ) → atPoint p (z i) (w i) = 0

/-- Distinct sites in `G` whose two *named* endpoints satisfy the two equations. -/
def onWalls (T : Table I E) (G : Finset E) (z w : I → W) (p q : PlanePoly W) : Finset E := G.filter fun e ↦
  atPoint p (z (T.q e)) (w (T.q e)) = 0 ∧ atPoint q (z (T.r e)) (w (T.r e)) = 0

/-- Both count statements use the very same samples and walls. In particular
positive hit density does not mean many pairs but few distinct sites. -/
def TwoWalls (G : Finset E) (L N : ℕ) (τ fraction : ℝ) (z w : I → W) : Prop :=
  ∃ S ⊆ T.ends, ∃ U ⊆ T.ends, S.card ≤ N ∧ U.card ≤ N ∧ ∃ p q : PlanePoly W,
    SampleWall D G L N τ S z w p ∧ SampleWall D G L N τ U z w q ∧
    fraction * G.card ≤ ((G.filter fun e ↦
      τ ≤ ((D.hitTicks G L (T.q e) S).card : ℝ) ∧ τ ≤ ((D.hitTicks G L (T.r e) U).card : ℝ)).card : ℝ) ∧
    fraction * G.card ≤ ((onWalls T G z w p q).card : ℝ)

/-- A sufficient threshold in original half-ticks, strictly exceeded. -/
def tickCost (N H R M : ℕ) : ℕ := 2*(2*M + wallDegree N * (4*H+3*R))

section Field
variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F] [Fintype ι]
  {t : F} {V : Finset (Place k F)} (D : Model T V K)

/-- Interpolate before choosing any target. One scalar chart works over the
whole physical endpoint pool and place list, for *every* sample. -/
theorem sample_walls (b : Basis ι (RatFunc k) F) {A : Div k F} (hb : ∀ j, b j ∈ SpanWall.L A)
    (ht : Transcendental k t) (G : Finset E) (y : I → F) (sp : SpareOn D G y) {L N H : ℕ}
    (hy : ∀ i ∈ T.ends, height k (y i) ≤ H) {τ : ℝ}
    (high : (tickCost N H (jetLossDiv ht 1).degree A.degree : ℝ) < τ) :
    ∀ S ⊆ T.ends, S.card ≤ N → ∃ p : PlanePoly F,
      SampleWall D G L N τ S y (fun i ↦ paramDeriv k ht (y i)) p := by
  obtain ⟨c,hn,hi,hh,hc⟩ := exists_common_chart (k := k) (T.ends.image y) V
  let f (i : I) := (y i-algebraMap k F c)⁻¹
  have hf (i) (h : i ∈ T.ends) (v : V) : f i ∈ v.1.integers :=
    v.1.mem_integers_iff_ord_nonneg.mpr (hi _ (mem_image_of_mem y h) _ v.2)
  have sp' : SpareOn D G f := by
    intro e he l hp
    exact (sp e he l hp).trans_eq (hc _ (mem_image_of_mem y (T.q_end e)) _ (mem_image_of_mem y (T.r_end e)) l.1.1).symm
  let R := (jetLossDiv ht 1).degree
  have hpt (i) (h : i ∈ T.ends) : (pointDiv k (f i) (paramDeriv k ht (f i))).degree ≤ 2*H + R := by
    have hht : height k (f i) ≤ H := (hh _ (mem_image_of_mem y h)).trans_le (hy i h)
    simpa only [jet,div_one] using (degree_pointDiv_jet ht (a := 1) one_ne_zero (f i)).trans
      (add_le_add (Nat.mul_le_mul_left 2 hht) le_rfl)
  intro S hS hs
  have hnum : Fintype.card S ≤ N := (Fintype.card_coe S).trans_le hs
  obtain ⟨C,p,hC,hp,hz⟩ := interpolate b hb (fun j : S ↦ f j) (fun j : S ↦ paramDeriv k ht (f j)) hnum
    (fun j ↦ hpt j (hS j.2))
  let : Infinite F := Infinite.of_injective _ (algebraMap k F).injective
  refine ⟨raw (wallDegree N) (algebraMap k F c) p, raw_ne _ hp.ne_zero hp.degree_le, raw_degree _ hp.degree_le,?_,?_⟩
  · intro i hi
    apply raw_jet_zero _ hp.degree_le c _ (hn _ (mem_image_of_mem y (hS hi)))
    exact hz ⟨i,hi⟩
  · intro i hi hticks
    apply raw_jet_zero _ hp.degree_le c _ (hn _ (mem_image_of_mem y hi))
    apply force_batch D sp' hf ht hp hS (fun j hj ↦ hz ⟨j,hj⟩) i hi
    have hcost : 2*(C.degree + wallDegree N*(pointDiv k (f i) (paramDeriv k ht (f i))).degree + wallDegree N*R) ≤
        tickCost N H R A.degree := by
      apply Nat.mul_le_mul_left 2
      calc
        _ ≤ 2*A.degree + wallDegree N*(2*H+R) + wallDegree N*(2*H+R) + wallDegree N*R :=
          Nat.add_le_add_right (Nat.add_le_add hC (Nat.mul_le_mul_left _ (hpt i hi))) _
        _ = _ := by ring
    exact hcost.trans_lt (Nat.cast_lt.mp (high.trans_le hticks))

/-- The exact load/cap and cardinality interface of `Model.two_batches`, plus
the spare order, scalar heights and strict interpolation threshold. -/
theorem two_batch_walls [Fintype E] (b : Basis ι (RatFunc k) F) {A : Div k F} (hb : ∀ j, b j ∈ SpanWall.L A)
    (ht : Transcendental k t) (G : Finset E) (y : I → F) (sp : SpareOn D G y) {L N n H : ℕ}
    (hL : 0 < L) (hN : 0 < N) (hNn : N ≤ n) (hn : T.ends.card ≤ n) {a C J : ℝ}
    (ha : 0 ≤ a) (hC : 0 < C) (hJ : 0 < J) (hc : D.HeightCaps (C*J))
    (hm : ∀ i, (T.incident G i).Nonempty → a*n*J ≤ (∑ l ∈ D.layers, (D.neighbors G L l i).card : ℕ))
    (hy : ∀ i ∈ T.ends, height k (y i) ≤ H)
    (high : (tickCost N H (jetLossDiv ht 1).degree A.degree : ℝ) < a*N*J/(4*L)) :
    TwoWalls D G L N (a*N*J/(4*L)) ((a/(16*L*C))^2) y (fun i ↦ paramDeriv k ht (y i)) := by
  obtain ⟨S,hS,U,hU,hs,hu,hcount⟩ := D.two_batches G hL hN hNn hn ha hC hJ hc hm
  have make := sample_walls D b hb ht G y sp (L := L) hy high
  obtain ⟨p,hp⟩ := make S hS hs
  obtain ⟨q,hq⟩ := make U hU hu
  refine ⟨S,hS,U,hU,hs,hu,p,q,hp,hq,hcount,hcount.trans (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro e he
  obtain ⟨he,hl,hr⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,hp.capture _ (T.q_end e) hl,hq.capture _ (T.r_end e) hr⟩

end Field
end
end Audit104.LayerWall
