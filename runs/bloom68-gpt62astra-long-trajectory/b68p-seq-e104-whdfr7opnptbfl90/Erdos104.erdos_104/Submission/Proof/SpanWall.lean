import Submission.Proof.SpanWallDenominator

/-!
# Elementary moving plane wall

Public entry point. `moving_plane_wall` produces **one** polynomial over the
function field, before any nonsampled points, places, or hit intervals have
been specified. `moving_jet_wall` uses only scalar reduction keys of the first
coordinate; it computes the loss for a fixed derivative denominator.

The hit data below are finite sets of half-ticks allocated to each sampled
row. We filter by the actual Height keys and take a union before taking a card.
Thus the right sides are twice lengths, not multiplicity-counted partner bills.
-/

namespace Audit104.SpanWall
noncomputable section
open Audit104.Height LocalDeriv Module
open scoped Classical
variable {k F I ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype I]

/-- Union of actual integral plane hits on allocated half-ticks. -/
def planeHitTicks (X Y : I → F) (x y : F) (P : Place k F) (alloc : I → Finset ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun i ↦ (alloc i).filter fun j ↦
    x ∈ P.integers ∧ y ∈ P.integers ∧ X i ∈ P.integers ∧ Y i ∈ P.integers ∧
    P.classKey (j/2+1) x = P.classKey (j/2+1) (X i) ∧ P.classKey (j/2+1) y = P.classKey (j/2+1) (Y i)

variable [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] [Fintype ι]

/-- `D = 4 ⌊√N⌋`. All sampled points lie on the wall, as does *every* point of
hit length greater than the actual coefficient degree plus `D` times its plane
height. For targets also of height ≤ `H`, `2 deg A + 2 D H` suffices in length
units. `basisDiv` supplies an effective `A` for any finite function-field basis. -/
theorem moving_plane_wall (b : Basis ι (RatFunc k) F) {A : Div k F} (hb : ∀ i, b i ∈ L A)
    (X Y : I → F) {N H : ℕ} (hN : Fintype.card I ≤ N) (hH : ∀ i, (pointDiv k (X i) (Y i)).degree ≤ H) :
    ∃ (C : Div k F) (p : PlanePoly F),
      C.degree ≤ 2*A.degree + wallDegree N * H ∧ IsWall C (wallDegree N) p ∧
      (∀ i, atPoint p (X i) (Y i) = 0) ∧
      ∀ (x y : F) (S : Finset (Place k F)) (alloc : Place k F → I → Finset ℕ),
        2*(C.degree + wallDegree N * (pointDiv k x y).degree) <
          ∑ P ∈ S, (planeHitTicks X Y x y P (alloc P)).card → atPoint p x y = 0 := by
  obtain ⟨C,p,hC,hp,hz⟩ := interpolate b hb X Y hN hH
  refine ⟨C,p,hC,hp,hz,fun x y S alloc h ↦ force_of_plane_hits hp hz x y S _ ?_ h⟩
  intro P _ j hj
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hj
  exact ⟨i,(Finset.mem_filter.mp hi).2⟩

/-- A scalar first-coordinate hit with an optional prepaid precision margin.
Jet integrality is tested at the witness, not postulated on the whole curve. -/
def jetHitTicks {t : F} (ht : Transcendental k t) (a : F) (X : I → F) (x : F) (P : Place k F)
    (spare : ℕ) (alloc : I → Finset ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun i ↦ (alloc i).filter fun j ↦
    x ∈ P.integers ∧ jet ht a x ∈ P.integers ∧ X i ∈ P.integers ∧ jet ht a (X i) ∈ P.integers ∧
    P.classKey (j/2+1+spare) x = P.classKey (j/2+1+spare) (X i)

/-- Same wall for sampled and forced first jets, with a place-by-place computed
correction. One may use `sum_jetLoss_le_base` for a fiber bill. With a spare digit
at a place where `a dₓt` is a unit, the correction vanishes (`jetLoss_one_spare`). -/
theorem moving_jet_wall (b : Basis ι (RatFunc k) F) {A : Div k F} (hb : ∀ i, b i ∈ L A)
    {t : F} (ht : Transcendental k t) {a : F} (ha : a ≠ 0) (X : I → F) {N H : ℕ}
    (hN : Fintype.card I ≤ N) (hH : ∀ i, (pointDiv k (X i) (jet ht a (X i))).degree ≤ H) :
    ∃ (C : Div k F) (p : PlanePoly F),
      C.degree ≤ 2*A.degree + wallDegree N * H ∧ IsWall C (wallDegree N) p ∧
      (∀ i, atPoint p (X i) (jet ht a (X i)) = 0) ∧
      ∀ (x : F) (S : Finset (Place k F)) (spare : ℕ) (alloc : Place k F → I → Finset ℕ),
        2*(C.degree + wallDegree N * (pointDiv k x (jet ht a x)).degree + ∑ P ∈ S, jetLoss P t a spare) <
          ∑ P ∈ S, (jetHitTicks ht a X x P spare (alloc P)).card → atPoint p x (jet ht a x) = 0 := by
  obtain ⟨C,p,hC,hp,hz⟩ := interpolate b hb X (fun i ↦ jet ht a (X i)) hN hH
  refine ⟨C,p,hC,hp,hz,fun x S spare alloc h ↦ force_of_scalar_jet_hits hp ht ha hz x S _ spare ?_ h⟩
  intro P _ j hj
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hj
  exact ⟨i,(Finset.mem_filter.mp hi).2⟩

/-- One-spare-digit corollary requiring only scalar input heights. `R` is the
degree of the *proved finitely supported* global denominator divisor, independent
of the sample, target, place list and allocations. In particular the place bill
is not `R` times the number of witnesses. -/
theorem scalar_height_jet_wall (b : Basis ι (RatFunc k) F) {A : Div k F} (hb : ∀ i, b i ∈ L A)
    {t : F} (ht : Transcendental k t) {a : F} (ha : a ≠ 0) (X : I → F) {N H : ℕ}
    (hN : Fintype.card I ≤ N) (hH : ∀ i, height k (X i) ≤ H) :
    let R := (jetLossDiv ht a).degree
    ∃ (C : Div k F) (p : PlanePoly F),
      C.degree ≤ 2*A.degree + wallDegree N * (2*H + R) ∧ IsWall C (wallDegree N) p ∧
      (∀ i, atPoint p (X i) (jet ht a (X i)) = 0) ∧
      ∀ (x : F) (S : Finset (Place k F)) (alloc : Place k F → I → Finset ℕ),
        2*(C.degree + wallDegree N * (2*height k x + R) + R) <
          ∑ P ∈ S, (jetHitTicks ht a X x P 1 (alloc P)).card → atPoint p x (jet ht a x) = 0 := by
  dsimp only
  obtain ⟨C,p,hC,hp,hz,hforce⟩ := moving_jet_wall b hb ht ha X hN (fun i ↦
    (degree_pointDiv_jet ht ha (X i)).trans (add_le_add (Nat.mul_le_mul_left 2 (hH i)) le_rfl))
  refine ⟨C,p,hC,hp,hz,fun x S alloc h ↦ hforce x S 1 alloc (lt_of_le_of_lt ?_ h)⟩
  exact Nat.mul_le_mul_left _ (add_le_add (add_le_add le_rfl (Nat.mul_le_mul_left _ (degree_pointDiv_jet ht ha x)))
    (sum_le_degree (jetLossDiv ht a) S))

end
end Audit104.SpanWall
