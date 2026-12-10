import Submission.Proof.BillWallsLayer

/-! # Two field walls on one restriction of the original nominations -/
namespace BillWalls
noncomputable section
open Audit104 Audit104.LayerWall Audit104.FollowForce Audit104.FollowLocal Audit104.PoleLayer
open Audit104.SpanWall Audit104.LocalDeriv Audit104.Height Finset Module
open scoped Classical
variable {F I E ι : Type*} [Field F]

/-- Both equations on *each* site of `S`. The first variable is position,
the second is velocity. The two polynomials need not be distinct. -/
def Carries (T : Table I E) (S : Finset E) (d : ℕ) (z w : I → F) :=
  ∃ p q : PlanePoly F, p ≠ 0 ∧ q ≠ 0 ∧ p.totalDegree ≤ d ∧ q.totalDegree ≤ d ∧
    ∀ e ∈ S, atPoint p (z (T.q e)) (w (T.q e)) = 0 ∧ atPoint q (z (T.r e)) (w (T.r e)) = 0

/-- The native axis names the polar hub coordinate. The opposite endpoints
are interpolated in the *other* coordinate of that one common chart. -/
def ordinate (D : Frame I E F) (ax : Axis) (i : I) := (ax.chart (D.pin i)).y

@[simp] theorem nominated_pin (D : Frame I E F) (r : Hub) : (D.nominate r).pin = D.pin := by cases r <;> rfl

variable [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F]
  [Fintype E] {P : Prices} {D : Frame I E F} {n : ℕ} {J : ℝ} {r : Hub} {ax : Axis} {G : Finset E}

abbrev velocity (D : Frame I E F) (ax : Axis) := fun i ↦ clockDeriv ℂ F (ordinate D ax i)

namespace Core
variable (c : Core P D n J r ax G)
include c

private theorem heights : let W := D.nominate r
    (∀ i ∈ W.T.hubs, (height ℂ (ax.chart (W.pin i)).x:ℝ) ≤ P.C*J) ∧
    (∀ i ∈ W.T.ends, (height ℂ (ax.chart (W.pin i)).y:ℝ) ≤ P.C*J) := by
  have h := D.nominate_caps r c.cap
  exact ⟨fun i hi ↦ h i ((D.nominate r).within (mem_union_left _ hi)) ax,
    fun i hi ↦ by simpa using h i ((D.nominate r).within (mem_union_right _ hi)) ax.flip⟩

/-- Exact split price: useful if one can bound clock loss separately from
basis poles. The basis is over the displayed clock's rational subfield. -/
theorem two_walls [Fintype ι] (b : Basis ι (RatFunc ℂ) F) {A : SpanWall.Div ℂ F} (hb : ∀ j, b j ∈ L A)
    {k : ℕ} (hk : 0 < k) (kn : k ≤ n)
    (high : (tickCost k ⌊P.C*J⌋₊ (jetLossDiv (clock_transcendental ℂ F) 1).degree A.degree:ℝ) < P.load*k*J/(4*P.L)) :
    TwoWalls (D.selectedModel ℂ BillWalls.tolerance r ax) G P.L k (P.load*k*J/(4*P.L)) P.fraction
      (ordinate D ax) (velocity D ax) := by
  let W := D.nominate r
  have h := follow_two_walls W.T (D.places ℂ) (ax.chart ∘ W.pin) (ax.chart ∘ W.site)
    (fun v e ↦ FollowLocal.tolerance v.1 BillWalls.tolerance (W.pin (W.T.p e))) (W.inChart ax) (W.sepEnds ax)
    b hb (clock_transcendental ℂ F) G P.hL hk kn ((ends_fit D r).trans c.fits) P.load_pos.le P.hC c.positive
    c.heights.1 (fun i hi ↦ Nat.le_floor (c.heights.2 i hi)) (Nat.floor_le (mul_pos P.hC c.positive).le) c.loaded high
  change TwoWalls (D.selectedModel ℂ BillWalls.tolerance r ax) G P.L k _ P.fraction (ordinate W ax) (velocity W ax) at h
  cases r <;> exact h

private theorem counted {k : ℕ} {τ : ℝ} (two : TwoWalls (D.selectedModel ℂ BillWalls.tolerance r ax) G P.L k τ P.fraction
    (ordinate D ax) (velocity D ax)) : ∃ S ⊆ G, P.captured*(n:ℝ)^2 ≤ S.card ∧
      Carries (D.nominate r).T S (8*k.sqrt) (ordinate D ax) (velocity D ax) := by
  obtain ⟨p,q,hp,hq,dp,dq,h⟩ := two.captured_count
  have d : 2*wallDegree k = 8*k.sqrt := by unfold wallDegree; omega
  refine ⟨onWalls (D.nominate r).T G _ _ p q,filter_subset ..,?_,p,q,hp,hq,dp.trans_eq d,dq.trans_eq d,fun _ he ↦ (mem_filter.mp he).2⟩
  rw [Prices.captured,mul_assoc]; exact (mul_le_mul_of_nonneg_left c.large P.fraction_pos.le).trans h

/-- The count is relative to the ORIGINAL pin budget. One fixed nominated
role pair and pruned graph work for all the admitted scales and bases. -/
theorem envelope_walls [Fintype ι] (b : Basis ι (RatFunc ℂ) F) {A : SpanWall.Div ℂ F} (hb : ∀ j, b j ∈ L A)
    {k : ℕ} (hk : P.start ≤ k) (kn : k ≤ n) (small : (A.degree:ℝ) ≤ P.seedCoeff*k.sqrt*J) :
    ∃ S ⊆ G, P.captured*(n:ℝ)^2 ≤ S.card ∧ Carries (D.nominate r).T S (8*k.sqrt) (ordinate D ax) (velocity D ax) :=
  c.counted (c.two_walls b hb (P.start_pos.trans_le hk) kn (P.clock_budget b hb c.positive hk small))

/-- With separately inexpensive ramification, the allowed basis envelope
is linear in `k J`, not `√k J`. -/
theorem split_budget_walls [Fintype ι] (b : Basis ι (RatFunc ℂ) F) {k : ℕ} (hk : P.start ≤ k) (kn : k ≤ n)
    (hm : ((basisDiv b).degree:ℝ) ≤ P.seedCoeff*k*J)
    (hr : ((jetLossDiv (clock_transcendental ℂ F) 1).degree:ℝ) ≤ 2*P.seedCoeff*k.sqrt*J) :
    ∃ S ⊆ G, P.captured*(n:ℝ)^2 ≤ S.card ∧ Carries (D.nominate r).T S (8*k.sqrt) (ordinate D ax) (velocity D ax) :=
  c.counted (c.two_walls b (mem_L_basisDiv b) (P.start_pos.trans_le hk) kn (P.tick_budget c.positive hk hm hr))

/-- At a genuine *single* matched complex place, also return the lower
bound on the product of the two covered physical role sizes. No equation
or coefficient of a chosen wall is assumed regular. -/
theorem at_place [Fintype ι] (b : Basis ι (RatFunc ℂ) F) {k : ℕ} (hk : P.start ≤ k) (kn : k ≤ n)
    (small : ((basisDiv b).degree:ℝ) ≤ P.seedCoeff*k.sqrt*J) (v : Place ℂ F) (z w : I → ℂ)
    (read : ∀ i ∈ (D.nominate r).T.ends, Reads v (ordinate D ax i) (z i) ∧ Reads v (velocity D ax i) (w i)) :
    ∃ p q : PlanePoly ℂ, p ≠ 0 ∧ q ≠ 0 ∧ p.totalDegree ≤ 8*k.sqrt ∧ q.totalDegree ≤ 8*k.sqrt ∧
      P.captured*(n:ℝ)^2 ≤ (onWalls (D.nominate r).T G z w p q).card ∧
      P.captured*(n:ℝ)^2 ≤ (((D.nominate r).T.lefts.filter fun i ↦ atPoint p (z i) (w i) = 0).card:ℝ)*
        (((D.nominate r).T.rights.filter fun i ↦ atPoint q (z i) (w i) = 0).card:ℝ) := by
  let W := D.nominate r
  obtain ⟨p,q,hp,hq,dp,dq,hs,he⟩ := matched_follow_count W.T (D.places ℂ) (ax.chart ∘ W.pin) (ax.chart ∘ W.site)
    (fun v e ↦ FollowLocal.tolerance v.1 BillWalls.tolerance (W.pin (W.T.p e))) (W.inChart ax) (W.sepEnds ax)
    b (mem_L_basisDiv b) (clock_transcendental ℂ F) G P.hL (P.start_pos.trans_le hk) kn ((ends_fit D r).trans c.fits)
    P.load_pos.le P.hC c.positive c.heights.1 c.heights.2 c.loaded (P.clock_budget b (mem_L_basisDiv b) c.positive hk small) v z w
    (by simpa only [Function.comp_apply,W,nominated_pin,velocity,ordinate] using read)
  have h : P.captured*(n:ℝ)^2 ≤ P.fraction*G.card := by
    rw [Prices.captured,mul_assoc]; exact mul_le_mul_of_nonneg_left c.large P.fraction_pos.le
  exact ⟨p,q,hp,hq,dp,dq,h.trans hs,h.trans he⟩

end Core
end
end BillWalls
