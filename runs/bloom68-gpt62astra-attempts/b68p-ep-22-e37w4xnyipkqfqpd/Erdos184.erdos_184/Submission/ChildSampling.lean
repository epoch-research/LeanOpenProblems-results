import Submission.ChildNumerics
import Submission.ChildCollisions
import Submission.Route

/-! # One labeling that passes the cuts and the collision test

The cut test for each `(child, color)` has the unconditional failure bound
from `Random`. The unconditioned first moment for the collision test uses the
same full vertex labeling. No independence between these events is assumed.
-/
namespace EG.Child
noncomputable section
open Finset Hierarchy
variable {V : Type*} [DecidableEq V]

def indices (kids : Finset (Finset V)) (m : ℕ) : Finset (Finset V × Fin m) := kids ×ˢ univ

/-- Charge all label tests (including empty buckets) to their own child. -/
theorem indices_few (kids : Finset (Finset V)) (m : ℕ) (hd : (kids : Set (Finset V)).PairwiseDisjoint id)
    (hmin : ∀ K ∈ kids, 2*m ≤ K.card) : 2*(indices kids m).card ≤ (kids.biUnion id).card := by
  calc 2*(indices kids m).card = ∑ _K ∈ kids, 2*m := by simp [indices,Nat.mul_left_comm]
       _ ≤ ∑ K ∈ kids, (id K).card := sum_le_sum hmin
       _ = _ := (card_biUnion hd).symm

private theorem cost_share {j h D : ℕ} (hD : 4 ≤ D) (hj : j ≤ h*D^2) :
    (j:ℝ)/(D:ℝ)^3 / ((h:ℝ)+1) ≤ 1/4 := by
  have hD' : (4:ℝ) ≤ D := by exact_mod_cast hD
  have hD₀ : (0:ℝ) < D := by linarith only [hD']
  have hj' : (j:ℝ) ≤ (h:ℝ)*(D:ℝ)^2 := by exact_mod_cast hj
  rw [div_div]; apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  calc (j:ℝ)*4 ≤ ((h:ℝ)*(D:ℝ)^2)*D := mul_le_mul hj' hD' (by norm_num) (by positivity)
       _ = (D:ℝ)^3*h := by ring
       _ ≤ 1*((D:ℝ)^3*(h+1)) := by rw [one_mul]; gcongr; linarith

variable [Fintype V] {E blue : Edges V} {S : Finset V}

/-- A single simultaneous choice of universal child routers and at most `|C|`
same-label trials. The routers are on the original pool, not its quotient. -/
theorem choose_labels (w : Cluster E S (logOrder S.card)) (q : Bounds S.card (logOrder S.card) w.s)
    (cuts : ∀ K ∈ w.kids, Cut blue K (kappa (logOrder S.card)) ((w.s:ℝ)^20/4)) :
    ∃ ω : V → Fin (colors (logOrder S.card) w.s),
      (∀ K ∈ w.kids, ∀ i, Router blue (Random.sample K {i} ω) (degreeCap (logOrder S.card) w.s)) ∧
      (clashes E (w.kids.biUnion id) (S \ (w.C ∪ w.Y)) ω).card ≤ w.C.card := by
  classical
  let L := logOrder S.card
  let D := degreeCap L w.s
  let b := colors L w.s
  let U := w.kids.biUnion id
  let R := S \ (w.C ∪ w.Y)
  have hd : 4 ≤ D := q.cap_lo
  have hb : 0 < b := pow_pos (by omega : 0 < D) 3
  let : NeZero b := ⟨hb.ne'⟩
  let J := indices w.kids b
  let P (j : Finset V × Fin b) (ω : V → Fin b) := Cut blue (Random.sample j.1 {j.2} ω) (eps L) (sampledTol L w.s)
  have hsize (K) (hK : K ∈ w.kids) : 2*b ≤ K.card := q.child_size hK
  have hJn : 2*J.card ≤ S.card := (indices_few _ _ w.disj hsize).trans (card_le_card (w.union_sub.trans w.parent_sub))
  have hsum : (∑ _j ∈ J, Random.failBound S.card) < 1/2 := by
    have hlt := Random.card_mul_failBound_lt_one q.order
      ((hJn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans_lt (Random.sq_lt_budget q.order))
    push_cast at hlt; simp only [sum_const,nsmul_eq_mul]; linarith only [hlt]
  have hε : 100*eps L = kappa L := by unfold eps; ring
  have hpoint : ∀ j ∈ J, Random.prob (fun ω => ¬ P j ω) ≤ Random.failBound S.card := by
    intro j hj
    have hK := (mem_product.mp hj).1
    have hord : 2 ≤ j.1.card := by have := hsize _ hK; omega
    have hs := card_le_card ((w.child_sub _ hK).trans w.parent_sub)
    simpa only [P,sampledTol,Random.density_singleton] using
      Random.prob_not_cut_sample_le blue j.1 {j.2} hord hs
        (by rw [Random.density_singleton]; positivity) q.eps_pos q.eps_small q.tol_pos
        (by rw [Random.density_singleton]; exact q.sample_room) (by rw [hε]; exact cuts _ hK)
  have htr : (triples E U R).card ≤ w.C.card*D^2 :=
    (triples_card _ _ _ w.inside_deg w.outside_deg).trans (Nat.mul_le_mul_right _ (card_le_card w.union_sub))
  have hcost : Random.avg (fun ω : V → Fin b => ((clashes E U R ω).card : ℝ)) / ((w.C.card:ℝ)+1) ≤ 1/4 := by
    rw [avg_clashes]; simpa only [b,colors,Nat.cast_pow] using cost_share hd htr
  obtain ⟨ω,hω,hbill⟩ := Random.exists_all_and_cost J P hpoint (fun ω => ((clashes E U R ω).card : ℝ))
    (fun _ => Nat.cast_nonneg _) (by positivity : 0 < (w.C.card:ℝ)+1) (by linarith only [hsum,hcost])
  refine ⟨ω,?_,?_⟩
  · intro K hK i
    have hcut := hω (K,i) (mem_product.mpr ⟨hK,mem_univ _⟩)
    have hQn := card_le_card <| (Random.sample_subset K {i} ω).trans ((w.child_sub _ hK).trans w.parent_sub)
    exact router_of_cut _ _ hQn (by omega : 1 ≤ D) q.cap_hi q.eps_pos (by linarith only [q.eps_small]) q.route_room hcut
  · have hc : (clashes E U R ω).card < w.C.card+1 := by exact_mod_cast hbill
    exact Nat.le_of_lt_succ hc

end
end EG.Child
