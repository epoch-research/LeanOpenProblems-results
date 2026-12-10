import Submission.Upper.ThetaCollisions
import Submission.Upper.ThetaPacking
import Submission.Upper.ThetaTemplate

/-! # Forcing a theta in an almost-regular graph

We count ordered pairs of walks of length `k` with common ends. If their
number exceeds the collision bound by a factor `(s+2)^2`, some endpoint pair
admits `s+2` walks with all pairwise round trips clean. Otherwise the last
trace ratio is bounded. By log-convexity this bounds `d^k / |V|`.

The sampling-at-fixed-ends argument is the ordinary (uncoloured) version of
Janzer, *Rainbow Turán number of even cycles, repeated patterns and blow-ups
of cycles*, arXiv:2006.01062, §3, “Finding good theta graphs”. For equality conflicts we use the direct
split-at-a-repeated-vertex estimate in `ThetaCollisions`.
-/

namespace Erdos571.Theta
open SimpleGraph Finset Batch Alg
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem richEnds_of_many_rounds {k s D : ℕ} (hk : 0 < k)
    (hpos : ∀ x, 1 ≤ G.degree x) (hD : ∀ x, G.degree x ≤ D)
    (h : (s+2)^2 * ((2*k)^2 * (D * total G (k-1))) < total G k) :
    ∃ x y, RichEnds G k (s+2) x y := by
  classical
  have pair : ∃ x y, (s+2)^2 * (badPairs G k x y).card < walks G k x y ^ 2 := by
    by_contra! hall
    apply h.not_ge
    calc
      total G k = ∑ x, ∑ y, walks G k x y ^ 2 := sum_congr rfl fun x _ ↦ moment_eq G k x
      _ ≤ ∑ x, ∑ y, (s+2)^2 * (badPairs G k x y).card := sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hall x y
      _ = (s+2)^2 * ∑ x, ∑ y, (badPairs G k x y).card := by simp only [mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ ((sum_le_sum fun x _ ↦ badPairs_bound G k x).trans (repeats_bound G hpos hD))
  obtain ⟨x,y,hxy⟩ := pair
  obtain ⟨f,hf⟩ := exists_nonconflicting (fun p q : Route G k x y ↦ ¬(p.round q).Clean) s
    (by
      rw [card_route]; convert! hxy using 2
      congr 2)
  have clean (i j) (hij : i ≠ j) := not_not.mp (hf i j hij)
  have simple (i : Fin (s+2)) : ∀ a ≤ k, ∀ b ≤ k, (f i).get a = (f i).get b → a = b := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact fun _ ha _ hb he ↦ Route.round_inj_first hk (clean i j hj.symm) ha hb he
  let p (i : Fin (s+2)) : Segment G k := Segment.ofSeq (f i).get (simple i) (fun _ ha ↦ (f i).adj ha)
  refine ⟨x,y,p,fun i ↦ ⟨by simp [p],by simp [p]⟩,?_⟩
  intro i j hij a _ ha b hb₀ hb
  simpa only [p,Segment.get_ofSeq ha.le,Segment.get_ofSeq hb.le] using Route.round_disjoint (clean i j hij) ha hb₀ hb

/-- Coefficient in the integral finite criterion. -/
def coeff (k s K : ℕ) := (s+2)^2 * (2*k)^2 * K

/-- `d^k > #V * coeff^k` forces many internally disjoint *simple* paths of
length exactly `k`, without a minimum size assumption on the host. -/
theorem richEnds_of_scale [Nonempty V] {k s K d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hlo : ∀ x, d ≤ G.degree x) (hhi : ∀ x, G.degree x ≤ K*d)
    (hsize : Fintype.card V * (coeff k s K)^k < d^k) : ∃ x y, RichEnds G k (s+2) x y := by
  have hpos : ∀ x, 1 ≤ G.degree x := fun x ↦ hd.trans_le (hlo x)
  apply richEnds_of_many_rounds G hk hpos hhi
  by_contra! h
  have hlast : total G k ≤ (coeff k s K * d) * total G (k-1) := by simpa only [coeff,mul_assoc] using h
  have H := (total_lower G hlo k).trans (total_le_of_last G hpos hk hlast)
  rw [pow_two,mul_pow,← mul_assoc] at H
  exact hsize.not_ge (Nat.le_of_mul_le_mul_right H (pow_pos hd _))

/-- Almost-regular embedding criterion for the endpoint-rooted path power. -/
theorem power_contained_of_scale [Nonempty V] {u t K d : ℕ} (hu : 0 < u) (hd : 0 < d)
    (hlo : ∀ x, d ≤ G.degree x) (hhi : ∀ x, G.degree x ≤ K*d)
    (hsize : Fintype.card V * (coeff (u+1) t K)^(u+1) < d^(u+1)) :
    cleanPower (rootedPath u) t ⊑ G := by
  obtain ⟨x,y,h⟩ := richEnds_of_scale G (Nat.succ_pos u) hd hlo hhi hsize
  exact (power_select (rootedPath u) (Fin.castLEEmb (by omega : t ≤ t+2))).isContained.trans
    (contained_of_rich hu (by omega) h)

end Erdos571.Theta
