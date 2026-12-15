import Submission.TransferSetup

/-!
# Cost of trimming the dilation graph

Charge a discarded edge to its two endpoints. The joint density and the
centered divisibility sign are the same at both endpoints. Each charge is
periodic, and its complete mean factors into a prime and an auxiliary part.
-/
noncomputable section
namespace ET.TL
open Finset Pad Transfer Filter
open scoped Topology

variable {P Q S : Finset ℕ} {u : Cutoff} {J k p : ℕ} {B δ : ℝ}

/-- The joint density removed by the cutoff at a single point. -/
def lost (Q : Finset ℕ) (u : Cutoff) (S : Finset ℕ) (n : ℕ) : ℝ :=
  den Q n * post Q n S * (1 - u n S)

def charge (Q : Finset ℕ) (u : Cutoff) (p : ℕ) (S : Finset ℕ) (n : ℕ) : ℝ :=
  |mark p n| * lost Q u S n

def edgeCost (Q : Finset ℕ) (u : Cutoff) (p : ℕ) (S : Finset ℕ) (X : ℕ) : ℝ :=
  avg (step p S * X) fun n ↦ charge Q u p S n + charge Q u p S (n + step p S)

lemma cutoff_bound {a b c w : ℝ} (ha : |a| ≤ w) (hb : b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    |a - a * b * c| ≤ w * (1 - b) + w * (1 - c) := by
  have hbc := sub_nonneg.mpr (mul_le_one₀ hb hc.1 hc.2)
  rw [mul_assoc, ← mul_one_sub, abs_mul, abs_of_nonneg hbc, ← mul_add]
  refine mul_le_mul ha ?_ hbc ((abs_nonneg a).trans ha)
  linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc.2)]

lemma pointwise (h : Ready P Q u J k B δ) (hs : S ∈ Q.powerset) {f g : ℕ → ℝ}
    (hf : OneBounded f) (hg : OneBounded g) (p n : ℕ) :
    |atom Q f g p S n - term Q u f g p S n| ≤
      charge Q u p S n + charge Q u p S (n + step p S) := by
  have hj := mul_nonneg (den_pos h.safe n).le (post_nonneg Q n S)
  have ha : |atom Q f g p S n| ≤ |mark p n| * (den Q n * post Q n S) := by
    rw [atom, abs_mul, abs_mul, abs_mul, abs_of_nonneg hj, mul_comm |mark p n|]
    have hw := mul_nonneg hj (abs_nonneg (mark p n))
    exact (mul_le_of_le_one_right (mul_nonneg hw (abs_nonneg _)) (hg _)).trans
      (mul_le_of_le_one_right hw (hf _))
  unfold term charge lost
  rw [joint_step h.safe hs, mark_step]
  simpa only [mul_assoc] using cutoff_bound ha (h.range n S).2 (h.range (n + step p S) S)

lemma sum_bound (h : Ready P Q u J k B δ) (X : ℕ) {f g : ℕ → ℝ}
    (hf : OneBounded f) (hg : OneBounded g) :
    |full P Q X f g - trimmed P Q u X f g| ≤
      ∑ p ∈ P, ∑ S ∈ Q.powerset, edgeCost Q u p S X := by
  simp only [full, trimmed, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p _ ↦ ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun S hs ↦ ?_)
  rw [← avg_sub, edgeCost]
  exact (abs_avg_le ..).trans (avg_mono fun n _ ↦ pointwise h hs hf hg p n)

lemma lost_periodic (h : Ready P Q u J k B δ) (S : Finset ℕ) :
    Function.Periodic (lost Q u S) (period Q) := by
  intro n
  rw [lost, lost, den_periodic Q n, post_periodic Q n, h.per n]

lemma charge_periodic (h : Ready P Q u J k B δ) (p : ℕ) (S : Finset ℕ) :
    Function.Periodic (charge Q u p S) (p * period Q) := by
  intro n
  rw [charge, charge, periodic_of_dvd (mark_periodic p) (dvd_mul_right p (period Q)),
    periodic_of_dvd (lost_periodic h S) (dvd_mul_left (period Q) p)]

/-- Each endpoint contributes the same complete mean. -/
def edgeMean (Q : Finset ℕ) (u : Cutoff) (p : ℕ) (S : Finset ℕ) : ℝ :=
  2 * avg (p * period Q) (charge Q u p S)

lemma tendsto_shift {q : ℕ} (hq : 0 < q) {f : ℕ → ℝ} (hf : Function.Periodic f q) (a : ℕ) :
    Tendsto (fun X ↦ avg X fun n ↦ f (n + a)) atTop (𝓝 (avg q f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_avg_shift hq hf (half_pos hε)] with X hX
  rw [Real.dist_eq]
  simpa only [Nat.add_comm a] using (hX a).trans_lt (half_lt_self hε)

lemma tendsto_edgeCost (h : Ready P Q u J k B δ) (hp : p ∈ P) (hs : S ∈ Q.powerset) :
    Tendsto (edgeCost Q u p S) atTop (𝓝 (edgeMean Q u p S)) := by
  have t := tendsto_shift (Nat.mul_pos (h.prime p hp).pos h.safe.pos) (charge_periodic h p S)
  have td : Tendsto (fun X : ℕ ↦ step p S * X) atTop atTop :=
    tendsto_atTop_mono (fun X ↦ Nat.le_mul_of_pos_left X (step_pos h hp hs)) tendsto_id
  unfold edgeCost edgeMean
  simp_rw [avg_add, two_mul]
  exact ((t 0).add (t (step p S))).comp td

lemma avg_abs_mark (hp : 0 < p) : avg p (fun n ↦ |mark p n|) ≤ 2 * (1 / (p:ℝ)) := by
  calc
    _ ≤ avg p (fun n ↦ (if p ∣ n then (1:ℝ) else 0) + 1 / (p:ℝ)) := by
      refine avg_mono fun n _ ↦ ?_
      rw [mark]
      refine (abs_sub _ _).trans ?_
      have hi : (0:ℝ) ≤ if p ∣ n then 1 else 0 := by split <;> norm_num
      rw [abs_of_nonneg hi, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (p:ℝ))]
    _ = _ := by rw [avg_add, avg_dvd hp, avg_const hp, mul_zero, add_zero, two_mul]

lemma sum_lost (Q : Finset ℕ) (u : Cutoff) :
    (∑ S ∈ Q.powerset, avg (period Q) (lost Q u S)) = mean Q (fun n S ↦ 1 - u n S) := by
  unfold lost
  simp only [mean, mul_sum, ← mul_assoc, avg_sum]

lemma sum_edgeMean (h : Ready P Q u J k B δ) (hp : p ∈ P) :
    (∑ S ∈ Q.powerset, edgeMean Q u p S) ≤ 4 * δ * (1 / (p:ℝ)) := by
  have pp := (h.prime p hp).pos
  have hper : Function.Periodic (fun n ↦ |mark p n|) p := (mark_periodic p).comp abs
  have hcrt (S : Finset ℕ) : avg (p * period Q) (charge Q u p S) =
      avg p (fun n ↦ |mark p n|) * avg (period Q) (lost Q u S) :=
    PD.avg_crt_mul pp h.safe.pos (coprime h hp) hper (lost_periodic h S)
  simp_rw [edgeMean, hcrt]
  rw [← mul_sum, ← mul_sum, sum_lost]
  have hnn : 0 ≤ mean Q (fun n S ↦ 1 - u n S) :=
    mean_nonneg h.safe fun n S _ ↦ sub_nonneg.mpr (h.range n S).2
  calc
    _ ≤ 2 * (2 * (1 / (p:ℝ)) * δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (avg_abs_mark pp) h.loss hnn (by positivity))
        (by norm_num)
    _ = _ := by ring

end ET.TL

namespace ET.Transfer
open Pad Filter
open scoped Topology

/-- The loss from both cutoffs is small uniformly in the one-bounded tests. -/
theorem trim_loss {P Q : Finset ℕ} {u : Cutoff} {J k : ℕ} {B δ : ℝ}
    (h : Ready P Q u J k B δ) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ f g : ℕ → ℝ, OneBounded f → OneBounded g →
      |full P Q X f g - trimmed P Q u X f g| ≤ 5 * δ * mass P := by
  have ht : Tendsto (fun X ↦ ∑ p ∈ P, ∑ S ∈ Q.powerset, TL.edgeCost Q u p S X)
      atTop (𝓝 (∑ p ∈ P, ∑ S ∈ Q.powerset, TL.edgeMean Q u p S)) :=
    tendsto_finsetSum P fun p hp ↦
      tendsto_finsetSum Q.powerset fun S hs ↦ TL.tendsto_edgeCost h hp hs
  have hlt : (∑ p ∈ P, ∑ S ∈ Q.powerset, TL.edgeMean Q u p S) < 5 * δ * mass P := by
    calc
      _ ≤ 4 * δ * mass P := by
        rw [mass, Finset.mul_sum]
        exact Finset.sum_le_sum fun _ hp ↦ TL.sum_edgeMean h hp
      _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) hd)
        (zero_lt_one.trans_le h.mass_ge)
  filter_upwards [ht.eventually (gt_mem_nhds hlt)] with X hX
  intro f g hf hg
  exact (TL.sum_bound h X hf hg).trans hX.le

end ET.Transfer
