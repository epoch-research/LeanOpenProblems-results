import Submission.E713.PortStats
import Submission.E713.ClustPacking

open Filter SimpleGraph Finset
open scoped Classical BigOperators Topology

noncomputable section
namespace E713.Port
open Clustering

/-- At a moment peak, the actual reduced graphs have disjoint four-vertex clusters
which cover almost every vertex and whose neighborhoods have negligible total discrepancy. -/
theorem clusterPack_of_peak {n : ℕ → ℕ} {X : ∀ i, SimpleGraph (Fin (n i))}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (r : Reduction X) (p : MomentPeak r) :
    Nonempty (ClusterPack r.graph) := by
  let D (i : ℕ) := Real.sqrt (n i)
  let E (i : ℕ) := (∑ a, deviation (p.rows i) (D i) a) / ((n i : ℝ)*D i)
  let M (i : ℕ) := ((r.data i).missing : ℝ) / (n i : ℝ)
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E,D,deviation,gap,sum_add_distrib,add_div,zero_add] using
      (p.degreeL1.add p.duL1).add p.slack
  have hM : Tendsto M atTop (𝓝 0) := r.omitted
  let t (i : ℕ) := Real.sqrt (E i) + M i + 1/((i : ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [t,Real.sqrt_zero,zero_add] using
      (hE.sqrt.add hM).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hgood : ∀ᶠ i in atTop, 0 < (n i : ℝ) ∧ t i ≤ 1/1000 := by
    filter_upwards [hn.eventually_ge_atTop 1, ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1/1000)] with i hi hti
    exact ⟨by exact_mod_cast (show 0 < n i from hi),hti.le⟩
  have make (i : ℕ) : ∃ q : Family (Fin (n i)),
      (0 < (n i : ℝ) ∧ t i ≤ 1/1000) → Controls (r.graph i) (D i) (t i) q := by
    by_cases hg : 0 < (n i : ℝ) ∧ t i ≤ 1/1000
    · have hd : 0 < D i := Real.sqrt_pos.mpr hg.1
      have hm : 0 ≤ M i := by dsimp [M]; positivity
      have he : 0 ≤ E i := div_nonneg (sum_nonneg (fun a _ => dev_nonneg _ _ a)) (mul_pos hg.1 hd).le
      have hp : 0 < 1 / ((i : ℝ) + 1) := by positivity
      have hti : 0 < t i := by dsimp [t]; positivity
      have hs : t i*D i ≤ D i/1000 := by linarith only [mul_le_mul_of_nonneg_right hg.2 hd.le]
      have hes : E i ≤ t i*t i := by
        rw [← Real.mul_self_sqrt he]
        apply mul_self_le_mul_self (Real.sqrt_nonneg _)
        dsimp only [t]; linarith only [hm,hp]
      have hbudget := (div_le_iff₀ (mul_pos hg.1 hd)).mp hes
      have hmi : M i ≤ t i := by dsimp only [t]; linarith only [Real.sqrt_nonneg (E i),hp]
      obtain ⟨q,hq⟩ := extract (p.rows i) hd (by simp [D]) hti hs
        (by simp only [Fintype.card_fin]; exact hbudget.trans_eq (by ring))
        (by simpa only [Fintype.card_fin] using (div_le_iff₀ hg.1).mp hmi)
      exact ⟨q,fun _ => hq⟩
    · exact ⟨default,fun e => (hg e).elim⟩
  choose P hP using make
  have H : ∀ᶠ i in atTop, Controls (r.graph i) (D i) (t i) (P i) := hgood.mono (fun i hi => hP i hi)
  have out_eq (i : ℕ) : (P i).out = univ \ (P i).sets.biUnion id := by
    unfold Family.out; congr!
  have hout : Tendsto (fun i => ((P i).out.card : ℝ) / (n i : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall (fun _ => by positivity)) ?_ (by simpa only [mul_zero] using ht.const_mul 16)
    filter_upwards [H,hgood] with i he hg
    exact (div_le_iff₀ hg.1).mpr (by simpa only [Fintype.card_fin] using he.out)
  have normLimit {f : ℕ → ℝ} {c : ℝ} (hnn : ∀ i, 0 ≤ f i)
      (hle : ∀ᶠ i in atTop, f i ≤ c*t i*(n i : ℝ)*D i) :
      Tendsto (fun i => f i / ((n i : ℝ)*D i)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall (fun i => div_nonneg (hnn i) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))) ?_
      (by simpa only [mul_zero] using ht.const_mul c)
    filter_upwards [hle,hgood] with i hi hg
    exact (div_le_iff₀ (mul_pos hg.1 (Real.sqrt_pos.mpr hg.1))).mpr (by simpa only [mul_assoc] using hi)
  refine ⟨{ sets := fun i => (P i).sets
            card4 := fun i => (P i).four
            disj := fun i => (P i).disj
            cover := ?_
            lost := ?_
            error := ?_ }⟩
  · have hh := hout.const_sub (1 : ℝ)
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hgood] with i hg
    have hc := card_sdiff_add_card_eq_card (subset_univ ((P i).sets.biUnion id))
    simp only [card_univ,Fintype.card_fin] at hc
    have hc' : ((P i).out.card : ℝ) + ((P i).sets.biUnion id).card = (n i : ℝ) := by
      rw [out_eq]; exact_mod_cast hc
    field_simp [ne_of_gt hg.1]
    linarith only [hc']
  · apply normLimit (c := 33) (fun i => by positivity)
    filter_upwards [H] with i he
    simpa only [out_eq,Fintype.card_fin] using he.lost
  · apply normLimit (c := 704) (fun i => by positivity)
    filter_upwards [H] with i he
    simpa only [Family.cost,Fintype.card_fin] using he.cost

end E713.Port
