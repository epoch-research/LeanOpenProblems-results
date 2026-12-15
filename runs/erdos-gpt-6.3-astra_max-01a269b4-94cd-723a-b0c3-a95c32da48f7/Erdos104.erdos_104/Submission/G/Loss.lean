import Submission.G.Maps

noncomputable section
namespace Erdos104.G
open Erdos104 D A M W T Z H P L B Filter Topology

namespace LossAux
variable {s : Stream} {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x : ℕ → Pair → E} {y : ℕ → Pair → F}

-- Record a majorant so that variations can be added before taking the average.
structure Stable (s : Stream) (x : ℕ → Pair → E) : Prop where
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in s.U, ∀ p ∈ (s i).P, ‖x i p‖ ≤ B
  drift : ∃ m : Pay, Tendsto (fun i => (s i).avg (m i)) s.U (𝓝 0) ∧
    ∀ i p, dist (x i ((s i).step p)) (x i p) ≤ m i p

lemma scalar {f : Pay} (hf : Watch s f) : Stable s f := by
  obtain ⟨B,hB,hb⟩ := hf.bound
  refine ⟨⟨B,hB.le,by simpa only [Real.norm_eq_abs] using hb⟩,
    fun i p => |f i ((s i).step p) - f i p|,hf.slow,fun i p => ?_⟩
  exact (Real.dist_eq _ _).le

lemma pair (hx : Stable s x) (hy : Stable s y) : Stable s (fun i p => (x i p, y i p)) := by
  obtain ⟨A,hA,ha⟩ := hx.bound
  obtain ⟨B,_,hb⟩ := hy.bound
  obtain ⟨m,hm,hm'⟩ := hx.drift
  obtain ⟨n,hn,hn'⟩ := hy.drift
  refine ⟨⟨max A B,hA.trans (le_max_left _ _),?_⟩,m+n,?_,fun i p => ?_⟩
  · filter_upwards [ha,hb] with i hi hj p hp
    exact max_le_max (hi p hp) (hj p hp)
  · simpa only [Clock.avg, Pi.add_apply, Finset.sum_add_distrib, add_div, add_zero] using hm.add hn
  · rw [Prod.dist_eq]
    exact max_le ((hm' i p).trans (le_add_of_nonneg_right (dist_nonneg.trans (hn' i p))))
      ((hn' i p).trans (le_add_of_nonneg_left (dist_nonneg.trans (hm' i p))))

lemma family {ι : Type} [Fintype ι] {u : ι → ℕ → Pair → E} (hu : ∀ j, Stable s (u j)) :
    Stable s (fun i p j => u j i p) := by
  choose b hb he using fun j => (hu j).bound
  choose m hm hd using fun j => (hu j).drift
  have hB := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hb j)
  refine ⟨⟨_,hB,?_⟩,fun i p => ∑ j, m j i p,?_,fun i p => ?_⟩
  · filter_upwards [eventually_all.mpr he] with i hi p hp
    exact (pi_norm_le_iff_of_nonneg hB).mpr fun j => (hi j p hp).trans
      (Finset.single_le_sum (fun k _ => hb k) (Finset.mem_univ j))
  · have ht := tendsto_finsetSum (a := fun _ : ι => (0 : ℝ)) Finset.univ (fun j _ => hm j)
    simp only [Finset.sum_const_zero, Clock.avg, ← Finset.sum_div] at ht
    simpa only [Clock.avg, Finset.sum_comm (s := (s _).P)] using ht
  · have hn (j) (_ : j ∈ Finset.univ) := dist_nonneg.trans (hd j i p)
    exact (dist_pi_le_iff (Finset.sum_nonneg hn)).mpr fun j => (hd j i p).trans
      (Finset.single_le_sum hn (Finset.mem_univ j))

lemma comp (hx : Stable s x) {φ : E → ℝ} (hφ : LipschitzWith 1 φ) :
    Watch s (fun i p => φ (x i p)) := by
  obtain ⟨B,hB,hb⟩ := hx.bound
  obtain ⟨m,hm,hd⟩ := hx.drift
  have hl (u v : E) : dist (φ u) (φ v) ≤ dist u v := by simpa using hφ.dist_le_mul u v
  refine ⟨⟨B + |φ 0| + 1,by positivity,?_⟩,?_⟩
  · filter_upwards [hb] with i hi p hp
    rw [← Real.norm_eq_abs, ← dist_zero_right]
    refine (dist_triangle _ (φ 0) _).trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one))
    simpa only [dist_zero_right,Real.norm_eq_abs] using
      add_le_add ((hl (x i p) 0).trans (by simpa only [dist_zero_right] using hi p hp))
        (le_refl (dist (φ 0) 0))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun i => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (s i).pos.le) ?_
    intro i
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) (s i).pos.le
    rw [← Real.dist_eq]
    exact (hl _ _).trans (hd i p)

end LossAux
open LossAux
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {f : Pay} {g : Chart ι} {d : ι → Pay}

theorem watch_loss (hh : ∀ j, Watch Y.s (h.h j)) (hf : Watch Y.s f)
    (hg : ∀ j k, Watch Y.s (g j k)) (hd : ∀ j, Watch Y.s (d j)) (R : ℝ) :
    Watch Y.s (fun i p => -loss R (item h f g d i p)) := by
  have hv : Stable Y.s (h.vec) := family (fun j => scalar (hh j))
  have hm : Stable Y.s (predMat g) := family (fun j => family (fun k => scalar (hg j k)))
  have hw : Stable Y.s (item h f g d) := pair hv (pair (scalar hf)
    (pair hm (family (fun j => scalar (hd j)))))
  exact comp hw (Metric.lipschitz_infDist_pt {v : Item ι | solves R v}).neg

theorem item_limit (ha : Ahead h f C g d) {l : Line z} {p : ℕ → Pair} (hp : Probe l p) :
    Tendsto (fun i => item h f g d (parent i) (p i)) z.U (𝓝 (gItem h f g d l)) := by
  obtain ⟨h',rfl,_,he⟩ := ha.eq'
  refine (observe ha.eq hp).prodMk_nhds ((hp.near (h'.ok none).bound (he.paid none).calm).prodMk_nhds
    (Tendsto.prodMk_nhds ?_ ?_))
  · exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k =>
      hp.near (ha.gr j k).pred (ha.gr j k).steady
  · exact tendsto_pi_nhds.mpr fun j => hp.near (ha.pr j).pred (ha.pr j).steady

end Erdos104.G
