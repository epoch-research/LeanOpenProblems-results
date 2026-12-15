import Submission.N.Base

noncomputable section
namespace Erdos104.N
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {f : Pay}

private lemma fit_error {x y t : Vec ι} {u N L : ℝ} (ht : ‖t‖ ≤ N)
    (hx : dist x y ≤ 2 * L) (hu : dist u (y ⬝ᵥ t) ≤ 2 * L) :
    |u - x ⬝ᵥ t| ≤ (2 + 2 * Fintype.card ι * N) * L := by
  have hd : dist (y ⬝ᵥ t) (x ⬝ᵥ t) ≤ ∑ _j : ι, 2 * L * N := by
    rw [Real.dist_eq, ← sub_dotProduct, dotProduct]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Pi.sub_apply, abs_mul, ← Real.dist_eq, dist_comm, ← Real.norm_eq_abs]
    exact mul_le_mul ((dist_le_pi_dist x y j).trans hx) ((norm_le_pi_norm t j).trans ht)
      (norm_nonneg _) (dist_nonneg.trans hx)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hd
  rw [← Real.dist_eq]
  exact (dist_triangle _ _ _).trans ((add_le_add hu hd).trans (le_of_eq (by ring)))

private lemma select_fit {N : ℝ} (hn : 0 < N) (w : Item ι) :
    ∃ t : Vec ι, ‖t‖ ≤ N ∧
      |w.2.1 - w.1 ⬝ᵥ t| ≤ (2 + 2 * Fintype.card ι * N) * loss N w ∧
      ∀ j, |w.2.2.2 j - prod w.2.2.1 t j| ≤ (2 + 2 * Fintype.card ι * N) * loss N w := by
  have hs : ∃ v : Item ι, solves N v ∧ dist w v ≤ 2 * loss N w := by
    rcases (show 0 ≤ loss N w from Metric.infDist_nonneg).eq_or_lt with he|hp
    · exact ⟨w, (loss_zero hn w).mp he.symm, by rw [dist_self, ← he, mul_zero]⟩
    have hne : {v : Item ι | solves N v}.Nonempty :=
      ⟨(0,0,0,0), 0, by simpa using hn.le, by simp, by ext; simp [prod]⟩
    obtain ⟨v,hv,hd⟩ := (Metric.infDist_lt_iff hne).mp
      (show loss N w < 2 * loss N w by linarith)
    exact ⟨v,hv,hd.le⟩
  obtain ⟨v,⟨t,ht,hf,hd⟩,hv⟩ := hs
  simp only [Prod.dist_eq, max_le_iff] at hv
  rw [hf, dotProduct_comm t v.1, hd] at hv
  refine ⟨t,ht,fit_error ht hv.1 hv.2.1,fun j => ?_⟩
  exact fit_error ht ((dist_le_pi_dist _ _ j).trans hv.2.2.1)
    ((dist_le_pi_dist _ _ j).trans hv.2.2.2)

private lemma masked_null {r : Pay} {K : ℝ} (hr : ∀ i p, 0 ≤ r i p)
    (h0 : Null Y.s (masked Y r)) (hf : ∀ i p, |f i p| ≤ K * r i p) :
    Null Y.s (masked Y f) := by
  have ht := h0.const_mul K
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Y.s i).pos.le) ?_
  intro i
  simp only [Clock.avg, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) (Y.s i).pos.le
  simp only [masked, abs_mul, abs_of_nonneg (hr i p)]
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hf i p) (abs_nonneg _)

private lemma add_cost {s : Stream} {D : Pay} (hc : Budget s C) (hd : Budget s D) :
    Budget s (C+D) ∧ (∀ {u}, Quiet s C u → Quiet s (C+D) u) ∧
      (∀ {u}, Tiny s D u → Tiny s (C+D) u) := by
  obtain ⟨A,hA,ha⟩ := hc
  obtain ⟨B,hB,hb⟩ := hd
  have up {u} (hp : Capped s C u) : Capped s (C+D) u := by
    intro ε he
    obtain ⟨L,hL,hi⟩ := hp ε he
    refine ⟨L,hL,?_⟩
    filter_upwards [hi,hb] with i hi hbi
    obtain ⟨b,hb'⟩ := hi
    refine ⟨b,fun p hp => ⟨(hb' p hp).1,(hb' p hp).2.trans ?_⟩⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (zero_le_one.trans (hbi.2 p hp))) he.le)
  refine ⟨⟨A+B,by linarith,?_⟩,fun hq => ⟨up hq.1,up hq.2⟩,?_⟩
  · filter_upwards [ha,hb] with i hi hj
    refine ⟨?_,fun p hp => (hi.2 p hp).trans
      (le_add_of_nonneg_right (zero_le_one.trans (hj.2 p hp)))⟩
    simp only [Clock.avg, Pi.add_apply, Finset.sum_add_distrib, add_div]
    exact add_le_add hi.1 hj.1
  · intro u hu ε he
    filter_upwards [hu ε he,ha] with i hi hj p hp
    exact (hi p hp).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (zero_le_one.trans (hj.2 p hp))) he.le)

theorem fit {g : Chart ι} {d : ι → Pay} {N : ℝ} (ha : Ahead h f C g d) (hn : 0 < N)
    (h0 : Null Y.s (fun i p => Y.z i p * loss N (item h f g d i p))) :
    ∃ (b : ι → Pay) (D : Pay), (∀ j, Bounds Y.s (b j) N) ∧ Budgeted h g f b d D := by
  choose t ht hfix hcoord using fun i p => select_fit hn (item h f g d i p)
  let b : ι → Pay := fun j i p => t i p j
  let r : Option ι → Pay
    | none => masked Y (f - est h b)
    | some j => masked Y (d j - estimate g b j)
  have hr : ∀ j, Null Y.s (r j) := by
    rintro (_|j)
    · exact masked_null (fun _ _ => Metric.infDist_nonneg) h0 hfix
    · exact masked_null (fun _ _ => Metric.infDist_nonneg) h0 (fun i p => hcoord i p j)
  obtain ⟨D,hd,_,tiny⟩ := T.supply (g := fun j : Empty => j.elim) (f := r)
    Y.toBook.lim (fun j => j.elim) hr
  obtain ⟨hb,hq,hs⟩ := add_cost ha.eq.bank.pos hd
  refine ⟨b,C+D,?_,hb,hs (tiny none),fun j => hq (ha.pr j).err,fun j => hs (tiny (some j))⟩
  refine fun j => Eventually.of_forall fun i p _ => ?_
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (t i p) j).trans (ht i p)

end Erdos104.N
