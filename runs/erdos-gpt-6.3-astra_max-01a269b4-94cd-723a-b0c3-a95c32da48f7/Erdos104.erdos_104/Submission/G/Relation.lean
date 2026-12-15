import Submission.G.Maps

noncomputable section
namespace Erdos104.G
open Erdos104 D A M W T Z H P L B Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {f : Pay} {g : Chart ι} {d : ι → Pay}

theorem product_rate {x y k : Pay} (hx : See Y.s C x) (hy : See Y.s C y)
    (hk : Predict Y.s C (partner Y x y) k) (l : Line z) :
    Rate l (fun t => if t.Active then mean t x * mean t y else 0) (mean l k) := by
  refine H.link hk _ fun t ht => ?_
  have hpair (i : ℕ) : (l.pair t i).swap = t.pair l i := rfl
  have hp := Line.probe ht.symm
  by_cases ha : t.Active
  · rw [if_pos ha]
    refine ((hp.near hx.bound hx.calm).mul (hp.near hy.bound hy.calm)).congr' ?_
    filter_upwards [hp.active.mpr ha] with i hi
    simp only [partner, hpair, Pulse.z, flag, if_pos hi, one_mul]
  · rw [if_neg ha]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ultrafilter.eventually_not.mpr (hp.active.not.mpr ha)] with i hi
    simp [partner, hpair, Pulse.z, flag, hi]

-- Locate the role together with the label; the population already bounds the offsets.
lemma supported (hh : EquippedLab h C) {S : Set (Vec ι)} (hc : IsClosed S)
    (hs : Thick fun l : Line z => l.Active ∧ h.val l ∈ S) :
    ∃ r x, h.Supp z r x ∧ x ∈ S := by
  obtain ⟨s,⟨hm,H,hH⟩,hp⟩ := hs
  have ht : Thick fun l : Line z => l.Active ∧ |l.b| ≤ H ∧ h.val l ∈ S := by
    refine ⟨s,⟨hm,H,hH⟩,fun l hl => ⟨(hp l hl).1, le_of_tendsto l.intercept.abs ?_, (hp l hl).2⟩⟩
    filter_upwards [hH,hl] with i hi hj using (View.mem_zone.mp (hi hj)).2
  obtain ⟨q,hq⟩ := Lab.sees hh z
  have ho : Observed (fun l : Line z => (l.role.val, h.val l)) := by
    refine ⟨fun i v => (v.1.val, q i v), fun l => Tendsto.prodMk_nhds ?_ (hq l)⟩
    exact tendsto_const_nhds.congr' (l.fixed.mono fun _ hi => congrArg Fin.val hi.symm)
  obtain ⟨B,_,hB⟩ := h.region (z := z) hh
  have hK := (Set.finite_range (@Fin.val 3)).isCompact.prod
    ((isCompact_closedBall (0 : Vec ι) B).inter_right hc)
  obtain ⟨⟨_,x⟩,⟨⟨r,rfl⟩,_,hx⟩,hd⟩ := Erdos104.H.locate ho ht hK (fun l hl =>
    ⟨Set.mem_range_self _, Metric.mem_closedBall.mpr (by simpa using hB l), hl.2.2⟩)
  obtain ⟨δ,hδ,hr⟩ := Metric.isOpen_iff.mp (isOpen_discrete {r.val}) _ (Set.mem_singleton _)
  refine ⟨r,x,⟨H, fun ε he => (hd _ (lt_min hδ he)).mono ?_⟩,hx⟩
  rintro l ⟨hl,hnear⟩
  rw [Prod.dist_eq] at hnear
  exact ⟨hl.1, Fin.ext (hr (Metric.mem_ball.mpr ((le_max_left _ _).trans_lt
    (lt_min_iff.mp hnear).1))), hl.2.1, (le_max_right _ _).trans_lt (lt_min_iff.mp hnear).2⟩

-- Subtract a constant cone before applying thick, to retain a closed positive gap.
private lemma rate_zero (hh : EquippedLab h C) {φ : Vec ι → ℝ} (hc : Continuous φ)
    (he : ∀ r x, h.Supp z r x → φ x = 0) (l : Line z) (hl : l.Active) {v : ℝ}
    (hs : Z.Sum (Z.cone l 0 1 (fun u => if u.Active then φ (h.val u) else 0)) (l.θ 0 1 * v)) :
    v = 0 := by
  by_contra hn
  let ε := v * v / 2
  have hε : 0 < ε := half_pos (mul_self_pos.mpr hn)
  have hp : 0 < v * (l.θ 0 1 * v) + -ε * (l.θ 0 1 * 1) := by
    apply (mul_pos (H.flat hh.equip z l hl).1 hε).trans_eq
    unfold ε; ring
  have ht := ((hs.mul v).add ((l.fund 0 1 one_pos).mul (-ε))).thick hp
  suffices hm : Thick fun u : Line z => u.Active ∧ h.val u ∈ {x | ε ≤ v * φ x} by
    obtain ⟨r,x,hx,hbad⟩ := supported hh (isClosed_le continuous_const (continuous_const.mul hc)) hm
    change ε ≤ v * φ x at hbad
    rw [he r x hx, mul_zero] at hbad
    exact hε.not_ge hbad
  refine ht.mono ?_
  intro u hu
  by_cases hr : l.role = u.role
  · simp [Z.cone, hr] at hu
  simp only [Z.cone, if_neg hr, mul_one] at hu
  rw [mul_left_comm v, mul_comm (-ε), ← mul_add, ← sub_eq_add_neg] at hu
  have hv := sub_pos.mp (pos_of_mul_pos_right hu (le_max_left _ _))
  split at hv
  · next ha => exact ⟨ha,hv.le⟩
  · rw [mul_zero] at hv; exact (hε.not_ge hv.le).elim

omit [Fintype ι] in
lemma sum_finset {q : ι → Line z → ℝ} {w : ι → ℝ} (hq : ∀ j, Z.Sum (q j) (w j))
    (s : Finset ι) : Z.Sum (fun u => ∑ j ∈ s, q j u) (∑ j ∈ s, w j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Z.Sum.zero
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact (hq j).add ih

theorem predicted (ha : Ahead h f C g d) {h' : Lab Y (Option ι)} (eq' : EquippedLab h' C)
    (pr : ∀ j, h'.h (some j) = h.h j) (pn : h'.h none = f) (t : Vec ι)
    (he : ∀ j u, h'.Supp z j u → u none = t ⬝ᵥ liftVec u) (l : Line z) (hl : l.Active) :
    (fun j => mean l (d j)) = prod (gm g l) t := by
  funext j
  have hv (k : ι) : See Y.s C (h.h k) := ⟨(h.ok k).bound, (ha.eq.paid k).calm⟩
  have hf : See Y.s C f := by rw [← pn]; exact ⟨(h'.ok none).bound, (eq'.paid none).calm⟩
  have hd := product_rate (hv j) hf (ha.pr j) l 0 1 one_pos
  have hg := sum_finset (fun k => (product_rate (hv j) (hv k) (ha.gr j k) l 0 1 one_pos).mul
    (t k)) Finset.univ
  have hw : (∑ k, t k * (l.θ 0 1 * mean l (g j k))) = l.θ 0 1 * prod (gm g l) t j := by
    unfold prod
    rw [dotProduct_comm, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  rw [hw] at hg
  have hs := hd.add (hg.mul (-1))
  rw [neg_one_mul, ← sub_eq_add_neg, ← mul_sub] at hs
  let φ (u : Vec (Option ι)) := u (some j) * (u none - t ⬝ᵥ liftVec u)
  have hc : Continuous φ := (continuous_apply _).mul ((continuous_apply _).sub
    (continuous_const.dotProduct (continuous_pi fun k => continuous_apply (some k))))
  apply sub_eq_zero.mp
  refine rate_zero eq' hc (fun r u hu => by simp [φ, he r u hu]) l hl (hs.cong ?_)
  intro u
  by_cases hr : l.role = u.role <;> by_cases hu : u.Active <;>
    simp [Z.cone, hr, hu, φ, Lab.val, pn, pr, liftVec, dotProduct, mul_sub, Finset.mul_sum]
  rw [← sub_eq_add_neg]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

end Erdos104.G
