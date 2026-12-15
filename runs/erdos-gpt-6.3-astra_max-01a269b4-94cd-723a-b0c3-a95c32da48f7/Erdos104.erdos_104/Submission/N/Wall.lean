import Submission.N.Base

noncomputable section
namespace Erdos104.N
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {w : Crop z} {D : Pay} {l : Line z} {x r : ℝ}

private lemma cheap_half (s : Finset V) (g : V → ℝ) {δ B n : ℝ} (hd : 0 < δ) (hB : 0 < B)
    (hm : δ * n ≤ s.card) (hb : ∑ v ∈ s, |g v| ≤ B * n) :
    δ / 2 * n ≤ ((s.filter fun v => |g v| ≤ B / (δ / 2)).card : ℝ) := by
  let good (v : V) := |g v| ≤ B / (δ / 2)
  let t := s.filter fun v => ¬ good v
  have ht : (t.card : ℝ) * (B / (δ / 2)) ≤ B * n := calc
    _ = ∑ _ ∈ t, B / (δ / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ t, |g v| := Finset.sum_le_sum fun _ h => (lt_of_not_ge (Finset.mem_filter.mp h).2).le
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)).trans hb
  rw [← mul_div_assoc, div_le_iff₀ (half_pos hd), mul_comm _ B, mul_assoc] at ht
  have hsmall : (t.card : ℝ) ≤ n * (δ / 2) := le_of_mul_le_mul_left ht hB
  rw [← Finset.card_filter_add_card_filter_not (s := s) good, Nat.cast_add] at hm
  change δ * n ≤ ((s.filter good).card : ℝ) + t.card at hm
  change δ / 2 * n ≤ ((s.filter good).card : ℝ)
  linarith only [hm,hsmall]

theorem paid_line {P : Line z → Prop} (hs : Thick P) (hb : Budget w.pulse.s D) :
    ∃ l : Line z, P l ∧ coreCost w D l := by
  obtain ⟨s,⟨⟨δ,hd,hm⟩,H,hz⟩,hP⟩ := hs
  obtain ⟨B,hB,hb⟩ := hb
  change ∀ᶠ i in w.pulse.U, (∑ p ∈ (w.B.s i).P, D i p) / w.B.size i ^ 2 ≤ B ∧
    ∀ p ∈ (w.B.s i).P, 1 ≤ D i p at hb
  simp only [w.Ueq,w.size] at hb
  let g : Cost := fun i v => (∑ p ∈ row (w.B.s i).P v, D i p) / (k i : ℝ)
  let t (i : ℕ) := (s i).filter fun v => |g i v| ≤ B / (δ / 2)
  have ht : Pop z t := by
    refine ⟨⟨δ / 2,half_pos hd,?_⟩,H,hz.mono fun _ hi => (Finset.filter_subset _ _).trans hi⟩
    filter_upwards [hm,hb] with i hi hbi
    refine cheap_half (s i) (g i) hd (zero_lt_one.trans_le hB) hi ?_
    have hk : 0 < (k i : ℝ) := by unfold k; positivity
    have hn (p) (hp : p ∈ (w.B.s i).P) := zero_le_one.trans (hbi.2 p hp)
    have h0 (v : V) : 0 ≤ g i v := div_nonneg (Finset.sum_nonneg fun p hp =>
      hn p (mem_row.mp hp).1) hk.le
    simp_rw [fun v => abs_of_nonneg (h0 v), g, row]
    rw [← Finset.sum_div, div_le_iff₀ hk, mul_assoc, ← pow_two,
      Finset.sum_fiberwise_eq_sum_filter _ _ Prod.fst]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p hp _ => hn p hp)).trans ((div_le_iff₀ (sq_pos_of_pos hk)).mp hbi.1)
  obtain ⟨l,hl⟩ := ht.witness
  have h := hl.mono fun _ hi => Finset.mem_filter.mp hi
  refine ⟨l,hP l (h.mono fun _ hi => hi.1),B / (δ / 2),?_⟩
  exact h.mono fun _ hi => by rw [Real.norm_eq_abs]; exact hi.2

theorem active_core (w : Crop z) (hl : l.Active) (hi : inside l x r) :
    ∀ᶠ i in z.U, ∀ p ∈ row (z.atI i).P (l.seq i), tent x r ((z.atI i).X p) ≠ 0 → p ∈ w.pulse.A i := by
  by_contra hn
  have he := Ultrafilter.eventually_not.mpr hn
  simp only [not_forall] at he
  obtain ⟨p,hp⟩ := Time.choose (t := z.time) he
  obtain ⟨H,hs⟩ := ray_support l x r
  have hpr : Probe l p := by
    refine ⟨hp.mono fun _ h => h.1,H,?_⟩
    filter_upwards [hp,hs] with i h hsi
    exact (View.mem_patch.mp (hsi _ h.1 h.2.1).1).2
  let q := limU z.time fun i => (z.atI i).x (p i)
  have hq : Tendsto (fun i => (z.atI i).x (p i)) z.U (𝓝 q) := hpr.loc.tend
  have hx : |q.1 - x| ≤ r := by
    refine le_of_tendsto (hq.fst_nhds.sub_const x).abs ?_
    filter_upwards [hp] with i h
    exact le_of_not_gt fun ht => h.2.1 (max_eq_left (sub_nonpos.mpr ht.le))
  have hr : ‖q‖ < radius a := by
    have eq : l.point q.1 = q := Prod.ext rfl (hpr.inc hq).symm
    exact eq ▸ hi q.1 hx
  obtain ⟨i,h,ha,hx'⟩ := (hp.and ((hpr.active.mpr hl).and
    (hq.norm.eventually (gt_mem_nhds hr)))).exists
  exact h.2.2 (Finset.mem_inter.mpr ⟨ha,mem_core.mpr ⟨(mem_row.mp h.1).1,box_in hx'.le⟩⟩)

end Erdos104.N
