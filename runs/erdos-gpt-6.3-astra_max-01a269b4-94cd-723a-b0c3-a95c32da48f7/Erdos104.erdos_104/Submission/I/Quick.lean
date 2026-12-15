import Submission.I.Base

noncomputable section
namespace Erdos104.I
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {w : Crop z} {h : Lab Y ι}

-- Request the parent estimate at a tolerance that pays for the whole patch.
private lemma fast_patch (z : Lens Y C F) (H : ℝ) (Q : ℝ → ℕ → Prop)
    (hq : ∀ d : ℝ, 0 < d → ∀ᶠ n in Y.U, Q d n) :
    Fast z (fun i δ => ∃ d, 0 ≤ d ∧ Q d (parent i) ∧
      d * ∑ p ∈ (z.atI i).patch H, C (parent i) p ≤ δ) := by
  intro δ hδ
  obtain ⟨B,hB,hpatch⟩ := z.patch H
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have fine := Y.t.before (P := fun j n => Q (δ j / (B * (j:ℝ)^2)) n) (by
    intro j hj
    have : 0 < j := by omega
    exact hq _ (div_pos (hδ j) (by positivity)))
  filter_upwards [fine,hpatch] with i hi hc
  have hk : 0 < k i := by unfold k; omega
  have hb : 0 < B * (k i:ℝ)^2 := by positivity
  have hd := (div_pos (hδ (k i)) hb).le
  exact ⟨_,hd,hi,(mul_le_mul_of_nonneg_left hc hd).trans (div_mul_cancel₀ _ hb.ne').le⟩

theorem paid_marks {f : Fee} (hf : Fine Y C f) (z : Lens Y C F) (H : ℝ) :
    Fast z (fun i δ => ∀ e ∈ boundedEdges z H i, |f (parent i) e| ≤ δ) := by
  intro δ hδ
  have hp := fast_patch z H (fun d n => ∀ e ∈ Y.E n, |f n e| ≤ d * C n (slot e 0)) hf
  filter_upwards [hp δ hδ,z.charge] with i hi hc e he
  obtain ⟨d,hd,hf',hcost⟩ := hi
  obtain ⟨he,hn⟩ := Finset.mem_filter.mp he
  have hm : slot e 0 ∈ (z.atI i).patch H := View.mem_patch.mpr
    ⟨(z.atI i).page.marks.pair he (L.diff 0), by rwa [slot,TwoAux.vertex_pt he (L.diff 0)]⟩
  exact (hf' e he).trans ((mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun p h => zero_le_one.trans (hc p (View.mem_patch.mp h).1)) hm) hd).trans hcost)

private lemma slot_error {w : View a} {H d : ℝ} {f c : Pair → ℝ} {e : Edge}
    (hw : w.e ∈ w.E) (he : e ∈ w.E) (hn : ‖w.pt e‖ ≤ H) (j : R)
    (hc : ∀ p ∈ w.P, 1 ≤ c p) (hd : 0 ≤ d)
    (hs : ∀ p ∈ w.P, |f (w.page.rows.step p) - f p| ≤ d * c p) :
    |f (slot e j) - f (w.home (v e j))| ≤
      d * ∑ p ∈ w.patch (giant a * (2*a.K * (giant a * H))), c p := by
  have hp := w.page.marks.pair he (L.diff j)
  have hl := w.page.marks.line e he j
  have hslot : slot e j ∈ row w.P (v e j) := mem_row.mpr ⟨hp,rfl⟩
  have hhome : w.home (v e j) ∈ row w.P (v e j) := mem_row.mpr ⟨View.home_mem hw hl,rfl⟩
  have hk : 1 ≤ 2*a.K := by linarith only [a.hk]
  have hb : |w.b (v e j)| ≤ giant a * H := by
    refine (View.line_bnd hw hp).trans ?_
    rw [TwoAux.vertex_pt he (L.diff j)]
    exact mul_le_mul_of_nonneg_left hn (zero_le_one.trans (giant_le a))
  have hb' := hb.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hb) hk)
  have hx : |w.X (slot e j)| ≤ 2*a.K * (giant a * H) := by
    have h := hn.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hn) (giant_le a))
    have hs' : ‖w.x (slot e j)‖ ≤ giant a * H := by rw [slot,TwoAux.vertex_pt he (L.diff j)]; exact h
    rw [Prod.norm_def,Real.norm_eq_abs] at hs'
    exact (max_le_iff.mp hs').1.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hb) hk)
  have hy := (View.home_bnd hw hl).trans (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hk))
  rcases le_total (w.page.rows.r (slot e j)) (w.page.rows.r (w.home (v e j))) with hr | hr
  · exact segment_error hw hb' hc hd hs hslot hhome hx hy hr
  · rw [abs_sub_comm]
    exact segment_error hw hb' hc hd hs hhome hslot hy hx hr

theorem fast_tags (hh : EquippedLab h C) (z : Lens Y C F) (H : ℝ) :
    Fast z (fun i δ => ∀ e ∈ boundedEdges z H i, ∀ j,
      dist (h.tag (parent i) e j) (rep h z i (v e j)) ≤ δ) := by
  intro δ hδ
  have hp := fast_patch z (giant a * (2*a.K * (giant a * H)))
    (fun d n => ∀ q, ∀ p ∈ (Y.s n).P,
      |h.h q n ((Y.s n).step p) - h.h q n p| ≤ d * C n p)
    (fun d hd => eventually_all.mpr fun q => (hh.paid q).calm d hd)
  filter_upwards [hp δ hδ,z.good,z.charge] with i hi hw hc e he j
  obtain ⟨d,hd,hs,hcost⟩ := hi
  obtain ⟨he,hn⟩ := Finset.mem_filter.mp he
  refine (dist_pi_le_iff (hδ _).le).mpr fun q => ?_
  rw [Real.dist_eq]
  exact (slot_error hw he hn j hc hd (hs q)).trans hcost

theorem tight (hh : EquippedLab h C) (w : Crop z) : tied (h.pass hh w) := by
  intro δ hd
  change ∀ᶠ i in w.pulse.U, agrees (w.B.E i) ((h.pass hh w).tag i) δ
  rw [w.Ueq]
  filter_upwards [fast_tags hh z (a.K+3) (fun _ => δ/2) (fun _ => half_pos hd)] with i hi
  rw [w.sub]
  have near (e : Edge) (he : e ∈ body (z.atI i)) (j : R) :
      dist ((h.pass hh w).tag i e j) (rep h z i (v e j)) ≤ δ/2 := by
    obtain ⟨hm,hb⟩ := mem_body.mp he
    have hp : slot e j ∈ core (z.atI i) := mem_core.mpr
      ⟨(z.atI i).page.marks.pair hm (L.diff j), by rwa [slot,TwoAux.vertex_pt hm (L.diff j)]⟩
    have eq : (h.pass hh w).tag i e j = h.tag (parent i) e j := by
      funext q
      simp only [Lab.tag,Lab.vec,Lab.pass,P.inner,flag,if_pos hp,one_mul]
    rw [eq]
    exact hi e (Finset.mem_filter.mpr ⟨hm,box_out hb⟩) j
  intro e he f hf j hj
  have h₁ := near e he j
  rw [hj] at h₁
  exact (dist_triangle_right _ _ _).trans ((add_le_add h₁ (near f hf j)).trans_eq (add_halves δ))

end Erdos104.I
