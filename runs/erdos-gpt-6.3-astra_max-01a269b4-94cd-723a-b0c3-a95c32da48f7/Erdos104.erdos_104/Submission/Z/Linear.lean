import Submission.Z.Bounds
noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {f g : Cost}

theorem Localized.tend (hf : Localized z f) : Tendsto (tot z f) z.U (𝓝 (massL z f)) := by
  apply Bd.tend
  obtain ⟨H,hH,h⟩ := hf
  obtain ⟨B,hB,hb⟩ := z.lines H
  refine ⟨B*H,?_⟩
  filter_upwards [h,hb] with i hi hn
  have hs : (z.atI i).zone H ⊆ (z.atI i).L := Finset.filter_subset _ _
  have he : ∑ l ∈ (z.atI i).L, f i l = ∑ l ∈ (z.atI i).zone H, f i l := by
    refine (Finset.sum_subset hs (fun l hl hn => ?_)).symm
    exact by_contra fun h => hn (View.mem_zone.mpr ⟨hl,(hi l hl).2 h⟩)
  have hkp : 0 < (k i:ℝ) := by unfold k; positivity
  rw [tot,he,Real.norm_eq_abs,abs_div,abs_of_pos hkp,div_le_iff₀ hkp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _l ∈ (z.atI i).zone H, H := Finset.sum_le_sum fun l hl => (hi l (hs hl)).1
    _ ≤ _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_right_comm B];gcongr

theorem Localized.val (hf : Localized z f) (l : Line z) : Tendsto (l.onL f) z.U (𝓝 (l.val f)) := by
  obtain ⟨H,_,h⟩ := hf
  exact Bd.tend ⟨H, (h.and l.mem).mono fun i hi => by rw [Real.norm_eq_abs]; exact (hi.1 _ hi.2).1⟩

theorem Localized.add (hf : Localized z f) (hg : Localized z g) : Localized z (f+g) := by
  obtain ⟨H,h1,h⟩ := hf
  obtain ⟨J,h2,j⟩ := hg
  refine ⟨H+J,by positivity,?_⟩
  filter_upwards [h,j] with i hi ji l hl
  obtain ⟨ha,hb⟩ := hi l hl
  obtain ⟨ja,jb⟩ := ji l hl
  refine ⟨(abs_add_le _ _).trans (add_le_add ha ja),fun h => ?_⟩
  by_cases hn : f i l = 0
  · exact (jb (fun hh => h (by simp [hn,hh]))).trans (by linarith)
  · exact (hb hn).trans (by linarith)

theorem Localized.mul (c : ℝ) (hf : Localized z f) : Localized z (c • f) := by
  obtain ⟨H,hH,h⟩ := hf
  refine ⟨max H (|c| * H),hH.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h] with i hi l hl
  obtain ⟨ha,hb⟩ := hi l hl
  simp only [Pi.smul_apply, smul_eq_mul,abs_mul]
  exact ⟨(mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans (le_max_right _ _),
    fun h => (hb (right_ne_zero_of_mul h)).trans (le_max_left _ _)⟩

theorem massL_add (hf : Localized z f) (hg : Localized z g) :
    massL z (f+g) = massL z f + massL z g := by
  apply tendsto_nhds_unique (hf.add hg).tend
  unfold tot; simpa only [tot,Pi.add_apply,Finset.sum_add_distrib,add_div] using hf.tend.add hg.tend

theorem massL_mul (c : ℝ) (hf : Localized z f) : massL z (c • f) = c * massL z f := by
  apply tendsto_nhds_unique (hf.mul c).tend
  unfold tot; simpa only [tot,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_div_assoc] using hf.tend.const_mul c

theorem val_add (l : Line z) (hf : Localized z f) (hg : Localized z g) :
    l.val (f+g) = l.val f + l.val g := by
  exact tendsto_nhds_unique ((hf.add hg).val l) ((hf.val l).add (hg.val l))

theorem val_mul (l : Line z) (c : ℝ) (hf : Localized z f) : l.val (c • f) = c * l.val f := by
  exact tendsto_nhds_unique ((hf.mul c).val l) ((hf.val l).const_mul c)



end Erdos104.Z
