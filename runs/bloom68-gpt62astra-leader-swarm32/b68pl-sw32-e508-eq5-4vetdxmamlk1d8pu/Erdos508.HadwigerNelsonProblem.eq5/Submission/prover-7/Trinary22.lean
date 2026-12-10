import Submission.DensityShellCore
import Submission.TwoHop22

/-! # Trinary density marks and the two-step omission contradiction -/
noncomputable section
namespace HN.Trinary22
open DensityShell Set Filter MeasureTheory Metric
open scoped Topology ENNReal

/-- Only the labels `a,b` have any nonvanishing density along the test radii. -/
def good (S : Fin 5 → Set ℂ) (a b : Fin 5) (x : ℂ) : Prop :=
  ∀ i, i≠a → i≠b → absent (S i) x

open Classical in
/-- Marks a pure point of the first label by +1 and of the second by −1. -/
def mark (S : Fin 5 → Set ℂ) (a b : Fin 5) (x : ℂ) : ℝ :=
  if full (S a) x then 1 else if full (S b) x then -1 else 0

lemma measurable_mark (S : Fin 5 → Set ℂ) (a b : Fin 5) : Measurable (mark S a b) := by
  classical
  exact Measurable.ite (measurableSet_full _) measurable_const
    (Measurable.ite (measurableSet_full _) measurable_const measurable_const)

/-- A measurable partition up to a null set suffices even at a nonelementary density point. -/
lemma sum_frac_partition (S : Fin 5 → Set ℂ) (c : ℂ → Fin 5)
    (hm : ∀ i, MeasurableSet (S i)) (hpart : ∀ᵐ z : ℂ, ∀ i, z∈S i ↔ c z=i)
    (n : ℕ) (x : ℂ) : ∑ i, frac (S i) (radius n) x = 1 := by
  let E (i : Fin 5) := S i ∩ ball x (radius n)
  have hd : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).Pairwise (Function.onFun (AEDisjoint volume) E) := by
    intro i hi j hj ij
    have dz : ∀ᵐ z : ℂ, z ∉ E i ∩ E j := by
      filter_upwards [hpart] with z hz hh
      exact ij (((hz i).1 hh.1.1).symm.trans ((hz j).1 hh.2.1))
    change volume (E i ∩ E j) = 0
    simpa only [not_not, Set.ofPred_mem_eq] using (ae_iff.mp dz)
  have hu : (⋃ i ∈ (Finset.univ : Finset (Fin 5)), E i) =ᵐ[volume] ball x (radius n) := by
    filter_upwards [hpart] with z hz
    apply propext; change (z ∈ ⋃ i ∈ (Finset.univ : Finset (Fin 5)), E i) ↔ _
    simp only [E, Finset.mem_univ, iUnion_true, mem_iUnion, mem_inter_iff, exists_and_right]
    exact ⟨And.right, fun h => ⟨⟨c z,(hz _).2 rfl⟩,h⟩⟩
  have ht := measureReal_biUnion_finset₀ hd (fun i _ => ((hm i).inter measurableSet_ball).nullMeasurableSet)
    (fun i _ => measure_ne_top_of_subset (show E i ⊆ ball x (radius n) from inter_subset_right) measure_ball_lt_top.ne)
  simp only [frac, ← Finset.sum_div]
  change ((∑ i, volume.real (E i)) / _) = _
  rw [← ht, measureReal_congr hu]
  unfold Measure.real
  rw [vol_ball_center x (radius_pos n).le, div_self]
  exact (ball_vol_real_pos (radius_pos n)).ne'

lemma full_of_others_absent {S : Fin 5 → Set ℂ} {x : ℂ} {b : Fin 5}
    (hsum : ∀ n, ∑ i, frac (S i) (radius n) x = 1)
    (h : ∀ i, i≠b → absent (S i) x) : full (S b) x := by
  let s := (Finset.univ : Finset (Fin 5)).erase b
  have ht : Tendsto (fun n => ∑ i ∈ s, frac (S i) (radius n) x) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (f := fun i n ↦ frac (S i) (radius n) x) (a:=fun _ ↦ (0:ℝ)) s
        (fun i hi => h i (Finset.ne_of_mem_erase hi))
  have H := (tendsto_const_nhds (x:=(1:ℝ))).sub ht
  change Tendsto (fun n => (1:ℝ) - _) atTop (𝓝 (1-0)) at H
  simp only [sub_zero] at H
  apply H.congr
  intro n
  have hh := Finset.add_sum_erase (Finset.univ : Finset (Fin 5))
    (fun i => frac (S i) (radius n) x) (Finset.mem_univ b)
  rw [hsum n] at hh
  change 1 - ∑ i ∈ (Finset.univ.erase b), frac (S i) (radius n) x = _
  linarith

private lemma no_both {s : Set ℂ} {x : ℂ} (h : full s x) (k : absent s x) : False :=
  one_ne_zero (tendsto_nhds_unique h k)

/-- At adjacent good points the ternary mark reverses sign, including the mixed state `0`. -/
lemma mark_edge (S : Fin 5 → Set ℂ) (c : ℂ → Fin 5)
    (hm : ∀ i, MeasurableSet (S i)) (hi : ∀ i, Independent (S i))
    (hpart : ∀ᵐ z : ℂ, ∀ i, z∈S i ↔ c z=i)
    {a b : Fin 5} {x y : ℂ} (hg : good S a b x) (hg' : good S a b y)
    (hxy : ‖x-y‖=1) : mark S a b x = -mark S a b y := by
  have H {v w : ℂ} (hvw : ‖v-w‖=1) {j k : Fin 5} (hg : good S j k w)
      (hf : full (S j) v) : ¬ full (S j) w ∧ full (S k) w := by
    have t := absent_of_full (hm j) (hi j) hvw hf
    refine ⟨fun h => no_both h t,full_of_others_absent (fun n => sum_frac_partition S c hm hpart n w) ?_⟩
    intro i hh; by_cases e:i=j
    · simpa [e] using t
    · exact hg i e hh
  have yx : ‖y-x‖=1 := (norm_sub_rev _ _).trans hxy
  by_cases h : full (S a) x
  · simp [mark,h,(H hxy hg' h).1,(H hxy hg' h).2]
  by_cases k : full (S b) x
  · have hk := H (j:=b) (k:=a) hxy (fun i h₁ h₂ => hg' i h₂ h₁) k
    simp [mark,h,k,hk.2]
  · have na : ¬ full (S a) y := fun v => k (H yx hg v).2
    have nb : ¬ full (S b) y := fun v => h (H (j:=b) (k:=a) yx (fun i h₁ h₂ => hg i h₂ h₁) v).2
    simp [mark,h,k,na,nb]

/-- An a.e. vanishing trinary mark on a good circle omits *both* marked hues in
area measure on the disk. Combining with `HN.Moser25.not_omit_two` refutes it. -/
lemma omit_of_zero (S : Fin 5 → Set ℂ) (c : ℂ → Fin 5)
    (hm : ∀ i, MeasurableSet (S i)) (hi : ∀ i, Independent (S i))
    (hpart : ∀ᵐ z : ℂ, ∀ i, z∈S i ↔ c z=i) {a b : Fin 5} (p : ℂ)
    (hgood : ∀ᵐ t : ℝ, good S a b (p + (Circle.exp t : ℂ)))
    (hzero : ∀ᵐ t : ℝ, mark S a b (p + (Circle.exp t : ℂ)) = 0) :
    ∀ᵐ z ∂volume.restrict (ball p 2), c z ≠ a ∧ c z ≠ b := by
  have no_old : ∀ᵐ z ∂volume.restrict (closedBall p 2), ¬full (S a) z ∧ ¬full (S b) z := by
    apply ae_ball_of_twoHop_all 0 p (B:={z | ¬full (S a) z ∧ ¬full (S b) z})
    filter_upwards [ae_restrict_of_ae hgood,ae_restrict_of_ae hzero] with t hg hz
    intro s
    let v := p + (Circle.exp t : ℂ)
    let w := twoHop p (t,s)
    change ¬ full (S a) w ∧ ¬ full (S b) w
    have he : ‖w-v‖=1 := by simp [w,v,twoHop,circleMap,Circle.coe_exp]
    have hna : ¬full (S a) v := by intro hh; change mark S a b v=0 at hz; simp [mark,hh] at hz
    have hnb : ¬full (S b) v := by intro hh; change mark S a b v=0 at hz; simp [mark,hna,hh] at hz
    constructor
    · intro hh
      have z := absent_of_full (hm a) (hi a) he hh
      apply hnb (full_of_others_absent (fun n => sum_frac_partition S c hm hpart n v) ?_)
      intro i hb; by_cases e:i=a
      · simpa [e] using z
      · exact hg i e hb
    · intro hh
      have z := absent_of_full (hm b) (hi b) he hh
      apply hna (full_of_others_absent (fun n => sum_frac_partition S c hm hpart n v) ?_)
      intro i ha; by_cases e:i=b
      · simpa [e] using z
      · exact hg i ha e
  have f (i : Fin 5) := (ae_restrict_iff' (hm i)).mp (ae_full (S i))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall no_old,
     ae_restrict_of_ae hpart,ae_restrict_of_ae (f a),ae_restrict_of_ae (f b)] with z h0 hp ha hb
  exact ⟨fun e => h0.1 (ha ((hp _).2 e)),fun e => h0.2 (hb ((hp _).2 e))⟩
end HN.Trinary22
