import Submission.Radial.Defs

/-! # Translation-invariant means on discrete abelian groups

A box is averaged with multiplicity: distinct coefficient tuples need not give distinct
points of the group. A generator in the box changes its average by at most `2*C/(n+1)`,
independently of the other generators and without any torsion or countability hypothesis.
We take all scalar limits along one ultrafilter refining the directed net of boxes.
-/

noncomputable section
namespace Radial
namespace MeanBox

open Finset Filter Topology

/-- Normalized average of the entries with indices `0, …, n`. -/
private def seg (n : ℕ) (u : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range (n+1), u k) / ((n : ℝ)+1)

private lemma seg_const (n : ℕ) (c : ℝ) : seg n (fun _ => c) = c := by
  simp [seg, nsmul_eq_mul]; field_simp

private lemma seg_add (n : ℕ) (u v : ℕ → ℝ) :
    seg n (fun k => u k + v k) = seg n u + seg n v := by
  simp only [seg, sum_add_distrib, add_div]

private lemma seg_smul (n : ℕ) (r : ℝ) (u : ℕ → ℝ) :
    seg n (fun k => r * u k) = r * seg n u := by
  simp only [seg, ← mul_sum, mul_div_assoc]

private lemma seg_mono (n : ℕ) {u v : ℕ → ℝ} (h : ∀ k, u k ≤ v k) : seg n u ≤ seg n v :=
  div_le_div_of_nonneg_right (sum_le_sum fun k _ => h k) (by positivity)

private lemma seg_close (n : ℕ) {u v : ℕ → ℝ} {c : ℝ} (h : ∀ k, |u k - v k| ≤ c) :
    |seg n u - seg n v| ≤ c := by
  apply abs_sub_le_iff.mpr
  constructor
  · have hh := seg_mono n (fun k => show u k ≤ v k + c by linarith [(abs_sub_le_iff.mp (h k)).1])
    rw [seg_add, seg_const] at hh
    linarith
  · have hh := seg_mono n (fun k => show v k ≤ u k + c by linarith [(abs_sub_le_iff.mp (h k)).2])
    rw [seg_add, seg_const] at hh
    linarith

private lemma seg_step (n : ℕ) (u : ℕ → ℝ) {C : ℝ} (h : ∀ k, |u k| ≤ C) :
    |seg n (fun k => u (k+1)) - seg n u| ≤ (2*C)/((n : ℝ)+1) := by
  have tel : (∑ k ∈ range (n+1), u (k+1)) - (∑ k ∈ range (n+1), u k) = u (n+1) - u 0 := by
    linarith only [sum_range_succ' u (n+1), sum_range_succ u (n+1)]
  rw [seg, seg, ← sub_div, tel, abs_div, abs_of_pos (show 0 < (n : ℝ)+1 by positivity)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [h (n+1), h 0])) (by positivity)

variable {G : Type*} [AddCommGroup G]

/-- Iterated normalized segment averages, i.e. the pushforward of the uniform box law. -/
private def box (n : ℕ) : List G → (G → ℝ) → G → ℝ
  | [], f, x => f x
  | a :: l, f, x => seg n fun k => box n l f (x + k • a)

private lemma box_const (n : ℕ) (l : List G) (c : ℝ) (x : G) : box n l (fun _ => c) x = c := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [box, ih, seg_const]

private lemma box_add (n : ℕ) (l : List G) (f g : G → ℝ) (x : G) :
    box n l (fun y => f y + g y) x = box n l f x + box n l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [box, ih, seg_add]

private lemma box_smul (n : ℕ) (l : List G) (r : ℝ) (f : G → ℝ) (x : G) :
    box n l (fun y => r * f y) x = r * box n l f x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [box, ih, seg_smul]

private lemma box_mono (n : ℕ) (l : List G) {f g : G → ℝ} (h : ∀ y, f y ≤ g y) (x : G) :
    box n l f x ≤ box n l g x := by
  induction l generalizing x with
  | nil => exact h x
  | cons a l ih => exact seg_mono n fun k => ih _

private lemma box_bound (n : ℕ) (l : List G) {f : G → ℝ} {C : ℝ} (h : ∀ y, |f y| ≤ C) (x : G) :
    |box n l f x| ≤ C := by
  apply abs_le.mpr
  constructor
  · simpa only [box_const] using box_mono n l (fun y => (abs_le.mp (h y)).1) x
  · simpa only [box_const] using box_mono n l (fun y => (abs_le.mp (h y)).2) x

private lemma box_translate (n : ℕ) (l : List G) (f : G → ℝ) (h x : G) :
    box n l (fun y => f (y+h)) x = box n l f (x+h) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [box, ih, add_right_comm x h]

private lemma box_boundary (n : ℕ) (l : List G) {f : G → ℝ} {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    {h : G} (hh : h ∈ l) (x : G) :
    |box n l f (x+h) - box n l f x| ≤ (2*C)/((n : ℝ)+1) := by
  induction l generalizing x with
  | nil => simp at hh
  | cons a l ih =>
    rcases List.mem_cons.mp hh with rfl | hh
    · simpa only [box, succ_nsmul, ← add_assoc, add_right_comm x h] using
        seg_step n (fun k => box n l f (x + k • h)) (fun k => box_bound n l hb _)
    · apply seg_close
      intro k
      simpa only [add_right_comm x h] using ih hh (x + k • a)

/-- The common index, ordered by inclusion of generators and the usual order on box lengths. -/
private abbrev Idx (G : Type*) := Finset G × ℕ

private def ultr (G : Type*) : Ultrafilter (Idx G) := by
  classical exact Ultrafilter.of atTop

private def entry (f : G → ℝ) (i : Idx G) : ℝ := box i.2 i.1.toList f 0

private def limitAvg (f : G → ℝ) : ℝ := (ultr G : Filter (Idx G)).limUnder (entry f)

private lemma entry_lim {f : G → ℝ} (hf : Bd f) :
    Tendsto (entry f) (ultr G : Filter (Idx G)) (𝓝 (limitAvg f)) := by
  obtain ⟨C, hC⟩ := hf
  apply tendsto_nhds_limUnder
  have hm : Set.Icc (-C) C ∈ (ultr G).map (entry f) := by
    change ∀ᶠ i : Idx G in (ultr G : Filter (Idx G)), entry f i ∈ Set.Icc (-C) C
    exact Filter.Eventually.of_forall (fun i => abs_le.mp (box_bound i.2 i.1.toList hC 0))
  obtain ⟨r, _, hr⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨r, hr⟩

private lemma entry_lim_shift {f : G → ℝ} (hf : Bd f) (h : G) :
    Tendsto (fun i => entry (fun x => f (x+h)) i - entry f i) (ultr G : Filter (Idx G)) (𝓝 0) := by
  classical
  obtain ⟨C, hC⟩ := hf
  apply Tendsto.mono_left _ (Ultrafilter.of_le atTop)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hg : ∀ᶠ i : Idx G in atTop, h ∈ i.1 :=
    (eventually_ge_atTop (({h} : Finset G),0)).mono fun i hi => hi.1 (by simp)
  have hn : Tendsto (fun i : Idx G => i.2) atTop atTop := by
    exact tendsto_atTop.2 (fun n => (eventually_ge_atTop ((∅ : Finset G),n)).mono fun _ hi => hi.2)
  refine squeeze_zero' (g := fun i : Idx G => (2*C)/((i.2 : ℝ)+1)) (.of_forall fun _ => abs_nonneg _) ?_ ?_
  · filter_upwards [hg] with i hi
    simpa only [Function.comp_apply, entry, box_translate] using box_boundary i.2 i.1.toList hC (mem_toList.mpr hi) 0
  · simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (2*C)).comp ((tendsto_add_atTop_nat 1).comp hn)

/-- The normalized positive invariant functional obtained from the directed net of boxes. -/
def mean (G : Type*) [AddCommGroup G] : IM G where
  avg := limitAvg
  add f g hf hg := by
    apply Tendsto.limUnder_eq
    change Tendsto (fun i : Idx G => box i.2 i.1.toList (fun x => f x + g x) 0) _ _
    simpa only [entry, box_add] using (entry_lim hf).add (entry_lim hg)
  smul c f hf := by
    apply Tendsto.limUnder_eq
    change Tendsto (fun i : Idx G => box i.2 i.1.toList (fun x => c * f x) 0) _ _
    simpa only [entry, box_smul] using (entry_lim hf).const_mul c
  mono f g hf hg h := le_of_tendsto_of_tendsto (entry_lim hf) (entry_lim hg)
    (.of_forall (fun i => box_mono i.2 i.1.toList h 0))
  const c := by
    apply Tendsto.limUnder_eq
    change Tendsto (fun i : Idx G => box i.2 i.1.toList (fun _ => c) 0) _ _
    simpa only [box_const] using (tendsto_const_nhds (x := c) (f := (ultr G : Filter (Idx G))))
  shift f hf h := by
    have hs := (entry_lim_shift hf h).add (entry_lim hf)
    apply Tendsto.limUnder_eq
    simpa only [sub_add_cancel, zero_add] using hs

end MeanBox

/-- Every additive abelian group has a translation-invariant mean on bounded real functions. -/
theorem existsIM (G : Type*) [AddCommGroup G] : Nonempty (IM G) := ⟨MeanBox.mean G⟩

/-- Pointwise nonnegativity of a bounded scalar function implies nonnegativity of its mean. -/
theorem IM.avg_nonneg {G : Type*} [AddCommGroup G] (m : IM G) {f : G → ℝ} (hf : Bd f)
    (h : ∀ t, 0 ≤ f t) : 0 ≤ m.avg f := by
  simpa only [m.const] using m.mono (fun _ => 0) f ⟨0, fun _ => abs_zero.le⟩ hf h

/-- A normalized monotone mean preserves a uniform absolute-value bound. -/
theorem IM.abs_avg_le {G : Type*} [AddCommGroup G] (m : IM G) {f : G → ℝ} {C : ℝ}
    (hf : ∀ t, |f t| ≤ C) : |m.avg f| ≤ C := by
  apply abs_le.mpr
  constructor
  · simpa only [m.const] using m.mono _ _ ⟨|-C|, fun _ => le_rfl⟩ ⟨C, hf⟩
      (fun t => (abs_le.mp (hf t)).1)
  · simpa only [m.const] using m.mono _ _ ⟨C, hf⟩ ⟨|C|, fun _ => le_rfl⟩
      (fun t => (abs_le.mp (hf t)).2)

end Radial
