import Submission.B.Rank

noncomputable section
namespace Erdos104.B
open Erdos104 D A M W T Z H P L Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z}

-- If the two arms are both too small, the affine relation forces the base value to vanish.
private lemma small_arms {K A B C X Y Z : ℝ} (hk : 0 ≤ K) (ha : 1 ≤ K * |A|)
    (hb : |B| ≤ 2*K) (hc : |C| ≤ 2*K) (hr : A*X + B*Y + C*Z = 0)
    (hy : 8*K^2*|Y| ≤ |X|) (hz : 8*K^2*|Z| ≤ |X|) : X = 0 := by
  have he : A*X = -(B*Y + C*Z) := by linarith only [hr]
  have h : |X| ≤ K * (2*K*|Y| + 2*K*|Z|) := calc
    |X| ≤ K * |A| * |X| := le_mul_of_one_le_left (abs_nonneg _) ha
    _ = K * |B*Y + C*Z| := by rw [mul_assoc, ← abs_mul, he, abs_neg]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hk
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  exact abs_eq_zero.mp (le_antisymm (by linarith only [h,hy,hz]) (abs_nonneg _))

private lemma trio_zero (t : Trio z) (hh : EquippedLab h C) (u : Vec ι) (q : R)
    (hs : ∀ j : R, j ≠ q → 8*a.K^2*|u ⬝ᵥ h.val (t.lines j)| ≤ |u ⬝ᵥ h.val (t.lines q)|) :
    u ⬝ᵥ h.val (t.lines q) = 0 := by
  have hk : 0 ≤ a.K := zero_le_one.trans a.hk
  have hsep (i j : R) (hne : i ≠ j) : 1 ≤ a.K * |(t.lines i).m - (t.lines j).m| :=
    Line.sep (by rwa [t.role, t.role])
  have hmag (i j : R) : |(t.lines i).m - (t.lines j).m| ≤ 2*a.K := by
    refine (abs_sub _ _).trans ?_
    linarith only [(t.lines i).mag, (t.lines j).mag]
  have hr := t.rel hh u
  unfold L.rel at hr
  fin_cases q
  · exact small_arms hk (hsep 1 2 (by decide)) (hmag 2 0) (hmag 0 1) hr
      (hs 1 (by decide)) (hs 2 (by decide))
  · refine small_arms hk (hsep 2 0 (by decide)) (hmag 0 1) (hmag 1 2) ?_
      (hs 2 (by decide)) (hs 0 (by decide))
    rw [add_comm, ← add_assoc]
    exact hr
  · refine small_arms hk (hsep 0 1 (by decide)) (hmag 1 2) (hmag 2 0) ?_
      (hs 0 (by decide)) (hs 1 (by decide))
    rw [add_assoc, add_comm]
    exact hr

private def usable (h : Lab Y ι) (l : Line z) (u : Vec ι) (i : ℕ) (e : Edge) : Prop :=
  ∃ j : R, j ≠ l.role ∧ v e j ∈ center z i ∧
    |u ⬝ᵥ h.val l| ≤ 8*a.K^2*|u ⬝ᵥ rep h z i (v e j)|

open scoped Classical in
private lemma rare (hh : EquippedLab h C) {x r : ℝ}
    (ha : ∀ t : Trio z, Along t l → |t.pt.1-x| ≤ r →
      ∀ j : R, (t.lines j).role ≠ l.role → central (t.lines j))
    {d : ℝ} (hd : 0 < d) (u : Vec ι) (hne : u ⬝ᵥ h.val l ≠ 0) :
    ∀ᶠ i in z.U, (((star (z.atI i) (l.seq i) x r).filter
      (fun e => ¬ usable h l u i e)).card : ℝ) < d/2*(k i:ℝ) := by
  by_contra hbad
  let S := fun i => (star (z.atI i) (l.seq i) x r).filter fun e => ¬ usable h l u i e
  have hb : ∀ᶠ i in z.U, d/2*(k i:ℝ) ≤ (S i).card :=
    (Ultrafilter.eventually_not.mpr hbad).mono fun _ hi => le_of_not_gt hi
  have hs : ∀ᶠ i in z.U, S i ⊆ star (z.atI i) (l.seq i) x r :=
    Eventually.of_forall fun _ => Finset.filter_subset _ _
  obtain ⟨t,ht,he,hx⟩ := choose_trio hs (half_pos hd) hb
  apply hne
  rw [← ht.data.2.2 h]
  refine trio_zero t hh u l.role ?_
  intro j hj
  rw [ht.data.2.2 h]
  have hc : Continuous (fun y : Vec ι => u ⬝ᵥ y) := continuous_const.dotProduct continuous_id
  have htend : Tendsto (fun i => u ⬝ᵥ rep h z i ((t.lines j).seq i)) z.U
      (𝓝 (u ⬝ᵥ h.val (t.lines j))) := (hc.tendsto _).comp (observe hh (t.lines j).home_probe)
  refine le_of_tendsto (htend.abs.const_mul _) ?_
  filter_upwards [he, t.matchV, ha t ht hx j (by rwa [t.role])] with i hi hv hm
  apply le_of_not_ge
  intro hge
  apply (Finset.mem_filter.mp hi).2
  refine ⟨j,hj,?_,?_⟩ <;> rw [hv j]
  · exact hm
  · exact hge

-- Pick a single witness on each usable edge. Its role is the first coordinate,
-- so even when the choice of role varies the selected vertices are distinct.
private lemma usable_sum {i : ℕ} {x r : ℝ} {u : Vec ι} {S : System}
    (hf : (l.seq i).1 = l.role) (hs : S ⊆ star (z.atI i) (l.seq i) x r)
    (hu : ∀ e ∈ S, usable h l u i e) :
    (S.card:ℝ)*(u ⬝ᵥ h.val l)^2 ≤ 64*a.K^4*nrm h z u i := by
  classical
  unfold usable at hu
  choose! j hw using hu
  let g := fun e => v e (j e)
  have hinj : Set.InjOn g ↑S := by
    intro e he f he' heq
    have hj : j e = j f := congrArg Prod.fst heq
    have hne : (l.seq i).1 ≠ j e := by rw [hf]; exact (hw e he).1.symm
    change v e (j e) = v f (j f) at heq
    rw [← hj] at heq
    exact arm_inj _ _ x r hne (hs he) (hs he') heq
  have hsub : S.image g ⊆ center z i := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact (hw e he).2.1
  calc
    _ = ∑ _e ∈ S, (u ⬝ᵥ h.val l)^2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ S, 64*a.K^4*(u ⬝ᵥ rep h z i (g e))^2 := by
      refine Finset.sum_le_sum fun e he => ?_
      have hp := pow_le_pow_left₀ (abs_nonneg _) (hw e he).2.2 2
      rw [sq_abs, mul_pow, sq_abs, show (8*a.K^2)^2 = 64*a.K^4 by ring] at hp
      exact hp
    _ = 64*a.K^4 * ∑ p ∈ S.image g, (u ⬝ᵥ rep h z i p)^2 := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) (by positivity)

theorem arms {l : Line z} (hl : central l) (hh : EquippedLab h C) {x r : ℝ}
    (ha : ∀ t : Trio z, Along t l → |t.pt.1-x| ≤ r →
      ∀ j : R, (t.lines j).role ≠ l.role → central (t.lines j))
    {d : ℝ} (hd : 0 < d)
    (hs : ∀ᶠ i in z.U, d*(k i:ℝ) ≤ (star (z.atI i) (l.seq i) x r).card)
    (u : Vec ι) : ∀ᶠ i in z.U,
    d*(k i:ℝ)*(u ⬝ᵥ h.val l)^2 ≤ 1000*a.K^4*nrm h z u i := by
  classical
  have hn (i : ℕ) : 0 ≤ nrm h z u i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hu : u ⬝ᵥ h.val l = 0
  · filter_upwards [hl] with i _
    rw [hu, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (by positivity) (hn i)
  filter_upwards [hs, rare hh ha hd u hu, l.fixed] with i hsize hbad hf
  let S := (star (z.atI i) (l.seq i) x r).filter (usable h l u i)
  have hg : d/2*(k i:ℝ) ≤ S.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := star (z.atI i) (l.seq i) x r)
      (usable h l u i), Nat.cast_add S.card _] at hsize
    unfold S
    linarith only [hsize, hbad]
  have hsum := usable_sum (h := h) (u := u) (S := S) (x := x) (r := r) hf
    (Finset.filter_subset _ _) (fun _ he => (Finset.mem_filter.mp he).2)
  have hhalf := (mul_le_mul_of_nonneg_right hg (sq_nonneg _)).trans hsum
  linarith only [hhalf, mul_nonneg (show 0 ≤ a.K^4 by positivity) (hn i)]

end Erdos104.B
