import Submission.NearGrid

/-! At most nine ordered shell pairs contribute locally. The excluded
non-neighboring shells have vanishing smooth mass by the kernel tail bound. -/

noncomputable section
namespace Erdos66.NearMean
open Filter Finset Topology Schedule
variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {pad : Bool}
variable {S : Ladder P a r F c pad} {A : Geom.Layout} {lag : ℕ}

open Classical in
def nearSites (A : Geom.Layout) (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun x ↦ Adj (A.stage x) (A.stage (n-x))

def nearPairs (A : Geom.Layout) (n : ℕ) : Finset (ℕ × ℕ) := (nearSites A n).image (stages A n)

@[simp] lemma mem_nearSites {x n : ℕ} : x ∈ nearSites A n ↔ x ≤ n ∧ Adj (A.stage x) (A.stage (n-x)) := by
  classical simp [nearSites]

lemma mem_nearPairs {s t n : ℕ} : (s,t) ∈ nearPairs A n ↔ Adj s t ∧ (slice A s t n).Nonempty := by
  classical
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := mem_image.mp h; obtain ⟨hxn,hst⟩ := mem_nearSites.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (A.stage x,A.stage (n-x)) = (s,t) from e)
    exact ⟨hst,x,mem_slice.mpr ⟨hxn,rfl,rfl⟩⟩
  · rintro ⟨h,x,hx⟩; obtain ⟨hn,rfl,rfl⟩ := mem_slice.mp hx
    exact mem_image.mpr ⟨x,mem_nearSites.mpr ⟨hn,h⟩,rfl⟩

/-- Count each ordered summand exactly once. -/
lemma sum_slices (A : Geom.Layout) (n : ℕ) (f : ℕ → ℝ) :
    ∑ z ∈ nearPairs A n, ∑ x ∈ slice A z.1 z.2 n, f x = ∑ x ∈ nearSites A n, f x := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := stages A n) (t := nearPairs A n) (fun x hx ↦ mem_image_of_mem _ hx) f]
  apply sum_congr rfl
  rintro ⟨s,t⟩ hz
  apply sum_congr _ fun _ _ ↦ rfl
  ext x; simp only [mem_slice,mem_filter,mem_nearSites,stages,Prod.mk.injEq]
  constructor
  · rintro ⟨h,hs,ht⟩; exact ⟨⟨h,hs ▸ ht ▸ (mem_nearPairs.mp hz).1⟩,hs,ht⟩
  · rintro ⟨⟨h,_⟩,hs,ht⟩; exact ⟨h,hs,ht⟩

private def tailIndex (S : Ladder P a r F c pad) (lag n : ℕ) := S.occ lag n + lag - 1

/-- Largest endpoint needed for the smooth tail, independently of which of
the two large stages the bigger summand occupies. -/
def tailCut (S : Ladder P a r F c pad) (lag n : ℕ) := S.B (tailIndex S lag n)

theorem tendsto_tail_size (S : Ladder P a r F c pad) {lag : ℕ} (hd : 1 ≤ lag) :
    Tendsto (fun n : ℕ ↦ ((tailCut S lag n:ℝ)+1)/n) atTop (𝓝 0) := by
  have hidx : Tendsto (tailIndex S lag) atTop atTop := by
    apply tendsto_atTop.2; intro k
    filter_upwards [(S.tendsto_occ lag).eventually_ge_atTop (k+1)] with n hn
    dsimp only [tailIndex]; omega
  have h := ((tendsto_gap S).comp hidx).const_mul 2
  rw [mul_zero] at h
  apply squeeze_zero' (.of_forall fun _ ↦ by positivity) _ h
  filter_upwards [eventually_ge_atTop (S.B lag)] with n hn
  let k := tailIndex S lag n
  have he : k+1 = S.occ lag n+lag := by dsimp [k,tailIndex]; omega
  have h₁ : S.B (k+1) ≤ n := he ▸ (S.occ_spec hn).1
  have h₂ : 1 ≤ (S.B k:ℝ) := by exact_mod_cast S.B_pos k
  change ((S.B k:ℝ)+1)/n ≤ 2*((S.B k:ℝ)/S.B (k+1))
  rw [← mul_div_assoc]; gcongr
  · exact_mod_cast S.B_pos _
  · linarith only [h₂]

theorem eventually_tail_cut (S : Ladder P a r F c pad) {lag : ℕ} (hd : 1 ≤ lag) :
    ∀ᶠ n : ℕ in atTop, 2 * tailCut S lag n ≤ n := by
  filter_upwards [(tendsto_tail_size S hd).eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    eventually_gt_atTop 0] with n h hn
  rw [div_lt_div_iff₀ (by exact_mod_cast hn) (by norm_num)] at h
  exact_mod_cast (show 2*(tailCut S lag n:ℝ) ≤ n by linarith only [h])

lemma stage_upper (H : S.Aligned lag A) {s x : ℕ} (hx : A.stage x=s) : x < S.B (s+lag+1) :=
  (S.occ_eq_iff'.1 (H.stage_eq ▸ hx)).2

lemma far_in_tail (H : S.Aligned lag A) {x n : ℕ} (hx : x ≤ n) (hf : ¬ Adj (A.stage x) (A.stage (n-x))) :
    x ≤ tailCut S lag n ∨ n-x ≤ tailCut S lag n := by
  have hs : A.stage x ≤ S.occ lag n := H.stage_eq ▸ S.occ_mono lag hx
  have ht : A.stage (n-x) ≤ S.occ lag n := H.stage_eq ▸ S.occ_mono lag (Nat.sub_le ..)
  unfold Adj at hf; unfold tailCut tailIndex
  by_cases h : A.stage x+1 < A.stage (n-x)
  · exact Or.inl ((stage_upper H (s := A.stage x) rfl).le.trans (S.B_strict.monotone (by omega)))
  · exact Or.inr ((stage_upper H (s := A.stage (n-x)) rfl).le.trans (S.B_strict.monotone (by omega)))

/-- Mature near indices all lie in `[occ(n)-2,occ(n)]`. -/
theorem eventually_near_window (H : S.Aligned lag A) (hd : 1 ≤ lag) : ∀ᶠ n in atTop,
    ∀ z ∈ nearPairs A n, S.occ lag n - 2 ≤ min z.1 z.2 ∧ max z.1 z.2 ≤ S.occ lag n := by
  filter_upwards [eventually_tail_cut S hd] with n hn z hz
  obtain ⟨⟨hs,ht⟩,x,hx⟩ := mem_nearPairs.mp hz
  obtain ⟨hxn,he₁,he₂⟩ := mem_slice.mp hx
  have h₁ : z.1 ≤ S.occ lag n := he₁ ▸ H.stage_eq ▸ S.occ_mono lag hxn
  have h₂ : z.2 ≤ S.occ lag n := he₂ ▸ H.stage_eq ▸ S.occ_mono lag (Nat.sub_le ..)
  suffices h : S.occ lag n ≤ max z.1 z.2 + 1 by omega
  by_contra! h
  have hx₁ : x < tailCut S lag n := (stage_upper H he₁).trans_le (S.B_strict.monotone <| by dsimp [tailIndex]; omega)
  have hx₂ : n-x < tailCut S lag n := (stage_upper H he₂).trans_le (S.B_strict.monotone <| by dsimp [tailIndex]; omega)
  omega

theorem eventually_card_nearPairs (H : S.Aligned lag A) (hd : 1 ≤ lag) :
    ∀ᶠ n in atTop, (nearPairs A n).card ≤ 9 := by
  filter_upwards [eventually_near_window H hd] with n hn
  let U := Icc (S.occ lag n-2) (S.occ lag n)
  have hsub : nearPairs A n ⊆ U ×ˢ U := by
    intro z hz; obtain ⟨h,h'⟩ := hn z hz; simp only [U,mem_product,mem_Icc]; omega
  have hcard : U.card ≤ 3 := by simp only [U,Nat.card_Icc]; omega
  exact (card_le_card hsub).trans ((card_product ..) ▸ Nat.mul_le_mul hcard hcard)

/-- Uniform lifting from the larger stage index to all active near pairs at a
target. In particular, stages 0 and 1 never survive at large targets. -/
theorem eventually_on_pairs (H : S.Aligned lag A) (hd : 1 ≤ lag) {Q : ℕ → Prop} (hQ : ∀ᶠ j in atTop, Q j) :
    ∀ᶠ n in atTop, ∀ z ∈ nearPairs A n, Q (max z.1 z.2) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hQ
  filter_upwards [eventually_near_window H hd,(S.tendsto_occ lag).eventually_ge_atTop (J+2)] with n hn hn' z hz
  exact hJ _ (by have := hn z hz; omega)

private lemma two_tails {n X : ℕ} {T : Finset ℕ} (hT : T ⊆ range (n+1))
    (hcover : ∀ x ∈ T, x ≤ X ∨ n-x ≤ X) :
    ∑ x ∈ T, smooth n x ≤ 2 * ∑ x ∈ range (X+1), smooth n x := by
  classical
  let v x := if x ≤ X then smooth n x else 0
  have hv (x) : 0 ≤ v x := by dsimp [v]; split <;> simp [smooth_nonneg]
  have hm : ∑ x ∈ range (n+1), v x ≤ ∑ x ∈ range (X+1), smooth n x := by
    dsimp only [v]; rw [←sum_filter]; exact sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)) (fun _ _ _ ↦ smooth_nonneg ..)
  calc
    _ ≤ ∑ x ∈ T, (v x + v (n-x)) := sum_le_sum fun x hx ↦ by
      rcases hcover x hx with hs | hs
      · exact (show smooth n x = v x by simp [v,hs]) ▸ (le_add_of_nonneg_right (hv (n-x)))
      · have hxn : x ≤ n := Nat.le_of_lt_succ (mem_range.mp (hT hx))
        have he : v (n-x) = smooth n x := by simp [v,hs,smooth,Nat.sub_sub_self hxn,mul_comm]
        rw [←he]; exact le_add_of_nonneg_left (hv x)
    _ ≤ ∑ x ∈ range (n+1), (v x + v (n-x)) := sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ ↦ add_nonneg (hv _) (hv _))
    _ ≤ _ := by
      have e := sum_range_reflect v (n+1); simp only [Nat.add_one_sub_one] at e
      rw [sum_add_distrib,e]; linarith only [hm]

/-- The ordinary smooth mass restricted to all neighboring ordered stage
pairs has the same leading constant as the full kernel convolution. -/
theorem tendsto_smooth_near (H : S.Aligned lag A) (hd : 1 ≤ lag) :
    Tendsto (fun n : ℕ ↦ (∑ x ∈ nearSites A n, smooth n x) / Real.log n) atTop (𝓝 1) := by
  classical
  let T n := (range (n+1)).filter fun x ↦ ¬ Adj (A.stage x) (A.stage (n-x))
  have hfar : Tendsto (fun n : ℕ ↦ (∑ x ∈ T n, smooth n x) / Real.log n) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun n ↦ div_nonneg (sum_nonneg fun _ _ ↦ smooth_nonneg ..) (Real.log_natCast_nonneg _)) _
      (show Tendsto (fun n : ℕ ↦ 4 * Real.sqrt (((tailCut S lag n:ℝ)+1)/n)) atTop (𝓝 0) by
        simpa using (tendsto_tail_size S hd).sqrt.const_mul 4)
    filter_upwards [eventually_tail_cut S hd] with n hn
    have h := two_tails (T := T n) (filter_subset ..) (fun x hx ↦
      far_in_tail H (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)) (mem_filter.mp hx).2)
    have h' := div_le_div_of_nonneg_right h (Real.log_natCast_nonneg n)
    rw [mul_div_assoc] at h'
    have hcut := Kernel.rho_tail_le ((Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (Nat.mul_comm 2 _ ▸ hn))
    change _ ≤ 2 * Real.sqrt (((tailCut S lag n:ℝ)+1)/n) at hcut
    exact h'.trans (by dsimp only [smooth]; linarith only [hcut])
  have hc := Kernel.tendsto_rho_convolution.sub hfar; rw [sub_zero] at hc
  apply hc.congr; intro n
  have he := sum_filter_add_sum_filter_not (range (n+1)) (fun x ↦ Adj (A.stage x) (A.stage (n-x))) (smooth n)
  change (∑ x ∈ nearSites A n, smooth n x) + (∑ x ∈ T n, smooth n x) = _ at he
  change (∑ x ∈ range (n+1), smooth n x) / _ - _ = _
  rw [←he,add_div]; ring

end Erdos66.NearMean
