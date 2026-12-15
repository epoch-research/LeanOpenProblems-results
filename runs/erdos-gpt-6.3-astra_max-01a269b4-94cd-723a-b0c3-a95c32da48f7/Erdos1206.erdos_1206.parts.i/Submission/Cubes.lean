import Submission.Cubes.Density
import Submission.Cubes.Local

/-!
# Partial results on Sidon subsets of the first `N` cubes

These results do not require either of the declarations in `Submission.Spec`.

* `CubeCount.power_sidon` constructs sets of cardinality at least `N^(8/9-ε)`
  for every fixed positive `ε` and sufficiently large `N`.
  `CubeCount.power_lower` is the hereditary version.
* `CubeTransfer.packed_upper` proves an upper estimate of `19*N/20 + 2`.
* `CubeTransfer.limsup_ratio`, `CubeTransfer.tendsto_log_deviation` describe the
  limiting behaviour of the optimal density in terms of finite-prime relaxations.
* `CubeTransfer.two_ended` separates uniform density into positive limsup and
  the weaker uniform avoidance condition `CubeTransfer.TopPositive`.
* `CubeCount.force_mass`, `CubeCount.of_finite_group` concern the weighted count
  of primitive collisions remaining after coloring the roots.
* `CubeCount.Param.local_divergence` shows this count is unbounded if we require
  only a fixed relative width and the existence of a dilation into `1 mod M`.
-/

namespace CubeTransfer
open Finset Filter

/- An upper bound in the other direction.  Use dilations `d` of
   `1³ + 12³ = 9³ + 10³` with `N/120 < d ≤ N/12` and `3 ∤ d`.
   The four-element sets of roots for these dilations are pairwise disjoint. -/
private def indices (n : ℕ) := Ioc (n/120) (n/12) \
    (Ioc (n/360) (n/36)).image (3 * ·)

private lemma many_indices (n : ℕ) : n ≤ 20 * #(indices n) + 40 := by
  let s := Ioc (n/120) (n/12)
  let t := Ioc (n/360) (n/36)
  have h : #s ≤ #(indices n) + #t :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)
  rw [show #s = _ from Nat.card_Ioc _ _, show #t = _ from Nat.card_Ioc _ _] at h
  omega

private lemma good_index {n d : ℕ} (hd : d ∈ indices n) :
    n/120 < d ∧ d ≤ n/12 ∧ ¬3 ∣ d := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hd
  obtain ⟨a,b⟩ := mem_Ioc.mp h
  refine ⟨a,b,?_⟩
  rintro ⟨e,rfl⟩
  exact h' (mem_image.mpr ⟨e,mem_Ioc.mpr (by omega),rfl⟩)

private def hit (d x : ℕ) := x = d ∨ x = 9*d ∨ x = 10*d ∨ x = 12*d

private lemma separated {n d e x : ℕ} (hd : d ∈ indices n) (he : e ∈ indices n)
    (hx : hit d x) (hx' : hit e x) : d=e := by
  obtain ⟨a,b,c⟩ := good_index hd
  obtain ⟨a',b',c'⟩ := good_index he
  unfold hit at hx hx'
  omega

private lemma missing_choice {n : ℕ} {Y : Finset ℕ} (_hn : Y ⊆ Icc 1 n) (h : Safe Y) :
    ∃ f : ℕ → ℕ, (∀ d ∈ indices n, f d ∈ Icc 1 n \ Y) ∧ (∀ d ∈ indices n, hit d (f d)) := by
  have get : ∀ d ∈ indices n, ∃ x ∈ Icc 1 n \ Y, hit d x := by
    intro d hd
    obtain ⟨a,b,_⟩ := good_index hd
    by_contra! h'
    have hm : ∀ x, hit d x → x ∈ Y := by
      intro x hx
      by_contra hn
      exact h' x (mem_sdiff.mpr ⟨mem_Icc.mpr (by unfold hit at hx; omega),hn⟩) hx
    have he := h (hm d (by simp [hit])) (hm (12*d) (by simp [hit]))
      (hm (9*d) (by simp [hit])) (hm (10*d) (by simp [hit])) (by ring)
    omega
  choose! f hf hg using get
  exact ⟨f,hf,hg⟩

lemma packed_card {n : ℕ} {Y : Finset ℕ} (hY : Y ⊆ Icc 1 n) (h : Safe Y) :
    20 * Y.card ≤ 19 * n + 40 := by
  obtain ⟨f,hf,hg⟩ := missing_choice hY h
  have hle := card_le_card_of_injOn f (fun _ hi ↦ hf _ hi)
    (fun i hi j hj e ↦ separated hi hj (hg _ hi) (e.symm ▸ hg _ hj))
  rw [card_sdiff_of_subset hY,Nat.card_Icc] at hle
  have hcard := card_le_card hY
  rw [Nat.card_Icc] at hcard
  have := many_indices n
  omega

/-- The optimum satisfies `opt n ≤ (19/20) n + 2`. -/
theorem packed_upper (n : ℕ) : opt n ≤ 19/20 * (n:ℝ) + 2 := by
  obtain ⟨Y,hY,h,hy⟩ := best_attained (Icc 1 n)
  have hh : (20:ℝ) * Y.card ≤ 19 * n + 40 := by exact_mod_cast packed_card hY h
  rw [opt, ← hy]
  linarith

/-- A ceiling on the limiting density of the finite-prime relaxations. -/
theorem D_upper : D ≤ 19/20 := by
  by_contra! hd
  let a := (D + 19/20)/2
  have ha : a < D := by unfold a; linarith
  have hp : 0 < a-19/20 := by unfold a; linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (2/(a-19/20))
  obtain ⟨n,h,hn⟩ := ((frequently_gt_below_D ha).and_eventually
    (eventually_gt_atTop M)).exists
  have h₁ := (div_lt_iff₀ hp).mp (hM.trans (Nat.cast_lt.mpr hn))
  have h₂ : 0 < (n:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hn)
  rw [ratio,lt_div_iff₀ h₂] at h
  linarith [packed_upper n]

/-- The 1729 packing leaves every multiple of 27 untouched. The missing roots
in this subinterval of multiples can therefore be counted a second time, independently. -/
lemma packing_step {n : ℕ} {Y : Finset ℕ} (hY : Y ⊆ Icc 1 n) (h : Safe Y) :
    ∃ Z ⊆ Icc 1 (n/27), Safe Z ∧ 20 * Y.card + n + 20 * (n/27) ≤
      20 * n + 20 * Z.card + 40 := by
  let I := Icc 1 (n/27)
  let Z := I.filter fun i ↦ 27*i ∈ Y
  have hz : Z ⊆ I := filter_subset ..
  refine ⟨Z,hz,h.div_image (by decide : 0 < 27) (fun i hi ↦ (mem_filter.mp hi).2),?_⟩
  obtain ⟨f,hf,hg⟩ := missing_choice hY h
  let F := (I \ Z).image (27 * ·)
  have hF : F ⊆ Icc 1 n \ Y := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    have hc := mem_Icc.mp ha
    exact mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),fun hk ↦ hb (mem_filter.mpr ⟨ha,hk⟩)⟩
  have hs : ∀ d ∈ indices n, f d ∈ (Icc 1 n \ Y) \ F := by
    intro d hd
    refine mem_sdiff.mpr ⟨hf d hd,?_⟩
    intro he
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    have h₁ := (good_index hd).2.2
    have h₂ := hg d hd
    unfold hit at h₂
    omega
  have hl := card_le_card_of_injOn f (fun _ hi ↦ hs _ hi)
    (fun i hi j hj e ↦ separated hi hj (hg _ hi) (e.symm ▸ hg _ hj))
  have hc := card_le_card hF
  have he : #F = #I - #Z := by
    unfold F
    rw [card_image_of_injective _ (mul_right_injective₀ (by decide : (27:ℕ) ≠ 0)),card_sdiff_of_subset hz]
  rw [card_sdiff_of_subset hF] at hl
  rw [card_sdiff_of_subset hY,Nat.card_Icc] at hl hc
  have hk := card_le_card hY
  rw [Nat.card_Icc] at hk
  unfold I at he
  rw [Nat.card_Icc] at he
  have := many_indices n
  omega

/-- Iterating once improves the coefficient from `19/20` to `128/135`. -/
theorem twice_upper (n : ℕ) : opt n ≤ 128/135 * (n:ℝ) + 81/20 := by
  obtain ⟨Y,hY,h,hy⟩ := best_attained (Icc 1 n)
  obtain ⟨Z,hZ,h',hz⟩ := packing_step hY h
  have ha := packed_card hZ h'
  have hb : 540 * Y.card ≤ 512*n + 2187 := by omega
  rw [opt,← hy]
  have hc : (540:ℝ) * Y.card ≤ 512*n + 2187 := by exact_mod_cast hb
  linarith

end CubeTransfer
