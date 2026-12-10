import Mathlib

/-!
# Interior rank disks use few lines

Quantitative local bound on the number of original lines over a disk in the zonogon of
normal ranks, in terms of pair flags in a slightly larger disk. No combinatorial resolution
of multiple crossings or construction of an adjacent-swap tiling is needed.
-/

namespace Erdos101.RankRoster

open Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {ι : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The first `k` entries, with all ties at the cutoff included. -/
private def firstBlock (s : Finset ι) (T : ι → ℝ) (k : ℕ) : Finset ι :=
  s.filter fun i => (s.filter fun j => T j < T i).card < k

private lemma prefix_card (s : Finset ι) (T : ι → ℝ) {k : ℕ} (hk : k ≤ s.card) :
    k ≤ (firstBlock s T k).card := by
  classical
  let t := firstBlock s T k
  change k ≤ t.card
  by_contra! h
  obtain ⟨y, hys, hyt⟩ := Finset.exists_mem_notMem_of_card_lt_card (h.trans_le hk)
  obtain ⟨x, hx, hmin⟩ := (s \ t).exists_min_image T ⟨y, Finset.mem_sdiff.mpr ⟨hys,hyt⟩⟩
  have hs : s.filter (fun j => T j < T x) ⊆ t := by
    intro j hj
    by_contra hn
    exact (Finset.mem_filter.mp hj).2.not_ge (hmin j (Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp hj).1, hn⟩))
  apply (Finset.mem_sdiff.mp hx).2
  exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, (Finset.card_le_card hs).trans_lt h⟩

private def coeff (v c : ℝ) : ℝ := if v = 0 then c else if 0 < v then 1 else 0

private lemma coeff_bounds (v : ℝ) {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) :
    coeff v c ∈ Set.Icc (0:ℝ) 1 := by
  unfold coeff
  split_ifs <;> simp_all

/-- Strict ranks (`c=0`) or centered ranks (`c=1/2`) along a parametrized line;
`a_j t+b_j` is the signed height over the jth input line. -/
def track (I : Finset ι) (n : ι → V) (a b : ι → ℝ) (c t : ℝ) : V :=
  ∑ i ∈ I, coeff (a i * t + b i) c • n i

/-- Forward limiting rank, using the same convention on lines parallel to the track. -/
def endRank (I : Finset ι) (n : ι → V) (a b : ι → ℝ) (c : ℝ) : V :=
  ∑ i ∈ I, (if a i = 0 then coeff (b i) c else if 0 < a i then 1 else 0 : ℝ) • n i

private lemma no_change {a b t u : ℝ} (htu : t ≤ u)
    (hn : ¬ (a ≠ 0 ∧ t ≤ -b/a ∧ -b/a ≤ u)) (c : ℝ) :
    coeff (a * t + b) c = coeff (a * u + b) c := by
  by_cases ha : a = 0
  · simp [ha]
  push Not at hn
  have hout : -b/a < t ∨ u < -b/a :=
    (lt_or_ge (-b/a) t).imp_right (hn ha)
  unfold coeff
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases hout with h | h
  · have hh := (div_lt_iff_of_neg ha).mp h
    have hx := mul_le_mul_of_nonpos_left htu ha.le
    rw [if_neg (by nlinarith), if_neg (by nlinarith), if_neg (by nlinarith), if_neg (by nlinarith)]
  · have hh := (lt_div_iff_of_neg ha).mp h
    have hx := mul_le_mul_of_nonpos_left htu ha.le
    rw [if_neg (by nlinarith), if_pos (by nlinarith), if_neg (by nlinarith), if_pos (by nlinarith)]
  · have hh := (div_lt_iff₀ ha).mp h
    have hx := mul_le_mul_of_nonneg_left htu ha.le
    rw [if_neg (by nlinarith), if_pos (by nlinarith), if_neg (by nlinarith), if_pos (by nlinarith)]
  · have hh := (lt_div_iff₀ ha).mp h
    have hx := mul_le_mul_of_nonneg_left htu ha.le
    rw [if_neg (by nlinarith), if_neg (by nlinarith), if_neg (by nlinarith), if_neg (by nlinarith)]

private lemma count_change (I : Finset ι) (n : ι → V) {M : ℝ} (hM : ∀i ∈ I, ‖n i‖ ≤ M)
    (v w : ι → ℝ) (hv : ∀i ∈ I, v i ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀i ∈ I, w i ∈ Set.Icc (0:ℝ) 1) (p : ι → Prop) [DecidablePred p]
    (heq : ∀i ∈ I, ¬p i → v i = w i) :
    dist (∑i ∈ I, v i • n i) (∑i ∈ I, w i • n i) ≤ M * (I.filter p).card := by
  classical
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I, (if p i then M else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      split_ifs with hp
      · exact ((mul_le_mul_of_nonneg_right (abs_le.mpr
          ⟨by linarith [(hv i hi).1,(hw i hi).2], by linarith [(hv i hi).2,(hw i hi).1]⟩ :
          |v i - w i| ≤ 1) (norm_nonneg _)).trans (by simpa using hM i hi))
      · simp [heq _ hi hp]
    _ = _ := by rw [Finset.sum_ite]; simp [mul_comm]

lemma dist_track (I : Finset ι) (n : ι → V) {M : ℝ} (hM : ∀i ∈ I, ‖n i‖ ≤ M)
    (a b : ι → ℝ) {c t u : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (htu : t ≤ u) :
    dist (track I n a b c t) (track I n a b c u) ≤
      M * (I.filter fun i => a i ≠ 0 ∧ t ≤ -b i/a i ∧ -b i/a i ≤ u).card :=
  count_change I n hM _ _ (fun _ _ => coeff_bounds _ hc) (fun _ _ => coeff_bounds _ hc)
    _ (fun _ _ hn => no_change htu hn _)

lemma dist_end (I : Finset ι) (n : ι → V) {M : ℝ} (hM : ∀i ∈ I, ‖n i‖ ≤ M)
    (a b : ι → ℝ) {c t : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) :
    dist (track I n a b c t) (endRank I n a b c) ≤
      M * (I.filter fun i => a i ≠ 0 ∧ t ≤ -b i/a i).card := by
  apply count_change I n hM _ _ (fun _ _ => coeff_bounds _ hc)
  · intro i hi
    split_ifs <;> first | exact coeff_bounds _ hc | simp
  · intro i hi hn
    by_cases hai : a i = 0
    · simp [hai]
    simp only [hai, ↓reduceIte, ne_eq, not_false_eq_true, true_and, not_le] at hn ⊢
    rcases lt_or_gt_of_ne hai with hs | hs
    · have hh := (div_lt_iff_of_neg hs).mp hn
      simp [coeff, hs.not_gt,
        show a i * t + b i ≠ 0 by nlinarith, show ¬0 < a i * t + b i by nlinarith]
    · have hh := (div_lt_iff₀ hs).mp hn
      simp [coeff, hs, show a i * t + b i ≠ 0 by nlinarith, show 0 < a i * t + b i by nlinarith]

/-- Ambient rank zonogon expressed by its supporting halfspaces. A closed ball inside this
set permits the endpoint test in every direction. -/
def zonogon (I : Finset ι) (n : ι → V) : Set V :=
  {y | ∀ d : V, ⟪y, d⟫_ℝ ≤ ∑ j ∈ I, max 0 ⟪n j, d⟫_ℝ}

lemma endRank_support (I : Finset ι) (n : ι → V) (b : ι → ℝ) (c : ℝ) (d : V) :
    ⟪endRank I n (fun j => ⟪n j, d⟫_ℝ) b c, d⟫_ℝ = ∑ j ∈ I, max 0 ⟪n j,d⟫_ℝ := by
  unfold endRank
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j hj
  rw [real_inner_smul_left]
  rcases lt_trichotomy 0 ⟪n j, d⟫_ℝ with h | h | h
  · simp [h, h.ne', h.le]
  · simp [← h]
  · simp [h.not_gt, h.ne, h.le]

lemma endRank_far (I : Finset ι) (n : ι → V) (b : ι → ℝ) (c : ℝ) {d z : V}
    (hd : ‖d‖ = 1) {R : ℝ} (hR : 0 ≤ R) (hball : Metric.closedBall z R ⊆ zonogon I n) :
    R ≤ dist (endRank I n (fun j => ⟪n j, d⟫_ℝ) b c) z := by
  have hp : z + R • d ∈ Metric.closedBall z R := by
    simp [Metric.mem_closedBall, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, hd]
  have hh := hball hp d
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd,
    ← endRank_support I n b c d] at hh
  have hh' := real_inner_le_norm (endRank I n (fun j => ⟪n j, d⟫_ℝ) b c-z) d
  rw [inner_sub_left, hd, mul_one] at hh'
  rw [dist_eq_norm]
  linarith

/-- Each traversing track reaches `k` flags in the enlarged rank disk. `B` bounds ties in
its intersection times (at most four for the conjecture); weights may be normalized or raw. -/
theorem many_flags (I : Finset ι) (n : ι → V) (a b : ι → ℝ) {c : ℝ}
    (hc : c ∈ Set.Icc (0:ℝ) 1) {M : ℝ} (hM : 0 < M) (hn : ∀i ∈ I, ‖n i‖ ≤ M)
    {z : V} {t R : ℝ} {k B : ℕ}
    (hstart : dist (track I n a b c t) z ≤ R)
    (hfar : R + M * k ≤ dist (endRank I n a b c) z)
    (htie : ∀ u : ℝ, (I.filter fun j => a j ≠ 0 ∧ -b j / a j = u).card ≤ B) :
    k ≤ (I.filter fun j => a j ≠ 0 ∧
        dist (track I n a b c (-b j / a j)) z ≤ R + M * (k + B : ℕ)).card := by
  classical
  let T := fun j => -b j/a j
  let J := I.filter fun j => a j ≠ 0 ∧ t ≤ T j
  have ht : dist (endRank I n a b c) z ≤ M * J.card + R := by
    refine (dist_triangle _ (track I n a b c t) _).trans (add_le_add ?_ hstart)
    rw [dist_comm]
    exact dist_end I n hn a b hc
  have hkR : M*(k:ℝ) ≤ M * J.card := by linarith
  have hk : k ≤ J.card := by exact_mod_cast (le_of_mul_le_mul_left hkR hM)
  apply (prefix_card J T hk).trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiJ, hr⟩ := Finset.mem_filter.mp hi
  obtain ⟨hiI, hia, htTi⟩ := Finset.mem_filter.mp hiJ
  refine Finset.mem_filter.mpr ⟨hiI, hia, ?_⟩
  apply (dist_triangle _ (track I n a b c t) _).trans
  rw [add_comm R]
  apply add_le_add _ hstart
  rw [dist_comm]
  refine (dist_track I n hn a b hc htTi).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
  apply Nat.cast_le.mpr
  have hs : I.filter (fun j => a j ≠ 0 ∧ t ≤ T j ∧ T j ≤ T i) ⊆
      (J.filter fun j => T j < T i) ∪ (I.filter fun j => a j ≠ 0 ∧ T j = T i) := by
    intro j hj
    obtain ⟨hjI, hja, htj, hle⟩ := Finset.mem_filter.mp hj
    rcases hle.lt_or_eq with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hjI, hja, htj⟩,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjI, hja, h⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hr.le (htie _)))

/-- Fractional tie convention on the normal rank of a physical point. -/
def rank (I : Finset ι) (n : ι → V) (off : ι → ℝ) (c : ℝ) (p : V) : V :=
  ∑ j ∈ I, (if ⟪n j, p⟫_ℝ - off j = 0 then c else if 0 < ⟪n j,p⟫_ℝ - off j
    then 1 else 0 : ℝ) • n j

lemma rank_line (I : Finset ι) (n : ι → V) (off : ι → ℝ) (p d : V) (c t : ℝ) :
    rank I n off c (p + t • d) =
      track I n (fun j => ⟪n j,d⟫_ℝ) (fun j => ⟪n j,p⟫_ℝ - off j) c t := by
  unfold rank track coeff
  apply Finset.sum_congr rfl
  intro j _
  have h : ⟪n j,p + t • d⟫_ℝ - off j = ⟪n j,d⟫_ℝ * t + (⟪n j,p⟫_ℝ - off j) := by
    rw [inner_add_right, inner_smul_right]; ring
  rw [h]

/-- Crossing of the parametrized line `p+ℝd` with the hyperplane of affine equation
`⟨n,x⟩=off`, used only when `⟨n,d⟫≠0`. -/
def cross (p d n : V) (off : ℝ) : V := p + (-(⟪n,p⟫_ℝ - off)/⟪n,d⟫_ℝ) • d

lemma cross_eq (p d n : V) (off : ℝ) (hne : ⟪n,d⟫_ℝ ≠ 0) :
    ⟪n,cross p d n off⟫_ℝ = off := by
  unfold cross
  rw [inner_add_right, inner_smul_right, div_mul_cancel₀ _ hne]; ring

/-- Count all **ordered pairs** (each true crossing produces one flag for each of its two
nonparallel labels) whose rank position is in the closed radius-`r` disk about `z`. The line
in slot `i` is parametrized by `p i + t • d i`; the line in slot `j` has normal equation
`⟨n j,x⟩=off j`. In dimension two these are ordinary line-intersection flags. -/
def diskFlags (I : Finset ι) (n p d : ι → V) (off : ι → ℝ) (c : ℝ) (z : V)
    (r : ℝ) : ℕ := ∑ i ∈ I, (I.filter fun j => ⟪n j,d i⟫_ℝ ≠ 0 ∧
      dist (rank I n off c (cross (p i) (d i) (n j) (off j))) z ≤ r).card

/-- Local label-roster inequality in an actual finite arrangement. `J` can be *any* set of
labels of marks above the small rank disk; ranks include the chosen tie convention. The cost
per label is `k`, charged to the total number of pair flags in the slightly larger disk. -/
theorem roster_bound (I J : Finset ι) (hJ : J ⊆ I) (n p d : ι → V) (off : ι → ℝ)
    {c M R : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (hM : 0 < M) (hR : 0 ≤ R) (z : V)
    (k B : ℕ) (hn : ∀ i ∈ I, ‖n i‖ ≤ M) (hd : ∀ i ∈ J, ‖d i‖ = 1)
    (hcap : ∀ x : V, (I.filter (fun j => ⟪n j,x⟫_ℝ = off j)).card ≤ B)
    (hball : Metric.closedBall z (R + M*k) ⊆ zonogon I n)
    (hvisit : ∀ i ∈ J, ∃ t : ℝ, dist (rank I n off c (p i + t • d i)) z ≤ R) :
    J.card*k ≤ diskFlags I n p d off c z (R + M*(k+B : ℕ)) := by
  classical
  unfold diskFlags
  calc
    J.card*k = ∑ _i ∈ J, k := by simp
    _ ≤ ∑ i ∈ J, (I.filter fun j => ⟪n j, d i⟫_ℝ ≠ 0 ∧
        dist (rank I n off c (cross (p i) (d i) (n j) (off j))) z ≤ R + M*(k+B : ℕ)).card := by
      apply Finset.sum_le_sum
      intro i hi
      let a := fun j => ⟪n j,d i⟫_ℝ
      let b := fun j => ⟪n j,p i⟫_ℝ - off j
      obtain ⟨t,ht⟩ := hvisit i hi
      rw [rank_line] at ht
      have htie : ∀ u : ℝ, (I.filter fun j => a j ≠ 0 ∧ -b j / a j = u).card ≤ B := by
        intro u
        apply (Finset.card_le_card _).trans (hcap (p i + u • d i))
        intro j hj
        obtain ⟨hj,hja,heq⟩ := Finset.mem_filter.mp hj
        apply Finset.mem_filter.mpr ⟨hj, ?_⟩
        rw [← heq]
        exact cross_eq _ _ _ _ hja
      have H := many_flags I n a b hc hM hn ht
        (endRank_far I n b c (hd i hi) (by positivity : 0 ≤ R+M*k) hball) htie
      simpa [cross, rank_line, a, b] using H
    _ ≤ _ := Finset.sum_le_sum_of_subset hJ

/-- Trivial global flag budget; no transversality, multiplicity or cap is used here. -/
theorem diskFlags_le_sq (I : Finset ι) (n p d : ι → V) (off : ι → ℝ) (c : ℝ) (z : V)
    (r : ℝ) : diskFlags I n p d off c z r ≤ I.card ^ 2 := by
  unfold diskFlags
  calc
    _ ≤ ∑ _i ∈ I, I.card := Finset.sum_le_sum fun _ _ => Finset.card_filter_le ..
    _ = _ := by simp [pow_two]

end

end Erdos101.RankRoster
