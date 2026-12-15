import Submission.Experiment
/-! Joint prefix transport on dyadic blocks. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {K l j u : ℕ} {I : Finset SP} {D : Pref} {z : Path}
variable {M : Mask} {J : Finset SP} {i : SP} {a b : ℕ × ℕ}

/-- The displacement and the set of flipped mask bits on the whole chain. -/
private def report (z : Path) (M : Mask) (I : Finset SP) (a : ℕ × ℕ) : GaussianInt × Finset SP :=
  (z a.2 - z a.1, I.filter fun i ↦ M i a.2 ≠ M i a.1)

private theorem displacement_count (w : Walk K (2^l) z) (hK : 1 ≤ K) (hu : u ≤ l) :
    (((pairs l u).image fun a ↦ z a.2 - z a.1).card : ℝ) ≤ (3 * ((K:ℝ) * 2^u))^2 := by
  let r := K * 2^u
  let B := Icc (-(r:ℤ)) r
  have hb : B.card ≤ 3 * r := by
    have hr : 0 < r := Nat.mul_pos hK (by positivity)
    unfold B
    rw [Int.card_Icc]
    omega
  have hc : ((pairs l u).image fun a ↦ z a.2 - z a.1).card ≤ (B ×ˢ B).card := by
    refine card_le_card_of_injOn (fun x : GaussianInt ↦ (x.re,x.im)) ?_ ?_
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨ht,hs⟩ := (pairs_mem hu).mp ha
      have h : Box (z a.2 - z a.1) r :=
        (w.lip a.2 a.1 (times_mem.mp (blk_times hu ht hs)) (times_mem.mp ht)).mono
          (Nat.mul_le_mul_left _ (blk_dist hs).le)
      simp only [mem_coe, mem_product, B, mem_Icc]
      unfold Box at h
      omega
    · exact fun _ _ _ _ he ↦ Zsqrtd.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
  rw [card_product] at hc
  have hd : ((pairs l u).image fun a ↦ z a.2 - z a.1).card ≤ (3 * (K * 2^u))^2 := by
    rw [sq]
    exact hc.trans (Nat.mul_le_mul hb hb)
  exact_mod_cast hd

/-- Charge `j+1` bits per flip, allowing a bounded normalization factor. -/
private theorem flip_mass (hn : I.card ≤ 2^(j+1)) :
    ∑ J ∈ I.powerset, (((2:ℝ)^(j+1))⁻¹)^J.card ≤ Real.exp 1 := by
  have hn' : (I.card:ℝ) ≤ 2^(j+1) := by exact_mod_cast hn
  have h := Real.prod_one_add_le_exp_sum I (f := fun _ ↦ ((2:ℝ)^(j+1))⁻¹)
    (fun _ ↦ by positivity)
  rw [prod_one_add, sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at h
  simp only [prod_const] at h
  exact h.trans (Real.exp_le_exp.mpr (div_le_one_of_le₀ hn' (by positivity)))

private theorem report_info (w : Walk K (2^l) z) (hK : 1 ≤ K) (hu : u ≤ l)
    (M : Mask) (hn : I.card ≤ 2^(j+1)) {β : Type*} [DecidableEq β] (X : ℕ × ℕ → β) :
    info (pairs l u) X (report z M I) ≤
      2 * ((u:ℝ) + Real.log K + 2) + 1 + ((j:ℝ) + 1) *
        (𝔼 a ∈ pairs l u, (changes I M a.2 a.1 : ℝ)) := by
  let B := 3 * ((K:ℝ) * 2^u)
  let q := ((2:ℝ)^(j+1))⁻¹
  let f := fun d : GaussianInt × Finset SP ↦ q^d.2.card / (B^2 * Real.exp 1)
  have hp : ∀ d, 0 < f d := by intro d; unfold f B q; positivity
  have hm : ∑ d ∈ (pairs l u).image (report z M I), f d ≤ 1 := by
    let S := (pairs l u).image fun a ↦ z a.2 - z a.1
    have hs : (pairs l u).image (report z M I) ⊆ S ×ˢ I.powerset := by
      intro d hd
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
      exact mem_product.mpr ⟨mem_image_of_mem _ ha, mem_powerset.mpr (filter_subset ..)⟩
    refine (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ ↦ (hp d).le)).trans ?_
    rw [sum_product]
    simp only [f, ← sum_div, sum_const, nsmul_eq_mul]
    exact div_le_one_of_le₀ (mul_le_mul (displacement_count w hK hu) (flip_mass hn)
      (sum_nonneg fun _ _ ↦ by positivity) (sq_nonneg _)) (by positivity)
  have h2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hB : Real.log (B^2 * Real.exp 1) ≤ 2 * ((u:ℝ) + Real.log K + 2) + 1 := by
    unfold B
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg u)]
  have hq : -Real.log q ≤ (j:ℝ) + 1 := by
    unfold q
    rw [Real.log_inv, neg_neg, Real.log_pow, Nat.cast_add_one]
    exact mul_le_of_le_one_right (by positivity) h2
  refine (info_le _ X _ f (fun _ _ ↦ hp _) hm).trans ?_
  rw [mul_expect, ← expect_const (pairs_ne hu) (2 * ((u:ℝ) + Real.log K + 2) + 1),
    ← expect_add_distrib]
  refine expect_le_expect fun a _ ↦ ?_
  change -Real.log (q^(changes I M a.2 a.1) / (B^2 * Real.exp 1)) ≤ _
  rw [Real.log_div (by unfold q; positivity) (by unfold B; positivity), Real.log_pow, neg_sub,
    sub_eq_add_neg, mul_comm _ (Real.log q), ← neg_mul]
  exact add_le_add hB (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _))

/- Coupling the two refined conditional laws -/

private theorem report_pos (hd : report z M I b = report z M I a) (i : SP) (x : F i) :
    pos z i b.1 = x + pos z i a.1 ↔ pos z i b.2 = x + pos z i a.2 := by
  have h : pos z i b.2 - pos z i b.1 = pos z i a.2 - pos z i a.1 := by
    simpa only [pos, report, map_sub] using congrArg (red i) (congrArg Prod.fst hd)
  constructor <;> intro hx
  · linear_combination h + hx
  · linear_combination hx - h

private theorem report_mask (hd : report z M I b = report z M I a) (hi : i ∈ I) :
    M i b.2 = M i b.1 ↔ M i a.2 = M i a.1 := by
  have h : i ∈ (report z M I b).2 ↔ i ∈ (report z M I a).2 := by rw [hd]
  simpa only [report, mem_filter, hi, true_and, ne_eq, not_iff_not] using h

private theorem report_obs (hd : report z M I b = report z M I a) (hi : i ∈ I) :
    obs z M i b.1 = obs z M i a.1 ↔ obs z M i b.2 = obs z M i a.2 := by
  have h : ∀ u v x y : Bool, (u = v ↔ x = y) → (v = y ↔ u = x) := by decide
  simp only [obs, Prod.mk.injEq]
  exact and_congr (by simpa using report_pos hd i 0) (h _ _ _ _ (report_mask hd hi))

private def refined (l u : ℕ) (z : Path) (M : Mask) (I J : Finset SP)
    (p : ℕ × ℕ → ℕ) (a : ℕ × ℕ) :=
  cell (pairs l u) (fun b ↦ (prior z M J (p b), report z M I b)) a

private theorem refined_eq (l u : ℕ) (z : Path) (M : Mask) (hJ : J ⊆ I) (a : ℕ × ℕ) :
    refined l u z M I J Prod.fst a = refined l u z M I J Prod.snd a := by
  refine filter_congr fun b _ ↦ ?_
  simp only [Prod.mk.injEq, prior_eq]
  exact and_congr_left fun hd ↦ forall_congr' fun _ ↦ forall_congr' fun hi ↦ report_obs hd (hJ hi)

/-- Center the false slice at the observed position. -/
private def slice (f : F i × Bool → ℝ) (y x : F i) := f (x + y, false)

private theorem slice_hell (f g : F i × Bool → ℝ) (y : F i) :
    hell (slice f y) (slice g y) ≤ hell f g := by
  refine (hell_comp (fun x ↦ f (x,false)) (fun x ↦ g (x,false)) (Equiv.addRight y)).le.trans ?_
  unfold hell
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun x _ ↦ ?_
  rw [Fintype.sum_bool]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- If the bit at `i` agrees, it agrees everywhere on this refined cell. -/
private theorem refined_match (l u : ℕ) (z : Path) (hJ : J ⊆ I) (hi : i ∈ I)
    (hm : M i a.2 = M i a.1) :
    slice (law (refined l u z M I J Prod.fst a) (fun b ↦ obs z M i b.1)) (pos z i a.1) =
    slice (law (refined l u z M I J Prod.snd a) (fun b ↦ obs z M i b.2)) (pos z i a.2) := by
  funext x
  unfold slice
  rw [← refined_eq l u z M hJ a, law_avg, law_avg]
  refine expect_congr rfl fun b hb ↦ ?_
  have hd : report z M I b = report z M I a := (Prod.mk.inj (mem_filter.mp hb).2).2
  simp only [obs, Prod.mk.injEq, report_pos hd i x, (report_mask hd hi).mpr hm]

private theorem hell_subprob {α : Type*} [Fintype α] (f g : α → ℝ)
    (hf : (∀ x, 0 ≤ f x) ∧ ∑ x, f x ≤ 1) (hg : (∀ x, 0 ≤ g x) ∧ ∑ x, g x ≤ 1) :
    hell f g ≤ 2 := by
  calc
    _ ≤ ∑ x, (f x + g x) := by
      refine sum_le_sum fun x _ ↦ ?_
      linear_combination Real.sq_sqrt (hf.1 x) + Real.sq_sqrt (hg.1 x) +
        2 * mul_nonneg (Real.sqrt_nonneg (f x)) (Real.sqrt_nonneg (g x))
    _ ≤ 2 := by rw [sum_add_distrib]; linarith only [hf.2, hg.2]

/-- Hellinger cost of revealing the report, at the endpoint selected by `p`. -/
private def gap (l u : ℕ) (z : Path) (M : Mask) (I J : Finset SP) (i : SP)
    (p : ℕ × ℕ → ℕ) (a : ℕ × ℕ) :=
  hell (law (refined l u z M I J p a) (fun b ↦ obs z M i (p b)))
    (law (cell (pairs l u) (fun b ↦ prior z M J (p b)) a) (fun b ↦ obs z M i (p b)))

private theorem pair_bound (hu : u ≤ l) (z : Path) (M : Mask) (hi : i ∈ I)
    (hJ : D i ⊆ I) (ha : a ∈ pairs l u) :
    hell (predict l z M D i a.1) (predict l z M D i a.2) ≤
      2 * (gap l u z M I (D i) i Prod.fst a + gap l u z M I (D i) i Prod.snd a) +
      2 * (if M i a.2 ≠ M i a.1 then (1:ℝ) else 0) := by
  by_cases hm : M i a.2 ≠ M i a.1
  · rw [if_pos hm, mul_one]
    obtain ⟨ht,hs⟩ := mem_product.mp (mem_filter.mp ha).1
    refine (hell_subprob _ _ (predict_good l z M D i _ ht) (predict_good l z M D i _ hs)).trans ?_
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (add_nonneg
      (sum_nonneg fun _ _ ↦ sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)))
  rw [if_neg hm, mul_zero, add_zero]
  unfold gap
  rw [fst_cell_law hu (prior z M (D i)) (obs z M i) a,
    snd_cell_law hu (prior z M (D i)) (obs z M i) a]
  refine (hell_tri _ (slice (law (refined l u z M I (D i) Prod.fst a)
    (fun b ↦ obs z M i b.1)) (pos z i a.1)) _).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · rw [hell_symm]
    exact slice_hell _ _ (pos z i a.1)
  · rw [refined_match l u z hJ hi (not_ne_iff.mp hm)]
    exact slice_hell _ _ (pos z i a.2)

/- Along either endpoint the expected gaps telescope. -/

private def remain (l u : ℕ) (z : Path) (M : Mask) (I J : Finset SP) (p : ℕ × ℕ → ℕ) :=
  info (pairs l u) (fun a ↦ prior z M J (p a)) (report z M I)

private theorem gap_bound (l u : ℕ) (z : Path) (M : Mask) (I J : Finset SP) (i : SP)
    (p : ℕ × ℕ → ℕ) :
    (𝔼 a ∈ pairs l u, gap l u z M I J i p a) ≤
      remain l u z M I J p - remain l u z M I (insert i J) p := by
  refine (info_hell (pairs l u) (fun a ↦ prior z M J (p a)) (report z M I)
    (fun a ↦ obs z M i (p a))).trans_eq ?_
  unfold remain
  rw [info_congr (pairs l u) (fun a ↦ (prior z M J (p a), obs z M i (p a)))
    (fun a ↦ prior z M (insert i J) (p a)) (report z M I) (fun _ _ _ _ ↦ prior_insert.symm)]

private theorem cost_bound (hu : u ≤ l) (z : Path) (M : Mask) (hi : i ∈ I) (hJ : D i ⊆ I) :
    cost l u (predict l z M D) i ≤
      2 * ((remain l u z M I (D i) Prod.fst - remain l u z M I (insert i (D i)) Prod.fst) +
        (remain l u z M I (D i) Prod.snd - remain l u z M I (insert i (D i)) Prod.snd)) +
      2 * (𝔼 a ∈ pairs l u, if M i a.2 ≠ M i a.1 then (1:ℝ) else 0) := by
  have h := expect_le_expect (s := pairs l u) (fun _ ha ↦ pair_bound hu z M hi hJ ha)
  rw [avg_pairs hu (fun a ↦ hell (predict l z M D i a.1) (predict l z M D i a.2)),
    expect_add_distrib, ← mul_expect, ← mul_expect, expect_add_distrib] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add
    (gap_bound l u z M I (D i) i Prod.fst) (gap_bound l u z M I (D i) i Prod.snd))
    (by norm_num)) _)

private theorem chain_bound (hu : u ≤ l) (z : Path) (M : Mask) (hc : Chain D J) (hJ : J ⊆ I) :
    ∑ i ∈ J, cost l u (predict l z M D) i ≤
      2 * ((remain l u z M I ∅ Prod.fst - remain l u z M I J Prod.fst) +
        (remain l u z M I ∅ Prod.snd - remain l u z M I J Prod.snd)) +
      2 * ∑ i ∈ J, 𝔼 a ∈ pairs l u, if M i a.2 ≠ M i a.1 then (1:ℝ) else 0 := by
  induction hc with
  | empty => simp
  | @push J i _ hn he ih =>
    have hJ' := (subset_insert i J).trans hJ
    have h := cost_bound (D := D) hu z M (hJ (mem_insert_self i J)) (by rw [he]; exact hJ')
    rw [he] at h
    rw [sum_insert hn, sum_insert hn]
    exact (add_le_add h (ih hJ')).trans_eq (by ring)

theorem chain_transport (w : Walk K (2^l) z) (hK : 1 ≤ K)
    (hu : u ≤ l) (M : Mask) (hc : Chain D I) (hn : I.card ≤ 2^(j+1)) :
    ∑ i ∈ I, cost l u (predict l z M D) i ≤
      1000 * ((u:ℝ) + Real.log K + 1) + 1000 * ((j:ℝ)+1) *
        (𝔼 t ∈ times l, 𝔼 s ∈ blk u t, (changes I M s t : ℝ)) := by
  let m := 𝔼 a ∈ pairs l u, (changes I M a.2 a.1 : ℝ)
  have hm : 0 ≤ m := expect_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have he : (𝔼 t ∈ times l, 𝔼 s ∈ blk u t, (changes I M s t : ℝ)) = m :=
    (avg_pairs hu (fun a ↦ (changes I M a.2 a.1 : ℝ))).symm
  have h (p : ℕ × ℕ → ℕ) :
      remain l u z M I ∅ p - remain l u z M I I p ≤
        2 * ((u:ℝ) + Real.log K + 2) + 1 + ((j:ℝ) + 1) * m := by
    unfold remain
    exact (sub_le_self _ (info_nn ..)).trans (report_info w hK hu M hn _)
  have hc' := chain_bound hu z M hc (Subset.refl I)
  rw [← expect_sum_comm] at hc'
  simp_rw [sum_boole] at hc'
  rw [he]
  refine hc'.trans ?_
  change 2 * (_ + _) + 2 * m ≤ _
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast hK)
  linarith only [h Prod.fst, h Prod.snd, hlog, (Nat.cast_nonneg u : (0:ℝ) ≤ u), hm,
    mul_nonneg (Nat.cast_nonneg j) hm]

end Moat
