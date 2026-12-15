import Submission.Reference
import Submission.BlockTarget
import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution

/-! Passing from compatible estimates on finite collections of blocks to the limit. -/
namespace Erdos66
open AdditiveCombinatorics Filter Finset Real
open scoped Topology
noncomputable section

/-- Take a limit of finite witnesses along an ultrafilter. Every coordinate has
finite range, and every estimate uses only finitely many coordinates. -/
private theorem allBlocks_of_finite (h : FiniteBlocks) : AllBlocks := by
  obtain ⟨k, ε, hε, h⟩ := h
  choose B hfit hok using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hlim (a : ℕ) : ∃ s ∈ (block a).powerset, ∀ᶠ M in U, B M a = s := by
    apply (Ultrafilter.eventually_exists_mem_iff (f := U) (P := fun s M ↦ B M a = s)
      (block a).powerset.finite_toSet).mp
    exact Eventually.of_forall fun M ↦ ⟨B M a, mem_powerset.mpr (hfit M a), rfl⟩
  choose A hA hlim using hlim
  refine ⟨k, ε, A, hε, fun a ↦ mem_powerset.mp (hA a), ?_⟩
  intro b hb n hn
  have heq : ∀ᶠ M in U, ∀ a ∈ Icc k b, B M a = A a :=
    (eventually_all_finset _).mpr fun a _ ↦ hlim a
  have hge : ∀ᶠ M in U, b ≤ M := (eventually_ge_atTop b).filter_mono (Ultrafilter.of_le _)
  obtain ⟨M, he, hM⟩ := (heq.and hge).exists
  have hsum : ∑ a ∈ Icc k b, actual A a b n = ∑ a ∈ Icc k b, actual (B M) a b n := by
    refine sum_congr rfl fun a ha ↦ ?_
    rw [actual, actual, he a ha, he b (mem_Icc.mpr ⟨hb, le_rfl⟩)]
  rw [hsum]
  exact hok M b (mem_Icc.mpr ⟨hb, hM⟩) n hn

/-! ### The partition into logarithmic blocks -/

private def level (n : ℕ) : ℕ := ⌊log n⌋₊

private lemma level_mono : Monotone level := by
  intro m n h
  apply Nat.floor_mono
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using log_natCast_nonneg n
  · exact log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h)

private lemma mem_nat_block {x a : ℕ} :
    (x : ℤ) ∈ block a ↔ 0 < (x : ℝ) ∧ level x = a := by
  rw [mem_block, Int.cast_natCast, level, Nat.floor_eq_iff (log_natCast_nonneg x)]
  by_cases hx : 0 < (x : ℝ)
  · rw [le_log_iff_exp_le hx, log_lt_iff_lt_exp hx, and_iff_right hx]
  · exact iff_of_false (fun h ↦ hx ((exp_pos _).trans_le h.1)) (fun h ↦ hx h.1)

private def joined (A : ℕ → Finset ℤ) (k : ℕ) : Set ℕ :=
  {x | k ≤ level x ∧ (x : ℤ) ∈ A (level x)}

private lemma mem_joined_block {x k : ℕ} : x ∈ joined block k ↔ ⌈exp k⌉₊ ≤ x := by
  simp only [joined, Set.mem_ofPred_eq, mem_nat_block, and_true, Nat.ceil_le,
    level, Nat.le_floor_iff (log_natCast_nonneg x)]
  exact ⟨fun ⟨h, hx⟩ ↦ (le_log_iff_exp_le hx).mp h, fun h ↦
    have hx := (exp_pos _).trans_le h
    ⟨(le_log_iff_exp_le hx).mpr h, hx⟩⟩

private def onBlock (A : ℕ → Finset ℤ) (w : ℤ → ℝ) (a x : ℕ) : ℝ :=
  if (x : ℤ) ∈ A a then w x else 0

private lemma indicator_joined {A : ℕ → Finset ℤ} (hA : Fits A) (w : ℤ → ℝ) (k : ℕ)
    {x n : ℕ} (hxn : x ≤ n) :
    (joined A k).indicator (fun i ↦ w i) x = ∑ a ∈ Icc k (level n), onBlock A w a x := by
  classical
  rw [sum_eq_ite (level x)]
  · by_cases h : k ≤ level x <;> simp [Set.indicator, joined, level_mono hxn, onBlock, h]
  · intro a _ hne
    exact if_neg fun h ↦ hne (mem_nat_block.mp (hA a h)).2.symm

/-! ### Weighted ordered pairs -/

private def pairSum (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), f i * f (n - i)

private lemma pairSum_one (S : Set ℕ) (n : ℕ) :
    pairSum (S.indicator (fun _ ↦ 1)) n = (sumRep S n : ℝ) := by
  classical
  calc
    _ = ∑ _p ∈ (antidiagonal n).filter (fun p ↦ p.1 ∈ S ∧ p.2 ∈ S), (1 : ℝ) := by
      rw [sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases h : i ∈ S <;> simp [Set.indicator, h]
    _ = _ := by simp [sumRep_def]

private def cross (A : ℕ → Finset ℤ) (w : ℤ → ℝ) (n a b : ℕ) : ℝ :=
  ∑ x ∈ cells n (A a) (A b), w x * w (n - x)

private lemma cross_symm (A : ℕ → Finset ℤ) (w : ℤ → ℝ) (n a b : ℕ) :
    cross A w n a b = cross A w n b a := by
  unfold cross
  refine sum_bij' (fun x _ ↦ (n : ℤ) - x) (fun x _ ↦ (n : ℤ) - x) ?_ ?_ ?_ ?_ ?_ <;>
    simp [and_comm, mul_comm]

private lemma block_nonneg {a : ℕ} {x : ℤ} (hx : x ∈ block a) : 0 ≤ x := by
  have h : (0 : ℝ) ≤ x := (exp_pos _).le.trans (mem_block.mp hx).1
  exact_mod_cast h

private lemma cross_range {A : ℕ → Finset ℤ} (hA : Fits A) (w : ℤ → ℝ) (n a b : ℕ) :
    cross A w n a b =
      ∑ i ∈ range (n + 1), onBlock A w a i * onBlock A w b (n - i) := by
  symm
  calc
    _ = ∑ i ∈ (range (n + 1)).filter (fun i : ℕ ↦ (i : ℤ) ∈ A a ∧ ((n - i : ℕ) : ℤ) ∈ A b),
        w i * w (↑(n - i) : ℤ) := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases h : (i : ℤ) ∈ A a <;> simp [onBlock, h, mul_ite]
    _ = _ := by
      unfold cross
      refine sum_bij (fun i _ ↦ (i : ℤ)) ?_ ?_ ?_ ?_
      · intro i hi
        obtain ⟨hr, ha, hb⟩ := mem_filter.mp hi
        rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hr))] at hb
        exact mem_cells.mpr ⟨ha, hb⟩
      · intro i _ j _ hij
        exact_mod_cast hij
      · intro x hx
        obtain ⟨ha, hb⟩ := mem_cells.mp hx
        have hx₀ := block_nonneg (hA a ha)
        have hx₁ := block_nonneg (hA b hb)
        refine ⟨x.toNat, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, ?_⟩, by omega⟩
        · rwa [Int.toNat_of_nonneg hx₀]
        · rwa [show ((n - x.toNat : ℕ) : ℤ) = n - x by omega]
      · intro i hi
        rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))]

/-- Split a square into its upper triangle and the reflection of its strict lower triangle. -/
private lemma sum_ords (f : ℕ → ℕ → ℝ) (hf : ∀ a b, f a b = f b a) (k L : ℕ) :
    ∑ a ∈ Icc k L, ∑ b ∈ Icc k L, f a b =
      ∑ b ∈ Icc k L, ∑ a ∈ Icc k b, (ords a b : ℝ) * f a b := by
  calc
    _ = (∑ a ∈ Icc k L, ∑ b ∈ Icc k L, if a ≤ b then f a b else 0) +
        (∑ b ∈ Icc k L, ∑ a ∈ Icc k L, if a < b then f a b else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b _ ↦ ?_
      rcases le_or_gt a b with h | h
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mpr h, hf b a]
    _ = _ := by
      rw [sum_comm, ← sum_add_distrib]
      refine sum_congr rfl fun b hb ↦ ?_
      have he : Icc k b = (Icc k L).filter (· ≤ b) := by
        have := (mem_Icc.mp hb).2
        ext a
        simp only [mem_filter, mem_Icc]
        omega
      rw [he, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, h.le, h.ne, ords, two_mul]
      · simp [ords]
      · simp [not_le.mpr h, not_lt.mpr h.le]

/-- Weighted contribution from pairs with larger block index `b`. -/
private def piece (A : ℕ → Finset ℤ) (w : ℤ → ℝ) (k b n : ℕ) : ℝ :=
  ∑ a ∈ Icc k b, (ords a b : ℝ) * cross A w n a b

private lemma pairSum_pieces {A : ℕ → Finset ℤ} (hA : Fits A) (w : ℤ → ℝ) (k n : ℕ) :
    pairSum ((joined A k).indicator (fun i ↦ w i)) n =
      ∑ b ∈ Icc k (level n), piece A w k b n := by
  unfold piece
  rw [← sum_ords (cross A w n) (cross_symm A w n)]
  simp_rw [cross_range hA]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [indicator_joined hA w k (Nat.le_of_lt_succ (mem_range.mp hi)),
    indicator_joined hA w k (Nat.sub_le n i), sum_mul]
  simp_rw [mul_sum]

private lemma piece_notMem {A : ℕ → Finset ℤ} (hA : Fits A) (w : ℤ → ℝ) (k : ℕ)
    {b n : ℕ} (hn : (n : ℤ) ∉ targets b) : piece A w k b n = 0 := by
  refine sum_eq_zero fun a ha ↦ mul_eq_zero_of_right _ (sum_eq_zero fun x hx ↦ ?_)
  obtain ⟨hx, hy⟩ := mem_cells.mp hx
  obtain ⟨hx₀, hx₁⟩ := mem_block.mp (hA a hx)
  obtain ⟨hy₀, hy₁⟩ := mem_block.mp (hA b hy)
  rw [Int.cast_sub] at hy₀ hy₁
  have hab : exp ((a : ℝ) + 1) ≤ exp ((b : ℝ) + 1) := by
    have := (mem_Icc.mp ha).2
    gcongr
  exfalso
  apply hn
  rw [mem_targets]
  constructor <;> linarith [exp_pos (a : ℝ)]

private lemma level_lt_of_target {b n : ℕ} (hn : (n : ℤ) ∈ targets b) : level n < b + 2 := by
  rw [mem_targets, Int.cast_natCast] at hn
  apply (Nat.floor_lt (log_natCast_nonneg n)).mpr
  apply (log_lt_iff_lt_exp ((exp_pos _).trans_le hn.1)).mpr
  refine hn.2.trans ?_
  rw [Nat.cast_add, Nat.cast_ofNat, show (b : ℝ) + 2 = 1 + (b + 1) by ring, exp_add 1]
  exact mul_lt_mul_of_pos_right exp_one_gt_two (exp_pos _)

/-- Only the two highest blocks can contribute to this convolution. -/
private lemma pairSum_two {A : ℕ → Finset ℤ} (hA : Fits A) (w : ℤ → ℝ)
    {k n : ℕ} (hk : k < level n) :
    pairSum ((joined A k).indicator (fun i ↦ w i)) n =
      piece A w k (level n - 1) n + piece A w k (level n) n := by
  rw [pairSum_pieces hA]
  refine sum_eq_add_of_mem _ _ (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega))
    (by omega) fun b hb hne ↦ piece_notMem hA w k ?_
  intro hn
  have := level_lt_of_target hn
  have := (mem_Icc.mp hb).2
  omega

/-! ### Removing a fixed initial segment of the reference sequence -/

private lemma logN_tendsto : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma level_tendsto : Tendsto level atTop atTop :=
  tendsto_nat_floor_atTop.comp logN_tendsto

private lemma refSeq_tendsto_zero : Tendsto refSeq atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ ↦ exp (-log n / 2)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp logN_tendsto).atBot_div_const
      (by norm_num))
  refine squeeze_zero' (Eventually.of_forall fun n ↦ (ref_pos n).le) ?_ he
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : exp (log n) ≤ ((n : ℤ) : ℝ) := by rw [Int.cast_natCast, exp_log (by positivity)]
  simpa [refZ] using refZ_le hn'

/-- For large `n` the two omitted ends are disjoint and are reflections of each other. -/
private lemma pairSum_cut (d n : ℕ) (hn : d + d ≤ n) :
    pairSum (fun i ↦ if d ≤ i then refSeq i else 0) n =
      1 - 2 * ∑ i ∈ range d, refSeq i * refSeq (n - i) := by
  let f (i : ℕ) := if i < d then refSeq i * refSeq (n - i) else 0
  have hf : ∑ i ∈ range (n + 1), f i = ∑ i ∈ range d, refSeq i * refSeq (n - i) := by
    have hr : (range (n + 1)).filter (· < d) = range d := by
      ext i
      simp only [mem_range, mem_filter]
      omega
    unfold f
    rw [← sum_filter, hr]
  have he : (∑ i ∈ range (n + 1), f i) + (∑ i ∈ range (n + 1), f (n - i)) =
      2 * ∑ i ∈ range d, refSeq i * refSeq (n - i) := by
    have hr : ∑ i ∈ range (n + 1), f (n - i) = ∑ i ∈ range (n + 1), f i :=
      sum_range_reflect f (n + 1)
    rw [hr, hf, two_mul]
  rw [eq_sub_iff_add_eq, ← he, pairSum, ← sum_add_distrib, ← sum_add_distrib, ← ref_conv n]
  refine sum_congr rfl fun i hi ↦ ?_
  have hin := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [f, Nat.sub_sub_self hin]
  split_ifs <;> first | omega | simp [mul_comm]

private lemma ref_limit (k : ℕ) :
    Tendsto (pairSum ((joined block k).indicator (fun i ↦ refZ i))) atTop (𝓝 1) := by
  let d := ⌈exp k⌉₊
  have hi (i : ℕ) : Tendsto (fun n ↦ refSeq i * refSeq (n - i)) atTop (𝓝 0) := by
    simpa using (refSeq_tendsto_zero.comp (tendsto_sub_atTop_nat i)).const_mul (refSeq i)
  have hs : Tendsto (fun n ↦ ∑ i ∈ range d, refSeq i * refSeq (n - i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range d) (fun i _ ↦ hi i)
  have hl : Tendsto (fun n ↦ 1 - 2 * ∑ i ∈ range d, refSeq i * refSeq (n - i))
      atTop (𝓝 1) := by simpa using (hs.const_mul 2).const_sub 1
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop (d + d)] with n hn
  rw [← pairSum_cut d n hn]
  congr 1
  ext i
  simp [Set.indicator, mem_joined_block, d, refZ]

/-! ### Comparison with the ideal weights -/

private lemma fits_block : Fits block := fun _ ↦ Subset.rfl

private lemma piece_actual (A : ℕ → Finset ℤ) (k b n : ℕ) :
    piece A (fun _ ↦ 1) k b n = ∑ a ∈ Icc k b, actual A a b n := by
  simp [piece, cross, actual]

private lemma piece_ideal_le (k b n : ℕ) : |piece block refZ k b n| ≤ 100 := by
  change |∑ a ∈ Icc k b, ideal a b n| ≤ 100
  rw [abs_of_nonneg (sum_nonneg fun a _ ↦ ideal_nonneg a b n)]
  have hsub : Icc k b ⊆ range (b + 1) := fun a ha ↦
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp ha).2)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ ↦ ideal_nonneg a b n)).trans
    (ideals_le b n)

private lemma piece_error {A : ℕ → Finset ℤ} {k b : ℕ} {δ : ℝ} (hA : Fits A)
    (hok : BlockOK A k b δ) (n : ℕ) :
    |piece A (fun _ ↦ 1) k b n - b * piece block refZ k b n| ≤ |δ| * b := by
  by_cases hn : (n : ℤ) ∈ targets b
  · rw [piece_actual]
    exact (hok n hn).trans (mul_le_mul_of_nonneg_right (le_abs_self δ) (Nat.cast_nonneg _))
  rw [piece_notMem hA _ _ hn, piece_notMem fits_block _ _ hn, mul_zero, sub_zero, abs_zero]
  positivity

/-- On either relevant block, replacing `b` by `log n` in the main term costs
at most twice the uniform bound for the ideal mass. -/
private lemma normalized_error {A : ℕ → Finset ℤ} {k b n : ℕ} {δ : ℝ} (hA : Fits A)
    (hok : BlockOK A k b δ) (hn : 0 < log n) (hb : b ≤ level n) (hb' : level n ≤ b + 1) :
    ‖piece A (fun _ ↦ 1) k b n / log n - piece block refZ k b n‖ ≤ |δ| + 200 / log n := by
  have hbl : (b : ℝ) ≤ log n :=
    (Nat.cast_le.mpr hb).trans (Nat.floor_le (log_natCast_nonneg n))
  have hdiff : |(b : ℝ) - log n| ≤ 2 := by
    have hu : (level n : ℝ) ≤ b + 1 := by exact_mod_cast hb'
    rw [abs_of_nonpos (sub_nonpos.mpr hbl)]
    linarith [show log n < (level n : ℝ) + 1 from Nat.lt_floor_add_one _]
  rw [Real.norm_eq_abs, div_sub' hn.ne', abs_div, abs_of_pos hn, div_le_iff₀ hn,
    add_mul, div_mul_cancel₀ _ hn.ne']
  refine (abs_sub_le _ ((b : ℝ) * piece block refZ k b n) _).trans (add_le_add ?_ ?_)
  · exact (piece_error hA hok n).trans (mul_le_mul_of_nonneg_left hbl (abs_nonneg _))
  · rw [← sub_mul, abs_mul]
    exact (mul_le_mul hdiff (piece_ideal_le k b n) (abs_nonneg _) (by norm_num)).trans_eq
      (by norm_num)

private lemma error_tendsto {A : ℕ → Finset ℤ} {k : ℕ} {ε : ℕ → ℝ} (hA : Fits A)
    (hε : Tendsto ε atTop (𝓝 0)) (hok : ∀ b, k ≤ b → BlockOK A k b (ε b))
    (B : ℕ → ℕ) (hB : ∀ n, B n ≤ level n ∧ level n ≤ B n + 1) :
    Tendsto (fun n ↦ piece A (fun _ ↦ 1) k (B n) n / log n - piece block refZ k (B n) n)
      atTop (𝓝 0) := by
  have ht : Tendsto B atTop atTop :=
    tendsto_atTop_mono (f := fun n ↦ level n - 1) (fun n ↦ Nat.sub_le_iff_le_add.mpr (hB n).2)
      ((tendsto_sub_atTop_nat 1).comp level_tendsto)
  have hu : Tendsto (fun n ↦ |ε (B n)| + 200 / log n) atTop (𝓝 0) := by
    simpa using (hε.comp ht).abs.add (logN_tendsto.const_div_atTop 200)
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [ht.eventually_ge_atTop k, logN_tendsto.eventually_gt_atTop 0] with n hk hn
  exact normalized_error hA (hok _ hk) hn (hB n).1 (hB n).2

/-- The finite block estimates suffice, with limiting constant `1`. -/
theorem of_finite_blocks (h : FiniteBlocks) : ∃ A : Set ℕ,
    Tendsto (fun n ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 1) := by
  obtain ⟨k, ε, A, hε, hA, hok⟩ := allBlocks_of_finite h
  refine ⟨joined A k, ?_⟩
  have hprev := error_tendsto hA hε hok (fun n ↦ level n - 1) (by intro n; omega)
  have hlast := error_tendsto hA hε hok level (by intro n; omega)
  have hlim := (hprev.add hlast).add (ref_limit k)
  rw [zero_add, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [level_tendsto.eventually_gt_atTop k] with n hk
  rw [pairSum_two fits_block refZ hk, ← pairSum_one, pairSum_two hA (fun _ ↦ 1) hk, add_div]
  abel

end
end Erdos66
